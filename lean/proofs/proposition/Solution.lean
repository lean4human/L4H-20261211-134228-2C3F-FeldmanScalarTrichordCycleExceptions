import Target

private lemma c99c_zmod_add_ne {n : ℕ} (hn : 6 ≤ n) (t : ZMod n) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1) : t + (m : ZMod n) ≠ t := by
  let : NeZero n := ⟨by omega⟩
  intro h
  have h0 : (m : ZMod n) = 0 := by
    have := sub_eq_zero.mpr h
    simpa [add_sub_cancel_left] using this
  have hdvd : n ∣ m := (ZMod.natCast_eq_zero_iff m n).mp h0
  have hle : n ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma c99c_zmod_cast_inj {n : ℕ} {a b : ℕ}
    (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  let : NeZero n := ⟨by omega⟩
  have h1 := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
  exact h1

private lemma c99c_zmod_val_one {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  let : NeZero n := ⟨by omega⟩
  have h : ((1 : ℕ) : ZMod n).val = 1 := ZMod.val_natCast_of_lt (by omega)
  simpa using h

private lemma c99c_window_unique_k {n : ℕ} (hn : 6 ≤ n) (t1 t2 : ZMod n)
    (k1 k2 : Fin (n - 3))
    (heq : ({t1, t1 + 1, t1 + ((k1.val + 2 : ℕ) : ZMod n)} : Set (ZMod n)) =
      {t2, t2 + 1, t2 + ((k2.val + 2 : ℕ) : ZMod n)}) : k1 = k2 := by
  let : NeZero n := ⟨by omega⟩
  have hk1 : k1.val < n - 3 := k1.isLt
  have hk2 : k2.val < n - 3 := k2.isLt
  have hk1_lt : k1.val + 2 < n := by omega
  have hk2_lt : k2.val + 2 < n := by omega
  have ht2_mem : t2 ∈ ({t1, t1 + 1, t1 + ((k1.val + 2 : ℕ) : ZMod n)} : Set (ZMod n)) := by
    rw [heq]; simp
  have ht2p1_mem : t2 + 1 ∈ ({t1, t1 + 1, t1 + ((k1.val + 2 : ℕ) : ZMod n)} : Set (ZMod n)) := by
    rw [heq]; simp
  have ht2k_mem : t2 + ((k2.val + 2 : ℕ) : ZMod n) ∈
      ({t1, t1 + 1, t1 + ((k1.val + 2 : ℕ) : ZMod n)} : Set (ZMod n)) := by
    rw [heq]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2_mem ht2p1_mem ht2k_mem
  rcases ht2_mem with h20 | h21 | h2k
  · subst h20
    rcases ht2k_mem with h0 | h1 | hk
    · exfalso; exact c99c_zmod_add_ne hn t2 (by omega) (by omega) h0
    · exfalso
      have h1' : ((k2.val + 2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        have h1'' : (k2.val : ZMod n) + 2 = 1 := by push_cast at h1; linear_combination h1
        push_cast; exact h1''
      have := c99c_zmod_cast_inj hk2_lt (by omega) h1'
      omega
    · have hk' : ((k2.val + 2 : ℕ) : ZMod n) = ((k1.val + 2 : ℕ) : ZMod n) := by
        linear_combination hk
      have := c99c_zmod_cast_inj hk2_lt hk1_lt hk'
      ext; omega
  · subst h21
    rcases ht2p1_mem with h0 | h1 | hk
    · exfalso
      have h0' : t1 + ((2 : ℕ) : ZMod n) = t1 := by
        push_cast; linear_combination h0
      exact c99c_zmod_add_ne hn t1 (by omega) (by omega) h0'
    · exfalso
      have h1' : (t1 + 1) + ((1 : ℕ) : ZMod n) = t1 + 1 := by simpa using h1
      exact c99c_zmod_add_ne hn (t1 + 1) (by omega) (by omega) h1'
    · have ht1_mem : t1 ∈ ({t1 + 1, t1 + 1 + 1, t1 + 1 + ((k2.val + 2 : ℕ) : ZMod n)} : Set (ZMod n)) := by
        rw [← heq]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1_mem
      rcases ht1_mem with h0 | h1 | hk2'
      · exfalso; exact c99c_zmod_add_ne hn t1 (m := 1) (by omega) (by omega) (by simpa using h0.symm)
      · exfalso
        have h1' : t1 + ((2 : ℕ) : ZMod n) = t1 := by
          push_cast; linear_combination -h1
        exact c99c_zmod_add_ne hn t1 (by omega) (by omega) h1'
      · exfalso
        have hsum : ((k2.val + 3 : ℕ) : ZMod n) = (0 : ZMod n) := by
          push_cast at hk2' ⊢; linear_combination -hk2'
        have hdvd : n ∣ k2.val + 3 := (ZMod.natCast_eq_zero_iff (k2.val + 3) n).mp hsum
        have hle : n ≤ k2.val + 3 := Nat.le_of_dvd (by omega) hdvd
        omega
  · subst h2k
    rcases ht2p1_mem with h0 | h1 | hk
    · exfalso
      have hsum : ((k1.val + 3 : ℕ) : ZMod n) = (0 : ZMod n) := by
        push_cast at h0 ⊢; linear_combination h0
      have hdvd : n ∣ k1.val + 3 := (ZMod.natCast_eq_zero_iff (k1.val + 3) n).mp hsum
      have hle : n ≤ k1.val + 3 := Nat.le_of_dvd (by omega) hdvd
      omega
    · exfalso
      have h1' : ((k1.val + 2 : ℕ) : ZMod n) = (0 : ZMod n) := by linear_combination h1
      have hdvd : n ∣ k1.val + 2 := (ZMod.natCast_eq_zero_iff (k1.val + 2) n).mp h1'
      have hle : n ≤ k1.val + 2 := Nat.le_of_dvd (by omega) hdvd
      omega
    · exfalso
      exact c99c_zmod_add_ne hn (t1 + ((k1.val + 2 : ℕ) : ZMod n)) (m := 1) (by omega) (by omega) (by simpa using hk)

private lemma c99c_hasCycle_of_witness {n : ℕ} (hn : 6 ≤ n)
    (w : Fin (n - 3) → ZMod n)
    (tOf : Fin (n - 3) → ZMod n)
    (kOf : Fin (n - 3) → Fin (n - 3))
    (hreal : ∀ i : Fin (n - 3),
      ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {tOf i, tOf i + 1, tOf i + ((kOf i).val + 2 : ℕ)})
    (hinj : Function.Injective kOf)
    (h012 : w ⟨0, by omega⟩ = 0 ∧ w ⟨1, by omega⟩ = 1 ∧ w ⟨2, by omega⟩ = 2) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  have hbij : Function.Bijective kOf := (Finite.injective_iff_bijective).mp hinj
  refine ⟨w, ⟨fun i => ⟨kOf i, tOf i, hreal i⟩, fun k => ?_⟩, h012⟩
  obtain ⟨i, hi⟩ := hbij.2 k
  refine ⟨i, ⟨tOf i, by rw [← hi]; exact hreal i⟩, ?_⟩
  intro j ⟨tj, htj⟩
  have hkj : kOf j = k := c99c_window_unique_k hn (tOf j) tj (kOf j) k ((hreal j).symm.trans htj)
  exact hinj (hkj.trans hi.symm)

private lemma c99c_set3_cab {α : Type*} (a b c : α) :
    ({c, a, b} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma c99c_set3_acb {α : Type*} (a b c : α) :
    ({a, c, b} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma c99c_set3_bac {α : Type*} (a b c : α) :
    ({b, a, c} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma c99c_set3_bca {α : Type*} (a b c : α) :
    ({b, c, a} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma c99c_set3_cba {α : Type*} (a b c : α) :
    ({c, b, a} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private def c99c_step (n : ℕ) (flip : ℕ → Bool) (j : ℕ) : ℕ :=
  if flip j then n + 1 - (j + 3) else j + 3

private def c99c_even_pos (n : ℕ) (flip : ℕ → Bool) (b : ℕ) : ZMod n :=
  1 + ∑ j ∈ Finset.range b, (c99c_step n flip j : ZMod n)

private def c99c_even_word (n : ℕ) (flip : ℕ → Bool) (i : Fin (n - 3)) : ZMod n :=
  if i.val = 0 then 0
  else if i.val = 1 then 1
  else if i.val = 2 then 2
  else
    let b := (i.val - 1) / 2
    if i.val % 2 = 1 then c99c_even_pos n flip b
    else c99c_even_pos n flip b + 1

private lemma c99c_even_cycle_of_flip {n : ℕ} (hn8 : 8 ≤ n) (heven : n % 2 = 0)
    (flip : ℕ → Bool)
    (hsum : ∑ j ∈ Finset.range (n / 2 - 2), (c99c_step n flip j : ZMod n) = -1) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  let : NeZero n := ⟨by omega⟩
  have hstep_bounds : ∀ j < n / 2 - 2, 3 ≤ c99c_step n flip j ∧ c99c_step n flip j ≤ n - 2 := by
    intro j hj; unfold c99c_step; split_ifs <;> omega
  have hpos_step : ∀ b, c99c_even_pos n flip (b + 1) =
      c99c_even_pos n flip b + (c99c_step n flip b : ZMod n) := by
    intro b; unfold c99c_even_pos; rw [Finset.sum_range_succ]; ring
  have hpos_last : c99c_even_pos n flip (n / 2 - 2) = 0 := by
    unfold c99c_even_pos; rw [hsum]; ring
  let kOf : Fin (n - 3) → Fin (n - 3) := fun i =>
    if i.val = 0 then ⟨0, by omega⟩
    else
      let j := (i.val - 1) / 2
      if i.val % 2 = 1 then ⟨c99c_step n flip j - 2, by have := hstep_bounds j (by omega); omega⟩
      else ⟨n + 1 - c99c_step n flip j - 2, by have := hstep_bounds j (by omega); omega⟩
  let tOf : Fin (n - 3) → ZMod n := fun i =>
    if i.val = 0 then 0
    else
      let j := (i.val - 1) / 2
      if i.val % 2 = 1 then c99c_even_pos n flip j
      else c99c_even_pos n flip (j + 1)
  have hword_eval : ∀ (idx : ℕ) (hidx : idx < n - 3),
      c99c_even_word n flip ⟨idx, hidx⟩ =
        if idx = 0 then 0
        else if idx % 2 = 1 then c99c_even_pos n flip ((idx - 1) / 2)
        else c99c_even_pos n flip ((idx - 1) / 2) + 1 := by
    intro idx hidx
    unfold c99c_even_word
    dsimp only
    by_cases h0 : idx = 0
    · simp [h0]
    · by_cases h1 : idx = 1
      · subst h1; simp [c99c_even_pos]
      · by_cases h2 : idx = 2
        · subst h2; simp [c99c_even_pos]; ring
        · simp [h0, h1, h2]
  have hreal : ∀ i : Fin (n - 3),
      ({c99c_even_word n flip i,
        c99c_even_word n flip ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        c99c_even_word n flip ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {tOf i, tOf i + 1, tOf i + ((kOf i).val + 2 : ℕ)} := by
    intro i
    have hilt : i.val < n - 3 := i.isLt
    by_cases h0 : i.val = 0
    · have hi1 : (i.val + 1) % (n - 3) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      have hi2 : (i.val + 2) % (n - 3) = 2 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      rw [hword_eval i.val i.isLt, hword_eval _ _, hword_eval _ _]
      simp only [hi1, hi2]
      simp [h0, tOf, kOf, c99c_even_pos, one_add_one_eq_two]
    · by_cases hodd : i.val % 2 = 1
      · set j := (i.val - 1) / 2
        have hj_lt : j < n / 2 - 2 := by omega
        have hi1_val : (i.val + 1) % (n - 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep_b := hstep_bounds j hj_lt
        rw [hword_eval i.val i.isLt, hword_eval _ _, hword_eval _ _]
        simp only [h0, hodd, ↓reduceIte, tOf, kOf, hi1_val]
        have h1ne0 : i.val + 1 ≠ 0 := by omega
        have h1even : (i.val + 1) % 2 ≠ 1 := by omega
        have h1div : (i.val + 1 - 1) / 2 = j := by omega
        simp only [h1ne0, h1even, h1div, ↓reduceIte]
        have hk_eq : c99c_step n flip j - 2 + 2 = c99c_step n flip j := by omega
        by_cases hlast : i.val + 2 = n - 3
        · have hi2_val : (i.val + 2) % (n - 3) = 0 := by rw [hlast, Nat.mod_self]
          simp only [hi2_val, ↓reduceIte]
          have hj1 : j + 1 = n / 2 - 2 := by omega
          have h0eq : (0 : ZMod n) = c99c_even_pos n flip j + ((c99c_step n flip j : ℕ) : ZMod n) := by
            rw [← hpos_step j, hj1, hpos_last]
          rw [hk_eq, ← h0eq]
        · have hi2_val : (i.val + 2) % (n - 3) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
          have h2ne0 : i.val + 2 ≠ 0 := by omega
          have h2odd : (i.val + 2) % 2 = 1 := by omega
          have h2div : (i.val + 2 - 1) / 2 = j + 1 := by omega
          simp only [hi2_val, h2ne0, h2odd, h2div, ↓reduceIte]
          rw [hk_eq, hpos_step j]
      · set j := (i.val - 1) / 2
        have hj_lt : j < n / 2 - 2 := by omega
        have hstep_b := hstep_bounds j hj_lt
        rw [hword_eval i.val i.isLt, hword_eval _ _, hword_eval _ _]
        simp only [h0, hodd, ↓reduceIte, tOf, kOf]
        have hk_eq : n + 1 - c99c_step n flip j - 2 + 2 = n + 1 - c99c_step n flip j := by omega
        have hcomp : c99c_even_pos n flip (j + 1) + ((n + 1 - c99c_step n flip j : ℕ) : ZMod n) =
            c99c_even_pos n flip j + 1 := by
          rw [hpos_step j, Nat.cast_sub (by omega)]
          push_cast
          simp only [ZMod.natCast_self]
          ring
        by_cases hlast : i.val + 1 = n - 3
        · have hi1_val : (i.val + 1) % (n - 3) = 0 := by rw [hlast, Nat.mod_self]
          have hi2_val : (i.val + 2) % (n - 3) = 1 := by
            have : i.val + 2 = (n - 3) + 1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hi1_val, hi2_val, ↓reduceIte]
          have h1ne0 : (1 : ℕ) ≠ 0 := by omega
          have h1odd : (1 : ℕ) % 2 = 1 := rfl
          simp only [h1ne0, ↓reduceIte]
          have hj1 : j + 1 = n / 2 - 2 := by omega
          have hp0 : c99c_even_pos n flip ((1 - 1) / 2) = 1 := by simp [c99c_even_pos]
          rw [hp0, hk_eq, hcomp, hj1, hpos_last, zero_add]
          exact c99c_set3_cab 0 1 (c99c_even_pos n flip j + 1)
        · have hi1_val : (i.val + 1) % (n - 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hi2_val : (i.val + 2) % (n - 3) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
          have h1ne0 : i.val + 1 ≠ 0 := by omega
          have h1odd : (i.val + 1) % 2 = 1 := by omega
          have h1div : (i.val + 1 - 1) / 2 = j + 1 := by omega
          have h2ne0 : i.val + 2 ≠ 0 := by omega
          have h2even : (i.val + 2) % 2 ≠ 1 := by omega
          have h2div : (i.val + 2 - 1) / 2 = j + 1 := by omega
          simp only [hi1_val, hi2_val, h1ne0, h1odd, h1div, h2ne0, h2even, h2div, ↓reduceIte]
          rw [hk_eq, hcomp]
          exact c99c_set3_cab (c99c_even_pos n flip (j + 1)) (c99c_even_pos n flip (j + 1) + 1)
            (c99c_even_pos n flip j + 1)
  have hinj : Function.Injective kOf := by
    intro i1 i2 heq
    have hlt1 : i1.val < n - 3 := i1.isLt
    have hlt2 : i2.val < n - 3 := i2.isLt
    have hv := congrArg Fin.val heq
    dsimp only [kOf] at hv
    by_cases h10 : i1.val = 0 <;> by_cases h20 : i2.val = 0
    · ext; omega
    · simp only [h10, h20, ↓reduceIte] at hv
      have hb := hstep_bounds ((i2.val - 1) / 2) (by omega)
      split_ifs at hv <;> (dsimp only at hv; omega)
    · simp only [h10, h20, ↓reduceIte] at hv
      have hb := hstep_bounds ((i1.val - 1) / 2) (by omega)
      split_ifs at hv <;> (dsimp only at hv; omega)
    · simp only [h10, h20, ↓reduceIte] at hv
      set j1 := (i1.val - 1) / 2
      set j2 := (i2.val - 1) / 2
      have hmin1 : c99c_step n flip j1 = j1 + 3 ∨ c99c_step n flip j1 = n + 1 - (j1 + 3) := by
        unfold c99c_step; split_ifs <;> simp
      have hmin2 : c99c_step n flip j2 = j2 + 3 ∨ c99c_step n flip j2 = n + 1 - (j2 + 3) := by
        unfold c99c_step; split_ifs <;> simp
      by_cases hj : j1 = j2
      · have hjeq : (i1.val - 1) / 2 = (i2.val - 1) / 2 := hj
        dsimp only [j2] at hmin2
        split_ifs at hv <;>
          (dsimp only at hv; rw [hjeq] at hv; rcases hmin2 with h2 | h2 <;> (try rw [h2] at hv) <;> (ext; omega))
      · dsimp only [j1, j2] at hmin1 hmin2
        split_ifs at hv <;>
          (dsimp only at hv; rcases hmin1 with h1 | h1 <;> rcases hmin2 with h2 | h2 <;> (try rw [h1] at hv) <;> (try rw [h2] at hv) <;> (ext; omega))
  exact c99c_hasCycle_of_witness (by omega) (c99c_even_word n flip) tOf kOf hreal hinj
    (by simp [c99c_even_word])

private def c99c_odd_pos (n : ℕ) (flip : ℕ → Bool) (b : ℕ) : ZMod n :=
  3 + ∑ j ∈ Finset.range b, (c99c_step n flip j : ZMod n)

private def c99c_odd_word (n : ℕ) (flip : ℕ → Bool) (i : Fin (n - 3)) : ZMod n :=
  if i.val = 0 then 0
  else if i.val = 1 then 1
  else if i.val = 2 then 2
  else if i.val = 3 then ((n / 2 + 3 : ℕ) : ZMod n)
  else
    let b := (i.val - 4) / 2
    if i.val % 2 = 0 then c99c_odd_pos n flip b
    else c99c_odd_pos n flip b + 1

private lemma c99c_odd_word_012 {n : ℕ} (hn : 6 ≤ n) (flip : ℕ → Bool) :
    c99c_odd_word n flip ⟨0, by omega⟩ = 0 ∧
    c99c_odd_word n flip ⟨1, by omega⟩ = 1 ∧
    c99c_odd_word n flip ⟨2, by omega⟩ = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [c99c_odd_word]

private def c99c_odd_kOf {n : ℕ} (hn15 : 15 ≤ n) (hodd : n % 2 = 1) (flip : ℕ → Bool)
    (i : Fin (n - 3)) : Fin (n - 3) :=
  let m := n / 2
  have hstep_bounds : ∀ j < m - 3, 3 ≤ c99c_step n flip j ∧ c99c_step n flip j ≤ n - 2 := by
    intro j hj; unfold c99c_step; split_ifs <;> omega
  if i.val = 0 then ⟨0, by omega⟩
  else if i.val = 1 then ⟨m, by omega⟩
  else if i.val = 2 then ⟨m - 1, by omega⟩
  else if i.val = 3 then ⟨m - 2, by omega⟩
  else
    let j := (i.val - 4) / 2
    if i.val % 2 = 0 then ⟨c99c_step n flip j - 2, by have := hstep_bounds j (by omega); omega⟩
    else ⟨n + 1 - c99c_step n flip j - 2, by have := hstep_bounds j (by omega); omega⟩

private lemma c99c_odd_kOf_inj {n : ℕ} (hn15 : 15 ≤ n) (hodd : n % 2 = 1) (flip : ℕ → Bool) :
    Function.Injective (c99c_odd_kOf hn15 hodd flip) := by
  set m := n / 2
  set kOf := c99c_odd_kOf hn15 hodd flip
  intro i1 i2 heq
  have hlt1 : i1.val < n - 3 := i1.isLt
  have hlt2 : i2.val < n - 3 := i2.isLt
  have hv := congrArg Fin.val heq
  have hrange : ∀ i : Fin (n - 3), 4 ≤ i.val →
      (kOf i).val = (i.val - 4) / 2 + 1 ∨ (kOf i).val = n - 1 - ((i.val - 4) / 2 + 3) := by
    intro i hi4
    have hilt : i.val < n - 3 := i.isLt
    unfold kOf c99c_odd_kOf; dsimp only
    simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
      show i.val ≠ 2 by omega, show i.val ≠ 3 by omega, ↓reduceIte]
    unfold c99c_step
    split_ifs <;> (dsimp only; omega)
  by_cases h1 : i1.val < 4 <;> by_cases h2 : i2.val < 4
  · have hcase : ∀ i : Fin (n - 3), i.val < 4 →
        (i.val = 0 ∧ (kOf i).val = 0) ∨ (i.val = 1 ∧ (kOf i).val = m) ∨
        (i.val = 2 ∧ (kOf i).val = m - 1) ∨ (i.val = 3 ∧ (kOf i).val = m - 2) := by
      intro i hi
      by_cases c0 : i.val = 0
      · left; exact ⟨c0, by simp [kOf, c99c_odd_kOf, c0]⟩
      · by_cases c1 : i.val = 1
        · right; left; exact ⟨c1, by simp [kOf, c99c_odd_kOf, c1, m]⟩
        · by_cases c2 : i.val = 2
          · right; right; left; exact ⟨c2, by simp [kOf, c99c_odd_kOf, c2, m]⟩
          · have c3 : i.val = 3 := by omega
            right; right; right; exact ⟨c3, by simp [kOf, c99c_odd_kOf, c3, m]⟩
    rcases hcase i1 h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hcase i2 h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (ext; omega)
  · have hr2 := hrange i2 (by omega)
    have h1v : (kOf i1).val = 0 ∨ (kOf i1).val = m ∨ (kOf i1).val = m - 1 ∨ (kOf i1).val = m - 2 := by
      unfold kOf c99c_odd_kOf; dsimp only; split_ifs <;> (dsimp only; omega)
    omega
  · have hr1 := hrange i1 (by omega)
    have h2v : (kOf i2).val = 0 ∨ (kOf i2).val = m ∨ (kOf i2).val = m - 1 ∨ (kOf i2).val = m - 2 := by
      unfold kOf c99c_odd_kOf; dsimp only; split_ifs <;> (dsimp only; omega)
    omega
  · unfold kOf c99c_odd_kOf at hv; dsimp only at hv
    simp only [show i1.val ≠ 0 by omega, show i1.val ≠ 1 by omega,
      show i1.val ≠ 2 by omega, show i1.val ≠ 3 by omega,
      show i2.val ≠ 0 by omega, show i2.val ≠ 1 by omega,
      show i2.val ≠ 2 by omega, show i2.val ≠ 3 by omega, ↓reduceIte] at hv
    set j1 := (i1.val - 4) / 2
    set j2 := (i2.val - 4) / 2
    have hmin1 : c99c_step n flip j1 = j1 + 3 ∨ c99c_step n flip j1 = n + 1 - (j1 + 3) := by
      unfold c99c_step; split_ifs <;> simp
    have hmin2 : c99c_step n flip j2 = j2 + 3 ∨ c99c_step n flip j2 = n + 1 - (j2 + 3) := by
      unfold c99c_step; split_ifs <;> simp
    by_cases hj : j1 = j2
    · have hjeq : (i1.val - 4) / 2 = (i2.val - 4) / 2 := hj
      dsimp only [j2] at hmin2
      split_ifs at hv <;>
        (dsimp only at hv; rw [hjeq] at hv; rcases hmin2 with h2' | h2' <;> (try rw [h2'] at hv) <;> (ext; omega))
    · dsimp only [j1, j2] at hmin1 hmin2
      split_ifs at hv <;>
        (dsimp only at hv; rcases hmin1 with h1' | h1' <;> rcases hmin2 with h2' | h2' <;> (try rw [h1'] at hv) <;> (try rw [h2'] at hv) <;> (ext; omega))

private lemma c99c_odd_cycle_of_flip {n : ℕ} (hn15 : 15 ≤ n) (hodd : n % 2 = 1)
    (flip : ℕ → Bool)
    (hsum : ∑ j ∈ Finset.range (n / 2 - 3), (c99c_step n flip j : ZMod n) = -3) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  let : NeZero n := ⟨by omega⟩
  set m := n / 2
  have hstep_bounds : ∀ j < m - 3, 3 ≤ c99c_step n flip j ∧ c99c_step n flip j ≤ n - 2 := by
    intro j hj; unfold c99c_step; split_ifs <;> omega
  have hpos_step : ∀ b, c99c_odd_pos n flip (b + 1) =
      c99c_odd_pos n flip b + (c99c_step n flip b : ZMod n) := by
    intro b; unfold c99c_odd_pos; rw [Finset.sum_range_succ]; ring
  have hpos_last : c99c_odd_pos n flip (m - 3) = 0 := by
    unfold c99c_odd_pos; rw [hsum]; ring
  let kOf := c99c_odd_kOf hn15 hodd flip
  let tOf : Fin (n - 3) → ZMod n := fun i =>
    if i.val = 0 then 0
    else if i.val = 1 then 1
    else if i.val = 2 then 2
    else if i.val = 3 then 3
    else
      let j := (i.val - 4) / 2
      if i.val % 2 = 0 then c99c_odd_pos n flip j
      else c99c_odd_pos n flip (j + 1)
  have hreal : ∀ i : Fin (n - 3),
      ({c99c_odd_word n flip i,
        c99c_odd_word n flip ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        c99c_odd_word n flip ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {tOf i, tOf i + 1, tOf i + ((kOf i).val + 2 : ℕ)} := by
    intro i
    have hilt : i.val < n - 3 := i.isLt
    by_cases h0 : i.val = 0
    · have hi1 : (i.val + 1) % (n - 3) = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      have hi2 : (i.val + 2) % (n - 3) = 2 := by rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hi1, hi2]
      simp [c99c_odd_word, h0, tOf, kOf, c99c_odd_kOf]
    · by_cases h1 : i.val = 1
      · have hi1 : (i.val + 1) % (n - 3) = 2 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        have hi2 : (i.val + 2) % (n - 3) = 3 := by rw [h1]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hi1, hi2]
        simp [c99c_odd_word, h1, tOf, kOf, c99c_odd_kOf]
        have hm1 : (1 : ZMod n) + ((m : ZMod n) + 2) = ((n / 2 : ℕ) : ZMod n) + 3 := by dsimp only [m]; ring
        rw [hm1, one_add_one_eq_two]
      · by_cases h2 : i.val = 2
        · have hi1 : (i.val + 1) % (n - 3) = 3 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          have hi2 : (i.val + 2) % (n - 3) = 4 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hi1, hi2]
          simp [c99c_odd_word, h2, tOf, kOf, c99c_odd_kOf, c99c_odd_pos]
          have hm1 : (2 : ZMod n) + (((m - 1 : ℕ) : ZMod n) + 2) = ((n / 2 : ℕ) : ZMod n) + 3 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; dsimp only [m]; push_cast; ring
          have hm2 : (2 : ZMod n) + 1 = 3 := by ring
          rw [hm1, hm2]
          exact (c99c_set3_acb 2 (((n / 2 : ℕ) : ZMod n) + 3) 3).symm
        · by_cases h3 : i.val = 3
          · have hi1 : (i.val + 1) % (n - 3) = 4 := by rw [h3]; exact Nat.mod_eq_of_lt (by omega)
            have hi2 : (i.val + 2) % (n - 3) = 5 := by rw [h3]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hi1, hi2]
            simp [c99c_odd_word, h3, tOf, kOf, c99c_odd_kOf, c99c_odd_pos]
            have hm1 : (3 : ZMod n) + (((m - 2 : ℕ) : ZMod n) + 2) = ((n / 2 : ℕ) : ZMod n) + 3 := by
              rw [Nat.cast_sub (by omega : 2 ≤ m)]; dsimp only [m]; push_cast; ring
            rw [hm1]
            exact c99c_set3_cab 3 (3 + 1) (((n / 2 : ℕ) : ZMod n) + 3)
          · set j := (i.val - 4) / 2
            have hj_lt : j < m - 3 := by omega
            have hstep_b := hstep_bounds j hj_lt
            by_cases hev : i.val % 2 = 0
            · have hi1_val : (i.val + 1) % (n - 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              have h1odd : (i.val + 1) % 2 ≠ 0 := by omega
              have h1div : (i.val + 1 - 4) / 2 = j := by omega
              have hk_eq : c99c_step n flip j - 2 + 2 = c99c_step n flip j := by omega
              by_cases hlast : i.val + 2 = n - 3
              · have hi2_val : (i.val + 2) % (n - 3) = 0 := by rw [hlast, Nat.mod_self]
                have hj1 : j + 1 = m - 3 := by omega
                have h0eq : (0 : ZMod n) = c99c_odd_pos n flip j + ((c99c_step n flip j : ℕ) : ZMod n) := by
                  rw [← hpos_step j, hj1, hpos_last]
                simp only [c99c_odd_word, h0, h1, h2, h3, hev, hi1_val, hi2_val, h1odd, h1div, tOf, kOf, c99c_odd_kOf,
                  show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega,
                  show i.val + 1 ≠ 2 by omega, show i.val + 1 ≠ 3 by omega, ↓reduceIte]
                rw [hk_eq, ← h0eq]
              · have hi2_val : (i.val + 2) % (n - 3) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
                have h2ev : (i.val + 2) % 2 = 0 := by omega
                have h2div : (i.val + 2 - 4) / 2 = j + 1 := by omega
                simp only [c99c_odd_word, h0, h1, h2, h3, hev, hi1_val, hi2_val, h1odd, h1div, h2ev, h2div,
                  tOf, kOf, c99c_odd_kOf, show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega,
                  show i.val + 1 ≠ 2 by omega, show i.val + 1 ≠ 3 by omega,
                  show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega,
                  show i.val + 2 ≠ 2 by omega, show i.val + 2 ≠ 3 by omega, ↓reduceIte]
                rw [hk_eq, hpos_step j]
            · have hk_eq : n + 1 - c99c_step n flip j - 2 + 2 = n + 1 - c99c_step n flip j := by omega
              have hcomp : c99c_odd_pos n flip (j + 1) + ((n + 1 - c99c_step n flip j : ℕ) : ZMod n) =
                  c99c_odd_pos n flip j + 1 := by
                rw [hpos_step j, Nat.cast_sub (by omega)]
                push_cast
                simp only [ZMod.natCast_self]
                ring
              by_cases hlast : i.val + 1 = n - 3
              · have hi1_val : (i.val + 1) % (n - 3) = 0 := by rw [hlast, Nat.mod_self]
                have hi2_val : (i.val + 2) % (n - 3) = 1 := by
                  have : i.val + 2 = (n - 3) + 1 := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                have hj1 : j + 1 = m - 3 := by omega
                simp only [c99c_odd_word, h0, h1, h2, h3, hev, hi1_val, hi2_val, tOf, kOf, c99c_odd_kOf, ↓reduceIte]
                rw [hk_eq, hcomp, hj1, hpos_last, zero_add]
                exact c99c_set3_cab 0 1 (c99c_odd_pos n flip j + 1)
              · have hi1_val : (i.val + 1) % (n - 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hi2_val : (i.val + 2) % (n - 3) = i.val + 2 := Nat.mod_eq_of_lt (by omega)
                have h1ev : (i.val + 1) % 2 = 0 := by omega
                have h1div : (i.val + 1 - 4) / 2 = j + 1 := by omega
                have h2odd : (i.val + 2) % 2 ≠ 0 := by omega
                have h2div : (i.val + 2 - 4) / 2 = j + 1 := by omega
                simp only [c99c_odd_word, h0, h1, h2, h3, hev, hi1_val, hi2_val, h1ev, h1div, h2odd, h2div,
                  tOf, kOf, c99c_odd_kOf, show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 1 by omega,
                  show i.val + 1 ≠ 2 by omega, show i.val + 1 ≠ 3 by omega,
                  show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega,
                  show i.val + 2 ≠ 2 by omega, show i.val + 2 ≠ 3 by omega, ↓reduceIte]
                rw [hk_eq, hcomp]
                exact c99c_set3_cab (c99c_odd_pos n flip (j + 1)) (c99c_odd_pos n flip (j + 1) + 1)
                  (c99c_odd_pos n flip j + 1)
  exact c99c_hasCycle_of_witness (by omega) (c99c_odd_word n flip) tOf kOf hreal (c99c_odd_kOf_inj hn15 hodd flip) (c99c_odd_word_012 (by omega) flip)

private lemma c99c_sum_pairs_zero (n a : ℕ) (flip : ℕ → Bool) (t : ℕ)
    (hbound : a + 2 * t + 3 ≤ n)
    (hflip : ∀ i < t, flip (a + 2 * i) = false ∧ flip (a + 2 * i + 1) = true) :
    ∑ j ∈ Finset.Ico a (a + 2 * t), (c99c_step n flip j : ZMod n) = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.Ico a (a + 2 * (t + 1)) =
        Finset.Ico a (a + 2 * t) ∪ {a + 2 * t, a + 2 * t + 1} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Ico a (a + 2 * t)) {a + 2 * t, a + 2 * t + 1} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    rw [hsplit, Finset.sum_union hdisj, ih (by omega) (fun i hi => hflip i (by omega)), zero_add]
    rw [Finset.sum_pair (by omega)]
    have hf := hflip t (by omega)
    unfold c99c_step
    rw [hf.1, hf.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Nat.cast_sub (by omega)]
    push_cast
    simp only [ZMod.natCast_self]
    ring

private lemma c99c_step_sub_cast {n a : ℕ} (ha : a ≤ n + 1) :
    ((n + 1 - a : ℕ) : ZMod n) = 1 - (a : ZMod n) := by
  rw [Nat.cast_sub ha]
  push_cast
  simp only [ZMod.natCast_self, zero_add]

private lemma c99c_hasCycle_mod4_0 {n : ℕ} (hn8 : 8 ≤ n) (hmod : n % 4 = 0) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  let t := (n / 2 - 4) / 2
  let flip : ℕ → Bool := fun j => if j < 2 * t then (j % 2 == 1) else false
  refine c99c_even_cycle_of_flip hn8 (by omega) flip ?_
  have hr : Finset.range (n / 2 - 2) = Finset.Ico 0 (0 + 2 * t) ∪ {2 * t, 2 * t + 1} := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hdisj : Disjoint (Finset.Ico 0 (0 + 2 * t)) {2 * t, 2 * t + 1} := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hx2; omega
  rw [hr, Finset.sum_union hdisj, c99c_sum_pairs_zero n 0 flip t (by omega) (by
    intro i hi; simp [flip, show 2 * i < 2 * t by omega, show 2 * i + 1 < 2 * t by omega]), zero_add]
  rw [Finset.sum_pair (by omega)]
  unfold c99c_step
  have hf1 : flip (2 * t) = false := by simp [flip]
  have hf2 : flip (2 * t + 1) = false := by simp [flip, show ¬ (2 * t + 1 < 2 * t) by omega]
  rw [hf1, hf2]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hsum_nat : (2 * t + 3) + (2 * t + 1 + 3) = n - 1 := by omega
  have hcast : ((2 * t + 3 : ℕ) : ZMod n) + ((2 * t + 1 + 3 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, hsum_nat]
  rw [hcast, Nat.cast_sub (by omega)]
  simp only [ZMod.natCast_self, zero_sub, Nat.cast_one]

private lemma c99c_hasCycle_mod4_2 {n : ℕ} (hn18 : 18 ≤ n) (hmod : n % 4 = 2) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  let t := (n / 2 - 9) / 2
  let flip : ℕ → Bool := fun j =>
    if j = 3 ∨ j = 5 ∨ j = 6 then true
    else if j < 7 then false
    else ((j - 7) % 2 == 1)
  refine c99c_even_cycle_of_flip (by omega) (by omega) flip ?_
  have hr : Finset.range (n / 2 - 2) = Finset.range 7 ∪ Finset.Ico 7 (7 + 2 * t) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 7) (Finset.Ico 7 (7 + 2 * t)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
  rw [hr, Finset.sum_union hdisj, c99c_sum_pairs_zero n 7 flip t (by omega) (by
    intro i hi
    have h1 : ¬ (7 + 2 * i = 3 ∨ 7 + 2 * i = 5 ∨ 7 + 2 * i = 6) := by omega
    have h2 : ¬ (7 + 2 * i < 7) := by omega
    have h3 : ¬ (7 + 2 * i + 1 = 3 ∨ 7 + 2 * i + 1 = 5 ∨ 7 + 2 * i + 1 = 6) := by omega
    have h4 : ¬ (7 + 2 * i + 1 < 7) := by omega
    simp [flip, h4]
    omega), add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : (c99c_step n flip 0 : ZMod n) = 3 := by simp [c99c_step, flip]
  have hs1 : (c99c_step n flip 1 : ZMod n) = 4 := by simp [c99c_step, flip]
  have hs2 : (c99c_step n flip 2 : ZMod n) = 5 := by simp [c99c_step, flip]
  have hs3 : (c99c_step n flip 3 : ZMod n) = 1 - 6 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs4 : (c99c_step n flip 4 : ZMod n) = 7 := by simp [c99c_step, flip]
  have hs5 : (c99c_step n flip 5 : ZMod n) = 1 - 8 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs6 : (c99c_step n flip 6 : ZMod n) = 1 - 9 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6]; ring

private lemma c99c_hasCycle_mod4_1 {n : ℕ} (hn21 : 21 ≤ n) (hmod : n % 4 = 1) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  let t := (n / 2 - 10) / 2
  let flip : ℕ → Bool := fun j =>
    if j = 4 ∨ j = 5 ∨ j = 6 then true
    else if j < 7 then false
    else ((j - 7) % 2 == 1)
  refine c99c_odd_cycle_of_flip (by omega) (by omega) flip ?_
  have hr : Finset.range (n / 2 - 3) = Finset.range 7 ∪ Finset.Ico 7 (7 + 2 * t) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 7) (Finset.Ico 7 (7 + 2 * t)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
  rw [hr, Finset.sum_union hdisj, c99c_sum_pairs_zero n 7 flip t (by omega) (by
    intro i hi
    have h1 : ¬ (7 + 2 * i = 4 ∨ 7 + 2 * i = 5 ∨ 7 + 2 * i = 6) := by omega
    have h2 : ¬ (7 + 2 * i < 7) := by omega
    have h3 : ¬ (7 + 2 * i + 1 = 4 ∨ 7 + 2 * i + 1 = 5 ∨ 7 + 2 * i + 1 = 6) := by omega
    have h4 : ¬ (7 + 2 * i + 1 < 7) := by omega
    simp [flip, h4]
    omega), add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : (c99c_step n flip 0 : ZMod n) = 3 := by simp [c99c_step, flip]
  have hs1 : (c99c_step n flip 1 : ZMod n) = 4 := by simp [c99c_step, flip]
  have hs2 : (c99c_step n flip 2 : ZMod n) = 5 := by simp [c99c_step, flip]
  have hs3 : (c99c_step n flip 3 : ZMod n) = 6 := by simp [c99c_step, flip]
  have hs4 : (c99c_step n flip 4 : ZMod n) = 1 - 7 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs5 : (c99c_step n flip 5 : ZMod n) = 1 - 8 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs6 : (c99c_step n flip 6 : ZMod n) = 1 - 9 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6]; ring

private lemma c99c_hasCycle_mod4_3 {n : ℕ} (hn19 : 19 ≤ n) (hmod : n % 4 = 3) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  let t := (n / 2 - 9) / 2
  let flip : ℕ → Bool := fun j =>
    if j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 then true
    else if j < 6 then false
    else ((j - 6) % 2 == 1)
  refine c99c_odd_cycle_of_flip (by omega) (by omega) flip ?_
  have hr : Finset.range (n / 2 - 3) = Finset.range 6 ∪ Finset.Ico 6 (6 + 2 * t) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 6) (Finset.Ico 6 (6 + 2 * t)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
  rw [hr, Finset.sum_union hdisj, c99c_sum_pairs_zero n 6 flip t (by omega) (by
    intro i hi
    have h1 : ¬ (6 + 2 * i = 0 ∨ 6 + 2 * i = 1 ∨ 6 + 2 * i = 3 ∨ 6 + 2 * i = 4) := by omega
    have h2 : ¬ (6 + 2 * i < 6) := by omega
    have h3 : ¬ (6 + 2 * i + 1 = 0 ∨ 6 + 2 * i + 1 = 1 ∨ 6 + 2 * i + 1 = 3 ∨ 6 + 2 * i + 1 = 4) := by omega
    have h4 : ¬ (6 + 2 * i + 1 < 6) := by omega
    simp [flip, h4]
    omega), add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hs0 : (c99c_step n flip 0 : ZMod n) = 1 - 3 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs1 : (c99c_step n flip 1 : ZMod n) = 1 - 4 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs2 : (c99c_step n flip 2 : ZMod n) = 5 := by simp [c99c_step, flip]
  have hs3 : (c99c_step n flip 3 : ZMod n) = 1 - 6 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs4 : (c99c_step n flip 4 : ZMod n) = 1 - 7 := by
    unfold c99c_step; simp only [flip]; exact c99c_step_sub_cast (by omega)
  have hs5 : (c99c_step n flip 5 : ZMod n) = 8 := by simp [c99c_step, flip]
  rw [hs0, hs1, hs2, hs3, hs4, hs5]; ring

private def c99c_pairCheck (n t u other : ℕ) : Option ℕ :=
  if u == (t + 1) % n then
    let m := (other + n - t) % n
    if 2 ≤ m && m ≤ n - 2 then some (m - 2) else none
  else none

private def c99c_orOpt (o1 o2 : Option ℕ) : Option ℕ :=
  match o1 with
  | some v => some v
  | none => o2

private def c99c_winK (n a b c : ℕ) : Option ℕ :=
  c99c_orOpt (c99c_pairCheck n a b c)
    (c99c_orOpt (c99c_pairCheck n b a c)
      (c99c_orOpt (c99c_pairCheck n b c a)
        (c99c_orOpt (c99c_pairCheck n c b a)
          (c99c_orOpt (c99c_pairCheck n a c b)
            (c99c_pairCheck n c a b)))))

private lemma c99c_pairCheck_sound {n : ℕ} (hn : 6 ≤ n) (x y z : ZMod n) {k : ℕ}
    (h : c99c_pairCheck n x.val y.val z.val = some k) :
    k < n - 3 ∧ ({x, y, z} : Set (ZMod n)) = {x, x + 1, x + ((k + 2 : ℕ) : ZMod n)} := by
  let : NeZero n := ⟨by omega⟩
  unfold c99c_pairCheck at h
  dsimp only at h
  split_ifs at h with hy hm
  · simp only [Option.some.injEq] at h
    simp only [beq_iff_eq] at hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hxlt : x.val < n := ZMod.val_lt x
    have hzlt : z.val < n := ZMod.val_lt z
    have hy_eq : y = x + 1 := by
      have h1 : (y.val : ZMod n) = (((x.val + 1) % n : ℕ) : ZMod n) := by rw [hy]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_mod] at h1
      simpa using h1
    have hz_eq : z = x + ((k + 2 : ℕ) : ZMod n) := by
      have hk2 : k + 2 = (z.val + n - x.val) % n := by omega
      have h1 : ((k + 2 : ℕ) : ZMod n) = (((z.val + n - x.val) % n : ℕ) : ZMod n) := by rw [hk2]
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega)] at h1
      push_cast at h1
      simp only [ZMod.natCast_zmod_val, ZMod.natCast_self] at h1
      push_cast; linear_combination -h1
    exact ⟨by omega, by rw [hy_eq, hz_eq]⟩

private lemma c99c_winK_sound {n : ℕ} (hn : 6 ≤ n) (a b c : ZMod n) {k : ℕ}
    (h : c99c_winK n a.val b.val c.val = some k) :
    k < n - 3 ∧ ∃ t : ZMod n, ({a, b, c} : Set (ZMod n)) = {t, t + 1, t + ((k + 2 : ℕ) : ZMod n)} := by
  unfold c99c_winK at h
  have hor : ∀ {o1 o2 : Option ℕ}, c99c_orOpt o1 o2 = some k → o1 = some k ∨ o2 = some k := by
    intro o1 o2 ho; cases o1 with
    | none => exact Or.inr ho
    | some v => exact Or.inl ho
  rcases hor h with h1 | hrest
  · obtain ⟨hlt, heq⟩ := c99c_pairCheck_sound hn a b c h1; exact ⟨hlt, a, heq⟩
  · rcases hor hrest with h2 | hrest
    · obtain ⟨hlt, heq⟩ := c99c_pairCheck_sound hn b a c h2
      exact ⟨hlt, b, (c99c_set3_bac b a c).trans heq⟩
    · rcases hor hrest with h3 | hrest
      · obtain ⟨hlt, heq⟩ := c99c_pairCheck_sound hn b c a h3
        exact ⟨hlt, b, (c99c_set3_cab b c a).trans heq⟩
      · rcases hor hrest with h4 | hrest
        · obtain ⟨hlt, heq⟩ := c99c_pairCheck_sound hn c b a h4
          exact ⟨hlt, c, (c99c_set3_cba c b a).trans heq⟩
        · rcases hor hrest with h5 | h6
          · obtain ⟨hlt, heq⟩ := c99c_pairCheck_sound hn a c b h5
            exact ⟨hlt, a, (c99c_set3_acb a c b).trans heq⟩
          · obtain ⟨hlt, heq⟩ := c99c_pairCheck_sound hn c a b h6
            exact ⟨hlt, c, (c99c_set3_bca c a b).trans heq⟩

private lemma c99c_pairCheck_exact {n : ℕ} (hn : 6 ≤ n) (t : ZMod n) (k : Fin (n - 3)) :
    c99c_pairCheck n t.val (t + 1).val (t + ((k.val + 2 : ℕ) : ZMod n)).val = some k.val := by
  let : NeZero n := ⟨by omega⟩
  have hk : k.val < n - 3 := k.isLt
  unfold c99c_pairCheck
  have ht : t.val < n := ZMod.val_lt t
  have h1 : (t + 1).val = (t.val + 1) % n := by
    rw [ZMod.val_add, c99c_zmod_val_one (by omega)]
  have hm : ((t + ((k.val + 2 : ℕ) : ZMod n)).val + n - t.val) % n = k.val + 2 := by
    have hklt : k.val + 2 < n := by omega
    have hv : (t + ((k.val + 2 : ℕ) : ZMod n)).val = (t.val + (k.val + 2)) % n := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt hklt]
    rw [hv]
    by_cases hlt : t.val + (k.val + 2) < n
    · rw [Nat.mod_eq_of_lt hlt]
      have hsub : t.val + (k.val + 2) + n - t.val = n + (k.val + 2) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hklt]
    · have hge : n ≤ t.val + (k.val + 2) := by omega
      have hlt2 : t.val + (k.val + 2) - n < n := by omega
      have hmod : (t.val + (k.val + 2)) % n = t.val + (k.val + 2) - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      have hsub : t.val + (k.val + 2) - n + n - t.val = k.val + 2 := by omega
      rw [hsub, Nat.mod_eq_of_lt hklt]
  have hcond : 2 ≤ k.val + 2 ∧ k.val + 2 ≤ n - 2 := by omega
  rw [h1, hm]
  simp [hcond.1, hcond.2]

private lemma c99c_winK_complete {n : ℕ} (hn : 6 ≤ n) (a b c t : ZMod n) (k : Fin (n - 3))
    (h : ({a, b, c} : Set (ZMod n)) = {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) :
    c99c_winK n a.val b.val c.val = some k.val := by
  have hk : k.val < n - 3 := k.isLt
  have hneq_t1 : t ≠ t + 1 := by simpa using (c99c_zmod_add_ne hn t (m := 1) (by omega) (by omega)).symm
  have hneq_tk : t ≠ t + ((k.val + 2 : ℕ) : ZMod n) := (c99c_zmod_add_ne hn t (by omega) (by omega)).symm
  have hneq_1k : t + 1 ≠ t + ((k.val + 2 : ℕ) : ZMod n) := by
    intro h1
    have h2 : ((k.val + 2 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      have h1' : (k.val : ZMod n) + 2 = 1 := by push_cast at h1; linear_combination -h1
      push_cast; exact h1'
    have := c99c_zmod_cast_inj (by omega) (by omega) h2
    omega
  have hne_none : c99c_winK n a.val b.val c.val ≠ none := by
    have ht_in : t ∈ ({a, b, c} : Set (ZMod n)) := by rw [h]; simp
    have ht1_in : t + 1 ∈ ({a, b, c} : Set (ZMod n)) := by rw [h]; simp
    have htk_in : t + ((k.val + 2 : ℕ) : ZMod n) ∈ ({a, b, c} : Set (ZMod n)) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht_in ht1_in htk_in
    have hor_ne : ∀ {o1 o2 : Option ℕ}, (o1 ≠ none ∨ o2 ≠ none) → c99c_orOpt o1 o2 ≠ none := by
      intro o1 o2 ho; cases o1 with
      | none => simp [c99c_orOpt]; rcases ho with h' | h'; exact absurd rfl h'; exact h'
      | some v => simp [c99c_orOpt]
    unfold c99c_winK
    rcases ht_in with rfl | rfl | rfl <;>
    rcases ht1_in with h1 | h1 | h1 <;>
    rcases htk_in with h2 | h2 | h2
    all_goals try exact absurd h1.symm hneq_t1
    all_goals try exact absurd h2.symm hneq_tk
    all_goals try exact absurd (h1.trans h2.symm) hneq_1k
    all_goals try (subst h1; subst h2; first
      | exact hor_ne (Or.inl (by rw [c99c_pairCheck_exact hn]; simp))
      | exact hor_ne (Or.inr (hor_ne (Or.inl (by rw [c99c_pairCheck_exact hn]; simp))))
      | exact hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inl (by rw [c99c_pairCheck_exact hn]; simp))))))
      | exact hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inl (by rw [c99c_pairCheck_exact hn]; simp))))))))
      | exact hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inl (by rw [c99c_pairCheck_exact hn]; simp))))))))))
      | exact hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inr (hor_ne (Or.inr (by rw [c99c_pairCheck_exact hn]; simp)))))))))))
  cases hval : c99c_winK n a.val b.val c.val with
  | none => exact absurd hval hne_none
  | some k' =>
    obtain ⟨hk'lt, t', ht'⟩ := c99c_winK_sound hn a b c hval
    have hkeq := c99c_window_unique_k hn t' t ⟨k', hk'lt⟩ k (ht'.symm.trans h)
    exact congrArg some (congrArg Fin.val hkeq)

private def c99c_checkWord (n : ℕ) (w : List ℕ) : Bool :=
  let L := n - 3
  if w.length != L then false
  else
    let ks := (List.range L).map fun i =>
      c99c_winK n (w.getD i 0 % n) (w.getD ((i + 1) % L) 0 % n) (w.getD ((i + 2) % L) 0 % n)
    (List.range L).all fun k => ks.count (some k) == 1

private lemma c99c_hasCycle_of_checkWord {n : ℕ} (hn : 6 ≤ n) (w : List ℕ)
    (hchk : c99c_checkWord n w = true) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      (∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) := by
  let : NeZero n := ⟨by omega⟩
  unfold c99c_checkWord at hchk
  dsimp only at hchk
  have hchk' : ((List.range (n - 3)).all fun k =>
      ((List.range (n - 3)).map fun i =>
        c99c_winK n (w.getD i 0 % n) (w.getD ((i + 1) % (n - 3)) 0 % n)
          (w.getD ((i + 2) % (n - 3)) 0 % n)).count (some k) == 1) = true := by
    split_ifs at hchk with hlen
    exact hchk
  set ks := (List.range (n - 3)).map fun i =>
    c99c_winK n (w.getD i 0 % n) (w.getD ((i + 1) % (n - 3)) 0 % n) (w.getD ((i + 2) % (n - 3)) 0 % n)
  have hall : ∀ k < n - 3, ks.count (some k) = 1 := by
    intro k hk
    have h1 := List.all_eq_true.mp hchk' k (List.mem_range.mpr hk)
    exact beq_iff_eq.mp h1
  let pw : Fin (n - 3) → ZMod n := fun i => ((w.getD i.val 0 : ℕ) : ZMod n)
  have hval_pw : ∀ i : Fin (n - 3), (pw i).val = w.getD i.val 0 % n := fun i =>
    ZMod.val_natCast n (w.getD i.val 0)
  have hex_i : ∀ k : Fin (n - 3), ∃ i : Fin (n - 3),
      c99c_winK n (pw i).val (pw ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (pw ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some k.val := by
    intro k
    have hpos : 0 < ks.count (some k.val) := by rw [hall k.val k.isLt]; omega
    have hmem : some k.val ∈ ks := List.count_pos_iff.mp hpos
    obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_map.mp hmem
    have hilt : i < n - 3 := List.mem_range.mp hi_mem
    refine ⟨⟨i, hilt⟩, ?_⟩
    simpa [hval_pw] using hi_eq
  have huniq_i : ∀ k : Fin (n - 3), ∀ i1 i2 : Fin (n - 3),
      c99c_winK n (pw i1).val (pw ⟨(i1.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (pw ⟨(i1.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some k.val →
      c99c_winK n (pw i2).val (pw ⟨(i2.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (pw ⟨(i2.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some k.val →
      i1 = i2 := by
    intro k i1 i2 h1 h2
    by_contra hne
    have hne_val : i1.val ≠ i2.val := fun h => hne (Fin.ext h)
    have hcnt : 2 ≤ ks.count (some k.val) := by
      have h1' : ks[i1.val]'(by simp [ks]) = some k.val := by
        simp only [ks, List.getElem_map, List.getElem_range]
        simpa [hval_pw] using h1
      have h2' : ks[i2.val]'(by simp [ks]) = some k.val := by
        simp only [ks, List.getElem_map, List.getElem_range]
        simpa [hval_pw] using h2
      have hcnt_ge : ∀ (l : List (Option ℕ)) (a : Option ℕ) (p q : ℕ)
          (hp : p < l.length) (hq : q < l.length), p ≠ q → l[p] = a → l[q] = a → 2 ≤ l.count a := by
        intro l
        induction l with
        | nil => intro _ p _ hp; simp at hp
        | cons hd tl ih =>
          intro a p q hp hq hpq hlp hlq
          cases p with
          | zero =>
            cases q with
            | zero => exact absurd rfl hpq
            | succ q' =>
              simp only [List.getElem_cons_zero] at hlp
              simp only [List.getElem_cons_succ] at hlq
              subst hlp
              have hmem : hd ∈ tl := List.mem_of_getElem hlq
              have hpos : 0 < tl.count hd := List.count_pos_iff.mpr hmem
              rw [List.count_cons_self]; omega
          | succ p' =>
            cases q with
            | zero =>
              simp only [List.getElem_cons_succ] at hlp
              simp only [List.getElem_cons_zero] at hlq
              subst hlq
              have hmem : hd ∈ tl := List.mem_of_getElem hlp
              have hpos : 0 < tl.count hd := List.count_pos_iff.mpr hmem
              rw [List.count_cons_self]; omega
            | succ q' =>
              simp only [List.getElem_cons_succ] at hlp hlq
              have h2 := ih a p' q' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq) (by omega) hlp hlq
              rw [List.count_cons]; omega
      exact hcnt_ge ks (some k.val) i1.val i2.val (by simp [ks]) (by simp [ks]) hne_val h1' h2'
    have := hall k.val k.isLt
    omega
  choose g hg using hex_i
  have hginj : Function.Injective g := by
    intro k1 k2 hgk
    have h1 := hg k1
    have h2 := hg k2
    rw [hgk] at h1
    have := h1.symm.trans h2
    exact Fin.ext (Option.some.inj this)
  have hgbij : Function.Bijective g := (Finite.injective_iff_bijective).mp hginj
  refine ⟨pw, ?_, ?_⟩
  · intro i
    obtain ⟨k, rfl⟩ := hgbij.2 i
    obtain ⟨_, t, ht⟩ := c99c_winK_sound hn _ _ _ (hg k)
    exact ⟨k, t, ht⟩
  · intro k
    obtain ⟨_, t, ht⟩ := c99c_winK_sound hn _ _ _ (hg k)
    refine ⟨g k, ⟨t, ht⟩, ?_⟩
    intro j ⟨tj, htj⟩
    have hj := c99c_winK_complete hn _ _ _ tj k htj
    exact huniq_i k j (g k) hj (hg k)

private def c99c_hasExt (n w0 w1 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, used =>
    match c99c_winK n a b w0, c99c_winK n b w0 w1 with
    | some k1, some k2 =>
      k1 != k2 && (used &&& (1 <<< k1)) == 0 && (used &&& (1 <<< k2)) == 0
    | _, _ => false
  | rem + 1, a, b, used =>
    (List.range n).any fun c =>
      match c99c_winK n a b c with
      | none => false
      | some k =>
        if (used &&& (1 <<< k)) != 0 then false
        else c99c_hasExt n w0 w1 rem b c (used ||| (1 <<< k))

private def c99c_noCycleDFS (n : ℕ) : Bool :=
  ([(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] : List (ℕ × ℕ × ℕ)).any
    fun p => c99c_hasExt n p.1 p.2.1 (n - 6) p.2.1 p.2.2 1

private lemma c99c_testBit_one_of_ne_zero {d : ℕ} (hd : d ≠ 0) : (1 : ℕ).testBit d = false := by
  rw [Bool.eq_false_iff]
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero, hd]

private lemma c99c_bit_zero_of_not_used (used k : ℕ)
    (h : used.testBit k = false) : (used &&& (1 <<< k)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hik : i = k
  · subst hik; simp [h]
  · by_cases hge : k ≤ i
    · have hne : i - k ≠ 0 := by omega
      simp [hge, c99c_testBit_one_of_ne_zero hne]
    · simp [hge]

private lemma c99c_hasExt_complete {n : ℕ} (hn : 6 ≤ n)
    (w : Fin (n - 3) → ZMod n)
    (kOf : Fin (n - 3) → Fin (n - 3))
    (hkWin : ∀ i : Fin (n - 3),
      c99c_winK n (w i).val (w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some (kOf i).val)
    (hkInj : Function.Injective kOf) :
    ∀ (rem pos used : ℕ) (hpos_lt : pos < n - 3), pos + rem + 1 = n - 3 → 2 ≤ pos →
      (∀ i : Fin (n - 3), pos - 1 ≤ i.val → used.testBit (kOf i).val = false) →
      c99c_hasExt n (w ⟨0, by omega⟩).val (w ⟨1, by omega⟩).val rem
        (w ⟨pos - 1, by omega⟩).val (w ⟨pos, hpos_lt⟩).val used = true := by
  let : NeZero n := ⟨by omega⟩
  intro rem
  induction rem with
  | zero =>
    intro pos used hpos_lt hlen hpos2 hused
    unfold c99c_hasExt
    have h1 := hkWin ⟨pos - 1, by omega⟩
    have h2 := hkWin ⟨pos, hpos_lt⟩
    have hm11 : (pos - 1 + 1) % (n - 3) = pos := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hpos_lt]
    have hm12 : (pos - 1 + 2) % (n - 3) = 0 := by
      have : pos - 1 + 2 = n - 3 := by omega
      rw [this, Nat.mod_self]
    have hm21 : (pos + 1) % (n - 3) = 0 := by
      have : pos + 1 = n - 3 := by omega
      rw [this, Nat.mod_self]
    have hm22 : (pos + 2) % (n - 3) = 1 := by
      have : pos + 2 = (n - 3) + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hm11, hm12] at h1
    simp only [hm21, hm22] at h2
    rw [h1, h2]
    have hne : (kOf ⟨pos - 1, by omega⟩).val ≠ (kOf ⟨pos, hpos_lt⟩).val := by
      intro h
      have := hkInj (Fin.ext h)
      have := congrArg Fin.val this
      dsimp only at this; omega
    have hu1 := c99c_bit_zero_of_not_used used _ (hused ⟨pos - 1, by omega⟩ (by dsimp only; omega))
    have hu2 := c99c_bit_zero_of_not_used used _ (hused ⟨pos, hpos_lt⟩ (by dsimp only; omega))
    simp [hne, hu1, hu2]
  | succ rem ih =>
    intro pos used hpos_lt hlen hpos2 hused
    unfold c99c_hasExt
    rw [List.any_eq_true]
    have hpos1_lt : pos + 1 < n - 3 := by omega
    let c := (w ⟨pos + 1, hpos1_lt⟩).val
    refine ⟨c, List.mem_range.mpr (ZMod.val_lt _), ?_⟩
    have hwin := hkWin ⟨pos - 1, by omega⟩
    have hm1 : (pos - 1 + 1) % (n - 3) = pos := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hpos_lt]
    have hm2 : (pos - 1 + 2) % (n - 3) = pos + 1 := by
      have : pos - 1 + 2 = pos + 1 := by omega
      rw [this, Nat.mod_eq_of_lt hpos1_lt]
    simp only [hm1, hm2] at hwin
    rw [hwin]
    have hu := c99c_bit_zero_of_not_used used _ (hused ⟨pos - 1, by omega⟩ (by dsimp only; omega))
    simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hsub1 : pos + 1 - 1 = pos := by omega
    have hgoal := ih (pos + 1) (used ||| (1 <<< (kOf ⟨pos - 1, by omega⟩).val)) hpos1_lt (by omega) (by omega) (by
      intro i hi
      rw [Nat.testBit_or, hused i (by omega), Bool.false_or, Nat.testBit_shiftLeft]
      have hne : (kOf i).val ≠ (kOf ⟨pos - 1, by omega⟩).val := by
        intro h
        have := hkInj (Fin.ext h)
        have := congrArg Fin.val this
        dsimp only at this; omega
      by_cases hge : (kOf ⟨pos - 1, by omega⟩).val ≤ (kOf i).val
      · simp [hge, c99c_testBit_one_of_ne_zero (show (kOf i).val - (kOf ⟨pos - 1, by omega⟩).val ≠ 0 by omega)]
      · simp [hge])
    simpa only [hsub1] using hgoal

private lemma c99c_mod_shift_add (a b d m : ℕ) :
    (a + (b + d) % m) % m = ((a + b) % m + d) % m := by
  rw [Nat.add_mod a ((b + d) % m), Nat.mod_mod, ← Nat.add_mod, ← add_assoc, Nat.add_mod (a + b) d]
  rw [Nat.add_mod ((a + b) % m) d, Nat.mod_mod]

private lemma c99c_set3_sub_shift {n : ℕ} (a b c t0 x y z : ZMod n)
    (h : ({a - t0, b - t0, c - t0} : Set (ZMod n)) = {x, y, z}) :
    ({a, b, c} : Set (ZMod n)) = {x + t0, y + t0, z + t0} := by
  ext u
  have hu := Set.ext_iff.mp h (u - t0)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  constructor <;> intro hm
  · have h1 : u - t0 = a - t0 ∨ u - t0 = b - t0 ∨ u - t0 = c - t0 := by
      rcases hm with rfl | rfl | rfl <;> simp
    rcases hu.mp h1 with h' | h' | h'
    · left; linear_combination h'
    · right; left; linear_combination h'
    · right; right; linear_combination h'
  · have h1 : u - t0 = x ∨ u - t0 = y ∨ u - t0 = z := by
      rcases hm with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;> ring
    rcases hu.mpr h1 with h' | h' | h'
    · left; linear_combination h'
    · right; left; linear_combination h'
    · right; right; linear_combination h'

private lemma c99c_set3_add_shift {n : ℕ} (a b c t0 x y z : ZMod n)
    (h : ({a, b, c} : Set (ZMod n)) = {x, y, z}) :
    ({a - t0, b - t0, c - t0} : Set (ZMod n)) = {x - t0, y - t0, z - t0} := by
  ext u
  have hu := Set.ext_iff.mp h (u + t0)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  constructor <;> intro hm
  · have h1 : u + t0 = a ∨ u + t0 = b ∨ u + t0 = c := by
      rcases hm with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;> ring
    rcases hu.mp h1 with h' | h' | h'
    · left; linear_combination h'
    · right; left; linear_combination h'
    · right; right; linear_combination h'
  · have h1 : u + t0 = x ∨ u + t0 = y ∨ u + t0 = z := by
      rcases hm with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;> ring
    rcases hu.mpr h1 with h' | h' | h'
    · left; linear_combination h'
    · right; left; linear_combination h'
    · right; right; linear_combination h'

private lemma c99c_noCycle_of_DFS {n : ℕ} (hn : 6 ≤ n) (hdfs : c99c_noCycleDFS n = false) :
    ¬ ∃ pitchWord : Fin (n - 3) → ZMod n,
      (∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) := by
  let : NeZero n := ⟨by omega⟩
  rintro ⟨pw, h1, h2⟩
  obtain ⟨i0, ⟨t0, ht0⟩, _⟩ := h2 ⟨0, by omega⟩
  let w : Fin (n - 3) → ZMod n := fun j =>
    pw ⟨(i0.val + j.val) % (n - 3), Nat.mod_lt _ (by omega)⟩ - t0
  have hshift_real : ∀ j : Fin (n - 3), ∀ k : Fin (n - 3),
      (∃ t : ZMod n, ({w j, w ⟨(j.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          w ⟨(j.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ↔
      (∃ t : ZMod n, ({pw ⟨(i0.val + j.val) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pw ⟨((i0.val + j.val) % (n - 3) + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pw ⟨((i0.val + j.val) % (n - 3) + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) := by
    intro j k
    have hidx1 : (i0.val + (j.val + 1) % (n - 3)) % (n - 3) = ((i0.val + j.val) % (n - 3) + 1) % (n - 3) :=
      c99c_mod_shift_add i0.val j.val 1 (n - 3)
    have hidx2 : (i0.val + (j.val + 2) % (n - 3)) % (n - 3) = ((i0.val + j.val) % (n - 3) + 2) % (n - 3) :=
      c99c_mod_shift_add i0.val j.val 2 (n - 3)
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t + t0, ?_⟩
      simp only [w, hidx1, hidx2] at ht
      have h' := c99c_set3_sub_shift _ _ _ t0 _ _ _ ht
      convert h' using 2; ring
    · rintro ⟨t, ht⟩
      refine ⟨t - t0, ?_⟩
      simp only [w, hidx1, hidx2]
      have h' := c99c_set3_add_shift _ _ _ t0 _ _ _ ht
      convert h' using 2; ring
  have hw1 : ∀ j : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
      ({w j, w ⟨(j.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(j.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)} := by
    intro j
    obtain ⟨k, tk, htk⟩ := h1 ⟨(i0.val + j.val) % (n - 3), Nat.mod_lt _ (by omega)⟩
    exact ⟨k, (hshift_real j k).mpr ⟨tk, htk⟩⟩
  choose kOf hkOf using hw1
  have hkWin : ∀ j : Fin (n - 3),
      c99c_winK n (w j).val (w ⟨(j.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (w ⟨(j.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some (kOf j).val := by
    intro j; obtain ⟨t, ht⟩ := hkOf j; exact c99c_winK_complete hn _ _ _ t (kOf j) ht
  have hkInj : Function.Injective kOf := by
    intro j1 j2 hkeq
    obtain ⟨_, _, huniq⟩ := h2 (kOf j1)
    have h1' := (hshift_real j1 (kOf j1)).mp (hkOf j1)
    have h2' := (hshift_real j2 (kOf j1)).mp (hkeq ▸ hkOf j2)
    have heq_idx : (⟨(i0.val + j1.val) % (n - 3), Nat.mod_lt _ (by omega)⟩ : Fin (n - 3)) =
        ⟨(i0.val + j2.val) % (n - 3), Nat.mod_lt _ (by omega)⟩ :=
      (huniq _ h1').trans (huniq _ h2').symm
    have hmod_eq : (i0.val + j1.val) % (n - 3) = (i0.val + j2.val) % (n - 3) := congrArg Fin.val heq_idx
    let : NeZero (n - 3) := ⟨by omega⟩
    have h1z : ((i0.val + j1.val : ℕ) : ZMod (n - 3)) = ((i0.val + j2.val : ℕ) : ZMod (n - 3)) := by
      rw [← ZMod.natCast_mod, hmod_eq, ZMod.natCast_mod]
    have h2z : (j1.val : ZMod (n - 3)) = (j2.val : ZMod (n - 3)) := by push_cast at h1z; linear_combination h1z
    have hv := congrArg ZMod.val h2z
    rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at hv
    exact Fin.ext hv
  have hw0_set : ({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Set (ZMod n)) = {0, 1, 2} := by
    have hi00 : (i0.val + 0) % (n - 3) = i0.val := by simp [Nat.mod_eq_of_lt i0.isLt]
    have h' := c99c_set3_add_shift _ _ _ t0 _ _ _ ht0
    simp only [w, hi00]
    convert h' using 2 <;> (push_cast; ring)
  have hk0 : kOf ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    obtain ⟨t, ht⟩ := hkOf ⟨0, by omega⟩
    have h01 : (0 + 1) % (n - 3) = 1 := Nat.mod_eq_of_lt (by omega)
    have h02 : (0 + 2) % (n - 3) = 2 := Nat.mod_eq_of_lt (by omega)
    simp only [h01, h02] at ht
    exact c99c_window_unique_k hn t 0 (kOf ⟨0, by omega⟩) ⟨0, by omega⟩
      (ht.symm.trans (hw0_set.trans (by simp)))
  have hext := c99c_hasExt_complete hn w kOf hkWin hkInj (n - 6) 2 1 (by omega) (by omega) (by omega) (by
    intro i hi
    have hne : (kOf i).val ≠ 0 := by
      intro h0
      have := hkInj (show kOf i = kOf ⟨0, by omega⟩ by rw [hk0]; exact Fin.ext h0)
      have := congrArg Fin.val this; dsimp only at this; omega
    exact c99c_testBit_one_of_ne_zero hne)
  have hmem_perm : ((w ⟨0, by omega⟩).val, (w ⟨1, by omega⟩).val, (w ⟨2, by omega⟩).val) ∈
      ([(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] : List (ℕ × ℕ × ℕ)) := by
    have h0in : (0 : ZMod n) ∈ ({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Set (ZMod n)) := by
      rw [hw0_set]; simp
    have h1in : (1 : ZMod n) ∈ ({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Set (ZMod n)) := by
      rw [hw0_set]; simp
    have h2in : (2 : ZMod n) ∈ ({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Set (ZMod n)) := by
      rw [hw0_set]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0in h1in h2in
    have h01 : (0 : ZMod n) ≠ 1 := fun he =>
      c99c_zmod_add_ne hn 0 (m := 1) (by omega) (by omega) (by simpa using he.symm)
    have h02 : (0 : ZMod n) ≠ 2 := fun he =>
      c99c_zmod_add_ne hn 0 (m := 2) (by omega) (by omega) (by simpa using he.symm)
    have h12 : (1 : ZMod n) ≠ 2 := fun he =>
      c99c_zmod_add_ne hn 1 (m := 1) (by omega) (by omega) (by simpa [one_add_one_eq_two] using he.symm)
    have hv0 : (0 : ZMod n).val = 0 := ZMod.val_zero
    have hv1 : (1 : ZMod n).val = 1 := c99c_zmod_val_one (by omega)
    have hv2 : (2 : ZMod n).val = 2 := by
      have : ((2 : ℕ) : ZMod n).val = 2 := ZMod.val_natCast_of_lt (by omega)
      simpa using this
    rcases h0in with h0' | h0' | h0' <;>
    rcases h1in with h1' | h1' | h1' <;>
    rcases h2in with h2' | h2' | h2'
    all_goals try exact absurd (h0'.trans h1'.symm) h01
    all_goals try exact absurd (h0'.trans h2'.symm) h02
    all_goals try exact absurd (h1'.trans h2'.symm) h12
    all_goals (rw [← h0', ← h1', ← h2', hv0, hv1, hv2]; simp)
  have htrue : c99c_noCycleDFS n = true := by
    unfold c99c_noCycleDFS
    rw [List.any_eq_true]
    exact ⟨((w ⟨0, by omega⟩).val, (w ⟨1, by omega⟩).val, (w ⟨2, by omega⟩).val), hmem_perm, hext⟩
  rw [htrue] at hdfs
  exact Bool.noConfusion hdfs

private lemma c99c_dfs_6 : c99c_noCycleDFS 6 = false := by decide
private lemma c99c_dfs_7 : c99c_noCycleDFS 7 = false := by decide
private lemma c99c_dfs_11 : c99c_noCycleDFS 11 = false := by decide

private lemma c99c_chk_9 : c99c_checkWord 9 [0, 2, 1, 7, 8, 3] = true := by decide
private lemma c99c_chk_10 : c99c_checkWord 10 [0, 1, 2, 4, 5, 9, 6] = true := by decide
private lemma c99c_chk_13 : c99c_checkWord 13 [0, 1, 2, 5, 3, 6, 7, 1, 8, 9] = true := by decide
private lemma c99c_chk_14 : c99c_checkWord 14 [0, 1, 2, 4, 5, 0, 1, 4, 5, 13, 6] = true := by decide
private lemma c99c_chk_15 : c99c_checkWord 15 [0, 1, 2, 4, 5, 0, 1, 10, 2, 9, 3, 4] = true := by decide
private lemma c99c_chk_17 : c99c_checkWord 17 [0, 1, 2, 11, 3, 4, 6, 7, 10, 11, 15, 16, 10, 11] = true := by decide


private lemma c99c_hasScalarCycle_of_checkWord {n : ℕ} (hn : 6 ≤ n) (w : List ℕ)
    (hchk : c99c_checkWord n w = true)
    (hw0 : w.getD 0 0 = 0) (hw1 : w.getD 1 0 = 1) (hw2 : w.getD 2 0 = 2) :
    ∃ pitchWord : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({pitchWord i, pitchWord ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          pitchWord ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (pitchWord ⟨0, by omega⟩ = 0 ∧ pitchWord ⟨1, by omega⟩ = 1 ∧ pitchWord ⟨2, by omega⟩ = 2) := by
  let : NeZero n := ⟨by omega⟩
  unfold c99c_checkWord at hchk
  dsimp only at hchk
  have hchk' : ((List.range (n - 3)).all fun k =>
      ((List.range (n - 3)).map fun i =>
        c99c_winK n (w.getD i 0 % n) (w.getD ((i + 1) % (n - 3)) 0 % n)
          (w.getD ((i + 2) % (n - 3)) 0 % n)).count (some k) == 1) = true := by
    split_ifs at hchk with hlen
    exact hchk
  set ks := (List.range (n - 3)).map fun i =>
    c99c_winK n (w.getD i 0 % n) (w.getD ((i + 1) % (n - 3)) 0 % n) (w.getD ((i + 2) % (n - 3)) 0 % n)
  have hall : ∀ k < n - 3, ks.count (some k) = 1 := by
    intro k hk
    have h1 := List.all_eq_true.mp hchk' k (List.mem_range.mpr hk)
    exact beq_iff_eq.mp h1
  let pw : Fin (n - 3) → ZMod n := fun i => ((w.getD i.val 0 : ℕ) : ZMod n)
  have hval_pw : ∀ i : Fin (n - 3), (pw i).val = w.getD i.val 0 % n := fun i =>
    ZMod.val_natCast n (w.getD i.val 0)
  have hex_i : ∀ k : Fin (n - 3), ∃ i : Fin (n - 3),
      c99c_winK n (pw i).val (pw ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (pw ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some k.val := by
    intro k
    have hpos : 0 < ks.count (some k.val) := by rw [hall k.val k.isLt]; omega
    have hmem : some k.val ∈ ks := List.count_pos_iff.mp hpos
    obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_map.mp hmem
    have hilt : i < n - 3 := List.mem_range.mp hi_mem
    refine ⟨⟨i, hilt⟩, ?_⟩
    simpa [hval_pw] using hi_eq
  have huniq_i : ∀ k : Fin (n - 3), ∀ i1 i2 : Fin (n - 3),
      c99c_winK n (pw i1).val (pw ⟨(i1.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (pw ⟨(i1.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some k.val →
      c99c_winK n (pw i2).val (pw ⟨(i2.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩).val
        (pw ⟨(i2.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩).val = some k.val →
      i1 = i2 := by
    intro k i1 i2 h1 h2
    by_contra hne
    have hne_val : i1.val ≠ i2.val := fun h => hne (Fin.ext h)
    have hcnt : 2 ≤ ks.count (some k.val) := by
      have h1' : ks[i1.val]'(by simp [ks]) = some k.val := by
        simp only [ks, List.getElem_map, List.getElem_range]
        simpa [hval_pw] using h1
      have h2' : ks[i2.val]'(by simp [ks]) = some k.val := by
        simp only [ks, List.getElem_map, List.getElem_range]
        simpa [hval_pw] using h2
      have hcnt_ge : ∀ (l : List (Option ℕ)) (a : Option ℕ) (p q : ℕ)
          (hp : p < l.length) (hq : q < l.length), p ≠ q → l[p] = a → l[q] = a → 2 ≤ l.count a := by
        intro l
        induction l with
        | nil => intro _ p _ hp; simp at hp
        | cons hd tl ih =>
          intro a p q hp hq hpq hlp hlq
          cases p with
          | zero =>
            cases q with
            | zero => exact absurd rfl hpq
            | succ q' =>
              simp only [List.getElem_cons_zero] at hlp
              simp only [List.getElem_cons_succ] at hlq
              subst hlp
              have hmem : hd ∈ tl := List.mem_of_getElem hlq
              have hpos : 0 < tl.count hd := List.count_pos_iff.mpr hmem
              rw [List.count_cons_self]; omega
          | succ p' =>
            cases q with
            | zero =>
              simp only [List.getElem_cons_succ] at hlp
              simp only [List.getElem_cons_zero] at hlq
              subst hlq
              have hmem : hd ∈ tl := List.mem_of_getElem hlp
              have hpos : 0 < tl.count hd := List.count_pos_iff.mpr hmem
              rw [List.count_cons_self]; omega
            | succ q' =>
              simp only [List.getElem_cons_succ] at hlp hlq
              have h2 := ih a p' q' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq) (by omega) hlp hlq
              rw [List.count_cons]; omega
      exact hcnt_ge ks (some k.val) i1.val i2.val (by simp [ks]) (by simp [ks]) hne_val h1' h2'
    have := hall k.val k.isLt
    omega
  choose g hg using hex_i
  have hginj : Function.Injective g := by
    intro k1 k2 hgk
    have h1 := hg k1
    have h2 := hg k2
    rw [hgk] at h1
    have := h1.symm.trans h2
    exact Fin.ext (Option.some.inj this)
  have hgbij : Function.Bijective g := (Finite.injective_iff_bijective).mp hginj
  refine ⟨pw, ⟨?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨k, rfl⟩ := hgbij.2 i
    obtain ⟨_, t, ht⟩ := c99c_winK_sound hn _ _ _ (hg k)
    exact ⟨k, t, ht⟩
  · intro k
    obtain ⟨_, t, ht⟩ := c99c_winK_sound hn _ _ _ (hg k)
    refine ⟨g k, ⟨t, ht⟩, ?_⟩
    intro j ⟨tj, htj⟩
    have hj := c99c_winK_complete hn _ _ _ tj k htj
    exact huniq_i k j (g k) hj (hg k)
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only [pw]; rw [hw0]; simp
    · dsimp only [pw]; rw [hw1]; simp
    · dsimp only [pw]; rw [hw2]; simp

private lemma c99c_finset3_eq_iff_set3_eq {α : Type*} [DecidableEq α] (a b c x y z : α) :
    ({a, b, c} : Finset α) = {x, y, z} ↔ ({a, b, c} : Set α) = {x, y, z} := by
  constructor
  · intro h
    have := congrArg (fun s : Finset α => (s : Set α)) h
    simpa [Finset.coe_insert, Finset.coe_singleton] using this
  · intro h
    apply Finset.coe_injective
    simpa [Finset.coe_insert, Finset.coe_singleton] using h

private lemma c99c_zmod_add1_val {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) :
    (i + 1).val = (i.val + 1) % m := by
  let : NeZero m := ⟨by omega⟩
  rw [ZMod.val_add, c99c_zmod_val_one (by omega)]

private lemma c99c_zmod_add2_val {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) :
    (i + 2).val = (i.val + 2) % m := by
  let : NeZero m := ⟨by omega⟩
  have h2 : (2 : ZMod m).val = 2 := by
    have : ((2 : ℕ) : ZMod m).val = 2 := ZMod.val_natCast_of_lt (by omega)
    simpa using this
  rw [ZMod.val_add, h2]

private lemma c99c_fin_to_zmod_cycle {n : ℕ} (hn : 6 ≤ n)
    (w : Fin (n - 3) → ZMod n)
    (h1 : ∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
      ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})
    (h2 : ∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
      ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) :
    let c : ZMod (n - 3) → ZMod n := fun i =>
      let : NeZero (n - 3) := ⟨by omega⟩
      w ⟨i.val, ZMod.val_lt i⟩
    (∀ i : ZMod (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
      ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
        {t, t + 1, t + ((k.val : ZMod n) + 2)}) ∧
    (∀ k : Fin (n - 3), ∃! i : ZMod (n - 3), ∃ t : ZMod n,
      ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
        {t, t + 1, t + ((k.val : ZMod n) + 2)}) := by
  let : NeZero (n - 3) := ⟨by omega⟩
  dsimp only
  set c : ZMod (n - 3) → ZMod n := fun i => w ⟨i.val, ZMod.val_lt i⟩
  have hreal_iff : ∀ (i : ZMod (n - 3)) (k : Fin (n - 3)),
      (∃ t : ZMod n, ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
        {t, t + 1, t + ((k.val : ZMod n) + 2)}) ↔
      (∃ t : ZMod n, ({w ⟨i.val, ZMod.val_lt i⟩,
        w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) := by
    intro i k
    have hc1 : c (i + 1) = w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [c]; congr 1; apply Fin.ext; exact c99c_zmod_add1_val (by omega) i
    have hc2 : c (i + 2) = w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [c]; congr 1; apply Fin.ext; exact c99c_zmod_add2_val (by omega) i
    have hkcast : ((k.val : ZMod n) + 2) = ((k.val + 2 : ℕ) : ZMod n) := by push_cast; rfl
    simp only [hc1, hc2, hkcast, c99c_finset3_eq_iff_set3_eq]; rfl
  constructor
  · intro i
    obtain ⟨k, hk⟩ := h1 ⟨i.val, ZMod.val_lt i⟩
    exact ⟨k, (hreal_iff i k).mpr hk⟩
  · intro k
    obtain ⟨i0, hi0, huniq⟩ := h2 k
    refine ⟨(i0.val : ZMod (n - 3)), ?_, ?_⟩
    · dsimp only; exact (hreal_iff _ k).mpr (by
        have hv : ((i0.val : ZMod (n - 3)).val) = i0.val := ZMod.val_natCast_of_lt i0.isLt
        have hfin : (⟨(i0.val : ZMod (n - 3)).val, ZMod.val_lt _⟩ : Fin (n - 3)) = i0 := Fin.ext hv
        simpa only [hv, hfin] using hi0)
    · intro j hj
      have hj' := (hreal_iff j k).mp hj
      have hjeq := huniq ⟨j.val, ZMod.val_lt j⟩ hj'
      have hv : j.val = i0.val := congrArg Fin.val hjeq
      rw [← ZMod.natCast_zmod_val j, hv]

private lemma c99c_fin_to_zmod_scalar {n : ℕ} (hn : 6 ≤ n)
    (h : ∃ w : Fin (n - 3) → ZMod n,
      ((∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
      (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
        ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
          w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)})) ∧
      (w ⟨0, by omega⟩ = 0 ∧ w ⟨1, by omega⟩ = 1 ∧ w ⟨2, by omega⟩ = 2)) :
    ∃ c : ZMod (n - 3) → ZMod n,
      ((∀ i : ZMod (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
        ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
          {t, t + 1, t + ((k.val : ZMod n) + 2)}) ∧
      (∀ k : Fin (n - 3), ∃! i : ZMod (n - 3), ∃ t : ZMod n,
        ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
          {t, t + 1, t + ((k.val : ZMod n) + 2)})) ∧
      (∃ i : ZMod (n - 3), ∃ t : ZMod n,
        (c i = t ∧ c (i + 1) = t + 1 ∧ c (i + 2) = t + 2) ∨
        (c i = t + 2 ∧ c (i + 1) = t + 1 ∧ c (i + 2) = t)) := by
  let : NeZero (n - 3) := ⟨by omega⟩
  obtain ⟨w, ⟨h1, h2⟩, hw0, hw1, hw2⟩ := h
  refine ⟨fun i => w ⟨i.val, ZMod.val_lt i⟩, c99c_fin_to_zmod_cycle hn w h1 h2, ?_⟩
  refine ⟨0, 0, Or.inl ?_⟩
  have hv0 : (0 : ZMod (n - 3)).val = 0 := ZMod.val_zero
  have hv1 : ((0 : ZMod (n - 3)) + 1).val = 1 := by
    rw [zero_add]; exact c99c_zmod_val_one (by omega)
  have hv2 : ((0 : ZMod (n - 3)) + 2).val = 2 := by
    rw [zero_add]
    have : ((2 : ℕ) : ZMod (n - 3)).val = 2 := ZMod.val_natCast_of_lt (by omega)
    simpa using this
  have h0' : (⟨(0 : ZMod (n - 3)).val, ZMod.val_lt _⟩ : Fin (n - 3)) = ⟨0, by omega⟩ := Fin.ext hv0
  have h1' : (⟨((0 : ZMod (n - 3)) + 1).val, ZMod.val_lt _⟩ : Fin (n - 3)) = ⟨1, by omega⟩ := Fin.ext hv1
  have h2' : (⟨((0 : ZMod (n - 3)) + 2).val, ZMod.val_lt _⟩ : Fin (n - 3)) = ⟨2, by omega⟩ := Fin.ext hv2
  dsimp only; rw [h0', h1', h2', hw0, hw1, hw2]; simp

private lemma c99c_zmod_to_fin_cycle {n : ℕ} (hn : 6 ≤ n)
    (c : ZMod (n - 3) → ZMod n)
    (h1 : ∀ i : ZMod (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
      ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
        {t, t + 1, t + ((k.val : ZMod n) + 2)})
    (h2 : ∀ k : Fin (n - 3), ∃! i : ZMod (n - 3), ∃ t : ZMod n,
      ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
        {t, t + 1, t + ((k.val : ZMod n) + 2)}) :
    let w : Fin (n - 3) → ZMod n := fun i => c (i.val : ZMod (n - 3))
    (∀ i : Fin (n - 3), ∃ k : Fin (n - 3), ∃ t : ZMod n,
      ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ∧
    (∀ k : Fin (n - 3), ∃! i : Fin (n - 3), ∃ t : ZMod n,
      ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
      {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) := by
  let : NeZero (n - 3) := ⟨by omega⟩
  dsimp only
  set w : Fin (n - 3) → ZMod n := fun i => c (i.val : ZMod (n - 3))
  have hreal_iff : ∀ (i : Fin (n - 3)) (k : Fin (n - 3)),
      (∃ t : ZMod n, ({w i, w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩,
        w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩} : Set (ZMod n)) =
        {t, t + 1, t + ((k.val + 2 : ℕ) : ZMod n)}) ↔
      (∃ t : ZMod n, ({c (i.val : ZMod (n - 3)), c ((i.val : ZMod (n - 3)) + 1),
        c ((i.val : ZMod (n - 3)) + 2)} : Finset (ZMod n)) =
        {t, t + 1, t + ((k.val : ZMod n) + 2)}) := by
    intro i k
    have hw1 : w ⟨(i.val + 1) % (n - 3), Nat.mod_lt _ (by omega)⟩ = c ((i.val : ZMod (n - 3)) + 1) := by
      dsimp only [w]; rw [ZMod.natCast_mod]; push_cast; rfl
    have hw2 : w ⟨(i.val + 2) % (n - 3), Nat.mod_lt _ (by omega)⟩ = c ((i.val : ZMod (n - 3)) + 2) := by
      dsimp only [w]; rw [ZMod.natCast_mod]; push_cast; rfl
    have hkcast : ((k.val + 2 : ℕ) : ZMod n) = ((k.val : ZMod n) + 2) := by push_cast; rfl
    simp only [hw1, hw2, hkcast, c99c_finset3_eq_iff_set3_eq]; rfl
  constructor
  · intro i
    obtain ⟨k, hk⟩ := h1 (i.val : ZMod (n - 3))
    exact ⟨k, (hreal_iff i k).mpr hk⟩
  · intro k
    obtain ⟨i0, hi0, huniq⟩ := h2 k
    refine ⟨⟨i0.val, ZMod.val_lt i0⟩, ?_, ?_⟩
    · dsimp only; exact (hreal_iff ⟨i0.val, ZMod.val_lt i0⟩ k).mpr (by simpa only [ZMod.natCast_zmod_val] using hi0)
    · intro j hj
      have hj' := (hreal_iff j k).mp hj
      have hjeq := huniq (j.val : ZMod (n - 3)) hj'
      have hv := congrArg ZMod.val hjeq
      rw [ZMod.val_natCast_of_lt j.isLt] at hv
      exact Fin.ext hv

private lemma c99c_noScalar9_dfs :
    c99c_hasExt 9 0 1 3 1 2 1 = false ∧ c99c_hasExt 9 2 1 3 1 0 1 = false := by decide

private lemma c99c_noScalarCycle_9 :
    ¬ ∃ c : ZMod (9 - 3) → ZMod 9,
      ((∀ i : ZMod (9 - 3), ∃ k : Fin (9 - 3), ∃ t : ZMod 9,
        ({c i, c (i + 1), c (i + 2)} : Finset (ZMod 9)) =
          {t, t + 1, t + ((k.val : ZMod 9) + 2)}) ∧
      (∀ k : Fin (9 - 3), ∃! i : ZMod (9 - 3), ∃ t : ZMod 9,
        ({c i, c (i + 1), c (i + 2)} : Finset (ZMod 9)) =
          {t, t + 1, t + ((k.val : ZMod 9) + 2)})) ∧
      (∃ i : ZMod (9 - 3), ∃ t : ZMod 9,
        (c i = t ∧ c (i + 1) = t + 1 ∧ c (i + 2) = t + 2) ∨
        (c i = t + 2 ∧ c (i + 1) = t + 1 ∧ c (i + 2) = t)) := by
  rintro ⟨c, ⟨h1, h2⟩, i0, t0, hsc⟩
  let c' : ZMod (9 - 3) → ZMod 9 := fun j => c (i0 + j) - t0
  have hshift_real : ∀ (j : ZMod (9 - 3)) (k : Fin (9 - 3)),
      (∃ t : ZMod 9, ({c' j, c' (j + 1), c' (j + 2)} : Finset (ZMod 9)) =
        {t, t + 1, t + ((k.val : ZMod 9) + 2)}) ↔
      (∃ t : ZMod 9, ({c (i0 + j), c (i0 + j + 1), c (i0 + j + 2)} : Finset (ZMod 9)) =
        {t, t + 1, t + ((k.val : ZMod 9) + 2)}) := by
    intro j k
    simp only [c99c_finset3_eq_iff_set3_eq]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t + t0, ?_⟩
      have h' := c99c_set3_sub_shift (c (i0 + j)) (c (i0 + (j + 1))) (c (i0 + (j + 2))) t0 _ _ _ ht
      rw [← add_assoc, ← add_assoc] at h'
      convert h' using 2; ring
    · rintro ⟨t, ht⟩
      refine ⟨t - t0, ?_⟩
      have h' := c99c_set3_add_shift (c (i0 + j)) (c (i0 + j + 1)) (c (i0 + j + 2)) t0 _ _ _ ht
      simp only [c', ← add_assoc]
      convert h' using 2; ring
  have hc'1 : ∀ j : ZMod (9 - 3), ∃ k : Fin (9 - 3), ∃ t : ZMod 9,
      ({c' j, c' (j + 1), c' (j + 2)} : Finset (ZMod 9)) =
        {t, t + 1, t + ((k.val : ZMod 9) + 2)} := by
    intro j; obtain ⟨k, hk⟩ := h1 (i0 + j); exact ⟨k, (hshift_real j k).mpr hk⟩
  have hc'2 : ∀ k : Fin (9 - 3), ∃! j : ZMod (9 - 3), ∃ t : ZMod 9,
      ({c' j, c' (j + 1), c' (j + 2)} : Finset (ZMod 9)) =
        {t, t + 1, t + ((k.val : ZMod 9) + 2)} := by
    intro k
    obtain ⟨j0, hj0, huniq⟩ := h2 k
    refine ⟨j0 - i0, (hshift_real (j0 - i0) k).mpr (by simpa [add_sub_cancel] using hj0), ?_⟩
    intro j hj
    have hjeq := huniq (i0 + j) ((hshift_real j k).mp hj)
    linear_combination hjeq
  obtain ⟨hw1, hw2⟩ := c99c_zmod_to_fin_cycle (by omega) c' hc'1 hc'2
  set w : Fin (9 - 3) → ZMod 9 := fun i => c' (i.val : ZMod (9 - 3))
  choose kOf hkOf using hw1
  have hkWin : ∀ j : Fin (9 - 3),
      c99c_winK 9 (w j).val (w ⟨(j.val + 1) % (9 - 3), Nat.mod_lt _ (by omega)⟩).val
        (w ⟨(j.val + 2) % (9 - 3), Nat.mod_lt _ (by omega)⟩).val = some (kOf j).val := by
    intro j; obtain ⟨t, ht⟩ := hkOf j; exact c99c_winK_complete (by omega) _ _ _ t (kOf j) ht
  have hkInj : Function.Injective kOf := by
    intro j1 j2 hkeq
    obtain ⟨_, _, huniq⟩ := hw2 (kOf j1)
    exact (huniq j1 (hkOf j1)).trans (huniq j2 (hkeq ▸ hkOf j2)).symm
  have hw_vals : ((w ⟨0, by omega⟩).val = 0 ∧ (w ⟨1, by omega⟩).val = 1 ∧ (w ⟨2, by omega⟩).val = 2) ∨
      ((w ⟨0, by omega⟩).val = 2 ∧ (w ⟨1, by omega⟩).val = 1 ∧ (w ⟨2, by omega⟩).val = 0) := by
    rcases hsc with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
    · left
      have e0 : w ⟨0, by omega⟩ = 0 := by dsimp only [w, c']; simp [h0]
      have e1 : w ⟨1, by omega⟩ = 1 := by dsimp only [w, c']; simp [h1']
      have e2 : w ⟨2, by omega⟩ = 2 := by dsimp only [w, c']; simp [h2']
      rw [e0, e1, e2]; decide
    · right
      have e0 : w ⟨0, by omega⟩ = 2 := by dsimp only [w, c']; simp [h0]
      have e1 : w ⟨1, by omega⟩ = 1 := by dsimp only [w, c']; simp [h1']
      have e2 : w ⟨2, by omega⟩ = 0 := by dsimp only [w, c']; simp [h2']
      rw [e0, e1, e2]; decide
  have hk0 : kOf ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    obtain ⟨t, ht⟩ := hkOf ⟨0, by omega⟩
    have h01 : (0 + 1) % (9 - 3) = 1 := by decide
    have h02 : (0 + 2) % (9 - 3) = 2 := by decide
    simp only [h01, h02] at ht
    have hset : ({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Set (ZMod 9)) = {0, 1, 2} := by
      rcases hsc with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
      · have e0 : w ⟨0, by omega⟩ = 0 := by dsimp only [w, c']; simp [h0]
        have e1 : w ⟨1, by omega⟩ = 1 := by dsimp only [w, c']; simp [h1']
        have e2 : w ⟨2, by omega⟩ = 2 := by dsimp only [w, c']; simp [h2']
        rw [e0, e1, e2]
      · have e0 : w ⟨0, by omega⟩ = 2 := by dsimp only [w, c']; simp [h0]
        have e1 : w ⟨1, by omega⟩ = 1 := by dsimp only [w, c']; simp [h1']
        have e2 : w ⟨2, by omega⟩ = 0 := by dsimp only [w, c']; simp [h2']
        rw [e0, e1, e2]; exact c99c_set3_cba 0 1 2
    exact c99c_window_unique_k (by omega) t 0 (kOf ⟨0, by omega⟩) ⟨0, by omega⟩
      (ht.symm.trans (hset.trans (by simp)))
  have hext := c99c_hasExt_complete (by omega) w kOf hkWin hkInj 3 2 1 (by omega) (by omega) (by omega) (by
    intro i hi
    have hne : (kOf i).val ≠ 0 := by
      intro h0
      have := hkInj (show kOf i = kOf ⟨0, by omega⟩ by rw [hk0]; exact Fin.ext h0)
      have := congrArg Fin.val this; dsimp only at this; omega
    exact c99c_testBit_one_of_ne_zero hne)
  rcases hw_vals with ⟨v0, v1, v2⟩ | ⟨v0, v1, v2⟩
  · rw [v0, v1, v2, c99c_noScalar9_dfs.1] at hext; exact Bool.noConfusion hext
  · rw [v0, v1, v2, c99c_noScalar9_dfs.2] at hext; exact Bool.noConfusion hext

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  constructor
  · rintro ⟨hex, hno⟩
    by_contra hne9
    by_cases hlt21 : n < 21
    · interval_cases n
      · obtain ⟨c, hc1, hc2⟩ := hex
        exact c99c_noCycle_of_DFS (by omega) c99c_dfs_6 ⟨_, c99c_zmod_to_fin_cycle (by omega) c hc1 hc2⟩
      · obtain ⟨c, hc1, hc2⟩ := hex
        exact c99c_noCycle_of_DFS (by omega) c99c_dfs_7 ⟨_, c99c_zmod_to_fin_cycle (by omega) c hc1 hc2⟩
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_0 (by omega) rfl))
      · exact absurd rfl hne9
      · exact hno (c99c_fin_to_zmod_scalar (by omega)
          (c99c_hasScalarCycle_of_checkWord (by omega) _ c99c_chk_10 rfl rfl rfl))
      · obtain ⟨c, hc1, hc2⟩ := hex
        exact c99c_noCycle_of_DFS (by omega) c99c_dfs_11 ⟨_, c99c_zmod_to_fin_cycle (by omega) c hc1 hc2⟩
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_0 (by omega) rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega)
          (c99c_hasScalarCycle_of_checkWord (by omega) _ c99c_chk_13 rfl rfl rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega)
          (c99c_hasScalarCycle_of_checkWord (by omega) _ c99c_chk_14 rfl rfl rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega)
          (c99c_hasScalarCycle_of_checkWord (by omega) _ c99c_chk_15 rfl rfl rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_0 (by omega) rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega)
          (c99c_hasScalarCycle_of_checkWord (by omega) _ c99c_chk_17 rfl rfl rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_2 (by omega) rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_3 (by omega) rfl))
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_0 (by omega) rfl))
    · have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_0 (by omega) h0))
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_1 (by omega) h1))
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_2 (by omega) h2))
      · exact hno (c99c_fin_to_zmod_scalar (by omega) (c99c_hasCycle_mod4_3 (by omega) h3))
  · rintro rfl
    constructor
    · obtain ⟨w, hw1, hw2⟩ := c99c_hasCycle_of_checkWord (by omega) _ c99c_chk_9
      exact ⟨_, c99c_fin_to_zmod_cycle (by omega) w hw1 hw2⟩
    · exact c99c_noScalarCycle_9
