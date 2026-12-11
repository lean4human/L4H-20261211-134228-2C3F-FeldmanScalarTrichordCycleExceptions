import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let realizes (c : ZMod (n - 3) → ZMod n) (i : ZMod (n - 3))
        (k : Fin (n - 3)) : Prop :=
      ∃ t : ZMod n,
        ({c i, c (i + 1), c (i + 2)} : Finset (ZMod n)) =
          {t, t + 1, t + ((k.val : ZMod n) + 2)}
    let isCycle (c : ZMod (n - 3) → ZMod n) : Prop :=
      (∀ i : ZMod (n - 3), ∃ k : Fin (n - 3), realizes c i k) ∧
      (∀ k : Fin (n - 3), ∃! i : ZMod (n - 3), realizes c i k)
    let hasScalarWindow (c : ZMod (n - 3) → ZMod n) : Prop :=
      ∃ i : ZMod (n - 3), ∃ t : ZMod n,
        (c i = t ∧ c (i + 1) = t + 1 ∧ c (i + 2) = t + 2) ∨
        (c i = t + 2 ∧ c (i + 1) = t + 1 ∧ c (i + 2) = t)
    ((∃ c, isCycle c) ∧ ¬ (∃ c, isCycle c ∧ hasScalarWindow c)) ↔ n = 9
