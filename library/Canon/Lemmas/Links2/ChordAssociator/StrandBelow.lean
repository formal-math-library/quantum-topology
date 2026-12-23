import Batteries.Data.Fin.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic

/-!
# The map of intervals of a monotone map

For a monotone map `φ` from `0, 1, …, n` to `0, 1, …, m`, every interval `[j, j + 1]` of the second
row that lies between `φ 0` and `φ n` lies between `φ i` and `φ (i + 1)` for exactly one `i`.  This
gives a partial map from the `m` intervals of the second row to the `n` intervals of the first row,
and composites of monotone maps go to composites of partial maps, in the opposite order.
-/

namespace Published2.ChordAssociator

variable {n m p : ℕ}

/-- The interval `i` with `φ i ≤ j < φ (i + 1)`, for a monotone map `φ` and an interval `j`; there
is none when `j < φ 0` or `φ n ≤ j`. -/
def strandBelow (φ : Fin (n + 1) →o Fin (m + 1)) (j : Fin m) : Option (Fin n) :=
  Fin.find? fun i => φ i.castSucc ≤ j.castSucc ∧ j.castSucc < φ i.succ

/-- The interval below `j` is the interval `i` exactly when `φ i ≤ j < φ (i + 1)`. -/
theorem strandBelow_eq_some_iff {φ : Fin (n + 1) →o Fin (m + 1)} {j : Fin m} {i : Fin n} :
    strandBelow φ j = some i ↔ φ i.castSucc ≤ j.castSucc ∧ j.castSucc < φ i.succ := by
  rw [strandBelow, Fin.find?_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun h => h.1, fun h => ⟨h, fun l hl hl' => ?_⟩⟩
  have h1 : φ l.succ ≤ φ i.castSucc := φ.monotone (Fin.succ_le_castSucc_iff.2 hl)
  exact absurd (hl'.2.trans_le (h1.trans h.1)) (lt_irrefl _)

/-- For the identity map every interval lies over itself. -/
theorem strandBelow_id : strandBelow (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = some :=
  funext fun _ => strandBelow_eq_some_iff.2 ⟨le_rfl, Fin.castSucc_lt_succ⟩

/-- The interval below an interval, for a composite of monotone maps. -/
theorem strandBelow_comp (φ : Fin (n + 1) →o Fin (m + 1)) (ψ : Fin (m + 1) →o Fin (p + 1))
    (j : Fin p) : strandBelow (ψ.comp φ) j = (strandBelow ψ j).bind (strandBelow φ) := by
  refine Option.ext fun i => ?_
  rw [Option.bind_eq_some_iff, strandBelow_eq_some_iff]
  simp only [strandBelow_eq_some_iff, OrderHom.comp_coe, Function.comp_apply]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨l, hl, hmax⟩ := (Finset.univ.filter fun l => ψ l ≤ j.castSucc).exists_max_image id
      ⟨φ i.castSucc, by simpa using h1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hl hmax
    have h3 : l < φ i.succ := lt_of_not_ge fun h => absurd ((ψ.monotone h).trans hl) (not_le.2 h2)
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (h3.trans_le (Fin.le_last _)).ne
    refine ⟨l, ⟨hl, lt_of_not_ge fun h => ?_⟩, hmax _ h1, h3⟩
    exact absurd (hmax _ h) (not_le.2 Fin.castSucc_lt_succ)
  · rintro ⟨l, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨(ψ.monotone h3).trans h1, h2.trans_le (ψ.monotone (Fin.castSucc_lt_iff_succ_le.1 h4))⟩

end Published2.ChordAssociator
