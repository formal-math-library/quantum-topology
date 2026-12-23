/-
Times at which the balls of a cube show pictures.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.TotalSurface

/-!
# Times of rest

While no ball of a cube changes, all of them show pictures.

## Main result

* `FurtherProofs.SingularCube.exists_subset_stillRegion`.
-/

open Set

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ}

/-- During a time without changes the ball `i` shows one picture. -/
theorem exists_subset_restTimes {m : ℕ} (i : Fin N) {s d : ℝ}
    (h : ∀ j : Fin m, s + d ≤ eventTime i j ∨ eventTime i j + 1 ≤ s - d) :
    ∃ a : Fin (m + 1), Ioo (s - d) (s + d) ⊆ restTimes i a := by
  have hm : ∃ a : ℕ, ∀ j : Fin m, a ≤ j → eventTime i j + 1 ≤ s - d :=
    ⟨m, fun j hj => absurd j.2 hj.not_gt⟩
  refine ⟨⟨Nat.find hm, Nat.lt_succ_of_le (Nat.find_min' hm fun j hj => absurd j.2 hj.not_gt)⟩,
    fun t ht j => ⟨fun hj => (Nat.find_spec hm j hj).trans_lt ht.1, fun hj => ht.2.trans_le ?_⟩⟩
  by_contra! h1
  refine Nat.find_min hm (Fin.le_def.1 hj : (j : ℕ) < Nat.find hm) fun k hk => ?_
  obtain rfl | hk := (Fin.le_def.2 hk : j ≤ k).eq_or_lt
  · exact (h j).resolve_left h1.not_ge
  · refine (h k).resolve_left fun h2 => ?_
    linarith [eventTime_add_period_le (i := i) hk, twenty_le_period m i]

/-- While no ball changes, all of them show pictures. -/
theorem exists_subset_stillRegion {Y : Type*} {m : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y)
    {s d : ℝ} (h : ∀ (i : Fin N) (j : Fin m), s + d ≤ eventTime i j ∨ eventTime i j + 1 ≤ s - d) :
    ∃ v : Fin N → Fin (m + 1), Ioo (s - d) (s + d) ×ˢ univ ⊆ stillRegion φ v := by
  choose v hv using fun i => exists_subset_restTimes i (h i)
  exact ⟨v, fun p hp i _ => hv i hp.1⟩

end FurtherProofs.SingularCube
