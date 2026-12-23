/-
A finite set of points is a submanifold of dimension zero.
-/
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Finite sets as submanifolds

## Main results

* `HigherBord.isLocalEquation_of_finite`: a finite set is a submanifold of dimension zero.
* `HigherBord.tangentSpace_of_finite`: its tangent spaces are zero.
-/

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ} {M : Set E} {x : E}

/-- A finite set is near each of its points the zero set of a linear isomorphism. -/
theorem isLocalEquation_of_finite (hM : M.Finite) (hx : x ∈ M) (L : E ≃L[ℝ] (Fin c → ℝ)) :
    IsLocalEquation M x fun e => L e - L x := by
  refine isLocalEquation_affine (L : E →L[ℝ] _) (L x) L.surjective
    (hM.subset (Set.sdiff_subset (t := {x}))).isClosed.isOpen_compl (fun h => h.2 rfl) ?_
  ext y
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
    not_not, and_congr_left_iff]
  intro h
  exact ⟨fun hy => congrArg L (h hy), fun hy => L.injective hy ▸ hx⟩

/-- The tangent space of a finite set at each of its points is zero. -/
theorem tangentSpace_of_finite [FiniteDimensional ℝ E] (hM : M.Finite) (hx : x ∈ M) :
    tangentSpace M x = ⊥ := by
  have := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  rw [tangentSpace_eq_ker (F := fun e => (L : E →L[ℝ] _) e - L x)
    (isLocalEquation_of_finite hM hx L) hx, fderiv_clm_sub_const]
  exact L.ker

end HigherBord
