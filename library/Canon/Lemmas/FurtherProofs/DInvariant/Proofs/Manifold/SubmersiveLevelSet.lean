import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Zero sets of submersions

`Canon.Lemmas.Manifold.RegularLevelSet` treats one real equation; here several are allowed.  Let
`G : E → F` be smooth, with surjective derivative on its zero set `S`, and `dim E = n + dim F`.
Then the restrictions to `S` of suitable linear maps `E → ℝⁿ` are the charts of a smooth atlas.
-/

open Set Module

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}

/-- A surjective linear map `G'` from a space of dimension `n + dim F` onto `F` can be completed
by a linear map `π` to `ℝⁿ` to a linear isomorphism `v ↦ (π v, G' v)` onto `ℝⁿ × F`. -/
theorem exists_continuousLinearEquiv_prod_of_surjective (hE : finrank ℝ E = n + finrank ℝ F)
    {G' : E →L[ℝ] F} (hG' : Function.Surjective G') :
    ∃ (π : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F),
      (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) = π.prod G' := by
  set K : Submodule ℝ E := LinearMap.ker (G' : E →ₗ[ℝ] F) with hK
  have hKn : finrank ℝ K = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (G' : E →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.2 hG', finrank_top, ← hK, hE] at h1
    exact Nat.add_left_cancel (h1.trans (Nat.add_comm _ _))
  let ψ : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin n)) (by rw [hKn, finrank_euclideanSpace_fin])
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (ψ : K →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ P
  let T₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × F := π₀.prod (G' : E →ₗ[ℝ] F)
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : π₀ v = 0 := congrArg Prod.fst hv
    have h2 : G' v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ K := h2
    have h3 : P v = ⟨v, hvK⟩ := by
      have := congrArg (fun f : K →ₗ[ℝ] K => f ⟨v, hvK⟩) hP
      exact this
    have h4 : ψ (P v) = 0 := h1
    rw [h3] at h4
    have h5 : (⟨v, hvK⟩ : K) = 0 := ψ.map_eq_zero_iff.1 h4
    exact congrArg Subtype.val h5
  have hfin : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n) × F) := by
    rw [hE, finrank_prod, finrank_euclideanSpace_fin]
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F :=
    (LinearMap.linearEquivOfInjective T₀ hinj hfin).toContinuousLinearEquiv
  refine ⟨LinearMap.toContinuousLinearMap π₀, T, ?_⟩
  ext v
  · rfl
  · rfl

end FurtherProofs.DInvariant.Manifold
