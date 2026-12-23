/-
A symplectic basis of the fundamental group bounded by the boundary circle.
-/
import Canon.Lemmas.HomologyCylinder.JohnsonKernel
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection

/-!
# The symplectic boundary basis

## Main results

* `Surface.OneBoundary.exists_isSymplecticBasis`: a basis on `Fin (2 * g)` that is symplectic for
  an intersection form up to sign, with product of commutators a loop of the boundary circle.
-/

open AlgebraicTopology
open scoped commutatorElement

namespace Surface.OneBoundary

variable {g : ℕ} (S : OneBoundary g)

/-- The fundamental group has a basis on `Fin (2 * g)` whose classes are symplectic, up to sign,
for the intersection form and whose product of commutators is the class of a boundary loop. -/
theorem exists_isSymplecticBasis :
    ∃ (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
      (b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint))
      (e : Fin g ⊕ Fin g ≃ Fin (2 * g)) (ε : ℤ) (γ : Path S.basepoint S.basepoint),
      S.IsIntersectionForm ω ∧ IsSymplecticBasis b ω e ε ∧ (∀ t, γ t ∈ S.boundary) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
          (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod := by
  classical
  obtain ⟨γ, hx, E, hγ, hrange, hE⟩ := S.exists_boundaryBasis
  obtain ⟨ω, k, hk, hω, hval, -⟩ := S.exists_isIntersectionForm_symplectic hγ hrange hx E hE
  let σ : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  let b := (FreeGroupBasis.ofRepr E).reindex σ
  have hb : ∀ i, b (σ i) = E.symm (FreeGroup.of i) := fun i => by
    rw [FreeGroupBasis.reindex_apply, σ.symm_apply_apply]
    rfl
  refine ⟨ω, b, σ, k, (FundamentalGroup.circleLoop γ).cast hx.symm hx.symm, hω,
    ⟨hk, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩, fun t => ?_,
    E.injective ?_⟩
  · rw [hb, hb, hval, (symplecticSum_single_apply i j).2.2.1, mul_zero]
  · rw [hb, hb, hval, (symplecticSum_single_apply i j).2.2.2, mul_zero]
  · rw [hb, hb, hval, (symplecticSum_single_apply i j).1, mul_ite, mul_one, mul_zero]
  · rw [hb, hb, hval, (symplecticSum_single_apply j i).2.1, mul_ite, mul_neg_one, mul_zero]
    exact if_congr eq_comm rfl rfl
  · exact hrange ▸ Set.mem_range_self _
  · rw [hE, map_list_prod, List.map_ofFn, surfaceRelator]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    rw [Function.comp_apply, map_commutatorElement, hb, hb, E.apply_symm_apply,
      E.apply_symm_apply, commutatorElement_def]

end Surface.OneBoundary
