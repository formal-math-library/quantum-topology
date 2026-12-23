/-
Linked balls seen in the unit ball of four-space.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FoamCategories.Ball.UnitBallManifold
import Canon.Lemmas.Manifold.BoundaryInverse

/-!
# Linked balls seen in the unit ball

A parametrisation of a linked ball is inverted by a diffeomorphism onto the closed unit ball of
`ℝ⁴`, whose composite with the inclusion is the coordinate of the ball.

## Main results

* `FloerLinks.LinkedBall.bijective_mfderivWithin_parametrisation`: a parametrisation has
  bijective differential at every point of the ball.
* `FloerLinks.LinkedBall.exists_diffeomorph_unitBall`: the diffeomorphism onto the unit ball
  inverse to a parametrisation; it carries the boundary onto the sphere.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Function FoamCat

noncomputable section

namespace FloerLinks.LinkedBall

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ : EuclideanSpace ℝ (Fin 4) → W}

/-- A parametrisation of a ball has bijective differential at every point of the closed ball. -/
theorem bijective_mfderivWithin_parametrisation (h : IsBallParametrization o φ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Bijective (mfderivWithin (𝓡 4) (𝓡∂ 4) φ (closedBall 0 1) x) := by
  obtain ⟨b, hb, -⟩ := h.2.2.2 x hx
  let b' := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)))
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv b' (Equiv.refl _)
  have heq : ∀ v, e v = mfderivWithin (𝓡 4) (𝓡∂ 4) φ (closedBall 0 1) x v := by
    intro v
    refine DFunLike.congr_fun (?_ : e.toLinearMap =
      (mfderivWithin (𝓡 4) (𝓡∂ 4) φ (closedBall 0 1) x).toLinearMap) v
    refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun i => ?_
    have hi : e ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) = b' i :=
      Basis.equiv_apply _ _ _ _
    refine hi.trans ?_
    rw [show b' i = b (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i) from
      Basis.reindex_apply _ _ _, hb]
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have : (⇑e) = ⇑(mfderivWithin (𝓡 4) (𝓡∂ 4) φ (closedBall 0 1) x) := funext heq
  exact this ▸ e.bijective

/-- A parametrised ball is diffeomorphic to the unit ball by the inverse of its parametrisation,
which carries the boundary exactly onto the sphere. -/
theorem exists_diffeomorph_unitBall [T2Space W] (h : IsBallParametrization o φ) :
    ∃ T : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, (∀ p, T p = φ (UnitBall.val p)) ∧
      (∀ p, T p ∈ (𝓡∂ 4).boundary W ↔ ‖UnitBall.val p‖ = 1) := by
  have hmem : ∀ p : UnitBall.Pt, UnitBall.val p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => mem_closedBall_zero_iff.2 (UnitBall.norm_val_le p)
  set f : UnitBall.Pt → W := fun p => φ (UnitBall.val p) with hf
  have hs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f := h.1.comp_contMDiff UnitBall.contMDiff_val hmem
  have hinj : Injective f := fun p q e => UnitBall.val_injective (h.2.1 (hmem p) (hmem q) e)
  have hsurj : Surjective f := fun w => by
    obtain ⟨x, hx, rfl⟩ := h.2.2.1.ge (mem_univ w)
    exact ⟨⟨x, hx⟩, rfl⟩
  have hd : ∀ p, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f p) := fun p => by
    have h1 := ((h.1 _ (hmem p)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 := ((UnitBall.contMDiff_val p).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h1.comp p h2.hasMFDerivWithinAt (s := univ) fun q _ => hmem q
    rw [show mfderiv (𝓡∂ 4) (𝓡∂ 4) f p = _ from (hasMFDerivWithinAt_univ.1 h3).mfderiv]
    exact (bijective_mfderivWithin_parametrisation h (hmem p)).comp
      (UnitBall.bijective_mfderiv_val p)
  let e : UnitBall.Pt ≃ₜ W :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hs.continuous
  have hb : ∀ p, f p ∈ (𝓡∂ 4).boundary W ↔ p ∈ (𝓡∂ 4).boundary UnitBall.Pt := fun p => by
    rw [← Brouwer.image_boundary_of_homeomorph (𝓡∂ 4) (𝓡∂ 4) e]
    exact e.injective.mem_set_image
  have hloc : ∀ p, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f p := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hs (hd p)
      (Filter.Eventually.of_forall fun y hy => (hb y).2 hy)
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun p => hloc p) ⟨hinj, hsurj⟩,
    fun p => rfl, fun p => ?_⟩
  exact (hb p).trans (UnitBall.isBoundaryPoint_iff p)

end FloerLinks.LinkedBall

end
