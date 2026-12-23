/-
The differential at the identity of a homomorphism to an affine group preserves brackets.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lie.ComplexificationDifferential
import Canon.Published3.Hopf.InvariantDerivation

/-!
# Left invariant vector fields and the differential at the identity

Let `ι` be a smooth homomorphism from a Lie group to the points of an affine group scheme, with
differential `δ`.  The left invariant vector field of a tangent vector `Z` differentiates the
functions of the scheme as the left invariant derivation of `δ Z` does, so `δ` preserves brackets.

## Main results

* `Manifold.contMDiff_infty_mulInvariantVectorField`: left invariant vector fields are smooth.
* `HopfAlgebra.IsDifferential.mfderiv_mulInvariantVectorField`: derivatives along them.
* `HopfAlgebra.IsDifferential.map_lie`: the differential is a homomorphism of Lie algebras.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  [LieGroup I ∞ G]

/-- The left invariant vector fields of a Lie group are smooth. -/
theorem contMDiff_infty_mulInvariantVectorField (v : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞
      fun g : G => (⟨g, mulInvariantVectorField v g⟩ : TangentBundle I G) := by
  have : IsManifold I (∞ + 1) G := inferInstanceAs (IsManifold I ∞ G)
  have h1 : ContMDiff I I.tangent ∞ fun g : G => (⟨g, 0⟩ : TangentBundle I G) :=
    Bundle.contMDiff_zeroSection _ _
  have h2 : ContMDiff I I.tangent ∞ fun _ : G => (⟨1, v⟩ : TangentBundle I G) := contMDiff_const
  have h3 := ((contMDiff_mul I ∞ (G := G)).contMDiff_tangentMap (m := ∞) le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2))
  convert! h3 with g
  · simp
  · simp only [Function.comp_apply, tangentMap]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    show mfderiv I I (g * ·) 1 v = mfderiv I I (fun z : G => z * 1) g (0 : E) +
      mfderiv I I (fun z : G => g * z) 1 v
    exact ((congrArg (· + _) ((mfderiv I I (fun z : G => z * 1) g).map_zero)).trans
      (zero_add _)).symm

end Manifold

namespace HopfAlgebra.IsDifferential

open Manifold VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {I : ModelWithCorners ℝ E M} {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  [LieGroup I ∞ G] {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {ι : G →* WithConv (H →ₐ[ℂ] ℂ)}
  {δ : GroupLieAlgebra I G →ₗ[ℝ] PointDerivation ℂ H}

/-- Functions of the points are differentiated along the left invariant field of `Z` by the left
invariant derivation of `δ Z`. -/
theorem mfderiv_mulInvariantVectorField (h : IsDifferential I ι δ)
    (hι : ∀ f : H, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g : G => (ι g).ofConv f) (Z : GroupLieAlgebra I G)
    (f : H) (g : G) :
    mfderiv I 𝓘(ℝ, ℂ) (fun g : G => (ι g).ofConv f) g (mulInvariantVectorField Z g) =
      (ι g).ofConv (Published3.invariantDerivation ℂ H (δ Z) f) := by
  obtain ⟨D, hD, e⟩ := h (leftShift (ι g).ofConv f)
  have h0 : (ι g).ofConv (Published3.invariantDerivation ℂ H (δ Z) f) =
      PointDerivation.toForm ℂ H (δ Z) (leftShift (ι g).ofConv f) :=
    (apply_formTranslateLinear (WithConv.toConv (ι g).ofConv.toLinearMap) _ f).trans
      (apply_leftShift_linear (ι g).ofConv _ f).symm
  rw [h0, e Z]
  have h1 : (fun k : G => (ι k).ofConv (leftShift (ι g).ofConv f)) =
      (fun k : G => (ι k).ofConv f) ∘ (g * ·) := funext fun k => by
    rw [Function.comp_apply, map_mul, apply_leftShift]
  rw [h1] at hD
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun k : G => (ι k).ofConv f) (g * 1)
      (mfderiv I 𝓘(ℝ, ℂ) (fun k : G => (ι k).ofConv f) (g * 1)) :=
    ((hι f).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt I I (g * ·) (1 : G) (mfderiv I I (g * ·) (1 : G)) :=
    ((contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hasMFDerivAt_unique hD (h2.comp (1 : G) h3)]
  show (mfderiv I 𝓘(ℝ, ℂ) (fun k : G => (ι k).ofConv f) g : E →L[ℝ] ℂ) _ =
    (mfderiv I 𝓘(ℝ, ℂ) (fun k : G => (ι k).ofConv f) (g * 1) : E →L[ℝ] ℂ) _
  rw [mul_one]
  rfl

/-- The differential takes the bracket of the Lie group to that of point derivations. -/
theorem map_lie [FiniteDimensional ℝ E] [BoundarylessManifold I G] (h : IsDifferential I ι δ)
    (hι : ∀ f : H, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g : G => (ι g).ofConv f)
    (Z W : GroupLieAlgebra I G) : δ ⁅Z, W⁆ = ⁅δ Z, δ W⁆ := by
  refine PointDerivation.ext fun f => ?_
  let X : Bool → (g : G) → TangentSpace I g := fun b => mulInvariantVectorField (if b then Z else W)
  have hX : ∀ (b : Bool) (f : H), frameDeriv X b (fun g : G => (ι g).ofConv f) =
      fun g => (ι g).ofConv (Published3.invariantDerivation ℂ H (δ (if b then Z else W)) f) :=
    fun b f => funext fun g => h.mfderiv_mulInvariantVectorField hι _ f g
  have key := mfderiv_mlieBracket_apply (X := X)
    (fun b => contMDiff_infty_mulInvariantVectorField _) true false (hι f) 1
  rw [hX, hX, hX, hX] at key
  obtain ⟨D, hD, e⟩ := h f
  rw [e, ← hD.mfderiv]
  have h1 : ∀ (ξ η : PointDerivation ℂ H), (ι 1).ofConv (Published3.invariantDerivation ℂ H ξ
      (Published3.invariantDerivation ℂ H η f)) =
      (WithConv.toConv (PointDerivation.toForm ℂ H ξ) *
        WithConv.toConv (PointDerivation.toForm ℂ H η)) f := fun ξ η => by
    rw [map_one]
    refine (apply_formTranslateLinear 1 _ _).trans ?_
    rw [one_mul]
    exact apply_formTranslateLinear _ _ f
  exact key.trans (congrArg₂ (· - ·) (h1 _ _) (h1 _ _))

end HopfAlgebra.IsDifferential

end
