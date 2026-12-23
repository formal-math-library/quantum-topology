/-
Lagrangians with spin structures in an open part of a symplectic manifold.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.RootPullback
import Canon.Lemmas.FurtherTheory.SkeinFloer.HolomorphicImmersion
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Lagrangians in an open part of a symplectic manifold

A Lagrangian with a spin structure in a complex symplectic manifold is one of every larger manifold.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {M M' : Type} [TopologicalSpace M] [ChartedSpace (Coord n × Coord n) M]
  [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M] [TopologicalSpace M']
  [ChartedSpace (Coord n × Coord n) M']
  [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M']
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}
  {σ' : (x : M') → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- The image of a Lagrangian under an open symplectic embedding. -/
theorem exists_carrier_eq_image {hσ : IsHolomorphicSymplecticForm σ}
    (hσ' : IsHolomorphicSymplecticForm σ') {ι : M → M'} (hι : IsOpenEmbedding ι)
    (hd : IsLocalDiffeomorph 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω ι)
    (hf : ∀ (x : M) (v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x),
      σ' (ι x) ![mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ι x v,
        mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ι x w] = σ x ![v, w])
    (L : SpinLagrangian hσ) : ∃ L' : SpinLagrangian hσ', L'.carrier = ι '' L.carrier := by
  let e : ↥(ι '' L.carrier) ≃ₜ L.carrier := (hι.isEmbedding.homeomorphImage L.carrier).symm
  let _ : ChartedSpace (Coord n) ↥(ι '' L.carrier) := e.chartedSpacePullback
  have _ : IsManifold 𝓘(ℂ, Coord n) ω ↥(ι '' L.carrier) := e.isManifold_pullback _ _
  have he : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω e := fun x =>
    ⟨e.continuous.continuousWithinAt, (contMDiff_id (I := 𝓘(ℂ, Coord n)) (n := ω) x).2⟩
  have he1 : ∀ x, HasMFDerivAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e x (.id ℂ (Coord n)) := fun x =>
    hasMFDerivWithinAt_univ.1 ((e.hasMFDerivWithinAt_pullback_iff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n)
      (f := id)).1 (hasMFDerivWithinAt_univ.2 (hasMFDerivAt_id x)))
  have he' : ∀ x, Function.Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) e x) := fun x => by
    rw [(he1 x).mfderiv]
    exact Function.injective_id
  have hval : (Subtype.val : ↥(ι '' L.carrier) → M') = ι ∘ Subtype.val ∘ e := funext fun x =>
    congrArg Subtype.val ((hι.isEmbedding.homeomorphImage L.carrier).apply_symm_apply x).symm
  have hv : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) ω
      (Subtype.val : ↥(ι '' L.carrier) → M') := by
    rw [hval]
    exact hd.contMDiff.comp (L.isSmoothEmbedding.contMDiff.comp he)
  have hder : ∀ (x : ↥(ι '' L.carrier)) (v : TangentSpace 𝓘(ℂ, Coord n) x),
      mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) (Subtype.val : ↥(ι '' L.carrier) → M') x v =
        mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ι (e x)
          (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) (Subtype.val : L.carrier → M) (e x) v) :=
    fun x v => by
    have h1 := ((hd (e x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((L.isSmoothEmbedding.contMDiff.mdifferentiableAt (x := e x) (by simp)).hasMFDerivAt.comp x
        (he1 x))
    have h2 := (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hval))).mfderiv
    exact congrArg (fun f : Coord n →L[ℂ] Coord n × Coord n => f v) h2
  refine ⟨{ carrier := ι '' L.carrier, isSmoothEmbedding := ?_, isotropic := ?_, spin :=
    L.spin.comap he he' },
    rfl⟩
  · refine ⟨SkeinFloer.isImmersion_of_injective_mfderiv hv fun x v w hvw => ?_, .subtypeVal⟩
    rw [hder, hder] at hvw
    exact L.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) (e x)
      (((hd (e x)).mfderivToContinuousLinearEquiv (by simp)).injective hvw)
  · intro x v w
    rw [hder, hder]
    have key : ∀ p : M', p = ι (e x) → ∀ a b : Coord n × Coord n,
        σ' (ι (e x)) ![a, b] = 0 → σ' p ![a, b] = 0 := by
      rintro _ rfl a b h
      exact h
    exact key _ (congrFun hval x) _ _ ((hf _ _ _).trans (L.isotropic _ _ _))

end FurtherTheory.LagrangianFloer

end
