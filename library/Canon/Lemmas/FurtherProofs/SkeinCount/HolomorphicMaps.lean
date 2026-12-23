/-
Holomorphic bare maps in other parametrisations.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Holomorphic bare maps and biholomorphisms

## Main results

* `SkeinCount.preserves_orientation`: a biholomorphism preserves the complex orientations.
* `SkeinCount.BareMap.IsHolomorphic.curveDeriv_turn`: the equation of a holomorphic bare map.
* `SkeinCount.BareMap.IsHolomorphic.comp`: holomorphy does not depend on the parametrisation.
-/

open Set Topology
open BorderedRiemannSurface (IsBiholomorphism IsHolomorphic)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}

/-- A biholomorphism preserves the complex orientations, also at the boundary. -/
theorem preserves_orientation (he : IsBiholomorphism e) :
    (BorderedRiemannSurface.orientation S).Preserves (BorderedRiemannSurface.orientation T) e := by
  intro p
  set D := surfaceDeriv e p
  have hinj : Function.Injective D := fun v w h => by
    have h1 := DFunLike.congr_fun (surfaceDeriv_symm_comp e p)
    exact (h1 v).symm.trans ((congrArg (surfaceDeriv e.symm (e p)) h).trans (h1 w))
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    let P := SkeinsOnBranes.Disc.planeEquiv
    obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ v, P (D v) = c * P v := he.1.exists_mfderiv_eq (e.contMDiff p)
    have h : D.toLinearMap = (P.symm.toLinearEquiv : ℂ →ₗ[ℝ] _) ∘ₗ
        (LinearMap.mulLeft ℝ c) ∘ₗ (P.toLinearEquiv : _ →ₗ[ℝ] ℂ) :=
      LinearMap.ext fun v => P.injective ((hc v).trans (P.apply_symm_apply _).symm)
    have h1 : LinearMap.det D.toLinearMap = Complex.normSq c := by
      rw [h]
      exact (LinearMap.det_conj (LinearMap.mulLeft ℝ c) P.symm.toLinearEquiv).trans
        (Algebra.norm_complex_apply c)
    rw [h1]
    refine Complex.normSq_pos.2 fun h0 => ?_
    have h2 : D (EuclideanSpace.single 1 1) = D 0 := P.injective <| by
      rw [hc, hc, h0, zero_mul, zero_mul]
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hinj h2)
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInjectiveEndo D.toLinearMap hinj
  exact ⟨A, fun _ => rfl, (Manifold.Orientation.reindex_finCongr_self A.finrank_eq _).trans
    ((Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 hdet)⟩

namespace BareMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} {u v : BareMap L}

/-- The equation of a holomorphic bare map holds for all vectors. -/
theorem IsHolomorphic.curveDeriv_turn
    {J : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hu : u.IsHolomorphic J) {p : u.carrier}
    (hJ : (J p (u.toFun p)).comp (J p (u.toFun p)) = -ContinuousLinearMap.id ℝ _)
    (a : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) u.toFun p (turn a) =
      structureAt (J p) (u.toFun p) (curveDeriv u.toFun p a) := by
  set D := curveDeriv (E := E) u.toFun p
  set A := structureAt (J p) (u.toFun p)
  have h1 : D (EuclideanSpace.single 0 1) = A (D (EuclideanSpace.single 1 1)) := hu.2 p
  have h2 : A (D (EuclideanSpace.single 0 1)) = -D (EuclideanSpace.single 1 1) := by
    rw [h1]
    exact DFunLike.congr_fun hJ _
  have h3 : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h4 : turn a = a 1 • EuclideanSpace.single 0 1 - a 0 • EuclideanSpace.single 1 1 := by
    simp [turn]
  rw [h4, map_sub, map_smul, map_smul]
  conv_rhs => rw [h3, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h2, ← h1]
  module

/-- Holomorphy does not depend on the parametrisation. -/
theorem IsHolomorphic.comp {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    {J : v.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hv : v.IsHolomorphic J) (he : IsBiholomorphism e) (h : v.toFun ∘ e = u.toFun)
    (hJ : ∀ p x, (J p x).comp (J p x) = -ContinuousLinearMap.id ℝ _) :
    u.IsHolomorphic fun p => J (e p) := by
  refine ⟨h ▸ hv.1.comp e.contMDiff, fun p => ?_⟩
  show curveDeriv (E := E) u.toFun p (EuclideanSpace.single 0 1) =
    structureAt (J (e p)) (u.toFun p) (curveDeriv u.toFun p (EuclideanSpace.single 1 1))
  have ht : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    simp [turn]
  rw [← h, curveDeriv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← ht,
    surfaceDeriv_turn he]
  exact hv.curveDeriv_turn (hJ (e p) _) _

end BareMap

end SkeinCount
