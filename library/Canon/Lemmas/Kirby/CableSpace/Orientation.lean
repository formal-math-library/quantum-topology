/-
Orientations of cable tubes.
-/
import Canon.Lemmas.Kirby.CableSpace.Tube
import Canon.Manifold3.OrientedSurgery

/-!
# The orientation of a cable tube

The solid tori of a cable sit in those of the tube by maps with positive Jacobian, so the cable
tube of a tube that preserves orientation preserves it.

* `Knot.Tube.PreservesOrientation.cableTube`: the statement.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot.Tube

variable {k : ℕ}

/-- The map of the solid torus into itself over a hole preserves orientation. -/
theorem preservesAt_cablePlug (j : Fin k) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun p : ℝ × ℂ => (p.1, cablePlug k j p.2)) p := by
  set r := Real.sqrt 2 * cableRadius k with hr
  have hr0 : 0 < r := mul_pos (by positivity) (cableRadius_pos j)
  have hd : ∀ x : ℝ × ℂ, HasFDerivAt (fun p : ℝ × ℂ => (p.1, cablePlug k j p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (cablePlug k j) x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) x := fun x =>
    hasFDerivAt_fst.prodMk
      (((contDiff_cablePlug j).differentiable (by simp) x.2).hasFDerivAt.comp x hasFDerivAt_snd)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, cablePlug k j p.2) :=
    contDiff_fst.prodMk ((contDiff_cablePlug j).comp contDiff_snd)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun x _ => (hc.contMDiff.of_le (by simp)).contMDiffAt)
    (fun x _ => ?_) (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ p)
  · rw [mfderiv_eq_fderiv, (hd x).fderiv]
    have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (cablePlug k j) x.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := fun a b hab =>
      Prod.ext (congrArg Prod.fst hab :)
        (injective_fderiv_cablePlug j x.2 (congrArg Prod.snd hab :))
    exact ⟨hinj, LinearMap.surjective_of_injective (f :=
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ (cablePlug k j) x.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap) hinj⟩
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have h0 : fderiv ℝ (cablePlug k j) 0 = r • ContinuousLinearMap.id ℝ ℂ := by
      refine HasFDerivAt.fderiv ?_
      have h := ((Clasper.contDiff_discShrink.differentiable (by simp)) (0 : ℂ)).hasFDerivAt
      rw [Clasper.fderiv_discShrink_zero] at h
      exact (h.const_smul r).const_add (cableCentre k j : ℂ)
    rw [(hd 0).fderiv, Prod.snd_zero, h0]
    have hmap : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((r • ContinuousLinearMap.id ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.prodMap LinearMap.id (r • LinearMap.id) := by
      ext <;> simp
    change 0 < LinearMap.det (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((r • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :
        (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)
    rw [hmap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
      Complex.finrank_real_complex]
    positivity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- **The cable tube preserves orientation** when the tube does. -/
theorem PreservesOrientation.cableTube {T : Tube L} {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (a : Fin n → ℕ) :
    (T.cableTube a).PreservesOrientation o := fun k x =>
  (hT _ _).comp (preservesAt_cablePlug _ x) ((T.contMDiff_self _).mdifferentiableAt (by simp))
    ((contDiff_fst.prodMk ((contDiff_cablePlug _).comp contDiff_snd)).differentiable
      (by simp) x).mdifferentiableAt

end Knot.Tube
