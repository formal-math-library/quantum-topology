/-
Bands of the left β-circles in the interior of the left core.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Left bands

The left β-circles have disjoint bands in the interior of the left core.  Their parameters may
be shifted beforehand so that no zero of the sine is at one of the finitely many crossings with
the glued lower circles.

## Main results

* `FloerTheory.BorderedUniqueness.exists_leftBands`: the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1}

/-- A shift of the parameter keeps the multiples of `π` out of finitely many angles. -/
private theorem exists_phase_notMem {T : Set Circle} (hT : T.Finite) :
    ∃ φ : ℝ, ∀ k : ℤ, Circle.exp (k * π + φ) ∉ T := by
  have hbad : (Circle.exp ⁻¹' T).Countable := by
    rw [← biUnion_preimage_singleton]
    refine hT.countable.biUnion fun a _ => ?_
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    exact (countable_range fun k : ℤ => t + k * (2 * π)).mono fun s hs =>
      (Circle.exp_eq_exp.1 hs).imp fun k h => h.symm
  have hc : (⋃ k : ℤ, (fun φ : ℝ => k * π + φ) ⁻¹' (Circle.exp ⁻¹' T)).Countable :=
    countable_iUnion fun k => hbad.preimage (add_right_injective _)
  obtain ⟨φ, hφ⟩ := (ne_univ_iff_exists_notMem _).1 fun h =>
    Cardinal.not_countable_real (h ▸ hc)
  exact ⟨φ, fun k h => hφ (mem_iUnion.2 ⟨k, h⟩)⟩

/-- **Left bands.**  The left β-circles have bands in the interior of the left core with the
zeros of the sine on their middle lines off the glued lower circles. -/
theorem exists_leftBands (L : AnalyticBorderedDiagram W.reverse) (H : AnalyticBorderedDiagram W) :
    ∃ B, IsLeftBands L H B := by
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  set D := gluedBased L H
  set c : Fin L.genus → Circle → GluedSurface L H := fun l => left L H ∘ L.beta l
  have hsrc : ∀ l s, L.beta l s ∉ L.endChart.source := fun l => beta_notMem L l
  have hemb : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l) := fun l =>
    isSmoothEmbedding_left L H (L.circle_spec.1 l).1 (hsrc l)
  have hup : ∀ l, D.upper ((upperIndex L H).symm (.inl l)) = c l := fun l =>
    congrArg (upperCircle L H) ((upperIndex L H).apply_symm_apply _)
  have hdis : Pairwise fun l m => Disjoint (range (c l)) (range (c m)) := fun l m h => by
    have hd : Disjoint (range (D.upper ((upperIndex L H).symm (.inl l))))
        (range (D.upper ((upperIndex L H).symm (.inl m)))) :=
      D.isCurveFamily_upper.disjoint ((upperIndex L H).symm.injective.ne (Sum.inl_injective.ne h))
    rwa [hup l, hup m] at hd
  have hcore : ∀ l s, c l s ∈ interior (leftCore L H) := fun l s =>
    left_mem_interior_leftCore L H (notMem_disc L (hsrc l s)
      (Metric.closedBall_subset_ball (by norm_num)))
  have hA : ∀ l, (c l ⁻¹' circleSet D.lower).Finite := fun l =>
    (((finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses).subset
      fun p hp => ⟨hp.1, mem_iUnion.2 ⟨_, (congrArg range (hup l)).symm ▸ hp.2⟩⟩ :
        (circleSet D.lower ∩ range (c l)).Finite).preimage
        (hemb l).isEmbedding.injective.injOn).subset fun s hs => ⟨hs, mem_range_self s⟩
  choose φ hφ using fun l => exists_phase_notMem (hA l)
  set γ : Fin L.genus → ℝ → GluedSurface L H := fun l θ => c l (Circle.exp (θ + φ l))
  have hsys := Isotopy.isCircleSystem_comp_exp (K := (interior (leftCore L H))ᶜ) hemb hdis
    fun l => disjoint_compl_right_iff_subset.2 (range_subset_iff.2 (hcore l))
  have hr : ∀ l, range (γ l) = range (c l) := fun l =>
    ((Circle.exp_surjective.comp (Equiv.addRight (φ l)).surjective).range_comp (c l))
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand (γ := γ)
    (K := (interior (leftCore L H))ᶜ)
    (fun l => (hsys.contMDiff l).comp (contDiff_id.add contDiff_const).contMDiff)
    (fun l θ => congrArg (c l) (by rw [add_right_comm, Circle.periodic_exp]))
    (fun l θ => by
      have hlin : HasFDerivAt (fun t : ℝ => t + φ l) (ContinuousLinearMap.id ℝ ℝ) θ :=
        (hasFDerivAt_id θ).add_const (φ l)
      have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ l) θ (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c l ∘ Circle.exp) (θ + φ l)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + φ l) θ (1 : ℝ)) :=
        mfderiv_comp_apply θ ((hsys.contMDiff l).mdifferentiableAt (by simp))
          hlin.hasMFDerivAt.mdifferentiableAt _
      rw [hlin.hasMFDerivAt.mfderiv] at h
      exact h.trans_ne (hsys.velocity_ne_zero l _))
    (fun l s t h => (hsys.injective l _ _ h).imp fun k hk => by linarith)
    (fun l m h => by simpa only [hr] using hdis h)
    isOpen_interior.isClosed_compl
    (fun l => disjoint_left.2 fun p hp => by
      obtain ⟨s, rfl⟩ := (hr l).subset hp
      exact not_not.2 (hcore l s))
  refine ⟨G, ⟨⟨hG, hGd, hGK⟩, fun l => ?_, fun l u hu => ?_⟩⟩
  · rw [(⟨hG, hGd, hGK⟩ : IsBandFamily _ G).range_bandCurve_zero, funext (hG0 l)]
    exact hr l
  · obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.1 hu
    rw [hG0]
    exact hφ l k

end FloerTheory.BorderedUniqueness

end
