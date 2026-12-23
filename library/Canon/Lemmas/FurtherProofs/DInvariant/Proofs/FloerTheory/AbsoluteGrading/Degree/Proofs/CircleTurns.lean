import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Turns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Classes

/-!
# Turns along the circles of a model

A field to the left of a system turns against the section as the circles do.  So round the standard
circles it turns zero times and round the moved ones, by the law of the turns, as often as the
crossed homomorphism says.  A path and a circle that are disjoint pair to zero.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.circleTurns_eq_circleTurning`: the field and
  the circles.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.circleTurning_movedCircle`: the
  moved circles.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.pairing_eq_zero_of_disjoint`: disjoint
  paths. -/

open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {I : IndexData S} {W : Set S} {z : S} {g : Fin n → Circle → S}

/-- **A field to the left of a system** turns as its circles. -/
theorem circleTurns_eq_circleTurning (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (τ : Tether S n) (k : Fin n) : circleTurns I τ g k = circleTurning I.sect (g k) := by
  have e := increment_fieldRatio_circle hI.field hI.sect (hg.family.contMDiff k)
    (fun t => by simpa using hg.pointsTo k t) (hg.sect_ne_zero k) (τ.base k)
  rw [circleTurns, e, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
    round_intCast]

/-- **Disjoint paths** pair to zero. -/
theorem pairing_eq_zero_of_disjoint [Nonempty S] {Φ : ℝ → S → S} {V : S → ℂ}
    (hΦ : IsPush Φ V) {s : ℝ} (hs : s ≠ 0) {γ δ : ℝ → S} (hγ : IsPushablePath Φ s W γ)
    (hδ : IsPushablePath Φ s W δ) (h : Disjoint (range γ) (range δ)) :
    FloerTheory.AbsoluteGrading.pairing Φ s (Finsupp.single γ 1) (Finsupp.single δ 1) = 0 := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1,
      γ p.1 ≠ Φ t (δ p.2) := by
    refine (isCompact_uIcc.prod isCompact_uIcc).eventually_forall_of_forall_eventually
      fun p _ => ?_
    have h₁ : Continuous fun z : ℝ × ℝ × ℝ => γ z.2.1 :=
      hγ.continuous.comp (continuous_fst.comp continuous_snd)
    have h₂ : Continuous fun z : ℝ × ℝ × ℝ => Φ z.1 (δ z.2.2) :=
      hΦ.continuous.comp (continuous_fst.prodMk
        (hδ.continuous.comp (continuous_snd.comp continuous_snd)))
    exact (isOpen_ne_fun h₁ h₂).eventually_mem (x := ((0 : ℝ), p)) (by
      show γ p.1 ≠ Φ 0 (δ p.2)
      rw [hΦ.apply_zero]
      exact fun e => disjoint_left.1 h (mem_range_self p.1) (e ▸ mem_range_self p.2))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (ρ / 2) |s| with ht
  have ht0 : 0 < t := lt_min (by linarith) (abs_pos.2 hs)
  have hz : ∀ u : ℝ, |u| = t → FloerTheory.AbsoluteGrading.crossCount (Φ u) γ δ = 0 := fun u hu => by
    rw [FloerTheory.AbsoluteGrading.crossCount, pairIncrement_eq_zero hγ.continuous
        ((continuous_push hΦ u).comp hδ.continuous)
      fun p hp => hball (by
        rw [Real.dist_eq, sub_zero, hu]
        exact (min_le_left _ _).trans_lt (by linarith)) p hp]
    simp
  rw [← pairing_time_eq hΦ hs ht0.ne' ((abs_of_pos ht0).le.trans (min_le_right _ _))
    (isPushable_single hγ 1) (isPushable_single hδ 1), pairing_single_single, pairWeight,
    hz t (abs_of_pos ht0), hz (-t) ((abs_neg t).trans (abs_of_pos ht0))]
  simp

namespace GradingModel

variable {m : ℕ} (M : GradingModel m) {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- A diffeomorphism that fixes the disc is the identity near the zeros of the section. -/
theorem isFixedNearZeros (hs : s ∈ M.fixedGroup) : IsFixedNearZeros s M.sect := fun p hp =>
  Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (M.zeros_subset ((M.zero_iff p).1 hp))) hs.2

/-- The section has no zero on the standard circles. -/
theorem sect_circle_ne_zero (k : Fin m) (t : Circle) : M.sect (M.circle k t) ≠ 0 := fun h =>
  disjoint_left.1 (M.disc_off k).1 (interior_subset (M.zeros_subset ((M.zero_iff _).1 h)))
    (mem_range_self t)

/-- **The turns of a moved circle** are given by the crossed homomorphism. -/
theorem circleTurning_movedCircle (hs : s ∈ M.fixedGroup) (k : Fin m) :
    circleTurning M.sect (M.movedCircle s k) = 4 * omega (windingCrossed (M.reading s))
      (classMatrix (M.reading s : Aut m) *ᵥ Pi.single (.inl k) 1) := by
  have hdet := fun p => hs.1 p (mem_univ p)
  have hfix := M.isFixedNearZeros hs
  set u := shiftDirection s M.sect hdet M.sect_continuous hfix
  have hdeg : ∀ γ : C(Circle, M.Surface),
      degree γ (cls u) = loopTurns (shiftRatio s M.sect ∘ γ) := fun γ => by
    rw [Bruschlinsky.degree_cls, degree_shiftDirection]
  have h := M.degree_moved s hs M.generatorMap M.coe_generatorMap (.inl k) (cls u)
  simp only [hdeg] at h
  have e : ∀ i, loopTurns (shiftRatio s M.sect ∘ M.generatorMap i) =
      4 * omega (windingCrossed (M.reading s)) (Pi.single i 1) := fun i => by
    rw [coe_generatorMap]
    exact M.turns_shift s hs i
  simp only [e] at h
  rw [show M.movedCircle s k = s ∘ M.circle k from rfl,
    circleTurning_comp_eq hdet M.sect_continuous hfix (M.circle_attaching.1 k).contMDiff
      (M.circle_attaching.isCurveFamily.velocity_ne_zero k) (M.sect_circle_ne_zero k),
    M.turning_circle, zero_add]
  refine h.trans ?_
  conv_rhs => rw [Matrix.mulVec_single_one,
    pi_eq_sum_univ' ((classMatrix (M.reading s : Aut m)).col (.inl k))]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Matrix.col_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
