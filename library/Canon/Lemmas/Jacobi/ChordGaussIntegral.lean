/-
The integral of one chord on a knot as the Gauss double integral.
-/
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.Universality.ChordBounds

/-!
# The integral of one chord is the Gauss double integral

For a smooth embedded closed curve `γ` of period `2π` the configuration space integral of the
diagram with one chord is the double integral over the square of the period of the density of
the chord, `det (γ' u, γ' v, γ u - γ v) / (4π ‖γ u - γ v‖³)`.

## Main results

* `Jacobi.Universality.knotConfigurationIntegral_singleChord_eq`: the Fubini form.
* `Jacobi.Universality.chordDensity_eq_gauss`: the density in the form of Gauss.
-/

open MeasureTheory Set
open Jacobi.Convergence (tripleDet)
open scoped ContDiff

noncomputable section

namespace Jacobi.Universality

variable {γ : ℝ → Space}

/-- The density of a chord is the integrand of Gauss. -/
theorem chordDensity_eq_gauss (γ : ℝ → Space) (u v : ℝ) :
    chordDensity γ u v = tripleDet (deriv γ u) (deriv γ v) (γ u - γ v) /
      (4 * Real.pi * ‖γ u - γ v‖ ^ 3) := by
  rw [chordDensity_eq, norm_sub_rev (γ u)]
  simp only [tripleDet, PiLp.sub_apply]
  ring

/-- **The Gauss double integral.** The configuration space integral of one chord on a smooth
embedded closed curve is the iterated integral of its density over the period. -/
theorem knotConfigurationIntegral_singleChord_eq (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi)) :
    Diagram.singleChord.knotConfigurationIntegral γ =
      ∫ u in Ico 0 (2 * Real.pi), ∫ v in Ico 0 (2 * Real.pi), chordDensity γ u v := by
  let π₂ : (Fin 2 → ℝ) × (Fin 0 → Space) → ℝ × ℝ := fun c => (c.1 0, c.1 1)
  have hpt : IsProbabilityMeasure (volume : Measure (Fin 0 → Space)) := ⟨by simp [volume_pi]⟩
  have hπ : MeasurePreserving π₂ volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (measurePreserving_fst (μ := (volume : Measure (Fin 2 → ℝ)))
        (ν := (volume : Measure (Fin 0 → Space))))
  have hemb : MeasurableEmbedding π₂ :=
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin 2 → ℝ))
        (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Space) PUnit.{1})).trans
      (MeasurableEquiv.prodPUnit.trans MeasurableEquiv.finTwoArrow)).measurableEmbedding
  set S : Set (ℝ × ℝ) := Ico 0 (2 * Real.pi) ×ˢ Ico 0 (2 * Real.pi) with hS
  have hdom : Diagram.singleChord.knotConfigurationDomain γ = π₂ ⁻¹' (S ∩ {z | z.1 ≠ z.2}) := by
    ext c
    simp only [Diagram.knotConfigurationDomain, mem_ofPred_eq, mem_preimage, mem_inter_iff,
      hS, mem_prod, π₂]
    constructor
    · rintro ⟨h, -, hi⟩
      refine ⟨⟨h 0, h 1⟩, fun e => ?_⟩
      have := hi (show Diagram.knotPosition γ c (Sum.inr 0) = Diagram.knotPosition γ c (Sum.inr 1)
        from congrArg γ e)
      simp at this
    · rintro ⟨⟨h0, h1⟩, hne⟩
      have hne' : γ (c.1 0) ≠ γ (c.1 1) := fun e => by
        obtain ⟨k, hk⟩ := hinj _ _ e
        have hk0 : k = 0 := by
          have hlt : |(k : ℝ)| < 1 := by
            rw [← mul_lt_mul_iff_of_pos_right Real.two_pi_pos, one_mul,
              ← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk, abs_of_pos Real.two_pi_pos]
            exact abs_sub_lt_iff.2 ⟨by linarith [h0.2, h1.1], by linarith [h1.2, h0.1]⟩
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
        exact hne hk
      refine ⟨fun l => by fin_cases l <;> assumption, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with l | l
        · exact ⟨[0, 1], ⟨0, by decide⟩, by simp [l]⟩
        · exact ⟨[1, 0], ⟨1, by decide⟩, by simp [l]⟩
      · rintro (v | a) (w | b) e
        · exact v.elim0
        · exact v.elim0
        · exact w.elim0
        · fin_cases a <;> fin_cases b <;>
            first | rfl | exact absurd e hne' | exact absurd e.symm hne'
  have hdiag : volume {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp
  have hae : (S ∩ {z | z.1 ≠ z.2} : Set (ℝ × ℝ)) =ᵐ[volume] S := by
    refine inter_ae_eq_left_of_ae_eq_univ ?_
    rw [ae_eq_univ]
    simpa [compl_ofPred, Function.comp_def] using hdiag
  have hdens : Diagram.singleChord.knotConfigurationDensity Diagram.singleChord.edgeTails γ =
      (fun z : ℝ × ℝ => chordDensity γ z.1 z.2) ∘ π₂ :=
    funext fun c => knotConfigurationDensity_singleChord γ c
  have hint : IntegrableOn (fun z : ℝ × ℝ => chordDensity γ z.1 z.2) S := by
    have h := Convergence.integrableOn_density hγ hper hγ' hinj _
      Diagram.isLoopFree_singleChord (Invariance.isEdgeDirection_edgeTails Diagram.singleChord)
    rw [hdens, hdom, hπ.integrableOn_comp_preimage hemb] at h
    exact h.congr_set_ae hae.symm
  rw [Diagram.knotConfigurationIntegral, hdens, hdom]
  simp only [Function.comp_def]
  rw [hπ.setIntegral_preimage_emb hemb (fun z : ℝ × ℝ => chordDensity γ z.1 z.2),
    setIntegral_congr_set hae, hS, Measure.volume_eq_prod, setIntegral_prod _ hint]

end Jacobi.Universality
