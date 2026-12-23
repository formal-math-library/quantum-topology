import Canon.Lemmas.Links2.Proofs.PuncturedStrip.Domain

/-!
# Jets on the strip with boundary punctures

A section of class `W^{1,p}` is stored with its derivatives along an orthonormal frame.  The metric
of the proofs and the official ones are equivalent, so the spaces of these jets agree as topological
vector spaces.

## Main results

* `exists_jetEquiv`: the two spaces of jets agree.
-/

open FloerAnalysis FloerAnalysis.Punctured HeegaardFloer MeasureTheory Set
open scoped ENNReal

namespace Published2.Links.PuncturedStrip

open Published2.PuncturedStrip (domain area HasStripLikeEnds)

/-- The strip with punctures is the strip up to a null set. -/
theorem restrict_domain (C : Finset ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (domain C ∅) = volume.restrict strip := by
  rw [← puncturedStrip_eq_domain]
  refine Measure.restrict_congr_set (Filter.EventuallyLE.antisymm
    puncturedStrip_subset.eventuallyLE ?_)
  exact interior_strip_ae_eq.symm.le.trans interior_strip_subset.eventuallyLE

/-- The area of the proofs is the official one for the conformal factor of the proofs. -/
theorem puncturedMeasure_eq_area (C : Finset ℝ) : puncturedMeasure C = area C ∅ (unscale C) := by
  rw [puncturedMeasure, area, restrict_domain]
  refine congrArg _ (funext fun x => ?_)
  rw [unscale, Real.sq_sqrt (zero_le_one.trans (one_le_puncturedDensity C x)), ENNReal.ofReal]

variable {C : Finset ℝ} {ρ : ℝ × ℝ → ℝ}

/-- The official area and the plain measure of the strip have the same null sets. -/
theorem restrict_strip_absolutelyContinuous_area (hρ : HasStripLikeEnds C ∅ ρ) :
    (volume : Measure (ℝ × ℝ)).restrict strip ≪ area C ∅ ρ :=
  restrict_domain C ▸ hρ.absolutelyContinuous_area

/-- The official area has no mass on the null sets of the strip. -/
theorem area_absolutelyContinuous : area C ∅ ρ ≪ (volume : Measure (ℝ × ℝ)).restrict strip :=
  restrict_domain C ▸ withDensity_absolutelyContinuous _ _

/-- The conformal factor does not vanish on the strip up to a null set. -/
theorem ae_ne_zero (hρ : HasStripLikeEnds C ∅ ρ) : ∀ᵐ x ∂volume.restrict strip, ρ x ≠ 0 := by
  rw [← restrict_domain C]
  exact (ae_restrict_mem Published2.PuncturedStrip.measurableSet_domain).mono fun x hx =>
    (hρ.pos x hx).ne'

/-- **The jets of the proofs and the official jets.**  The space of the jets with derivatives along
the frame of the proofs, in `L^p` of their area, agrees with the space of the jets with derivatives
along the official frame, in `L^p` of the official area: the map is kept, and the derivatives in the
directions of the coordinates are kept. -/
theorem exists_jetEquiv (hρ : HasStripLikeEnds C ∅ ρ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ e : Lp (V × V × V) p (puncturedMeasure C) ≃L[ℝ] Lp (V × V × V) p (area C ∅ ρ),
      ∀ ξ, ∀ᵐ x ∂volume.restrict strip,
        (e ξ x).1 = (ξ x).1 ∧ ρ x • (e ξ x).2 = unscale C x • (ξ x).2 := by
  obtain ⟨K, hK⟩ := exists_unscale_le_mul hρ
  obtain ⟨L, hL⟩ := exists_le_mul_unscale hρ
  rw [puncturedMeasure_eq_area, ← restrict_domain C]
  exact Published2.PuncturedStrip.exists_jetEquiv (measurable_scale C).2.aemeasurable
    hρ.aemeasurable (fun x _ => zero_lt_one.trans_le
      (Real.one_le_sqrt.2 (one_le_puncturedDensity C x))) hρ.pos V p hK hL

end Published2.Links.PuncturedStrip
