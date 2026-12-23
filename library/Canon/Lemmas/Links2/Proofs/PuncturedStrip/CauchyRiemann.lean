import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator
import Canon.Lemmas.Links2.Proofs.PuncturedStrip.Sections
import Canon.Published2.PuncturedStrip.CauchyRiemann

/-!
# The Cauchy-Riemann operator on the strip with boundary punctures

The proofs about polygons use a Cauchy-Riemann operator with a term of order zero, for a metric that
is given by the coordinates at the punctures.  It is the official operator plus this term, for each
metric with strip-like ends.

## Main results

* `exists_equiv_puncturedOperator`: isomorphisms of the sources and of the targets carry the
  operator of the proofs to the sum of the official one and the term of order zero.
-/

open FloerAnalysis FloerAnalysis.Punctured HeegaardFloer MeasureTheory Set
open scoped ENNReal

namespace Published2.Links.PuncturedStrip

open Published2.PuncturedStrip (area HasStripLikeEnds ExponentialWeight sections cauchyRiemann)

/-- The values of the official operator. -/
theorem coeFn_cauchyRiemann {P₀ P₁ : Finset ℝ} {ρ : ℝ × ℝ → ℝ} {hρ : HasStripLikeEnds P₀ P₁ ρ}
    {σ : ExponentialWeight P₀ P₁} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {F₀ F₁ : ℝ → Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ξ : sections hρ σ F₀ F₁ p) : cauchyRiemann hρ σ F₀ F₁ p ξ =ᵐ[area P₀ P₁ ρ] fun x =>
      (ξ.1 x).2.1 + Complex.I • (ξ.1 x).2.2 :=
  ((ContinuousLinearMap.fst ℝ V V + Complex.I • ContinuousLinearMap.snd ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLp ξ.1

variable {C : Finset ℝ} {ρ : ℝ × ℝ → ℝ}

/-- The forms of type `(0, 1)` of the proofs, written along the frame of the proofs, and the
official ones, written along the official frame, agree: their values in the direction of the
coordinate are kept. -/
theorem exists_formEquiv (hρ : HasStripLikeEnds C ∅ ρ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ e : Lp V p (puncturedMeasure C) ≃L[ℝ] Lp V p (area C ∅ ρ),
      ∀ η, ∀ᵐ x ∂volume.restrict strip, ρ x • e η x = unscale C x • η x := by
  obtain ⟨e, he⟩ := exists_jetEquiv hρ V p
  let i : V →L[ℝ] V × V × V := (ContinuousLinearMap.inr ℝ V (V × V)).comp (.inl ℝ V V)
  let q : V × V × V →L[ℝ] V := (ContinuousLinearMap.fst ℝ V V).comp (.snd ℝ V (V × V))
  have hi : ∀ v, (i v).2 = (v, 0) := fun _ => rfl
  have hq : ∀ j, q j = j.2.1 := fun _ => rfl
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  have h₁ : ∀ η : Lp V p (puncturedMeasure C), ∀ᵐ x ∂volume.restrict strip,
      ρ x • q.compLpL p (area C ∅ ρ) (e (i.compLpL p (puncturedMeasure C) η)) x =
        unscale C x • η x := fun η => by
    filter_upwards [he (i.compLpL p (puncturedMeasure C) η),
      (restrict_strip_absolutelyContinuous C).ae_le (i.coeFn_compLpL η),
      (restrict_strip_absolutelyContinuous_area hρ).ae_le
        (q.coeFn_compLpL (e (i.compLpL p (puncturedMeasure C) η)))] with x k₁ k₂ k₃
    have k := congrArg Prod.fst k₁.2
    rwa [k₂, hi, Prod.smul_fst, Prod.smul_fst, ← hq, ← k₃] at k
  have h₂ : ∀ η : Lp V p (area C ∅ ρ), ∀ᵐ x ∂volume.restrict strip,
      unscale C x • q.compLpL p (puncturedMeasure C) (e.symm (i.compLpL p (area C ∅ ρ) η)) x =
        ρ x • η x := fun η => by
    filter_upwards [he (e.symm (i.compLpL p (area C ∅ ρ) η)),
      (restrict_strip_absolutelyContinuous_area hρ).ae_le (i.coeFn_compLpL η),
      (restrict_strip_absolutelyContinuous C).ae_le
        (q.coeFn_compLpL (e.symm (i.compLpL p (area C ∅ ρ) η)))] with x k₁ k₂ k₃
    have k := congrArg Prod.fst k₁.2.symm
    rwa [e.apply_symm_apply, k₂, hi, Prod.smul_fst, Prod.smul_fst, ← hq, ← k₃] at k
  have hu : ∀ x, unscale C x ≠ 0 := fun x =>
    (zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity C x))).ne'
  refine ⟨.equivOfInverse
    ((q.compLpL p _).comp (e.toContinuousLinearMap.comp (i.compLpL p _)))
    ((q.compLpL p _).comp (e.symm.toContinuousLinearMap.comp (i.compLpL p _)))
    (fun η => ?_) fun η => ?_, fun η => ?_⟩
  all_goals
    simp only [ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  · refine Lp.ext (hac.ae_le ?_)
    filter_upwards [h₁ η, h₂ _] with x k₁ k₂
    exact smul_right_injective V (hu x) (k₂.trans k₁)
  · refine Lp.ext (area_absolutelyContinuous.ae_le ?_)
    filter_upwards [h₂ η, h₁ _, ae_ne_zero hρ] with x k₂ k₁ hf
    exact smul_right_injective V hf (k₁.trans k₂)
  · exact h₁ η

variable {d : ℕ}

/-- The terms of order zero of the proofs are official ones. -/
theorem exists_term (hρ : HasStripLikeEnds C ∅ ρ) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPuncturedTerm S) :
    ∃ A : Lp ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∞ (area C ∅ ρ),
      ∀ᵐ x ∂volume.restrict strip, ρ x • A x = unscale C x • S x := by
  obtain ⟨B, hB⟩ := hS.exists_isSubstitution C
  have hr := Measure.restrict_eq_self_of_ae_mem (ae_mem_interior C)
  have hm : MemLp S ∞ (puncturedMeasure C) :=
    memLp_top_of_bound (hr ▸ hB.aestronglyMeasurable) B (hr ▸ hB.ae_bound)
  obtain ⟨e, he⟩ := exists_formEquiv hρ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∞
  refine ⟨e (hm.toLp S), ?_⟩
  filter_upwards [he (hm.toLp S), (restrict_strip_absolutelyContinuous C).ae_le hm.coeFn_toLp]
    with x h₁ h₂
  rw [h₁, h₂]

/-- **The Cauchy-Riemann operator on the strip with boundary punctures.**  The operator of the
proofs, with the term `S` of order zero and real values on the edges, is the official one plus this
term: there are isomorphisms of the sources, which keeps the maps, and of the targets, which keeps
the values in the direction of the coordinate, that carry one operator to the other. -/
theorem exists_equiv_puncturedOperator {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPuncturedTerm S) (hC : IsSpaced C) (hρ : HasStripLikeEnds C ∅ ρ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ∃ (A : Lp ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ∞ (area C ∅ ρ))
      (e : puncturedSpace (CR.realSubspace d) hC p ≃L[ℝ]
        sections hρ 0 (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p)
      (e' : Lp (Fin d → ℂ) p (puncturedMeasure C) ≃L[ℝ] Lp (Fin d → ℂ) p (area C ∅ ρ)),
      (∀ᵐ x ∂volume.restrict strip, ρ x • A x = unscale C x • S x) ∧
      (∀ ξ, ∀ᵐ x ∂volume.restrict strip, ((e ξ).1 x).1 = (ξ.1 x).1) ∧
      (∀ η, ∀ᵐ x ∂volume.restrict strip, ρ x • e' η x = unscale C x • η x) ∧
      ∀ ξ, e' (puncturedOperator hS hC ξ) =ᵐ[area C ∅ ρ] fun x =>
        cauchyRiemann hρ 0 _ _ p (e ξ) x + A x ((e ξ).1 x).1 := by
  obtain ⟨A, hA⟩ := exists_term hρ hS
  obtain ⟨e, he⟩ := exists_equiv_sections hC hρ (CR.realSubspace d) p
  obtain ⟨e', he'⟩ := exists_formEquiv hρ (Fin d → ℂ) p
  refine ⟨A, e, e', hA, fun ξ => (he ξ).mono fun x hx => hx.1, he', fun ξ => ?_⟩
  refine area_absolutelyContinuous.ae_le ?_
  filter_upwards [hA, he ξ, he' (puncturedOperator hS hC ξ),
    (restrict_strip_absolutelyContinuous_area hρ).ae_le (coeFn_cauchyRiemann (e ξ)),
    (restrict_strip_absolutelyContinuous C).ae_le (coeFn_puncturedOperator hS hC ξ), ae_ne_zero hρ]
    with x k₁ k₂ k₃ k₄ k₅ hf
  have k := congrArg (· (ξ.1 x).1) k₁
  refine smul_right_injective _ hf ?_
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_apply] at k₂ k
  simp only [k₃, k₄, k₅, k₂.1, smul_add, smul_comm _ Complex.I, k₂.2.1, k₂.2.2, k]

end Published2.Links.PuncturedStrip
