import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.SectionEmbedding
import Canon.Published2.CauchyRiemannType

/-!
# Cauchy-Riemann operators on the triangle

The proofs about triangles write the linearised equation as `ξ ↦ ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)`, for
smooth sections `ξ` over the strip without the origin that decay at its three ends, with a positive
weight `ρ`.  The official real linear Cauchy-Riemann operator is a bounded operator between Sobolev
spaces, without weight.  At the smooth sections the first is `ρ` times the second.

## Main results

* `isRealCauchyRiemann_iff_triangleFieldOperator`: a bounded operator is the official one exactly
  when `ρ` times it is the operator of the proofs.
* `isRealCauchyRiemann_iff_triangleModelOperator`: the same for the complex structure `i`.
* `memLp_classicalJet`: for `p = 2` this covers every smooth section that decays at the ends.
-/

open MeasureTheory Set Published2.CauchyRiemannType FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleSections)
open FloerAnalysis hiding triangleStrip
open scoped ENNReal ContDiff

namespace Published2.Links.StripSobolev

variable {d : ℕ}

/-- Almost every point of the strip lies in the open strip. -/
private theorem ae_mem_openStrip :
    ∀ᵐ x ∂(volume.restrict HeegaardFloer.strip : Measure (ℝ × ℝ)), x ∈ openStrip := by
  rw [← restrict_openStrip]
  exact ae_restrict_mem isOpen_openStrip.measurableSet

/-- At points of the open strip the classical jet consists of the value and the derivatives. -/
private theorem classicalJet_eq (ξ : ℝ × ℝ → Fin d → ℂ) {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    TR.classicalJet ξ x = (ξ x, fderiv ℝ ξ x (1, 0), fderiv ℝ ξ x (0, 1)) := by
  rw [TR.classicalJet, fderivWithin_of_mem_nhds (s := HeegaardFloer.strip) (Filter.mem_of_superset
    (isOpen_openStrip.mem_nhds hx) (prod_mono Ioo_subset_Icc_self Subset.rfl))]

section Operator

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {S : Submodule ℝ (Lp (TR.Jet d) p (volume.restrict triangleStrip))}

/-- A smooth section over the triangle with integrable jet is of class `W^{1,p}`. -/
theorem mem_sobolevSpace_of_ae_eq_classicalJet {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ triangleStrip)
    {η : Lp (TR.Jet d) p (volume.restrict triangleStrip)}
    (h : ⇑η =ᵐ[volume.restrict triangleStrip] TR.classicalJet ξ) :
    η ∈ sobolevSpace (Fin d → ℂ) triangleStrip p := by
  have hm := ae_restrict_of_ae_restrict_of_subset (s := triangleStrip) sdiff_subset ae_mem_openStrip
  have hw : ∀ v, HasWeakPartial triangleStrip v ξ fun x => fderiv ℝ ξ x v := fun v =>
    hasWeakPartial_fderiv ((hξ.mono interior_subset).of_le (by exact_mod_cast le_top))
  constructor
  · refine (hw (1, 0)).congr ?_ ?_ <;> filter_upwards [h, hm] with x hx hx' <;>
      rw [hx, classicalJet_eq ξ hx']
  · refine (hw (0, 1)).congr ?_ ?_ <;> filter_upwards [h, hm] with x hx hx' <;>
      rw [hx, classicalJet_eq ξ hx']

/-- Let `S` be a space of smooth sections over the triangle that decay at the three ends, recorded
with their derivatives as elements of `L^p`, and let `A` have square `-1`.  A bounded operator from
`S` to `L^p` is the official real linear Cauchy-Riemann operator with the coefficients `A` and `B`
exactly when, multiplied by the weight, it is the operator of the proofs. -/
theorem isRealCauchyRiemann_iff_triangleFieldOperator
    (hA : ∀ x ∈ triangleStrip, ∀ v, A x (A x v) = -v)
    (hS : ∀ η ∈ S, ∃ ξ ∈ triangleSections d,
      ⇑η =ᵐ[volume.restrict triangleStrip] TR.classicalJet ξ)
    (D : S →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict triangleStrip)) :
    IsRealCauchyRiemann A B D ↔ ∀ ξ ∈ triangleSections d, ∀ η : S,
      ⇑η.1 =ᵐ[volume.restrict triangleStrip] TR.classicalJet ξ →
        triangleFieldOperator A B ξ =ᵐ[volume.restrict triangleStrip]
          fun x => triangleWeight x • D η x := by
  have hm : ∀ᵐ x ∂(volume.restrict triangleStrip : Measure (ℝ × ℝ)), x ∈ triangleStrip :=
    ae_restrict_mem ((measurableSet_Icc.prod MeasurableSet.univ).diff (measurableSet_singleton 0))
  constructor
  · intro h ξ _ η hη
    filter_upwards [h.2.2 η, hη, hm] with x h₁ h₂ hx
    rw [h₁, h₂, triangleFieldOperator_apply A B ξ hx]
    rfl
  · refine fun h => ⟨fun η hη => ?_, hA, fun η => ?_⟩
    · obtain ⟨ξ, hξ, he⟩ := hS η hη
      exact mem_sobolevSpace_of_ae_eq_classicalJet hξ.1.2.1 he
    · obtain ⟨ξ, hξ, he⟩ := hS η η.2
      filter_upwards [h ξ hξ η he, he, hm] with x h₁ h₂ hx
      rw [triangleFieldOperator_apply A B ξ hx] at h₁
      rw [← smul_right_injective _ (triangleWeight_pos hx.2).ne' h₁, h₂]
      rfl

/-- The same for the complex structure `i`: a bounded operator from a space of smooth sections over
the triangle to `L^p` is the official real linear Cauchy-Riemann operator with the coefficients `i`
and `B` exactly when, multiplied by the weight, it is the normal form of the proofs. -/
theorem isRealCauchyRiemann_iff_triangleModelOperator
    (hS : ∀ η ∈ S, ∃ ξ ∈ triangleSections d,
      ⇑η =ᵐ[volume.restrict triangleStrip] TR.classicalJet ξ)
    (D : S →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict triangleStrip)) :
    IsRealCauchyRiemann (fun _ => FloerAnalysis.Gauge.mulI d) B D ↔
      ∀ ξ ∈ triangleSections d, ∀ η : S,
        ⇑η.1 =ᵐ[volume.restrict triangleStrip] TR.classicalJet ξ →
          triangleModelOperator B ξ =ᵐ[volume.restrict triangleStrip]
            fun x => triangleWeight x • D η x :=
  isRealCauchyRiemann_iff_triangleFieldOperator (fun _ _ v => by simp [← smul_assoc]) hS D

end Operator

/-- A smooth section over the triangle that decays at the three ends is square integrable with its
derivatives, so for `p = 2` the comparison of the operators is about all these sections. -/
theorem memLp_classicalJet {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d) :
    MemLp (TR.classicalJet ξ) 2 (volume.restrict triangleStrip) := by
  obtain ⟨η, hη⟩ := exists_triangleSection (p := 2) (by simp) ⟨ξ, hξ⟩
  have hC : ContDiffOn ℝ 1 ξ openStrip :=
    (hξ.1.2.1.mono fun x hx => ⟨⟨Ioo_subset_Icc_self hx.1, hx.2⟩, fun h => by
      simpa [mem_singleton_iff.1 h] using hx.1.1⟩).of_le (by exact_mod_cast le_top)
  have hjet := Punctured.jet_ae_eq_fderiv η (by rwa [hη])
  have hm : AEStronglyMeasurable (TR.classicalJet ξ) (volume.restrict HeegaardFloer.strip) := by
    have hd := hC.continuousOn_fderiv_of_isOpen isOpen_openStrip le_rfl
    rw [← restrict_openStrip]
    exact ((hC.continuousOn.prodMk ((hd.clm_apply continuousOn_const).prodMk
      (hd.clm_apply continuousOn_const))).congr fun x hx =>
        classicalJet_eq ξ hx).aestronglyMeasurable isOpen_openStrip.measurableSet
  have hint := (integrable_withDensity_iff_integrable_smul'
    (measurable_puncturedDensity {0}).ennreal_ofReal (by simp)).1
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
        (Lp.memLp (η : Lp (TR.Jet d) 2 (puncturedMeasure {0}))))
  refine MemLp.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
    ((memLp_two_iff_integrable_sq_norm hm).2 (hint.mono' (hm.norm.pow 2) ?_))
  filter_upwards [Punctured.absolutelyContinuous_puncturedMeasure.ae_le hjet, ae_mem_openStrip]
    with x hx hx'
  have hu : 1 ≤ Punctured.unscale {0} x := Real.one_le_sqrt.2 (one_le_puncturedDensity _ x)
  have hσ : Punctured.unscale {0} x * Punctured.scale {0} x = 1 :=
    mul_inv_cancel₀ (zero_lt_one.trans_le hu).ne'
  have hle : ‖TR.classicalJet ξ x‖ ≤ ‖Punctured.unscale {0} x •
      (η : Lp (TR.Jet d) 2 (puncturedMeasure {0})) x‖ := by
    rw [hx, hη, classicalJet_eq ξ hx']
    simp only [Prod.smul_mk, smul_smul, hσ, one_smul]
    refine max_le_max ?_ le_rfl
    rw [norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) (hu.trans (Real.le_norm_self _))
  rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal
    (zero_le_one.trans (one_le_puncturedDensity _ x)), smul_eq_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Punctured.unscale,
    Real.sq_sqrt (zero_le_one.trans (one_le_puncturedDensity _ x))]
  rfl

end Published2.Links.StripSobolev
