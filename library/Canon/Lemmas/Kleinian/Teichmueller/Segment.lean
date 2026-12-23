/-
Almost shortest paths in the space of deformations.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Space

/-!
# Paths of almost the distance

If `h` carries one deformation to another and has coefficient `ν` of length at most `tanh d`, the
solutions of the coefficients `tanh (t d) / tanh d • ν` give a path of deformations which is
`d`-Lipschitz: this is the hyperbolic geodesic in the unit disc at each point.

## Main results

* `Kleinian.Teichmueller.exists_comp_solution`: deforming by an invariant coefficient.
* `Kleinian.Teichmueller.Space.exists_path`: the paths.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

variable {A : Frame} {F G : ℂ ≃ₜ ℂ} {k : ℝ} {μ : ℂ → ℂ} {p r : ℂ → ℂ}

/-- The coefficient is invariant under the deformed group. -/
def IsInvariant (x : Deformation A) (μ : ℂ → ℂ) : Prop :=
  ∀ a ∈ A.group, ∀ g : SL(2, ℂ),
    Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) →
      μ =ᵐ[volume] beltramiPullback g μ

/-- A multiple of an invariant coefficient is invariant. -/
theorem IsInvariant.const_mul {x : Deformation A} (h : IsInvariant x μ) (c : ℂ) :
    IsInvariant x fun z => c * μ z := fun a ha g hg => by
  filter_upwards [h a ha g hg] with z hz
  rw [beltramiPullback, mul_assoc, hz, beltramiPullback]

/-- The coefficient of the map between two deformations is invariant. -/
theorem isInvariant_between {d : ℝ} (x y : Deformation A) (hd : 0 ≤ d)
    (hμ : AEStronglyMeasurable μ volume) (hb : ∀ᵐ z, ‖μ z‖ ≤ Real.tanh d)
    (hp : HasWeakWirtinger (x.map.symm.trans y.map) p fun z => μ z * p z) :
    IsInvariant x μ := fun a ha g hg => by
  obtain ⟨c, hc⟩ := x.conjugates_between y a ha _ hg
  refine hc.coefficient_invariant (tanh_nonneg hd) (Real.tanh_lt_one d) hμ hb ?_ ?_ hp
  · simp [show x.map.symm 0 = 0 from x.map.symm_apply_eq.2 x.map_zero.symm, y.map_zero]
  · simp [show x.map.symm 1 = 1 from x.map.symm_apply_eq.2 x.map_one.symm, y.map_one]

/-- **Deforming further by an invariant coefficient.** -/
theorem exists_comp_solution (x : Deformation A) (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμ : AEStronglyMeasurable μ volume) (hb : ∀ᵐ z, ‖μ z‖ ≤ k) (hinv : IsInvariant x μ) :
    ∃ (y : Deformation A) (p : ℂ → ℂ),
      HasWeakWirtinger (x.map.symm.trans y.map) p fun z => μ z * p z := by
  obtain ⟨H, p, h0, h1, hp⟩ := exists_solution h₀ h₁ hμ hb
  have hd : IsNormalisedQC (Real.tanh (Real.artanh k)) H := by
    rw [Real.tanh_artanh ⟨by linarith, h₁⟩]
    exact ⟨h0, h1, μ, p, hμ, hb, hp⟩
  refine ⟨x.comp H (Real.artanh_nonneg h₀) hd fun a ha b hab => ?_, p, ?_⟩
  · induction b using QuotientGroup.induction_on with | _ g => ?_
    exact exists_conjugates_of_invariant h₀ h₁ hμ hb h0 h1 hp (hinv a ha g hab)
  · convert hp using 1
    funext z
    simp [Deformation.comp]

/-- The coefficients along a geodesic of the disc are at hyperbolic distance the parameter. -/
theorem norm_sub_le_of_geodesic {d s t : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hst : s ≤ t) {z : ℂ}
    (hz : ‖z‖ ≤ Real.tanh d) :
    ‖(Real.tanh (t * d) / Real.tanh d : ℝ) * z - (Real.tanh (s * d) / Real.tanh d : ℝ) * z‖ ≤
      Real.tanh ((t - s) * d) *
        ‖1 - conj ((Real.tanh (s * d) / Real.tanh d : ℝ) * z) *
          ((Real.tanh (t * d) / Real.tanh d : ℝ) * z)‖ := by
  have hk : 0 < Real.tanh d := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hd) (Real.cosh_pos d)
  set S := Real.tanh (s * d)
  set T := Real.tanh (t * d) with hT'
  set D := Real.tanh ((t - s) * d)
  have hS : 0 ≤ S := tanh_nonneg (mul_nonneg hs hd.le)
  have hST : S ≤ T := tanh_mono (mul_le_mul_of_nonneg_right hst hd.le)
  have hD : 0 ≤ D := tanh_nonneg (mul_nonneg (sub_nonneg.2 hst) hd.le)
  have hS1 : S < 1 := Real.tanh_lt_one _
  have hT1 : T < 1 := Real.tanh_lt_one _
  have hTeq : T * (1 + S * D) = S + D := by
    rw [hT', show t * d = s * d + (t - s) * d by ring, tanh_add,
      div_mul_cancel₀ _ (by nlinarith [mul_nonneg hS hD] : (1 : ℝ) + S * D ≠ 0)]
  have hr : 0 ≤ ‖z‖ / Real.tanh d ∧ ‖z‖ / Real.tanh d ≤ 1 :=
    ⟨by positivity, (div_le_one hk).2 hz⟩
  set u := ‖z‖ / Real.tanh d
  have e1 : (1 : ℂ) - conj ((S / Real.tanh d : ℝ) * z) * ((T / Real.tanh d : ℝ) * z) =
      ((1 - S * T * u ^ 2 : ℝ) : ℂ) := by
    have := Complex.conj_mul' z
    simp only [u]
    rw [map_mul, Complex.conj_ofReal]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div]
    linear_combination (-(S / (Real.tanh d : ℂ) * (T / (Real.tanh d : ℂ)))) * this
  rw [e1, ← sub_mul, norm_mul, ← Complex.ofReal_sub, norm_real, Real.norm_of_nonneg
    (by rw [← sub_div]; exact div_nonneg (sub_nonneg.2 hST) hk.le), norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 ?_), ← sub_div, div_mul_eq_mul_div, mul_div_assoc]
  · have h2 : S * T * u ^ 2 ≤ S * T := mul_le_of_le_one_right (mul_nonneg hS (hS.trans hST))
      (pow_le_one₀ hr.1 hr.2)
    nlinarith [mul_le_mul_of_nonneg_left h2 hD,
      mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.2 hST)]
  · exact mul_le_one₀ (mul_le_one₀ hS1.le (hS.trans hST) hT1.le) (sq_nonneg _)
      (pow_le_one₀ hr.1 hr.2)

namespace Space

/-- **Almost shortest paths.** -/
theorem exists_path (v w : Space A) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → Space A, γ 0 = v ∧ γ 1 = w ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ (dist v w + ε) * |s - t| := by
  obtain ⟨x, rfl⟩ := mk_surjective v
  obtain ⟨y, rfl, hq⟩ := exists_mk_of_dist_lt (lt_add_of_pos_right (dist (mk x) w) hε)
  set d := dist (mk x) (mk y) + ε
  have hd : 0 < d := add_pos_of_nonneg_of_pos dist_nonneg hε
  have hk : 0 < Real.tanh d := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hd) (Real.cosh_pos d)
  obtain ⟨μ, p, hμ, hb, hp⟩ := hq.exists_coefficient
  set c : Icc (0 : ℝ) 1 → ℝ := fun t => Real.tanh (t * d) / Real.tanh d with hc
  set ν : Icc (0 : ℝ) 1 → ℂ → ℂ := fun t z => (c t : ℂ) * μ z
  have hνm : ∀ t, AEStronglyMeasurable (ν t) volume := fun t => hμ.const_mul _
  have hνb : ∀ t, ∀ᵐ z, ‖ν t z‖ ≤ Real.tanh d := fun t => hb.mono fun z hz => by
    have h0 : 0 ≤ c t := div_nonneg (tanh_nonneg (mul_nonneg t.2.1 hd.le)) hk.le
    have h1 : c t ≤ 1 := (div_le_one hk).2 (tanh_mono (mul_le_of_le_one_left hd.le t.2.2))
    rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz
  choose z r hr using fun t => exists_comp_solution x hk.le (Real.tanh_lt_one d) (hνm t) (hνb t)
    ((isInvariant_between x y hd.le hμ hb hp).const_mul _)
  set H := fun t => x.map.symm.trans (z t).map with hH
  have h0 : ∀ t, H t 0 = 0 ∧ H t 1 = 1 := fun t => by
    simp [hH, show x.map.symm 0 = 0 from x.map.symm_apply_eq.2 x.map_zero.symm,
      show x.map.symm 1 = 1 from x.map.symm_apply_eq.2 x.map_one.symm, (z t).map_zero,
      (z t).map_one]
  have hdist : ∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ≤ t →
      dist (mk (z s)) (mk (z t)) ≤ ((t : ℝ) - s) * d := fun s t hst => by
    refine dist_mk_le (mul_nonneg (sub_nonneg.2 hst) hd.le) ?_
    have := isNormalisedQC_symm_trans hk.le (Real.tanh_lt_one d)
      (tanh_nonneg (mul_nonneg (sub_nonneg.2 hst) hd.le)) (Real.tanh_lt_one _) (hνm s) (hνb s)
      (hνm t) (hνb t) (hb.mono fun w hw => norm_sub_le_of_geodesic hd s.2.1 hst hw)
      (h0 s).1 (h0 s).2 (hr s) (h0 t).1 (h0 t).2 (hr t)
    convert this using 1
    exact Homeomorph.ext fun u => by simp [hH]
  refine ⟨fun t => mk (z (projIcc 0 1 zero_le_one t)), ?_, ?_, fun s hs t ht => ?_⟩
  · simp only [projIcc_left]
    refine mk_eq_mk.2 fun u _ => ?_
    suffices (z ⟨0, left_mem_Icc.2 zero_le_one⟩).map = x.map by rw [this]
    have hcl : IsNormalisedQC 0 (H ⟨0, left_mem_Icc.2 zero_le_one⟩) :=
      ⟨(h0 _).1, (h0 _).2, _, _, hνm _, ae_of_all _ fun w => by simp [ν, hc], hr _⟩
    ext u
    simpa [hH] using DFunLike.congr_fun hcl.eq_refl (x.map u)
  · simp only [projIcc_right]
    suffices (z ⟨1, right_mem_Icc.2 zero_le_one⟩).map = y.map by
      refine mk_eq_mk.2 fun u _ => ?_
      rw [this]
    have := eq_of_coefficient hk.le (Real.tanh_lt_one d) hμ hb (h0 _).1 (h0 _).2
      (F := H ⟨1, right_mem_Icc.2 zero_le_one⟩)
      (hr _) (ae_of_all _ fun w => by simp only [ν, hc, one_mul, div_self hk.ne',
        Complex.ofReal_one]) hq.map_zero hq.map_one hp (ae_of_all _ fun _ => rfl)
    ext u
    simpa [hH] using DFunLike.congr_fun this (x.map u)
  · simp only [projIcc_of_mem _ hs, projIcc_of_mem _ ht]
    rcases le_total s t with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), mul_comm]
      exact hdist ⟨s, hs⟩ ⟨t, ht⟩ h
    · rw [abs_of_nonneg (sub_nonneg.2 h), mul_comm, dist_comm]
      exact hdist ⟨t, ht⟩ ⟨s, hs⟩ h

end Space

end Kleinian.Teichmueller
