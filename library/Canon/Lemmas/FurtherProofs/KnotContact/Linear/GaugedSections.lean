/-
Admitted sections of a gauged problem and the weighted Sobolev spaces of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndInclusion
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Nested

/-!
# Admitted sections and weighted spaces

For small weights that decay at infinity the admitted solutions of a gauged problem are those in the
weighted Sobolev space of the half plane.  Two weights for which the operator has one index have the
same solutions, and so do two whose indices differ by one, if the radial section is added to the
smaller space.

## Main results

* `KnotContact.DiscProblem.IsGaugedBy.exists_mem_sections`
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open ScaledHalfPlane (area scale jet)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace KnotContact

open Gluing (endWeight)

variable {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec}
  {X : Finset ℂ}

namespace DiscProblem.IsGaugedBy

variable (h : P.IsGaugedBy Φ T) (hX : P.IsMarkedBy X)
include h hX

theorem isBoundedField (w : ℂ → ℝ) :
    GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X P.potential) := by
  obtain ⟨C, hC⟩ := h.exists_norm_potential_le hX
  exact ScaledHalfPlane.isBoundedField_symbol hX.1
    (hX.sdiff_eq ▸ h.contDiffOn_potential.continuousOn) hC

/-- The operator of the weighted spaces is the official one. -/
theorem operator_ae_eq {w : ℂ → ℝ} {F : ℝ → Submodule ℝ Vec} {v : ℂ → Vec}
    {ξ : ScaledHalfPlane.sections X w F} (hξ : (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v) :
    (ScaledHalfPlane.operator X w F P.potential ξ : ℂ → _) =ᵐ[area X w]
      fun z => scale X z • P.operator v z := by
  filter_upwards [ScaledHalfPlane.coeFn_operator (h.isBoundedField hX w) ξ, hξ,
    ScaledHalfPlane.ae_mem_area X w] with z h₁ h₂ hz
  rw [h₁, h₂, ScaledHalfPlane.symbol_apply, operator, dbarOperator, if_pos (hX.sdiff_eq ▸ hz)]
  simp only [jet, smul_add, smul_comm Complex.I]
  abel

/-- An admitted section whose image lies in a weighted space is a section there. -/
theorem exists_section_of_memLp {n : Option (Fin P.arity) → ℤ} (hT : ∀ e, IsSlowEnd (T e) (n e)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ v ∈ P.sections,
      MemLp (fun z => scale X z • P.operator v z) 4 (area X (endWeight X δ 0)) →
        ∃ ξ : ScaledHalfPlane.sections X (endWeight X δ 0) (fun s => (P.frame s).range),
          (ξ.1 : ℂ → _) =ᵐ[area X (endWeight X δ 0)] jet X v := by
  obtain ⟨δ₀, hδ₀, hind⟩ := h.exists_index hX hT
  refine ⟨δ₀, hδ₀, fun δ hδ v hv hm => ?_⟩
  obtain ⟨d, ⟨hd, hdδ⟩, hd0 : 0 < d⟩ := ((hX.eventually_exists_section hv).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ.1))).and
      self_mem_nhdsWithin |>.exists
  have hδ0 := hδ.1
  obtain ⟨ξ, hξ⟩ := hd ((d - δ) / 2) (by linarith)
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX.1 δ 0
  obtain ⟨C', hw'⟩ := Gluing.isWeight_endWeight hX.1 d ((d - δ) / 2)
  obtain ⟨hA, hAi⟩ := hind δ hδ 0 (by
    rw [mul_zero, zero_sub, abs_neg, abs_of_pos hδ0]; exact hδ.2) (by linarith)
  obtain ⟨hA', hAi'⟩ := hind d ⟨hd0, hdδ.trans hδ.2⟩ ((d - δ) / 2) (by
    rw [show 2 * ((d - δ) / 2) - d = -δ by ring, abs_neg, abs_of_pos hδ0]; exact hδ.2)
      (by linarith)
  rw [if_pos (by linarith)] at hAi hAi'
  obtain ⟨i, j, hi, hj, hi', hj', hij⟩ := exists_inclusion_endWeight hX.1 hdδ.le
    (show 2 * ((d - δ) / 2) - d ≤ 2 * 0 - δ by linarith) fun s => (P.frame s).range
  obtain ⟨x, rfl, -⟩ := ScaledHalfPlane.exists_eq_of_nested hA hA' (hAi.trans hAi'.symm) hi hj
    (hij _ (h.isBoundedField hX)) (x' := ξ) (y := hm.toLp)
    (Lp.ext ((ScaledHalfPlane.ae_area_iff hX.1 hw').2 (by
      filter_upwards [(ScaledHalfPlane.ae_area_iff hX.1 hw').1 (h.operator_ae_eq hX hξ),
        hj' hm.toLp, (ScaledHalfPlane.ae_area_iff hX.1 hw).1 hm.coeFn_toLp] with z e₁ e₂ e₃
      rw [e₁, e₂, e₃])))
  refine ⟨x, (ScaledHalfPlane.ae_area_iff hX.1 hw).2 ?_⟩
  filter_upwards [hi' x, (ScaledHalfPlane.ae_area_iff hX.1 hw').1 hξ] with z e₁ e₂
  rw [← e₁, e₂]

omit h in
/-- A section that decays at all ends is not a multiple of one that tends to a vector that is not
zero. -/
theorem eq_zero_of_radial {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * δ') {F : ℝ → Submodule ℝ Vec}
    {x : ScaledHalfPlane.sections X (endWeight X δ δ') F} {η : ℂ → Vec} {r : Vec} (hr : r ≠ 0)
    (hη : ContinuousOn η (upperHalf \ X)) (hηr : IsExpDecaying 1 fun w => η (Complex.exp w) - r)
    {t : ℝ} (hx : (fun z => (x.1 z).1) =ᵐ[volume.restrict upperHalf] fun z => t • η z) :
    t = 0 := by
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX.1 δ δ'
  obtain ⟨C₀, -, hC₀⟩ := ScaledHalfPlane.exists_representative 3 X.card C
  obtain ⟨v, hv, -, hvx, hvC, -, -⟩ := hC₀ X _ hX.1 le_rfl hw F x
  have hvη : EqOn v (fun z => t • η z) (upperHalf \ X) :=
    ScaledHalfPlane.eqOn_of_ae_eq hX.1 hw hv (hη.const_smul t) (by
      filter_upwards [hvx, (ScaledHalfPlane.ae_area_iff hX.1 hw).2 hx] with z e₁ e₂
      rw [← e₁, e₂])
  obtain ⟨κ, hκ, c, hc, R, hR⟩ := hX.exists_exp_le_endWeight hδ hδ' none
  obtain ⟨R', hR'⟩ := exists_mapsTo_endPoint P.puncture none
  have hreal (s : ℝ) : (s : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have h1 : Tendsto (fun s : ℝ => t • η (Complex.exp s)) atTop (𝓝 (t • r)) :=
    (Metric.tendsto_atTop.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hηr.exists_norm_lt hε
      exact ⟨N, fun s hs => by
        rw [dist_eq_norm]
        exact hN s (hreal s) (by simpa using hs)⟩).const_smul t
  have h2 : Tendsto (fun s : ℝ => t • η (Complex.exp s)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => C₀ * ‖x‖ / c * Real.exp (-κ * s)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max R (R' + 1))] with s hs
      have h3 := hR s (hreal s) (by
        rw [endSign, Option.elim_none, one_mul, Complex.ofReal_re]
        exact le_of_max_le_left hs)
      have h4 : endPoint P.puncture none s ∈ upperHalf \ X := hX.sdiff_eq ▸ hR' ⟨hreal s, by
        show R' < _
        rw [endSign, Option.elim_none, one_mul, Complex.ofReal_re]
        linarith [le_of_max_le_right hs]⟩
      have h5 := hvC _ h4
      rw [hvη h4, endPoint_none] at h5
      rw [endSign, Option.elim_none, one_mul, Complex.ofReal_re, endPoint_none] at h3
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h5
    · rw [← mul_zero (C₀ * ‖x‖ / c)]
      exact (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul _
  exact (smul_eq_zero.1 (tendsto_nhds_unique h1 h2)).resolve_right hr

/-- A section that may grow at infinity, with an admitted right-hand side, is the sum of a section
that decays and of a multiple of the radial one, so it is admitted. -/
theorem exists_mem_sections_of_operator {n : Option (Fin P.arity) → ℤ}
    (hT : ∀ e, IsSlowEnd (T e) (n e)) (hr : P.HasRadial) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ f ∈ discTargets P.puncture,
      ∀ ξ : ScaledHalfPlane.sections X (endWeight X δ 0) (fun s => (P.frame s).range),
        ((ScaledHalfPlane.operator X (endWeight X δ 0) (fun s => (P.frame s).range) P.potential ξ :
          ℂ → _) =ᵐ[area X (endWeight X δ 0)] fun z => scale X z • f z) →
            ∃ v ∈ P.sections, P.operator v = f ∧
              (ξ.1 : ℂ → _) =ᵐ[area X (endWeight X δ 0)] jet X v := by
  obtain ⟨hr0, η, hη, hLη, hηr⟩ := hr
  obtain ⟨δ₀, hδ₀, hind⟩ := h.exists_index hX hT
  refine ⟨δ₀, hδ₀, ?_⟩
  set F : ℝ → Submodule ℝ Vec := fun s => (P.frame s).range
  intro δ hδ f hf ξ hξ
  have hδ0 := hδ.1
  obtain ⟨δ₁, hδ₁, hfm⟩ := exists_memLp_scale_smul hX hf
  obtain ⟨δ₂, hδ₂, hηm⟩ := exists_memLp_scale_smul hX hLη
  obtain ⟨d, ⟨⟨hd, hdη⟩, hd1⟩, hd0 : 0 < d⟩ := (((eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hδ0)).and (hX.eventually_exists_section hη)).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min hδ₁ hδ₂)))).and
        self_mem_nhdsWithin |>.exists
  rw [lt_min_iff] at hd1
  -- the spaces of sections that decay, or may grow, at infinity
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX.1 δ 0
  obtain ⟨C₁, hw₁⟩ := Gluing.isWeight_endWeight hX.1 d d
  obtain ⟨C₂, hw₂⟩ := Gluing.isWeight_endWeight hX.1 d ((d - δ) / 2)
  obtain ⟨hA₁, hi₁⟩ := hind d ⟨hd0, hd.trans hδ.2⟩ d (by
    rw [show 2 * d - d = d by ring, abs_of_pos hd0]; exact hd.trans hδ.2) (by linarith)
  obtain ⟨hA₂, hi₂⟩ := hind d ⟨hd0, hd.trans hδ.2⟩ ((d - δ) / 2) (by
    rw [show 2 * ((d - δ) / 2) - d = -δ by ring, abs_neg, abs_of_pos hδ0]; exact hδ.2)
      (by linarith)
  rw [if_neg (by linarith)] at hi₁
  rw [if_pos (by linarith)] at hi₂
  have hfm' := hfm d ⟨hd0, hd1.1⟩ d (by rw [abs_of_pos hd0]; exact hd1.1)
  have hηm' := hηm d ⟨hd0, hd1.2⟩ d (by rw [abs_of_pos hd0]; exact hd1.2)
  obtain ⟨η₂, hη₂⟩ := hdη ((d - δ) / 2) (by linarith)
  obtain ⟨i, j, -, -, hi, hj, hij⟩ := exists_inclusion_endWeight hX.1 hd.le
    (show 2 * ((d - δ) / 2) - d ≤ 2 * 0 - δ by linarith) F
  obtain ⟨i', j', hi1, hj1, hi', hj', hij'⟩ := exists_inclusion_endWeight hX.1 le_rfl
    (show 2 * ((d - δ) / 2) - d ≤ 2 * d - d by linarith) F
  have hae := @ScaledHalfPlane.ae_area_iff X
  -- the operator with the radial section as an added unknown
  have hη' := (hae hX.1 hw₂).1 hη₂
  have hηj : ScaledHalfPlane.operator X (endWeight X d ((d - δ) / 2)) F P.potential η₂ =
      j' hηm'.toLp := Lp.ext ((hae hX.1 hw₂).2 (by
    filter_upwards [(hae hX.1 hw₂).1 (h.operator_ae_eq hX hη₂), hj' hηm'.toLp,
      (hae hX.1 hw₁).1 hηm'.coeFn_toLp] with z e₁ e₂ e₃
    rw [e₁, e₂, e₃]))
  obtain ⟨hÂ, hiÂ⟩ := ScaledHalfPlane.isFredholm_coprod hA₁
    (ContinuousLinearMap.toSpanSingleton ℝ hηm'.toLp)
  have hI : Function.Injective (i'.coprod (ContinuousLinearMap.toSpanSingleton ℝ η₂)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 : i' x.1 = (-x.2) • η₂ := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hx
    have h2 := IsGaugedBy.eq_zero_of_radial hX hd0 (by linarith) (x := x.1) hr0
      (hX.sdiff_eq ▸ hη.2.1.continuousOn) hηr (t := -x.2) (by
        filter_upwards [hi' x.1, (hae hX.1 hw₂).1 (Lp.coeFn_smul (-x.2) η₂.1), hη'] with z e₁ e₂ e₃
        rw [← e₁, h1]
        exact congrArg Prod.fst (e₂.trans (congrArg ((-x.2) • ·) e₃)))
    rw [h2, zero_smul, ← map_zero i'] at h1
    exact Prod.ext (hi1 h1) (neg_eq_zero.1 h2)
  obtain ⟨⟨x, t⟩, hx, hxt⟩ := ScaledHalfPlane.exists_eq_of_nested hÂ hA₂ (by
    rw [hiÂ, hi₁, hi₂, Module.finrank_self]
    push_cast
    ring) hI hj1 (fun x => by
      simp only [ContinuousLinearMap.coprod_apply, map_add, hij' _ (h.isBoundedField hX),
        ContinuousLinearMap.toSpanSingleton_apply, map_smul, hηj]) (x' := i ξ) (y := hfm'.toLp) (by
    rw [hij _ (h.isBoundedField hX)]
    refine Lp.ext ((hae hX.1 hw₂).2 ?_)
    filter_upwards [hj (ScaledHalfPlane.operator X (endWeight X δ 0) F P.potential ξ),
      (hae hX.1 hw).1 hξ, hj' hfm'.toLp, (hae hX.1 hw₁).1 hfm'.coeFn_toLp] with z e₁ e₂ e₃ e₄
    rw [e₁, e₂, e₃, e₄])
  have hg : f - t • P.operator η ∈ discTargets P.puncture :=
    (discTargetSpace P.puncture).sub_mem hf ((discTargetSpace P.puncture).smul_mem t hLη)
  obtain ⟨v, hv, hvg, hvx⟩ := h.exists_mem_sections_of_decay hX hd0 (by linarith) hg (ξ := x) (by
    have h1 : ScaledHalfPlane.operator X (endWeight X d d) F P.potential x =
      hfm'.toLp - t • hηm'.toLp := eq_sub_of_add_eq hxt
    rw [h1]
    filter_upwards [Lp.coeFn_sub hfm'.toLp (t • hηm'.toLp), Lp.coeFn_smul t hηm'.toLp,
      hfm'.coeFn_toLp, hηm'.coeFn_toLp] with z e₁ e₂ e₃ e₄
    rw [e₁, Pi.sub_apply, e₂, Pi.smul_apply, e₃, e₄, Pi.sub_apply, Pi.smul_apply, smul_sub,
      smul_comm t])
  have hηt : ContDiffOn ℝ ∞ (t • η) (puncturedHalf P.puncture) := contDiffOn_const.smul hη.2.1
  refine ⟨v + t • η, (discSectionSpace P.puncture P.frame P.radial).add_mem hv
    ((discSectionSpace P.puncture P.frame P.radial).smul_mem t hη), ?_, ?_⟩
  · rw [operator, dbarOperator_add hv.2.1 hηt, dbarOperator_smul hη.2.1]
    exact eq_sub_iff_add_eq.1 hvg
  · refine ScaledHalfPlane.ae_eq_jet hX.1 hw ((hae hX.1 hw).2 ?_) fun z hz =>
      (hv.2.1.add hηt).contDiffAt (puncturedHalf_mem_nhds hz)
    filter_upwards [hi ξ, hi' x, hη', (hae hX.1 hw₂).1 (Lp.coeFn_add (i' x).1 (t • η₂.1)),
      (hae hX.1 hw₂).1 (Lp.coeFn_smul t η₂.1), (hae hX.1 hw₁).1 hvx] with z e₁ e₂ e₃ e₄ e₅ e₆
    rw [← e₁, ← hx]
    refine congrArg Prod.fst (e₄.trans (congrArg₂ (· + ·) (e₂.trans e₆) (e₅.trans
      (congrArg (t • ·) e₃))))

omit hX in
/-- **The bridge.**  For small weights the sections of the weighted space with admitted right-hand
sides are the admitted ones. -/
theorem exists_mem_sections (hr : P.HasRadial) (hX : P.IsMarkedBy X)
    {n : Option (Fin P.arity) → ℤ} (hT : ∀ e, IsSlowEnd (T e) (n e)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, let w := endWeight X δ 0; let F s := (P.frame s).range
      (∀ v ∈ P.sections, MemLp (fun z => scale X z • P.operator v z) 4 (area X w) →
        ∃ ξ : ScaledHalfPlane.sections X w F, (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v) ∧
      ∀ f ∈ discTargets P.puncture, ∀ ξ : ScaledHalfPlane.sections X w F,
        ((ScaledHalfPlane.operator X w F P.potential ξ : ℂ → _) =ᵐ[area X w]
          fun z => scale X z • f z) →
          ∃ v ∈ P.sections, P.operator v = f ∧ (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.exists_section_of_memLp hX hT
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.exists_mem_sections_of_operator hX hT hr
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ => ⟨h₁ δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩,
    h₂ δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩⟩⟩

end DiscProblem.IsGaugedBy

end KnotContact

end
