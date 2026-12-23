/-
Sections on the half plane with marked points that solve a Cauchy-Riemann system with smooth
coefficients are smooth up to the boundary.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Representative
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.WeakSection

/-!
# Regularity on the half plane with marked points

A section whose value is continuous and that solves `∂v/∂x + i ∂v/∂y + B v = f` with smooth `B` and
`f` is smooth inside the half plane, as a weak solution.  If it is real on the boundary it is smooth
up to the boundary off the marked points, and solves the equation there as well.

## Main results

* `ScaledHalfPlane.contDiffAt_of_equation`: smoothness inside.
* `ScaledHalfPlane.contDiffWithinAt_of_real`: smoothness at the boundary.
* `ScaledHalfPlane.contDiffOn_of_operator_eq`: regularity of the representative.
* `ScaledHalfPlane.exists_smooth_representative`: regularity of sections.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ}

/-- A ball about an inner point of the half plane lies inside. -/
theorem closedBall_subset_pos {z : ℂ} (hz : 0 < z.im) :
    Metric.closedBall z (z.im / 2) ⊆ {y | 0 < y.im} := fun y hy => by
  have h1 := (Complex.abs_im_le_norm (y - z)).trans (mem_closedBall_iff_norm.1 hy)
  rw [Complex.sub_im, abs_le] at h1
  show 0 < y.im
  linarith [h1.1]

/-- Inside the half plane the representative of a solution is smooth and solves the equation. -/
theorem contDiffAt_of_equation (hX : IsMarking X) (hw : IsWeight X C w)
    {F : ℝ → Submodule ℝ (Fin d → ℂ)}
    {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hB : ContDiffOn ℝ ∞ B (upperHalf \ X))
    (hBb : GLUA.IsBoundedField (area X w) (symbol X B)) {f : ℂ → Fin d → ℂ}
    (hf : ContDiffOn ℝ ∞ f (upperHalf \ X)) {ξ : sections X w F}
    (h : (operator X w F B ξ : ℂ → _) =ᵐ[area X w] fun z => scale X z • f z)
    {v : ℂ → Fin d → ℂ} (hv : ContinuousOn v (upperHalf \ X))
    (hξ : (fun z => (ξ.1 z).1) =ᵐ[area X w] v) {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ v z ∧
      fderiv ℝ v z 1 + Complex.I • fderiv ℝ v z Complex.I + B z (v z) = f z := by
  set K := Metric.closedBall z (z.im / 2) with hK
  set U := halfCoord ⁻¹' Metric.ball z (z.im / 2) with hU
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKi : K ⊆ {y | 0 < y.im} := closedBall_subset_pos hz
  have hKX := subset_diff_of_pos hX hKi
  have hUo : IsOpen U := Metric.isOpen_ball.preimage halfCoord.continuous
  have hUK : U ⊆ halfCoord ⁻¹' K := preimage_mono Metric.ball_subset_closedBall
  obtain ⟨h₁, h₂⟩ := hasWeakPartial_section hX hw ξ hKc hKi
  have hres : ∀ {P : ℂ → Prop}, (∀ᵐ y ∂area X w, P y) → ∀ᵐ p ∂volume.restrict U, P (halfCoord p) :=
    fun h => ae_restrict_of_ae_restrict_of_subset hUK
      (ae_halfCoord hX hw hKc.measurableSet hKi h)
  have hs := continuousOn_inv_scale hX hKX
  have hmem : ∀ L : (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ∀ K' ⊆ U, IsCompact K' →
      MemLp (fun p => (scale X (halfCoord p))⁻¹ • L (ξ.1 (halfCoord p)).2) 4
        (volume.restrict K') := fun L K' hK' _ =>
    (memLp_field hX hw hKc hKX (P := fun z => (scale X z)⁻¹ • L.comp (ContinuousLinearMap.snd ℝ
      (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))) (hs.smul continuousOn_const) ξ.1).mono_measure
        (Measure.restrict_mono (hK'.trans hUK) le_rfl)
  have hBU : ContDiffOn ℝ ∞ (fun p => B (halfCoord p)) U :=
    hB.comp halfCoord.contDiff.contDiffOn fun p hp => hKX (hUK hp)
  have hfU : ContDiffOn ℝ ∞ (fun p => f (halfCoord p)) U :=
    hf.comp halfCoord.contDiff.contDiffOn fun p hp => hKX (hUK hp)
  obtain ⟨hsm, heq⟩ := contDiffOn_of_weak_quasilinear (p := 4) (by norm_num) (by simp) hUo
    (hUo.prod (isOpen_univ (X := Fin d → ℂ)))
    (A := fun _ => -Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))
    (B := fun x => -Complex.I • (f (halfCoord x.1) - B (halfCoord x.1) x.2))
    contDiffOn_const ((((hfU.comp contDiffOn_fst fun x hx => hx.1).sub
      ((hBU.comp contDiffOn_fst fun x hx => hx.1).clm_apply contDiffOn_snd))).const_smul _)
    (fun x _ y => by simp [smul_smul]) (u := v ∘ halfCoord)
    (hv.comp halfCoord.continuous.continuousOn fun p hp => hKX (hUK hp))
    (fun p hp => ⟨hp, mem_univ _⟩) (hmem (ContinuousLinearMap.snd ℝ _ _))
    (hmem (ContinuousLinearMap.fst ℝ _ _)) ((h₁.mono hUK).congr (hres hξ) .rfl)
    ((h₂.mono hUK).congr (hres hξ) .rfl) (by
      filter_upwards [hres h, hres (coeFn_operator hBb ξ), hres hξ,
        ae_restrict_mem hUo.measurableSet] with p e₁ e₂ e₃ hp
      have hr := (scale_pos hX.1 (hKX (hUK hp)).2).ne'
      have e : scale X (halfCoord p) • f (halfCoord p) =
          scale X (halfCoord p) • B (halfCoord p) (ξ.1 (halfCoord p)).1 +
            ((ξ.1 (halfCoord p)).2.1 + Complex.I • (ξ.1 (halfCoord p)).2.2) := e₁.symm.trans e₂
      rw [← inv_smul_smul₀ hr (f (halfCoord p)), e, smul_add, inv_smul_smul₀ hr,
        show (v ∘ halfCoord) p = (ξ.1 (halfCoord p)).1 from e₃.symm, add_sub_cancel_left]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.real_smul, smul_eq_mul]
      linear_combination ((scale X (halfCoord p))⁻¹ : ℝ) * (ξ.1 (halfCoord p)).2.2 i * Complex.I_sq)
  set q := halfCoord.symm z with hq
  have hqz : halfCoord q = z := halfCoord.apply_symm_apply z
  have hqU : q ∈ U := by
    rw [hU, mem_preimage, hqz]
    exact Metric.mem_ball_self (half_pos hz)
  have hu : ContDiffAt ℝ ∞ (v ∘ halfCoord) q := hsm.contDiffAt (hUo.mem_nhds hqU)
  have hvz : ContDiffAt ℝ ∞ v z := by
    have h3 := hu.comp z halfCoord.symm.contDiff.contDiffAt
    rwa [show (v ∘ halfCoord) ∘ halfCoord.symm = v by ext; simp] at h3
  refine ⟨hvz, ?_⟩
  have h3 := heq q hqU
  have h4 := ((hqz ▸ hvz.differentiableAt (by simp) : DifferentiableAt ℝ v (halfCoord q))
    ).hasFDerivAt.comp q halfCoord.hasFDerivAt |>.fderiv
  rw [h4] at h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, halfCoord_fst,
    halfCoord_snd, hqz, Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h3
  funext i
  have h5 := congrFun h3 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h5 ⊢
  linear_combination Complex.I * h5 + (fderiv ℝ v z 1 i + B z (v z) i - f z i) * Complex.I_sq

/-- A continuous map that solves the equation inside the half plane and is real on the boundary is
smooth up to the boundary, off the marked points. -/
theorem contDiffWithinAt_of_real {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hB : ContDiffOn ℝ ∞ B (upperHalf \ X)) {f : ℂ → Fin d → ℂ}
    (hf : ContDiffOn ℝ ∞ f (upperHalf \ X)) {v : ℂ → Fin d → ℂ}
    (hv : ContinuousOn v (upperHalf \ X))
    (hreal : ∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ CR.realSubspace d)
    (hin : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ v z ∧
      fderiv ℝ v z 1 + Complex.I • fderiv ℝ v z Complex.I + B z (v z) = f z)
    {s : ℝ} (hs : (s : ℂ) ∉ X) : ContDiffWithinAt ℝ ∞ v upperHalf s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 X.finite_toSet.isClosed.isOpen_compl (s : ℂ) hs
  set a := ε / 3 with ha
  have ha0 : 0 < a := by positivity
  set e : ℝ × ℝ → ℂ := fun p => s + halfCoord p with he
  have hes : ContDiff ℝ ∞ e := contDiff_const.add halfCoord.contDiff
  have him : ∀ p, (e p).im = p.1 := fun p => by simp [he, halfCoord_im]
  have hmaps : MapsTo e (closedRect a a) (upperHalf \ X) := fun p hp => by
    refine ⟨show 0 ≤ (e p).im by rw [him]; exact hp.1.1, hball (mem_ball_iff_norm.2 ?_)⟩
    rw [he, add_sub_cancel_left]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [halfCoord_re, halfCoord_im]
    have h1 := abs_le.2 hp.2
    have h2 := abs_le.2 ⟨(neg_nonpos.2 ha0.le).trans hp.1.1, hp.1.2⟩
    linarith
  have hopen : ∀ p ∈ openRect a a, 0 < (e p).im := fun p hp => by rw [him]; exact hp.1.1
  have hR : MapsTo (fun x : (ℝ × ℝ) × (Fin d → ℂ) => e x.1) (closedRect a a ×ˢ univ)
      (upperHalf \ X) := fun x hx => hmaps hx.1
  obtain ⟨r, hr, hsm⟩ := exists_contDiffOn_closedRect (P := TorusChart.coordIm d)
    (A := fun _ => -Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))
    (B := fun x => -Complex.I • (f (e x.1) - B (e x.1) x.2)) (u := v ∘ e) isOpen_univ ha0 ha0
    contDiffOn_const (((hf.comp (hes.comp contDiff_fst).contDiffOn hR).sub
      ((hB.comp (hes.comp contDiff_fst).contDiffOn hR).clm_apply contDiffOn_snd)).const_smul _)
    (fun x _ y => by simp [smul_smul])
    (fun y h₁ h₂ => by
      funext i
      have h3 : ((-Complex.I • y) i).im = 0 := congrFun h₂ i
      exact Complex.ext (by simpa using h3) (congrFun h₁ i))
    (hv.comp hes.continuous.continuousOn hmaps) (mapsTo_univ _ _)
    (fun p hp => ((hin _ (hopen p hp)).1.comp p hes.contDiffAt).contDiffWithinAt)
    (fun p hp => by
      obtain ⟨h₁, h₂⟩ := hin _ (hopen p hp)
      have h₃ := ((h₁.differentiableAt (by simp)).hasFDerivAt.comp p
        (halfCoord.hasFDerivAt.const_add (s : ℂ))).fderiv
      have h₄ : fderiv ℝ (v ∘ e) p = (fderiv ℝ v (e p)).comp (halfCoord : (ℝ × ℝ) →L[ℝ] ℂ) := h₃
      simp only [dirDeriv, h₄, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        halfCoord_fst, halfCoord_snd, smul_apply, ContinuousLinearMap.id_apply, Function.comp_apply]
      funext i
      have h₅ := congrFun h₂ i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₅ ⊢
      linear_combination -Complex.I * h₅ + fderiv ℝ v (e p) Complex.I i * Complex.I_sq)
    (fun t ht => by
      have h₁ : e (0, t) = ((s + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [he, halfCoord_re, halfCoord_im]
      have h₂ := (hmaps (x := (0, t)) ⟨⟨le_rfl, ha0.le⟩, ht⟩).2
      rw [h₁] at h₂
      rw [Function.comp_apply, h₁]
      exact TorusChart.coordIm_eq_zero_iff.2 (hreal _ h₂))
  set e' : ℂ → ℝ × ℝ := fun z => halfCoord.symm (z - s) with he'
  have hes' : ContDiff ℝ ∞ e' := halfCoord.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0 : e' s = (0, 0) := by simp [he', Prod.zero_eq_mk]
  have hee : ∀ z, e (e' z) = z := fun z => by simp [he, he']
  have hnhds : e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∈ 𝓝 (s : ℂ) :=
    hes'.continuous.continuousAt.preimage_mem_nhds (by
      rw [h0]
      exact prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hr) hr)
        (Ioo_mem_nhds (neg_neg_of_pos hr) hr))
  have hfin : ContDiffWithinAt ℝ ∞ ((v ∘ e) ∘ e')
      (e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∩ upperHalf) s :=
    (hsm (e' s) (by rw [h0]; exact ⟨⟨le_rfl, hr.le⟩, by simp [hr.le]⟩)).comp
      (s : ℂ) hes'.contDiffAt.contDiffWithinAt fun y hy =>
        ⟨⟨by rw [← him, hee]; exact hy.2, hy.1.1.2.le⟩, hy.1.2.1.le, hy.1.2.2.le⟩
  exact (hfin.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hnhds)
    self_mem_nhdsWithin)).congr (fun y _ => by simp [hee]) (by simp [hee])

/-- The jet of a section whose representative is smooth inside the half plane is that of the
representative. -/
theorem ae_eq_jet (hX : IsMarking X) (hw : IsWeight X C w) {F : ℝ → Submodule ℝ (Fin d → ℂ)}
    {ξ : sections X w F} {v : ℂ → Fin d → ℂ} (hξ : (fun z => (ξ.1 z).1) =ᵐ[area X w] v)
    (hv : ∀ z : ℂ, 0 < z.im → ContDiffAt ℝ ∞ v z) : (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v := by
  have hloc : ∀ z : ℂ, 0 < z.im → ∀ᵐ y ∂volume.restrict (Metric.ball z (z.im / 2)),
      ξ.1 y = jet X v y := by
    intro z hz
    set K := Metric.closedBall z (z.im / 2) with hK
    have hKc : IsCompact K := isCompact_closedBall _ _
    have hKi : K ⊆ {y | 0 < y.im} := closedBall_subset_pos hz
    have hKX := subset_diff_of_pos hX hKi
    obtain ⟨h₁, h₂⟩ := hasWeakPartial_section hX hw ξ hKc hKi
    have hK' : IsCompact (halfCoord ⁻¹' K) := halfCoord.toHomeomorph.isCompact_preimage.2 hKc
    have hs := continuousOn_inv_scale hX hKX
    have hclass : ∀ a : ℝ × ℝ, HasWeakPartial (halfCoord ⁻¹' K) a (fun p => (ξ.1 (halfCoord p)).1)
        fun p => fderiv ℝ v (halfCoord p) (halfCoord a) := fun a => by
      have hi := interior_subset (s := halfCoord ⁻¹' K)
      refine (hasWeakPartial_fderiv (f := v ∘ halfCoord) fun p hp => (((hv _ (hKi (hi hp))).comp p
        halfCoord.contDiff.contDiffAt).of_le (by simp)).contDiffWithinAt).congr ?_ ?_
      · filter_upwards [ae_halfCoord hX hw hKc.measurableSet hKi hξ] with p hp
        exact hp.symm
      · filter_upwards [ae_restrict_mem hK'.measurableSet] with p hp
        rw [((hv _ (hKi hp)).differentiableAt (by simp)).hasFDerivAt.comp p halfCoord.hasFDerivAt
          |>.fderiv]
        rfl
    have hm : ∀ a : ℂ, MemLp (fun p => fderiv ℝ v (halfCoord p) a) 4
        (volume.restrict (halfCoord ⁻¹' K)) := fun a => by
      have hc : ContinuousOn (fun p => fderiv ℝ v (halfCoord p) a) (halfCoord ⁻¹' K) := fun p hp =>
        ((((hv _ (hKi hp)).fderiv_right (m := 0) (by simp)).continuousAt.comp
          halfCoord.continuous.continuousAt).clm_apply continuousAt_const).continuousWithinAt
      obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hc
      have : IsFiniteMeasure (volume.restrict (halfCoord ⁻¹' K)) :=
        ⟨by simpa using hK'.measure_lt_top⟩
      exact MemLp.of_bound (hc.aestronglyMeasurable hK'.measurableSet) M
        (by filter_upwards [ae_restrict_mem hK'.measurableSet] with p hp using hM p hp)
    have hmem : ∀ L : (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] Fin d → ℂ,
        MemLp (fun p => (scale X (halfCoord p))⁻¹ • L (ξ.1 (halfCoord p)).2) 4
          (volume.restrict (halfCoord ⁻¹' K)) := fun L =>
      memLp_field hX hw hKc hKX (P := fun z => (scale X z)⁻¹ • L.comp (ContinuousLinearMap.snd ℝ
        (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))) (hs.smul continuousOn_const) ξ.1
    have e₁ := h₁.ae_eq (hclass (1, 0)) (hmem (ContinuousLinearMap.snd ℝ _ _)) (hm _)
    have e₂ := h₂.ae_eq (hclass (0, 1)) (hmem (ContinuousLinearMap.fst ℝ _ _)) (hm _)
    have hbi : halfCoord ⁻¹' Metric.ball z (z.im / 2) ⊆ interior (halfCoord ⁻¹' K) :=
      interior_maximal (preimage_mono Metric.ball_subset_closedBall)
        (Metric.isOpen_ball.preimage halfCoord.continuous)
    have hmp := measurePreserving_halfCoord.restrict_preimage
      (Metric.isOpen_ball (x := z) (ε := z.im / 2)).measurableSet
    have hemb : MeasurableEmbedding halfCoord := halfCoord.toHomeomorph.measurableEmbedding
    rw [← hmp.map_eq, hemb.ae_map_iff]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hbi e₁,
      ae_restrict_of_ae_restrict_of_subset hbi e₂,
      ae_restrict_of_ae_restrict_of_subset (hbi.trans interior_subset)
        (ae_halfCoord hX hw hKc.measurableSet hKi hξ),
      ae_restrict_mem (Metric.isOpen_ball.preimage halfCoord.continuous).measurableSet]
      with p h₁ h₂ h₃ hp
    have hpK : halfCoord p ∈ K := Metric.ball_subset_closedBall hp
    have hr := (scale_pos hX.1 (hKX hpK).2).ne'
    have hn : upperHalf ∈ 𝓝 (halfCoord p) := by
      rw [← mem_interior_iff_mem_nhds, interior_upperHalf]
      exact hKi hpK
    rw [halfCoord_fst] at h₁
    rw [halfCoord_snd] at h₂
    rw [jet, fderivWithin_of_mem_nhds hn, ← h₁, ← h₂, smul_inv_smul₀ hr, smul_inv_smul₀ hr, ← h₃]
  refine (ae_area_iff hX hw).2 ?_
  have hnull : volume {z : ℂ | 0 < z.im ∧ ξ.1 z ≠ jet X v z} = 0 :=
    measure_null_of_locally_null _ fun z hz =>
      ⟨Metric.ball z (z.im / 2) ∩ {y | ξ.1 y ≠ jet X v y}, by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Metric.ball_mem_nhds z (half_pos hz.1))] with y hy hy'
        exact ⟨hy', hy.2⟩, by
        have h := ae_iff.1 (hloc z hz.1)
        rwa [Measure.restrict_apply' Metric.isOpen_ball.measurableSet, inter_comm] at h⟩
  filter_upwards [ae_restrict_mem isClosed_upperHalf.measurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.2 hnull),
    ae_restrict_of_ae (compl_mem_ae_iff.2 (convex_upperHalf.addHaar_frontier volume))]
    with z hz h₁ h₂
  by_contra h
  refine h₁ ⟨?_, h⟩
  have h₃ : z ∈ interior upperHalf := by
    by_contra h₄
    exact h₂ ⟨subset_closure hz, h₄⟩
  rwa [interior_upperHalf] at h₃

/-- A smooth map that solves the equation inside the half plane solves it up to the boundary. -/
theorem equation_of_pos (hX : IsMarking X) {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hB : ContinuousOn B (upperHalf \ X)) {f : ℂ → Fin d → ℂ} (hf : ContinuousOn f (upperHalf \ X))
    {v : ℂ → Fin d → ℂ} (hv : ContDiffOn ℝ ∞ v (upperHalf \ X))
    (h : ∀ z : ℂ, 0 < z.im →
      fderiv ℝ v z 1 + Complex.I • fderiv ℝ v z Complex.I + B z (v z) = f z) :
    ∀ z ∈ upperHalf \ X, fderivWithin ℝ v upperHalf z 1 +
      Complex.I • fderivWithin ℝ v upperHalf z Complex.I + B z (v z) = f z := by
  have hfd := continuousOn_fderivWithin hv
  have hl : ContinuousOn (fun z => fderivWithin ℝ v upperHalf z 1 +
      Complex.I • fderivWithin ℝ v upperHalf z Complex.I + B z (v z)) (upperHalf \ X) :=
    ((hfd.clm_apply continuousOn_const).add
      ((hfd.clm_apply continuousOn_const).const_smul Complex.I)).add
        (hB.clm_apply hv.continuousOn)
  have he : EqOn (fun z => fderivWithin ℝ v upperHalf z 1 +
      Complex.I • fderivWithin ℝ v upperHalf z Complex.I + B z (v z)) f {z | 0 < z.im} :=
    fun z hz => by
      have hn : upperHalf ∈ 𝓝 z := by
        rw [← mem_interior_iff_mem_nhds, interior_upperHalf]
        exact hz
      simp only [fderivWithin_of_mem_nhds hn]
      exact h z hz
  refine he.of_subset_closure hl hf (subset_diff_of_pos hX Subset.rfl) fun z hz => ?_
  rw [Complex.closure_setOfPred_lt_im]
  exact hz.1

/-- **Regularity of the representative.**  If the term of order zero and the right-hand side are
smooth up to the boundary, so is the continuous representative of a solution, and it solves the
equation at each point. -/
theorem contDiffOn_of_operator_eq (hX : IsMarking X) (hw : IsWeight X C w)
    {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hB : ContDiffOn ℝ ∞ B (upperHalf \ X))
    (hBb : GLUA.IsBoundedField (area X w) (symbol X B)) {f : ℂ → Fin d → ℂ}
    (hf : ContDiffOn ℝ ∞ f (upperHalf \ X)) {ξ : sections X w (realBoundary d)}
    (h : (operator X w (realBoundary d) B ξ : ℂ → _) =ᵐ[area X w] fun z => scale X z • f z)
    {v : ℂ → Fin d → ℂ} (hv : ContinuousOn v (upperHalf \ X))
    (hreal : ∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ CR.realSubspace d)
    (hξ : (fun z => (ξ.1 z).1) =ᵐ[area X w] v) :
    ContDiffOn ℝ ∞ v (upperHalf \ X) ∧ (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v ∧
      ∀ z ∈ upperHalf \ X, fderivWithin ℝ v upperHalf z 1 +
        Complex.I • fderivWithin ℝ v upperHalf z Complex.I + B z (v z) = f z := by
  have hin := fun (z : ℂ) (hz : 0 < z.im) => contDiffAt_of_equation hX hw hB hBb hf h hv hξ hz
  have hsm : ContDiffOn ℝ ∞ v (upperHalf \ X) := fun z hz => by
    rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h0 | h0
    · have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h0)
      have h1 := contDiffWithinAt_of_real hB hf hv hreal hin (s := z.re) (by rw [hz']; exact hz.2)
      rw [hz'] at h1
      exact h1.mono sdiff_subset
    · exact (hin z h0).1.contDiffWithinAt
  exact ⟨hsm, ae_eq_jet hX hw hξ fun z hz => (hin z hz).1,
    equation_of_pos hX hB.continuousOn hf.continuousOn hsm fun z hz => (hin z hz).2⟩

/-- **Regularity.**  If the term of order zero and the right-hand side are smooth up to the
boundary, so is a section with real boundary values, and it solves the equation at each point. -/
theorem exists_smooth_representative (hX : IsMarking X) (hw : IsWeight X C w)
    {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hB : ContDiffOn ℝ ∞ B (upperHalf \ X))
    (hBb : GLUA.IsBoundedField (area X w) (symbol X B)) {f : ℂ → Fin d → ℂ}
    (hf : ContDiffOn ℝ ∞ f (upperHalf \ X)) {ξ : sections X w (realBoundary d)}
    (h : (operator X w (realBoundary d) B ξ : ℂ → _) =ᵐ[area X w] fun z => scale X z • f z) :
    ∃ v : ℂ → Fin d → ℂ, ContDiffOn ℝ ∞ v (upperHalf \ X) ∧
      (∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ CR.realSubspace d) ∧
      (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v ∧
      ∀ z ∈ upperHalf \ X, fderivWithin ℝ v upperHalf z 1 +
        Complex.I • fderivWithin ℝ v upperHalf z Complex.I + B z (v z) = f z := by
  obtain ⟨_, -, hrep⟩ := exists_representative d X.card C
  obtain ⟨v, hv, hreal, hξ, -⟩ := hrep X w hX le_rfl hw (realBoundary d) ξ
  obtain ⟨h1, h2, h3⟩ := contDiffOn_of_operator_eq hX hw hB hBb hf h hv hreal hξ
  exact ⟨v, h1, hreal, h2, h3⟩

end ScaledHalfPlane

end
