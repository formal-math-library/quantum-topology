/-
The new tube of a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.FieldBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.OvalTube
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing

/-!
# The tube born with a 1-handle

The box at the new point of index two has as its tube in the new cut the oval with a scaling of
the normal coordinate which grows along the rays.  Moving this scaling linearly to `normalScale`
gives an isotopy to the standard tube of `Node.IsBirthOneTwo`, so the extended node is joined to
the old one.

## Main results

* `HandleCalculus.Cerf.exists_tube_oneTwo`: the box, its tube and the moves.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open HandleCalculus.BirthModel Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {G G' : M → ℝ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (Space 3)}
  {Y : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}

namespace IsBirth

variable (hb : IsBirth G G' 1 a c ψ)

/-- The box at the new point of index two. -/
def ovalBox (q : ℂ × ℂ) : M := hb.ovalChart.symm (boxCoords (((1 / 2 : ℝ) / 2) • q))

include hb

omit [IsManifold (𝓡 4) ∞ M] in
/-- The cube of radius one half lies in the target. -/
theorem coordBox_subset_ovalChart :
    coordBox (1 / 2) ⊆ hb.ovalChart.target := by
  intro y hy
  obtain ⟨q, rfl⟩ := boxCoords.surjective y
  have h0 : |q.1.re| ≤ 1 / 2 := by simpa [boxCoords_apply] using hy 0
  have h1 : |q.1.im| ≤ 1 / 2 := by simpa [boxCoords_apply] using hy 1
  have h2 : |q.2.re| ≤ 1 / 2 := by simpa [boxCoords_apply] using hy 2
  have h3 : |q.2.im| ≤ 1 / 2 := by simpa [boxCoords_apply] using hy 3
  rw [abs_le] at h0
  have hu := Complex.norm_le_abs_re_add_abs_im q.1
  have hz := Complex.norm_le_abs_re_add_abs_im q.2
  exact (hb.ovalChart_symm_spec (by linarith [h0.2]) (norm_ovalModel_lt (by linarith [h0.2])
    (by linarith [abs_le.2 h0]) (by linarith))).1

variable [T2Space M]
  (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
  (hφ : IsFlowOf φ Y)
  (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
    differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
include hY hφ hread

/-- The box is a box at the new point, inside the chart. -/
theorem isFlowBox_ovalBox :
    IsFlowBox φ hb.ovalBox ∧ hb.ovalBox 0 = ψ.symm (axisPoint 3 (-1)) ∧
      hb.ovalBox '' boxDomain ⊆ ψ.source := by
  have he := hb.isLinearChart_ovalChart hread
  refine ⟨isFlowBox_chart hY hφ he (by norm_num) hb.coordBox_subset_ovalChart, ?_, ?_⟩
  · rw [ovalBox, smul_zero, map_zero, ← he.map_center, hb.ovalChart.left_inv he.mem_source]
  · rintro _ ⟨q, hq, rfl⟩
    have hm := hb.ovalChart.map_target (hb.coordBox_subset_ovalChart
      (boxCoords_smul_mem_coordBox (r := 1 / 2) (by norm_num) hq))
    exact ((hb.mem_axisZeroChart_source _ _ _).1 hm).1

/-- The orbit of a point of the side passes through the oval. -/
theorem exists_flow_ovalBox (s : ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    ∃ t ρ, 1 / 4 < ρ ∧ ‖(16 * ρ)⁻¹ • v‖ ≤ 1 / 4 ∧
      ρ = ovalRadius s (‖(16 * ρ)⁻¹ • v‖ ^ 2) ∧
      φ t (hb.ovalBox ((Circle.exp s : ℂ), v)) =
        hb.ovalChart.symm (boxCoords (ovalPoint (s, (16 * ρ)⁻¹ • v))) := by
  obtain ⟨R, hR, hR4, hRc, hRh⟩ := exists_ovalHeight_le s
  have hy : ∀ ρ : ℝ, 1 / 4 ≤ ρ → ‖(16 * ρ)⁻¹ • v‖ ≤ 1 / 4 := fun ρ hρ => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    calc (16 * ρ)⁻¹ * ‖v‖ ≤ 4⁻¹ * 1 := mul_le_mul (inv_anti₀ (by norm_num) (by linarith)) hv.le
          (norm_nonneg v) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hy2 : ∀ ρ : ℝ, 1 / 4 ≤ ρ → ‖(16 * ρ)⁻¹ • v‖ ^ 2 ≤ 1 / 16 := fun ρ hρ => by
    nlinarith [hy ρ hρ, norm_nonneg ((16 * ρ)⁻¹ • v)]
  have hdom : ∀ ρ ∈ Ioo (1 / 8 : ℝ) (3 / 2 * R), ρ * Real.cos s ≤ 3 / 4 := fun ρ hρ => by
    rcases le_or_gt (Real.cos s) 0 with hc | hc
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [hρ.1]) hc).trans (by norm_num)
    · nlinarith [mul_le_mul_of_nonneg_right hρ.2.le hc.le]
  have hmem : ∀ ρ ∈ Icc (1 / 4 : ℝ) R, ρ ∈ Ioo (1 / 8 : ℝ) (3 / 2 * R) := fun ρ hρ =>
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  obtain ⟨ρ, hρ, hzero⟩ := intermediate_value_Ioo' hR
    (f := fun r => ovalHeight s r + ‖(16 * r)⁻¹ • v‖ ^ 2)
    (fun r hr => by
      refine ((hasDerivAt_ovalHeight
        (by linarith [hdom r (hmem r hr)] : r * Real.cos s < 1).ne).continuousAt.add
          ?_).continuousWithinAt
      exact (((continuousAt_const.mul continuousAt_id).inv₀
        (show (16 : ℝ) * r ≠ 0 by linarith [hr.1])).smul
        continuousAt_const).norm.pow 2)
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨by linarith [hy2 R hR],
      by linarith [ovalHeight_gt (s := s) (by norm_num) le_rfl,
        sq_nonneg ‖(16 * (1 / 4 : ℝ))⁻¹ • v‖]⟩)
  have hQ : ‖(16 * ρ)⁻¹ • v‖ ^ 2 ∈ Ioo (-(1 / 20) : ℝ) (1 / 4) :=
    ⟨by linarith [sq_nonneg ‖(16 * ρ)⁻¹ • v‖], by linarith [hy2 ρ hρ.1.le]⟩
  have hρeq : ρ = ovalRadius s (‖(16 * ρ)⁻¹ • v‖ ^ 2) := eq_ovalRadius hQ (by linarith [hρ.1])
    (by linarith [hdom ρ (hmem ρ (Ioo_subset_Icc_self hρ))]) hzero
  refine ⟨-Real.log (4 * ρ), ρ, hρ.1, hy ρ hρ.1.le, hρeq, ?_⟩
  set q₀ : ℂ × ℂ := ((1 / 2 : ℝ) / 2) • ((Circle.exp s : ℂ), v)
  have hflow : ∀ u, linFlow 2 u (boxCoords q₀) = boxCoords (boxFlow u q₀) := fun u =>
    linFlow_saddleEquiv _ u q₀
  have hL : Real.exp (-(-Real.log (4 * ρ))) = 4 * ρ := by
    rw [neg_neg, Real.exp_log (by linarith [hρ.1])]
  have he := hb.isLinearChart_ovalChart hread
  have hint : ∀ u ∈ Ioo (-Real.log (6 * R)) (Real.log 2),
      linFlow 2 u (boxCoords q₀) ∈ hb.ovalChart.target := fun u hu => by
    have h1 : Real.exp (-u) < 6 * R := by
      rw [← Real.lt_log_iff_exp_lt (by linarith)]; linarith [hu.1]
    have h2 : Real.exp u < 2 := (Real.lt_log_iff_exp_lt two_pos).1 hu.2
    have h3 : 1 / 2 < Real.exp (-u) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos u) h2
    set r := Real.exp (-u) / 4 with hr
    have hq1 : (boxFlow u q₀).1 = r • (Circle.exp s : ℂ) := by
      simp only [q₀, boxFlow_apply, Prod.smul_fst, smul_smul, r]
      ring_nf
    have hre : (boxFlow u q₀).1.re = r * Real.cos s := by
      rw [hq1, Complex.smul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
    have hw : (boxFlow u q₀).1.re ≤ 3 / 4 := hre ▸ hdom r ⟨by linarith, by linarith⟩
    rw [hflow]
    refine (hb.ovalChart_symm_spec (by linarith) (norm_ovalModel_lt hw ?_ ?_)).1
    · rw [hq1, norm_smul, Circle.norm_coe, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [q₀, boxFlow_apply, Prod.smul_snd, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      norm_num
      nlinarith [norm_nonneg v, Real.exp_pos u]
  have hlog : Real.log (4 * ρ) < Real.log (6 * R) :=
    Real.log_lt_log (by linarith [hρ.1]) (by linarith [hρ.2])
  have hI : -Real.log (4 * ρ) ∈ Ioo (-Real.log (6 * R)) (Real.log 2) :=
    ⟨by linarith, by linarith [Real.log_pos one_lt_two,
      Real.log_nonneg (show (1 : ℝ) ≤ 4 * ρ by linarith [hρ.1])]⟩
  have hfl := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨neg_neg_of_pos (Real.log_pos (by linarith)),
      Real.log_pos one_lt_two⟩) (hY.of_le (by simp))
    ((hφ.isIntegralCurve _).isMIntegralCurveOn _)
    (fun u hu => (he.hasMFDerivAt_symm_linFlow (hint u hu)).hasMFDerivWithinAt)
    (show φ 0 (hb.ovalBox ((Circle.exp s : ℂ), v)) =
      hb.ovalChart.symm (linFlow 2 0 (boxCoords q₀)) by rw [hφ.map_zero, linFlow_zero]; rfl) hI
  refine hfl.trans ?_
  show hb.ovalChart.symm (linFlow 2 (-Real.log (4 * ρ)) (boxCoords q₀)) = _
  rw [hflow]
  congr 2
  simp only [q₀, boxFlow_apply, hL, Prod.smul_fst, Prod.smul_snd, smul_smul, ovalPoint, ← hρeq,
    Real.exp_neg, Real.exp_log (show (0 : ℝ) < 4 * ρ by linarith [hρ.1])]
  congr 2 <;> field_simp <;> ring

variable (hh : IsFlowCut Y h)
  (hcut : ∀ x ∈ ψ.source, h x = a * height (morseSign 1) 0 (ψ x))
include hh hcut

/-- The side of the box crosses the cut in the oval. -/
theorem sideTube_ovalBox_spec :
    IsCrossedSide φ h hb.ovalBox ∧ ∀ p : ℝ × ℂ, ∃ ρ, 1 / 4 < ρ ∧
      ‖(16 * ρ)⁻¹ • squash p.2‖ ≤ 1 / 4 ∧
      ρ = ovalRadius p.1 (‖(16 * ρ)⁻¹ • squash p.2‖ ^ 2) ∧
      sideTube φ h hb.ovalBox p =
        hb.ovalChart.symm (boxCoords (ovalPoint (p.1, (16 * ρ)⁻¹ • squash p.2))) := by
  have key : ∀ s v, ‖v‖ < 1 → ∃ ρ, 1 / 4 < ρ ∧ ‖(16 * ρ)⁻¹ • v‖ ≤ 1 / 4 ∧
      ρ = ovalRadius s (‖(16 * ρ)⁻¹ • v‖ ^ 2) ∧
      hb.ovalBox ((Circle.exp s : ℂ), v) ∈ IsFlowCut.crossed φ h ∧
      crossPoint φ h (hb.ovalBox ((Circle.exp s : ℂ), v)) =
        hb.ovalChart.symm (boxCoords (ovalPoint (s, (16 * ρ)⁻¹ • v))) := fun s v hv => by
    obtain ⟨t, ρ, h1, h2, h3, h4⟩ := hb.exists_flow_ovalBox hY hφ hread s hv
    obtain ⟨-, hs, hψ⟩ := hb.ovalPoint_spec (p := (s, (16 * ρ)⁻¹ • v)) h2
    refine ⟨ρ, h1, h2, h3, crossPoint_eq_of_flow_eq hh hφ h4 ?_⟩
    rw [hcut _ hs, hψ, (ovalModel_bounds (p := (s, (16 * ρ)⁻¹ • v)) h2).2.2.2, mul_zero]
  refine ⟨fun q h1 h2 => ?_, fun p => ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ :=
      ⟨_, Circle.exp_arg _⟩
    obtain ⟨ρ, -, -, -, hm, -⟩ := key s q.2 h2
    rwa [hs] at hm
  · obtain ⟨ρ, h1, h2, h3, -, he⟩ := key p.1 _ (norm_squash_lt_one p.2)
    exact ⟨ρ, h1, h2, h3, he⟩

/-- The tube of the box is the oval with a scaling which grows along the rays. -/
theorem exists_scale_sideTube :
    ∃ η : ℝ × ℂ → ℝ, ContDiff ℝ ∞ η ∧ (∀ p, 0 < η p) ∧
      (∀ s w, η (s + 2 * Real.pi, w) = η (s, w)) ∧
      (∀ s w, 0 < rayDeriv (fun v => η (s, v)) w) ∧ (∀ p, ‖η p • p.2‖ ≤ 1 / 4) ∧
      sideTube φ h hb.ovalBox = hb.radialTube η := by
  obtain ⟨hcr, hspec⟩ := hb.sideTube_ovalBox_spec hY hφ hread hh hcut
  have hbox := (hb.isFlowBox_ovalBox hY hφ hread).1
  choose ρ hρ hle hρeq hT using hspec
  set T := sideTube φ h hb.ovalBox
  have hTs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ T := by
    have h' := (contMDiff_sideTube hh hφ hbox hcr).1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact h'
  have hpt : ∀ p, T p ∈ hb.ovalChart.source ∧
      hb.ovalChart (T p) = boxCoords (ovalPoint (p.1, (16 * ρ p)⁻¹ • squash p.2)) := fun p => by
    have ht := (hb.ovalPoint_spec (p := (p.1, (16 * ρ p)⁻¹ • squash p.2)) (hle p)).1
    rw [hT p]
    exact ⟨hb.ovalChart.map_target ht, hb.ovalChart.right_inv ht⟩
  have hρn : ρ = fun p => ‖(boxCoords.symm (hb.ovalChart (T p))).1‖ := funext fun p => by
    rw [(hpt p).2, boxCoords.symm_apply_apply, ovalPoint, ← hρeq p, norm_smul, Circle.norm_coe,
      mul_one, Real.norm_of_nonneg (by linarith [hρ p])]
  have hρc : ContDiff ℝ ∞ ρ := by
    rw [hρn]
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    have h1 : ContDiffAt ℝ ∞ (fun p => hb.ovalChart (T p)) p := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_of_mem_maximalAtlas (hb.isLinearChart_ovalChart hread).mem_atlas
        (hpt p).1).comp p (hTs p))
    refine ((boxCoords.symm.contDiff.contDiffAt.comp p h1).fst).norm ℝ ?_
    show (boxCoords.symm (hb.ovalChart (T p))).1 ≠ 0
    rw [← norm_ne_zero_iff, ← congrFun hρn p]
    linarith [hρ p]
  have hper : ∀ s w, ρ (s + 2 * Real.pi, w) = ρ (s, w) := fun s w => by
    have : T (s + 2 * Real.pi, w) = T (s, w) := by
      simp [T, sideTube, boxSide, Circle.exp_add]
    rw [hρn]
    simp only [this]
  set η : ℝ × ℂ → ℝ := fun p => (16 * ρ p)⁻¹ * (Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ with hη
  have hsm : ∀ p, η p • p.2 = (16 * ρ p)⁻¹ • squash p.2 := fun p => by
    rw [squash, smul_smul]
  have hpos : ∀ p, 0 < η p := fun p => by
    have := hρ p
    have : 0 < ρ p := by linarith
    positivity
  have hc : ContDiff ℝ ∞ η := ((contDiff_const.mul hρc).inv fun p => by linarith [hρ p]).mul
    (((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt
      fun p => (show (0 : ℝ) < 1 + ‖p.2‖ ^ 2 by positivity).ne').inv
        fun p => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖p.2‖ ^ 2 by positivity)).ne')
  refine ⟨η, hc, hpos, fun s w => by simp [η, hper], fun s w => ?_,
    fun p => hsm p ▸ hle p, funext fun p => by rw [hT p, radialTube, hsm]⟩
  have hnorm : ∀ v : ℂ, η (s, v) ^ 2 * ‖v‖ ^ 2 = ‖(16 * ρ (s, v))⁻¹ • squash v‖ ^ 2 := fun v => by
    rw [← hsm (s, v), norm_smul, Real.norm_of_nonneg (hpos _).le]
    ring
  have hQ : ∀ v : ℂ, η (s, v) ^ 2 * ‖v‖ ^ 2 ∈ Ioo (-(1 / 20) : ℝ) (1 / 4) := fun v => by
    rw [hnorm]
    exact norm_sq_mem_Ioo ((hle (s, v)).trans_lt (by norm_num))
  refine rayDeriv_pos_of_identity (ρ := ovalRadius s) (κ := 1 / 16) (by norm_num)
    ((hc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w)
    ((ContDiffAt.comp (g := fun q : ℝ × ℝ => ovalRadius q.1 q.2) _
      (contDiffAt_ovalRadius (z := (s, η (s, w) ^ 2 * ‖w‖ ^ 2)) (hQ w))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    (by linarith [(ovalRadius_spec s (hQ w)).1.1]) (deriv_ovalRadius_nonneg s (hQ w)) fun v => ?_
  rw [hnorm, ← hρeq (s, v)]
  have : 0 < ρ (s, v) := by linarith [hρ (s, v)]
  simp only [η]
  field_simp

end IsBirth

namespace Cerf

omit [IsManifold (𝓡 4) ∞ M] in
/-- A combination of two scalings which grow along the rays grows along them. -/
theorem rayDeriv_combination_pos {η η' : ℂ → ℝ} {w : ℂ} (hη : DifferentiableAt ℝ η w)
    (hη' : DifferentiableAt ℝ η' w) (h1 : 0 < rayDeriv η w) (h2 : 0 < rayDeriv η' w) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < rayDeriv (fun v => (1 - θ) * η v + θ * η' v) w := by
  have hd := ((hη.hasFDerivAt.const_mul (1 - θ)).fun_add (hη'.hasFDerivAt.const_mul θ)).fderiv
  simp only [rayDeriv] at h1 h2 ⊢
  rw [hd]
  have := convex_Ioi (0 : ℝ) h1 h2 (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [mem_Ioi, smul_eq_mul] at this
  simp only [add_apply, smul_apply, smul_eq_mul]
  linarith

/-- At a birth of indices one and two the field has a box at the new point of index two, inside
the chart, whose tube in the new cut extends every node of the old cut off the chart to a node
which is joined to it. -/
theorem exists_tube_oneTwo [T2Space M] (hb : IsBirth G G' 1 a c ψ)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ Y)
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
    (hh : IsFlowCut Y h) (hcut : ∀ x ∈ ψ.source, h x = a * height (morseSign 1) 0 (ψ x)) :
    ∃ (c₂ : ℂ × ℂ → M) (T : ℝ × ℂ → M), IsFlowBox φ c₂ ∧ c₂ 0 = ψ.symm (axisPoint 3 (-1)) ∧
      c₂ '' boxDomain ⊆ ψ.source ∧
      (∀ s w, ∃ t, φ t (c₂ ((Circle.exp s : ℂ), squash w)) = T (s, w)) ∧
      (∀ p, T p ∈ ψ.source) ∧ IsTubeSystem {x | h x = 0} (fun _ : Fin 1 => T) ∧
      ∀ N : Node M, N.IsRegular → N.HasMorseLow →
        (∀ x ∈ ψ.source, N.cut x = a * flat (morseSign 1) (ψ x)) →
        (∀ x ∉ ψ.source, h x = N.cut x) → (∀ i p, N.tube i p ∉ ψ.source) →
        ∃ A, N.IsMove A ∧ N.IsBirthOneTwo A ∧
          Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) A
            (N.extend h fun _ : Fin 1 => T) := by
  obtain ⟨hbox, hc0, hsub⟩ := hb.isFlowBox_ovalBox hY hφ hread
  obtain ⟨η, hη, hηpos, hηper, hηray, hηle, hT⟩ :=
    hb.exists_scale_sideTube hY hφ hread hh hcut
  have hsys : ∀ ξ : ℝ × ℂ → ℝ, ContDiff ℝ ∞ ξ → (∀ p, 0 < ξ p) →
      (∀ s w, ξ (s + 2 * Real.pi, w) = ξ (s, w)) →
      (∀ s w, 0 < rayDeriv (fun v => ξ (s, v)) w) → (∀ p, ‖ξ p • p.2‖ ≤ 1 / 4) →
      IsTubeSystem {x | h x = 0} fun _ : Fin 1 => hb.radialTube ξ := fun ξ =>
    hb.isTubeSystem_radialTube hread hcut
  have hmem : ∀ ξ : ℝ × ℂ → ℝ, ∀ p, ‖ξ p • p.2‖ ≤ 1 / 4 → hb.radialTube ξ p ∈ ψ.source :=
    fun ξ p hp => (hb.ovalPoint_spec (p := (p.1, ξ p • p.2)) hp).2.1
  refine ⟨hb.ovalBox, sideTube φ h hb.ovalBox, hbox, hc0, hsub, fun s w => ⟨_, rfl⟩,
    fun p => hT ▸ hmem η p (hηle p), hT ▸ hsys η hη hηpos hηper hηray hηle,
    fun N hN hlow hflat hout hoff => ?_⟩
  -- the scalings between the standard one and that of the box
  set θ : ℝ → ℝ := Real.smoothTransition
  have hθ : ∀ u, θ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set ξ : ℝ → ℝ × ℂ → ℝ := fun u p => (1 - θ u) * normalScale p.2 + θ u * η p with hξdef
  have hξpos : ∀ u p, 0 < ξ u p := fun u p =>
    convex_Ioi (0 : ℝ) (normalScale_pos p.2) (hηpos p) (sub_nonneg.2 (hθ u).2) (hθ u).1
      (sub_add_cancel 1 (θ u))
  have hξle : ∀ u p, ‖ξ u p • p.2‖ ≤ 1 / 4 := fun u p => by
    have e : ξ u p • p.2 = (1 - θ u) • (normalScale p.2 • p.2) + θ u • (η p • p.2) := by
      rw [smul_smul, smul_smul, ← add_smul]
    rw [e]
    exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℂ) (1 / 4)
      (mem_closedBall_zero_iff.2 (norm_normalScale_smul_le p.2))
      (mem_closedBall_zero_iff.2 (hηle p)) (sub_nonneg.2 (hθ u).2) (hθ u).1
      (sub_add_cancel 1 (θ u)))
  have hξc : ∀ u, ContDiff ℝ ∞ (ξ u) := fun u =>
    (contDiff_const.mul (contDiff_normalScale.comp contDiff_snd)).add (contDiff_const.mul hη)
  have hR : ∀ u, IsTubeSystem {x | h x = 0} fun _ : Fin 1 => hb.radialTube (ξ u) := fun u =>
    hsys (ξ u) (hξc u) (hξpos u) (fun s w => by simp [ξ, hηper])
      (fun s w => rayDeriv_combination_pos (contDiff_normalScale.differentiable (by simp) w)
        ((hη.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w)
        (rayDeriv_normalScale_pos w) (hηray s w) (hθ u)) (hξle u)
  have hold : IsTubeSystem {x | h x = 0} N.tube :=
    { contMDiff := hN.isTubeSystem.contMDiff
      periodic := hN.isTubeSystem.periodic
      mfderiv_injective := hN.isTubeSystem.mfderiv_injective
      injective := hN.isTubeSystem.injective
      mem := fun i p => (hout _ (hoff i p)).trans (hN.isTubeSystem.mem i p) }
  have hext : ∀ u, IsTubeSystem {x | h x = 0}
      (Fin.append N.tube fun _ : Fin 1 => hb.radialTube (ξ u)) := fun u =>
    hold.append (hR u) fun i j p q e => hoff i p (e ▸ hmem (ξ u) q (hξle u q))
  have hregcut : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx h0 => by
    have h1 : differential (𝓡 4) 𝓘(ℝ, ℝ) h x (Y x) = 0 := DFunLike.congr_fun h0 (Y x)
    exact (hh.pos x hx).ne' h1
  set N₀ : Node M := N.extend h fun _ : Fin 1 => hb.radialTube (ξ 0)
  set N₁ : Node M := N.extend h fun _ : Fin 1 => sideTube φ h hb.ovalBox
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hR1 : hb.radialTube (ξ 1) = sideTube φ h hb.ovalBox := by
    rw [hT]
    congr 1
    funext p
    simp [ξ, hθ1]
  have hreg₀ : N₀.IsRegular := ⟨hh.contMDiff, hregcut, hext 0⟩
  have hreg₁ : N₁.IsRegular := ⟨hh.contMDiff, hregcut, by
    simpa only [N₁, Node.extend, Node.level, ← hR1] using hext 1⟩
  have hiso : N₀.IsTubeIsotopy N₁ := by
    refine ⟨rfl, rfl, Equiv.refl _,
      fun u => Fin.append N.tube fun _ : Fin 1 => hb.radialTube (ξ u), ?_, hext, rfl, fun i => ?_⟩
    · intro (i : Fin (N.count + 1))
      induction i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]
        exact (hN.isTubeSystem.contMDiff i).comp contMDiff_snd
      | right j =>
        simp only [Fin.append_right]
        have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
            fun q : ℝ × ℝ × ℂ => q :=
          contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
            (contMDiff_snd.comp contMDiff_snd))
        set F : ℝ × ℝ × ℂ → EuclideanSpace ℝ (Fin 4) :=
          fun q => boxCoords (ovalPoint (q.2.1, ξ q.1 q.2 • q.2.2))
        have hξj : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => ξ q.1 q.2 := by
          have hθc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => θ q.1 :=
            Real.smoothTransition.contDiff.comp contDiff_fst
          exact ((contDiff_const.sub hθc).mul
            (contDiff_normalScale.comp (contDiff_snd.comp contDiff_snd))).add
              (hθc.mul (hη.comp contDiff_snd))
        have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun q =>
          boxCoords.contDiff.contDiffAt.comp q
            ((contDiffAt_ovalPoint ((hξle q.1 q.2).trans_lt (by norm_num))).comp
              (f := fun q : ℝ × ℝ × ℂ => (q.2.1, ξ q.1 q.2 • q.2.2)) q
              ((contDiff_fst.comp contDiff_snd).prodMk
                (hξj.smul (contDiff_snd.comp contDiff_snd))).contDiffAt)
        have he := (hb.isLinearChart_ovalChart hread).mem_atlas
        exact fun q => ((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he
          (hb.ovalPoint_spec (p := (q.2.1, ξ q.1 q.2 • q.2.2)) (hξle q.1 q.2)).1).contMDiffAt).comp
            (f := fun q : ℝ × ℝ × ℂ => F q) q ((hF.contMDiff.comp hid) q)
    · show Fin.append N.tube (fun _ : Fin 1 => hb.radialTube (ξ 1)) i = N₁.tube i
      rw [hR1]
      rfl
  let e : Fin N.count ⊕ Unit ≃ Fin (N.count + 1) :=
    ((Equiv.refl (Fin N.count)).sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have hel : ∀ k, e (.inl k) = Fin.castAdd 1 k := fun k => by simp [e]
  have her : e (.inr ()) = Fin.natAdd N.count (0 : Fin 1) := by simp [e]
  have hbirth : N.IsBirthOneTwo N₀ := by
    refine ⟨e, ψ, a, hb.scale_pos, hb.mem_atlas, hb.closedBall_subset,
      fun x hx => ⟨?_, ?_⟩, hout, fun k => ?_, fun k => ?_, fun s w hw => ?_⟩
    · rw [hflat x hx, flat_morseSign_one]
    · show h x = _
      rw [hcut x hx, height_morseSign_one]
    · refine Set.disjoint_left.2 ?_
      rintro x hx ⟨p, -, rfl⟩
      exact hoff k p hx
    · show Fin.append N.tube (fun _ : Fin 1 => hb.radialTube (ξ 0)) (e (.inl k)) = N.tube k
      rw [hel, Fin.append_left]
    · have hp : ‖ξ 0 (s, w) • w‖ ≤ 1 / 4 := hξle 0 (s, w)
      obtain ⟨-, hs, hψ⟩ := hb.ovalPoint_spec (p := (s, ξ 0 (s, w) • w)) hp
      obtain ⟨-, hn, h0, -⟩ := ovalModel_bounds (p := (s, ξ 0 (s, w) • w)) hp
      have he : ξ 0 (s, w) = 1 / 8 := by simp [ξ, hθ0, normalScale_eq hw]
      refine (show _ = hb.radialTube (ξ 0) (s, w) from ?_).symm.subst
        (motive := fun x => x ∈ ψ.source ∧ ‖ψ x‖ < 4 ∧ ψ x 0 < 1 / 2 ∧ ψ x 2 = w.re / 8 ∧
          ψ x 3 = w.im / 8) ?_
      · show Fin.append N.tube (fun _ : Fin 1 => hb.radialTube (ξ 0)) (e (.inr ())) (s, w) = _
        rw [her, Fin.append_right]
      rw [IsBirth.radialTube, hψ]
      refine ⟨hs, hn, h0, ?_, ?_⟩
      · rw [(ovalModel_apply _).2.2.1]
        simp [ovalPoint, he, Complex.smul_re, -Complex.real_smul]
        ring
      · rw [(ovalModel_apply _).2.2.2]
        simp [ovalPoint, he, Complex.smul_im, -Complex.real_smul]
        ring
  exact ⟨N₀, ⟨hN, hreg₀, .inr (.inr (.inr (.inr (.inl ⟨hlow, hbirth⟩))))⟩, hbirth,
    .rel _ _ ⟨⟨hreg₀, hreg₁, .inr (.inl hiso)⟩, hiso⟩⟩

end Cerf

end HandleCalculus

end
