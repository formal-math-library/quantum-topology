/-
The lines of a neck as a vector field.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.HandlePinned
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Handle.NeckCharts
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SideAngle

/-!
# The lines of a neck as a vector field

The lines of the two ends of a neck, run towards the surface, form a vector field. In a frame which
is constant in the chart of the neck it nowhere points against the first vector, and where the
surface of the ends is that of the neck it is normal.

## Main definitions

* `neckField F φ`: the vector field.

## Main results

* `IsEndCharts.exists_frameColumn_eq`: it is vertical in the charts at the ends.
* `IsNeckChart.neckField_ne`: it does not point against the first vector of the frame.
* `IsNeckChart.exists_neckField_eq`: it is normal to the wall.
-/

open Set Filter Kuperberg Metric Manifold3.KKT Manifold
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h h' : M → ℝ}
  {φ : OpenPartialHomeomorph M VecThree} {k : Fin 2 → VecThree → VecThree} {κ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {s : ℝ}

/-- The vector field along the lines of the ends of the neck, towards the surface. -/
def neckField (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (φ : OpenPartialHomeomorph M VecThree) (p : M) : TangentSpace (𝓡 3) p :=
  F p (-moveOn (neckLine (φ p 2 / |φ p 2|) (φ p)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Its components. -/
theorem symm_neckField (hφ : IsNeckChart h h' φ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {q : VecThree}
    (hq : q ∈ neckBox) (hq2 : 0 < ε * q 2) :
    (F (φ.symm q)).symm (neckField F φ (φ.symm q)) = -moveOn (neckLine ε q) := by
  have h1 : q 2 / |q 2| = ε := by
    rcases hε with rfl | rfl
    · rw [one_mul] at hq2
      rw [abs_of_pos hq2, div_self hq2.ne']
    · have h2 : q 2 < 0 := by linarith
      rw [abs_of_neg h2, div_neg, div_self h2.ne]
  rw [neckField, LinearEquiv.symm_apply_apply, φ.right_inv (hφ.subset_target hq), h1]

/-- It is continuous on the ends. -/
theorem continuousOn_neckField (hF : IsFraming o F) :
    ContinuousOn (fun p => (⟨p, neckField F φ p⟩ : TangentBundle (𝓡 3) M))
      {p | p ∈ φ.source ∧ φ p 2 ≠ 0} := by
  intro p hp
  have h1 : ContinuousAt φ p := φ.continuousAt hp.1
  have h2 : ContinuousAt (fun p => φ p 2) p :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt).comp h1
  have h3 : ContinuousAt (fun p => φ p 2 / |φ p 2|) p := h2.div h2.abs (abs_ne_zero.2 hp.2)
  have h4 : Continuous fun x : ℝ × VecThree => neckLine x.1 x.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h5 : ∀ j : Fin 3, Continuous fun x : ℝ × VecThree => x.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
    have h0 := h5 0
    have h1 := h5 1
    have h2 := h5 2
    fin_cases i <;> simp <;> fun_prop
  have h5 : ContinuousAt (fun p => -moveOn (neckLine (φ p 2 / |φ p 2|) (φ p))) p :=
    ((moveOn.continuous.comp h4).continuousAt.comp (f := fun p => (φ p 2 / |φ p 2|, φ p))
      (h3.prodMk h1)).neg
  exact (hF.1.continuousAt.comp (f := fun p => (p, -moveOn (neckLine (φ p 2 / |φ p 2|) (φ p))))
    (continuousAt_id.prodMk h5)).continuousWithinAt

omit [IsManifold (𝓡 3) ∞ M] in
/-- **It is vertical in the charts at the ends.** -/
theorem IsEndCharts.exists_frameColumn_eq (hk : IsEndCharts k) (hφ : IsNeckChart h h' φ)
    (hF : IsChartFrame φ neckBox F) (i : Fin 2) {v : VecThree} (hv : ‖v‖ ≤ 1) : ∃ c : ℝ, 0 < c ∧
      ∀ G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p, frameColumn G (φ.symm ∘ k i) 2 v =
        c • (G (φ.symm (k i v))).symm (neckField F φ (φ.symm (k i v))) := by
  obtain ⟨c, hc, he⟩ := hk.line i v hv
  refine ⟨c, hc, fun G => ?_⟩
  have h1 : mfderiv (𝓡 3) (𝓡 3) (φ.symm ∘ k i) v (EuclideanSpace.single 2 1) =
      c • neckField F φ (φ.symm (k i v)) := by
    have h2 := symm_neckField (F := F) hφ (neckSide_eq i) (hk.mem_box i v) (hk.side i v)
    rw [LinearEquiv.symm_apply_eq] at h2
    rw [hk.mfderiv_eq hφ hF, he, h2, map_smul, neg_smul, ← smul_neg]
    exact map_smul (F (φ.symm (k i v))) c _
  rw [← map_smul, ← h1]
  rfl

/-- The third coordinate direction of a surface chart points to the upper side. -/
theorem inner_frameColumn_two_pos (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hκ : IsSurfaceChart o h κ) {v : VecThree} (hv : v 2 = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (κ v) ≠ 0) :
    0 < inner ℝ (frameColumn F κ 2 v) (gradVec F h (κ v)) := by
  have hd := det_frameColumn_pos hF hκ v
  have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hκ hv (k := 0) (by decide)
  have e1 := sum_frameColumn_mul_frameGradient (F := F) hh hκ hv (k := 1) (by decide)
  have e2 := sum_frameColumn_two_nonneg (F := F) hh hκ hv
  have h1 : inner ℝ (frameColumn F κ 2 v) (gradVec F h (κ v)) =
      ∑ i, frameColumn F κ 2 v i * frameGradient F h (κ v) i := by
    simp [PiLp.inner_apply, gradVec_apply, mul_comm]
  rw [h1]
  refine e2.lt_of_ne fun h2 => gradVec_ne_zero (F := F) hreg ?_
  rw [eq_comm] at h2
  rw [Fin.sum_univ_three] at e0 e1 h2
  ext i
  rw [gradVec_apply]
  refine (mul_eq_zero.1 ?_).resolve_left hd.ne'
  generalize frameColumn F κ 0 v = a at *
  generalize frameColumn F κ 1 v = b at *
  generalize frameColumn F κ 2 v = c at *
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    linear_combination (b 1 * c 2 - b 2 * c 1) * e0 + (c 1 * a 2 - c 2 * a 1) * e1 +
      (a 1 * b 2 - a 2 * b 1) * h2
  · simp only [Fin.mk_one, Fin.isValue]
    linear_combination (b 2 * c 0 - b 0 * c 2) * e0 + (c 2 * a 0 - c 0 * a 2) * e1 +
      (a 2 * b 0 - a 0 * b 2) * h2
  · simp only [Fin.reduceFinMk, Fin.isValue]
    linear_combination (b 0 * c 1 - b 1 * c 0) * e0 + (c 0 * a 1 - c 1 * a 0) * e1 +
      (a 0 * b 1 - a 1 * b 0) * h2

/-- The derivative of the equation of the ends. -/
theorem fderiv_neckCut (q u : VecThree) : fderiv ℝ neckCut q u = 2 * (q 0 * u 0 + q 1 * u 1) -
    (2 + 24 * deriv Real.smoothTransition (2 - 8 * q 2 ^ 2)) * (q 2 * u 2) := by
  have h2 := (((hasFDerivAt_coord q 2).pow 2).const_mul 8).const_sub 2
  have h3 : DifferentiableAt ℝ (fun q : VecThree => Real.smoothTransition (2 - 8 * q 2 ^ 2)) q :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp q
      h2.differentiableAt
  have h4 : fderiv ℝ (fun q : VecThree => Real.smoothTransition (2 - 8 * q 2 ^ 2)) q u =
      deriv Real.smoothTransition (2 - 8 * q 2 ^ 2) * -(16 * q 2 * u 2) := by
    rw [fderiv_smoothTransition_comp h2.differentiableAt, h2.fderiv]
    congr 1
    simp
    ring
  have h5 : fderiv ℝ neckCut q u = fderiv ℝ neck q u + 3 / 2 *
      fderiv ℝ (fun q : VecThree => Real.smoothTransition (2 - 8 * q 2 ^ 2)) q u :=
    congrArg (fun L => L u) ((contDiff_neck.differentiable (by simp) q).hasFDerivAt.add
      (h3.hasFDerivAt.const_mul (3 / 2))).fderiv
  rw [h5, h4, fderiv_neck]
  ring

/-- The differential of the function of the old surface, in the frame. -/
theorem IsNeckChart.exists_gradVec (hφ : IsNeckChart h h' φ) (hF : IsChartFrame φ neckBox F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    {q : VecThree} (hq : neckBox ∈ 𝓝 q) (h0 : neckCut q = 0) : ∃ c : ℝ, 0 < c ∧
      gradVec F h (φ.symm q) = c • !₂[2 * q 1,
        -((2 + 24 * deriv Real.smoothTransition (2 - 8 * q 2 ^ 2)) * q 2), 2 * q 0] := by
  have hqb := mem_of_mem_nhds hq
  have hq2 : q 2 ≠ 0 := fun h => (neckCut_pos h).ne' h0
  have hd := Real.smoothTransition.monotone.deriv_nonneg (x := 2 - 8 * q 2 ^ 2)
  have h1 : fderiv ℝ neckCut q ≠ 0 := fun h => by
    have h2 := congrArg (fun L : VecThree →L[ℝ] ℝ => L !₂[0, 0, 1]) h
    simp only [fderiv_neckCut, zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, mul_one, add_zero, zero_sub, neg_eq_zero, mul_eq_zero, hq2,
      or_false] at h2
    linarith
  have h2 : h (φ.symm q) = 0 := by rw [← sign_eq_zero_iff, hφ.sign_cut q hqb, h0, sign_zero]
  obtain ⟨c, hc, he⟩ := exists_pos_mfderiv_chart hφ.mem_maximalAtlas (hφ.subset_target hqb) hh
    (hreg _ h2) (contDiff_neckCut.differentiable (by simp) q) h1 (by
      filter_upwards [hq] with q' hq' using hφ.sign_cut q' hq') h0
  have h3 : ∀ i : Fin 3, fderiv ℝ neckCut q !₂[(EuclideanSpace.single i (1 : ℝ) : VecThree) 2,
      (EuclideanSpace.single i (1 : ℝ) : VecThree) 0, (EuclideanSpace.single i (1 : ℝ) :
        VecThree) 1] = (!₂[2 * q 1, -((2 + 24 * deriv Real.smoothTransition (2 - 8 * q 2 ^ 2)) *
          q 2), 2 * q 0] : VecThree) i := fun i => by
    rw [fderiv_neckCut]
    fin_cases i <;> simp
  refine ⟨c, hc, ?_⟩
  ext i
  rw [gradVec_apply, frameGradient, hF q hqb]
  exact (he _).trans (congrArg (fun x : ℝ => c * x) (h3 i))

/-- **The lines do not point against the first vector** near the middle disc. -/
theorem IsNeckChart.neckField_ne (hφ : IsNeckChart h h' φ) (hF : IsChartFrame φ neckBox F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    {q : VecThree} (hq : q ∈ neckRoof) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a • (F (φ.symm q)).symm (neckField F φ (φ.symm q)) + b • gradVec F h (φ.symm q) ≠
      (-1 : ℝ) • EuclideanSpace.single 0 1 := by
  have hqc : q ∈ neckCore 0 := ⟨(neck_le_neckCut q).trans hq.1.le, by rw [neg_zero]; exact hq.1.ge,
    hq.2⟩
  have hq2 : q 2 ≠ 0 := fun h => (neckCut_pos h).ne' hq.1
  have hd := Real.smoothTransition.monotone.deriv_nonneg (x := 2 - 8 * q 2 ^ 2)
  obtain ⟨c, hc, he⟩ := hφ.exists_gradVec hF hh hreg (neckBox_mem_nhds hqc) hq.1
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * q 2 := by
    rcases lt_or_gt_of_ne hq2 with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hL := mul_neckLine_two_pos hε hqc.1 hε2.le (mul_le_one_of_mem_neckCore hε hqc) (.inr hq2)
  rw [symm_neckField hφ hε (neckCore_subset 0 hqc) hε2, he]
  intro h1
  have h2 := congrArg (fun v : VecThree => ε * v 1) h1
  have h3 := congrArg (fun v : VecThree => v 0) h1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, moveOn_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.single_apply, one_ne_zero, if_false, if_true,
    mul_zero, mul_one] at h2 h3
  have h4 : 0 < c * (2 + 24 * deriv Real.smoothTransition (2 - 8 * q 2 ^ 2)) * (ε * q 2) := by
    positivity
  have h5 := mul_nonneg ha hL.le
  have h6 := mul_nonneg hb h4.le
  have h7 : a = 0 :=
    (mul_eq_zero.1 (by linarith : a * (ε * neckLine ε q 2) = 0)).resolve_right hL.ne'
  have h8 : b = 0 := (mul_eq_zero.1 (by linarith : b * (c * (2 + 24 *
    deriv Real.smoothTransition (2 - 8 * q 2 ^ 2)) * (ε * q 2)) = 0)).resolve_right h4.ne'
  rw [h7, h8] at h3
  norm_num at h3

/-- **The lines are normal to the wall** of the neck, where it is the old surface. -/
theorem IsNeckChart.exists_neckField_eq (hφ : IsNeckChart h h' φ) (hF : IsChartFrame φ neckBox F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    {q : VecThree} (hq : neckBox ∈ 𝓝 q) (h0 : neckCut q = 0) (hq2 : 5 / 8 < |q 2|) : ∃ c : ℝ,
      (F (φ.symm q)).symm (neckField F φ (φ.symm q)) = c • gradVec F h (φ.symm q) := by
  obtain ⟨c, hc, he⟩ := hφ.exists_gradVec hF hh hreg hq h0
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * q 2 := by
    rcases lt_or_gt_of_ne (show q 2 ≠ 0 from fun h => by rw [h, abs_zero] at hq2; linarith)
      with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have h1 : neck q = 0 := by rwa [← neckCut_eq_neck (by linarith : 1 / 2 ≤ |q 2|)]
  have h2 : deriv Real.smoothTransition (2 - 8 * q 2 ^ 2) = 0 := by
    have h3 : 2 - 8 * q 2 ^ 2 < 0 := by
      have h4 : (5 / 8) ^ 2 < q 2 ^ 2 := by
        rw [← sq_abs (q 2)]
        exact pow_lt_pow_left₀ hq2 (by norm_num) two_ne_zero
      linarith
    have h5 : Real.smoothTransition =ᶠ[𝓝 (2 - 8 * q 2 ^ 2)] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h3] with x hx using Real.smoothTransition.zero_of_nonpos hx.le
    rw [h5.deriv_eq, deriv_const]
  rw [symm_neckField hφ hε (mem_of_mem_nhds hq) hε2, he, neckLine_of_neck_eq_zero hε h1, h2]
  refine ⟨(2 - ε * q 2) / c, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ hc.ne', map_smul, ← neg_smul, neg_sub]
  congr 1
  ext i
  fin_cases i <;> simp [moveOn_apply]

end FurtherProofs.KuperbergFramed

end
