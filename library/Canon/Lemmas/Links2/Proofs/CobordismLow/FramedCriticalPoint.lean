import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepConditions
import Canon.Lemmas.Links2.FramedFunction.Frame
import Canon.Lemmas.Links2.Morse.NormalForm

/-!
# Framed critical points of functions on a framed surface

The proofs on two-dimensional cobordisms describe a framed critical point of a function on a surface
by a label, a covector on the tangent plane, where the official definition has tangent vectors, the
frame. The conditions of the proofs on the Hessian, the cubic term and the label hold exactly if the
critical point has an official frame with which the label agrees.

## Main definitions

* `Published2.Links.CobordismLow.IsDataOf`: the derivatives of a function at a critical point.
* `Published2.Links.CobordismLow.LabelAgrees`: a label agrees with a frame.

## Main results

* `Published2.Links.CobordismLow.isDataOf_criticalData`: the data of the proofs in a chart.
* `Published2.Links.CobordismLow.IsDataOf.isSaddle_iff`, `isMaximum_iff`: saddles and maxima.
* `Published2.Links.CobordismLow.IsDataOf.isBirthZeroOne_iff`, `isBirthOneTwo_iff`: births.
* `Published2.Links.CobordismLow.IsDataOf.isFramed_iff`: all critical points of framed functions.
-/

open Filter Module
open scoped ContDiff Manifold Topology

namespace Published2.Links.CobordismLow

open Canon.Bordism _root_.CobordismLow.DimensionTwo.Framed FramedFunction

/-- The value of the label of `J` on a tangent vector. -/
def labelValue (J : CriticalData) (w : ℝ × ℝ) : ℝ :=
  J.label.1 * w.1 + J.label.2 * w.2

/-- The vectors `e₀` and `e₁` on which a label is evaluated. The second vector of the frame of the
surface comes first, if the Hessian is not positive on it. The other vector is orthogonal to it for
the Hessian. -/
noncomputable def labelAxis (J : CriticalData) (i : ℕ) : ℝ × ℝ :=
  if i = 0 ∧ J.hessVV ≤ 0 then (0, 1) else J.normalVector

/-- The label of `J` **agrees with the frame** `v₀, …, vₖ₋₁` of a critical point. If `vᵢ` is in the
kernel of the Hessian `D`, the label is positive on `vᵢ`. Otherwise it is positive on the multiples
of the vector `eᵢ` of `labelAxis` which are on the same side as `vᵢ`: those multiples `w` for which
`D(vᵢ, w)` is negative. -/
def LabelAgrees (J : CriticalData) {k : ℕ} (v : Fin k → ℝ × ℝ) : Prop :=
  ∀ i : Fin k, J.hessian (v i) (labelAxis J i) * labelValue J (labelAxis J i) < 0 ∨
    J.hessian (v i) = 0 ∧ 0 < labelValue J (v i)

/-- The Hessian and the cubic term in the data `J` are those of the function `f` at the critical
point `0`. -/
structure IsDataOf (J : CriticalData) (f : ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ f ξ
  critical : fderiv ℝ f 0 = 0
  hessian_eq (x y) : J.hessian x y = Manifold.chartHessianB 𝓘(ℝ, ℝ × ℝ) f 0 x y
  cubic_eq (x) : J.cubic x = thirdDerivative 𝓘(ℝ, ℝ × ℝ) f 0 x

/-- The data of the proofs in a chart `c` with a label `a` are those of the last time. -/
theorem isDataOf_criticalData {c : ℝ × ℝ → Ambient 2} {a : ℝ × ℝ}
    (hc : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun ξ => (c ξ).2 1) ξ)
    (h0 : fderiv ℝ (fun ξ => (c ξ).2 1) 0 = 0) :
    IsDataOf (criticalData c a) fun ξ => (c ξ).2 1 where
  smooth := hc
  critical := h0
  hessian_eq x y := by
    rw [Manifold.chartHessian_eq_fderiv_fderiv]
    have h := ((hc.self_of_nhds.fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)).hasFDerivAt
    exact (DFunLike.congr_fun (h.clm_apply (hasFDerivAt_const y 0)).fderiv x).trans (by simp)
  cubic_eq x := by
    simp only [thirdDerivative, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id, zero_add]
    rfl

variable {J : CriticalData} {k : ℕ}

section Label

private theorem labelValue_normalVector : labelValue J J.normalVector = J.normalLabel := by
  simp only [labelValue, CriticalData.normalLabel, CriticalData.normalVector]
  ring

private theorem labelValue_second : labelValue J (0, 1) = J.label.2 := by
  simp [labelValue]

private theorem labelAxis_zero (hp : J.hessVV ≤ 0) : labelAxis J 0 = (0, 1) :=
  if_pos ⟨rfl, hp⟩

private theorem labelAxis_one : labelAxis J 1 = J.normalVector :=
  if_neg (by simp)

private theorem normalVector_ne_zero (hp : J.hessVV ≠ 0) : J.normalVector ≠ 0 :=
  fun h => hp (congrArg Prod.fst h)

private theorem isSaddle_iff_labelAxis :
    J.IsSaddle ↔ J.det < 0 ∧ labelValue J (labelAxis J 0) ≠ 0 := by
  refine and_congr_right fun _ => ?_
  by_cases hp : J.hessVV ≤ 0
  · simp [labelAxis_zero hp, labelValue_second, hp]
  · simp [labelAxis, labelValue_normalVector, hp, not_le.1 hp]

private theorem labelValue_ne_zero {v : Fin k → ℝ × ℝ} (hv : LabelAgrees J v) {i : Fin k}
    (hi : J.hessian (v i) (v i) = -2) : labelValue J (labelAxis J i) ≠ 0 := by
  rcases hv i with hv | hv
  · exact right_ne_zero_of_mul hv.ne
  · simp [hv.1] at hi

private theorem labelValue_pos {v : Fin k → ℝ × ℝ} (hv : LabelAgrees J v) {i : Fin k}
    (hi : J.hessian (v i) = 0) : 0 < labelValue J (v i) := by
  rcases hv i with hv | hv
  · rw [hi] at hv
    simp at hv
  · exact hv.2

private theorem ne_zero_of_labelValue_pos {x : ℝ × ℝ} (hx : 0 < labelValue J x) : x ≠ 0 := by
  rintro rfl
  simp [labelValue] at hx

end Label

namespace IsDataOf

variable {f : ℝ × ℝ → ℝ} (h : IsDataOf J f)

include h

/-! ### The Hessian in coordinates -/

private theorem apply (x y : ℝ × ℝ) : J.hessian x y =
    x.1 * y.1 * J.hessXX + (x.1 * y.2 + x.2 * y.1) * J.hessXV + x.2 * y.2 * J.hessVV := by
  have e (x : ℝ × ℝ) : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
  have hs := Manifold.chartHessian_comm (I := 𝓘(ℝ, ℝ × ℝ)) BoundarylessManifold.isInteriorPoint
    (h.smooth.self_of_nhds.contMDiffAt.of_le (by norm_cast)) (0, 1) (1, 0)
  simp only [CriticalData.hessXX, CriticalData.hessXV, CriticalData.hessVV, h.hessian_eq]
  conv_lhs => rw [e x, e y]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hs]
  ring

private theorem apply_comm (x y : ℝ × ℝ) : J.hessian x y = J.hessian y x := by
  rw [h.apply, h.apply y]
  ring

private theorem smul_apply (s : ℝ) (x y : ℝ × ℝ) :
    J.hessian (s • x) y = s * J.hessian x y := by
  simp only [h.apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem smul_apply_smul (s : ℝ) (x : ℝ × ℝ) :
    J.hessian (s • x) (s • x) = s * s * J.hessian x x := by
  rw [h.smul_apply, h.apply_comm, h.smul_apply, mul_assoc]

private theorem apply_normalVector (x : ℝ × ℝ) : J.hessian x J.normalVector = x.1 * J.det := by
  rw [h.apply, CriticalData.det, CriticalData.normalVector]
  ring

private theorem normalVector_apply (hd : J.det = 0) : J.hessian J.normalVector = 0 :=
  funext fun x => by rw [h.apply_comm, h.apply_normalVector, hd, mul_zero]; rfl

private theorem mul_apply_self (x : ℝ × ℝ) : J.hessVV * J.hessian x x =
    (x.1 * J.hessXV + x.2 * J.hessVV) ^ 2 + J.det * x.1 ^ 2 := by
  rw [h.apply, CriticalData.det]
  ring

private theorem mul_apply_self_pos (hd : 0 < J.det) {x : ℝ × ℝ} (hx : x ≠ 0) :
    0 < J.hessVV * J.hessian x x := by
  rw [h.mul_apply_self]
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
    have h3 : J.hessVV ≠ 0 := fun h3 => by
      rw [CriticalData.det, h3] at hd
      nlinarith
    rw [h1, zero_mul, zero_add]
    positivity
  · positivity

/-! ### The index -/

private theorem index_eq_one {u w : ℝ × ℝ} (hw : J.hessian w w < 0) (hu : u ≠ 0)
    (hu' : 0 ≤ J.hessian u u) : Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) f 0 = 1 := by
  rw [h.hessian_eq] at hw hu'
  rw [Manifold.morseIndex_eq_sSup_of_isInteriorPoint _ BoundarylessManifold.isInteriorPoint]
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  refine IsGreatest.csSup_eq ⟨⟨by simp, ℝ ∙ w, finrank_span_singleton hw0, fun v hv hv0 => ?_⟩, ?_⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have ht : t ≠ 0 := fun h => hv0 (by rw [h, zero_smul])
    have := mul_self_pos.2 ht
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    nlinarith
  · rintro n ⟨hn, V, rfl, hV⟩
    by_contra hlt
    have hV2 : V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact (hV u (hV2 ▸ trivial) hu).not_ge hu'

private theorem index_eq_two (hx : ∀ x ≠ 0, J.hessian x x < 0) :
    Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) f 0 = 2 :=
  (Manifold.morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun x hx' =>
    h.hessian_eq x x ▸ hx x hx').trans (by simp)

private theorem index_eq_zero (hx : ∀ x, 0 ≤ J.hessian x x) :
    Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) f 0 = 0 :=
  Manifold.morseIndex_eq_zero_of_nonneg fun x => h.hessian_eq x x ▸ hx x

/-! ### Non-degenerate critical points -/

/-- The critical point is non-degenerate exactly if the determinant of the data is not zero. -/
theorem isNondegenerateCriticalPoint_iff :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) f 0 ↔ J.det ≠ 0 := by
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, and_iff_right
    ⟨h.smooth.self_of_nhds.differentiableAt (by simp), h.critical⟩,
    ← Manifold.chartHessian_eq_fderiv_fderiv]
  simp only [← h.hessian_eq, h.apply]
  constructor
  · intro hn hd
    rw [CriticalData.det] at hd
    by_cases hv : J.normalVector = 0
    · have h1 : J.hessVV = 0 := congrArg Prod.fst hv
      have h2 : J.hessXV = 0 := neg_eq_zero.1 (congrArg Prod.snd hv)
      obtain ⟨w, hw⟩ := hn (0, 1) (by simp)
      simp [h1, h2] at hw
    · obtain ⟨w, hw⟩ := hn _ hv
      refine hw ?_
      simp only [CriticalData.normalVector]
      linear_combination w.1 * hd
  · intro hd u hu
    by_contra! hn
    have h1 := hn J.normalVector
    have h2 := hn (0, 1)
    have h3 := hn (1, 0)
    simp only [CriticalData.normalVector, mul_zero, zero_add, mul_one, add_zero] at h1 h2 h3
    have h4 : u.1 * J.det = 0 := by
      rw [CriticalData.det]
      linear_combination h1
    replace h4 := (mul_eq_zero.1 h4).resolve_right hd
    have h5 : u.2 * J.hessVV = 0 := by simpa [h4] using h2
    have h6 : u.2 * J.hessXV = 0 := by simpa [h4] using h3
    have h7 : u.2 ≠ 0 := fun h7 => hu (Prod.ext h4 h7)
    refine hd ?_
    rw [CriticalData.det, (mul_eq_zero.1 h5).resolve_left h7, (mul_eq_zero.1 h6).resolve_left h7]
    ring

private theorem isFramedMorsePoint_iff (v : Fin k → ℝ × ℝ) :
    IsFramedMorsePoint 𝓘(ℝ, ℝ × ℝ) f 0 v ↔ J.det ≠ 0 ∧
      Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) f 0 = k ∧
        ∀ i j, J.hessian (v i) (v j) = if i = j then -2 else 0 := by
  unfold IsFramedMorsePoint
  simp only [h.hessian_eq, h.isNondegenerateCriticalPoint_iff]

private theorem det_neg (h0 : J.det ≠ 0) (h1 : Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) f 0 = 1) :
    J.det < 0 := by
  refine h0.lt_of_le (not_lt.1 fun hd => ?_)
  have h2 := fun x (hx : x ≠ 0) => h.mul_apply_self_pos hd hx
  rcases le_or_gt J.hessVV 0 with hp | hp
  · have := h.index_eq_two fun x hx => neg_of_mul_pos_right (h2 x hx) hp
    omega
  · have := h.index_eq_zero fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [h.apply]
      · exact (pos_of_mul_pos_right (h2 x hx) hp.le).le
    omega

private theorem exists_smul {w : ℝ × ℝ} (hw : J.hessian w w < 0) :
    ∃ s : ℝ, 0 < s ∧ J.hessian (s • w) (s • w) = -2 := by
  have hw' : 0 < 2 / -J.hessian w w := div_pos two_pos (neg_pos.2 hw)
  refine ⟨√(2 / -J.hessian w w), Real.sqrt_pos.2 hw', ?_⟩
  rw [h.smul_apply_smul, Real.mul_self_sqrt hw'.le]
  have := hw.ne
  field_simp

private theorem exists_saddle_vector (hd : J.det < 0) (ha : labelValue J (labelAxis J 0) ≠ 0) :
    ∃ w, J.hessian w w < 0 ∧
      J.hessian w (labelAxis J 0) * labelValue J (labelAxis J 0) < 0 := by
  have ha' := mul_self_pos.2 ha
  by_cases hp : J.hessVV ≤ 0
  · rw [labelAxis_zero hp] at ha' ⊢
    set b := labelValue J (0, 1)
    have hs : J.hessXX < |J.hessXX| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
    set s := |J.hessXX| + 1
    have hs0 : 0 < s := by positivity
    rw [CriticalData.det] at hd
    have hq : 0 < J.hessXV ^ 2 - s * J.hessVV := by
      rcases hp.lt_or_eq with hp | hp
      · nlinarith [mul_neg_of_pos_of_neg hs0 hp, sq_nonneg J.hessXV]
      · rw [hp] at hd ⊢
        linarith
    refine ⟨(-J.hessXV * b, s * b), ?_, ?_⟩
    · rw [h.apply]
      have e : J.hessXV ^ 2 * (J.hessXX - s) - s * (J.hessXV ^ 2 - s * J.hessVV) < 0 := by
        nlinarith [mul_pos hs0 hq, mul_nonneg (sq_nonneg J.hessXV) (sub_pos.2 hs).le]
      nlinarith [mul_pos ha' (neg_pos.2 e)]
    · rw [h.apply]
      nlinarith [mul_pos ha' hq]
  · have e : labelAxis J 0 = J.normalVector := if_neg fun h => hp h.2
    rw [e] at ha' ⊢
    set b := labelValue J J.normalVector
    have hpd : J.hessVV * J.det < 0 := mul_neg_of_pos_of_neg (not_le.1 hp) hd
    refine ⟨b • J.normalVector, ?_, ?_⟩
    · rw [h.smul_apply_smul, h.apply_normalVector]
      exact mul_neg_of_pos_of_neg ha' hpd
    · rw [h.smul_apply, h.apply_normalVector]
      simp only [CriticalData.normalVector]
      nlinarith [mul_neg_of_pos_of_neg ha' hpd]

private theorem exists_axis_vector {i : ℕ} (he : J.hessian (labelAxis J i) (labelAxis J i) < 0)
    (ha : labelValue J (labelAxis J i) ≠ 0) : ∃ t : ℝ,
      J.hessian (t • labelAxis J i) (t • labelAxis J i) = -2 ∧
        J.hessian (t • labelAxis J i) (labelAxis J i) * labelValue J (labelAxis J i) < 0 := by
  have ha' := mul_self_pos.2 ha
  set b := labelValue J (labelAxis J i)
  have h1 : J.hessian (b • labelAxis J i) (b • labelAxis J i) < 0 := by
    rw [h.smul_apply_smul]
    exact mul_neg_of_pos_of_neg ha' he
  obtain ⟨s, hs, hsw⟩ := h.exists_smul h1
  refine ⟨s * b, by rwa [mul_smul], ?_⟩
  rw [h.smul_apply]
  nlinarith [mul_pos hs (mul_pos ha' (neg_pos.2 he))]

/-- The minima `CriticalData.IsMinimum` of the proofs are the official non-degenerate critical
points with the empty frame. -/
theorem isMinimum_iff (v : Fin 0 → ℝ × ℝ) :
    J.IsMinimum ↔ IsFramedMorsePoint 𝓘(ℝ, ℝ × ℝ) f 0 v := by
  rw [h.isFramedMorsePoint_iff]
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hd.ne', h.index_eq_zero fun x => ?_, fun i => i.elim0⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h.apply]
    · exact (pos_of_mul_pos_right (h.mul_apply_self_pos hd hx) hp.le).le
  · rintro ⟨h0, h1, -⟩
    have h2 (x) : 0 ≤ J.hessian x x := by
      by_contra! h2
      by_cases h3 : ∀ x ≠ 0, J.hessian x x < 0
      · have := h.index_eq_two h3
        omega
      · push Not at h3
        obtain ⟨u, hu, hu'⟩ := h3
        have := h.index_eq_one h2 hu hu'
        omega
    have hp : 0 ≤ J.hessVV := h2 (0, 1)
    have h3 := h2 (2 * J.hessXV, -(J.hessXX + 1))
    have h4 := h2 J.normalVector
    rw [h.apply_normalVector] at h4
    have hp' : 0 < J.hessVV := hp.lt_of_ne fun hp => h0 <| by
      have e : J.hessVV = 0 := hp.symm
      simp only [h.apply, e] at h3
      have hq : J.hessXV ^ 2 = 0 := by nlinarith [sq_nonneg J.hessXV]
      rw [CriticalData.det, e, hq]
      ring
    exact ⟨hp', (nonneg_of_mul_nonneg_right h4 hp').lt_of_ne h0.symm⟩

/-- **Saddles.** The saddles `CriticalData.IsSaddle` of the proofs, which have a label, are the
non-degenerate critical points with an official frame of one vector with which the label agrees. -/
theorem isSaddle_iff : J.IsSaddle ↔ ∃ v : Fin 1 → ℝ × ℝ,
    IsFramedMorsePoint 𝓘(ℝ, ℝ × ℝ) f 0 v ∧ LabelAgrees J v := by
  simp only [h.isFramedMorsePoint_iff, isSaddle_iff_labelAxis]
  constructor
  · rintro ⟨hd, ha⟩
    obtain ⟨w, hw, hwa⟩ := h.exists_saddle_vector hd ha
    obtain ⟨s, hs, hsw⟩ := h.exists_smul hw
    refine ⟨fun _ => s • w, ⟨hd.ne, ?_, fun i j => ?_⟩, fun i => .inl ?_⟩
    · rcases le_or_gt 0 J.hessVV with hp | hp
      · exact h.index_eq_one hw (u := (0, 1)) (by simp) hp
      · refine h.index_eq_one hw (normalVector_ne_zero hp.ne) ?_
        rw [h.apply_normalVector]
        exact (mul_pos_of_neg_of_neg hp hd).le
    · rw [Subsingleton.elim i j, if_pos rfl]
      exact hsw
    · rw [Subsingleton.elim i 0, h.smul_apply, mul_assoc]
      exact mul_neg_of_pos_of_neg hs hwa
  · rintro ⟨v, ⟨h0, h1, h2⟩, h3⟩
    exact ⟨h.det_neg h0 h1, labelValue_ne_zero h3 (i := 0) (by simp [h2])⟩

/-- **Maxima.** The maxima `CriticalData.IsMaximum` of the proofs, which have a label, are the
non-degenerate critical points with an official frame of two vectors with which the label agrees. -/
theorem isMaximum_iff : J.IsMaximum ↔ ∃ v : Fin 2 → ℝ × ℝ,
    IsFramedMorsePoint 𝓘(ℝ, ℝ × ℝ) f 0 v ∧ LabelAgrees J v := by
  simp only [h.isFramedMorsePoint_iff]
  constructor
  · rintro ⟨hp, hd, ha, hb⟩
    have e0 := labelAxis_zero hp.le
    obtain ⟨s, h1, h2⟩ := h.exists_axis_vector (i := 0) (by rwa [e0])
      (by rwa [e0, labelValue_second])
    obtain ⟨t, h3, h4⟩ := h.exists_axis_vector (i := 1) (by
      rw [labelAxis_one, h.apply_normalVector]
      exact mul_neg_of_neg_of_pos hp hd) (by rwa [labelAxis_one, labelValue_normalVector])
    have h5 : J.hessian (s • labelAxis J 0) (t • labelAxis J 1) = 0 := by
      rw [h.apply_comm, h.smul_apply, h.apply_comm, e0, labelAxis_one, h.apply_normalVector]
      simp
    refine ⟨![s • labelAxis J 0, t • labelAxis J 1], ⟨hd.ne', h.index_eq_two fun x hx =>
      neg_of_mul_pos_right (h.mul_apply_self_pos hd hx) hp.le, fun i j => ?_⟩, fun i => ?_⟩
    · fin_cases i <;> fin_cases j
      exacts [h1, h5, (h.apply_comm _ _).trans h5, h3]
    · fin_cases i
      exacts [.inl h2, .inl h4]
  · rintro ⟨v, ⟨h0, h1, h2⟩, h3⟩
    have h4 : ∀ x ≠ 0, J.hessian x x < 0 := fun x hx => by
      by_contra! h4
      have := h.index_eq_one (w := v 0) (by simp [h2]) hx h4
      omega
    have hp : J.hessVV < 0 := h4 (0, 1) (by simp)
    have h5 := h4 J.normalVector (normalVector_ne_zero hp.ne)
    rw [h.apply_normalVector] at h5
    have h6 := labelValue_ne_zero h3 (i := 0) (by simp [h2])
    have h7 := labelValue_ne_zero h3 (i := 1) (by simp [h2])
    exact ⟨hp, pos_of_mul_neg_right h5 hp.le, by simpa [labelAxis_zero hp.le, labelValue_second]
      using h6, by simpa [labelAxis_one, labelValue_normalVector] using h7⟩

/-! ### Births -/

private theorem eq_smul {e x w : ℝ × ℝ} (he : J.hessian e = 0) (he0 : e ≠ 0)
    (hx : J.hessian x = 0) (hw : J.hessian w w ≠ 0) : ∃ t : ℝ, x = t • e := by
  have h1 : x.1 * e.2 - x.2 * e.1 = 0 := by
    have h2 : (x.1 * e.2 - x.2 * e.1) * J.hessian w w =
        (w.1 * e.2 - w.2 * e.1) * J.hessian x w + (x.1 * w.2 - x.2 * w.1) * J.hessian e w := by
      simp only [h.apply]
      ring
    rw [hx, he] at h2
    exact (mul_eq_zero.1 (h2.trans (by simp))).resolve_right hw
  by_cases h3 : e.1 = 0
  · have h4 : e.2 ≠ 0 := fun h4 => he0 (Prod.ext h3 h4)
    have h5 : x.1 = 0 := by simpa [h3, h4] using h1
    exact ⟨x.2 / e.2, Prod.ext (by simp [h3, h5]) (by simp [h4])⟩
  · refine ⟨x.1 / e.1, Prod.ext (by simp [h3]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

private theorem isFramedBirthDeathPoint_iff {m : ℕ} (v : Fin (m + 1) → ℝ × ℝ) :
    IsFramedBirthDeathPoint 𝓘(ℝ, ℝ × ℝ) f 0 v ↔
      Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) f 0 = m ∧ (∃ w, J.hessian w w ≠ 0) ∧
        (∀ i j : Fin m, J.hessian (v i.castSucc) (v j.castSucc) = if i = j then -2 else 0) ∧
          J.hessian (v (Fin.last m)) = 0 ∧ 0 < J.cubic (v (Fin.last m)) := by
  have hs := BirthDeath.isSingularity_iff (I := 𝓘(ℝ, ℝ × ℝ)) (m := m)
    (h.smooth.mono fun _ hx => hx.contMDiffAt) BoundarylessManifold.isInteriorPoint
  have hc : Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) f 0 := Manifold.isCriticalPoint_iff_fderiv.2
    ⟨h.smooth.self_of_nhds.differentiableAt (by simp), h.critical⟩
  have h0 {x : ℝ × ℝ} : J.hessian x = 0 ↔ ∀ w, J.hessian x w = 0 := funext_iff
  unfold IsFramedBirthDeathPoint
  rw [hs, and_iff_right hc, and_assoc]
  simp only [h0, ← h.hessian_eq, h.cubic_eq]
  refine and_congr_right fun hm => ?_
  constructor
  · rintro ⟨⟨u, hu, hk, -⟩, h1⟩
    refine ⟨?_, h1⟩
    by_contra! hw
    have h2 : J.hessXX = 0 := hw (1, 0)
    have h3 : J.hessVV = 0 := hw (0, 1)
    have h4 : J.hessXV = 0 := by simpa [h.apply, h2, h3] using hw (1, 1)
    have h5 : ℝ ∙ u = ⊤ := by
      rw [← hk]
      refine LinearMap.ker_eq_top.2 (LinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_)
      exact (h.hessian_eq x y).symm.trans (by simp [h.apply, h2, h3, h4])
    have h6 := finrank_span_singleton (K := ℝ) hu
    rw [h5, finrank_top] at h6
    simp at h6
  · rintro ⟨⟨w, hw⟩, h1, h2, h3⟩
    have h0 : v (Fin.last m) ≠ 0 := fun h0 => by
      rw [h0, ← zero_smul ℝ (0 : ℝ × ℝ), thirdDerivative_smul] at h3
      simp at h3
    refine ⟨⟨v (Fin.last m), h0, ?_, h3.ne'⟩, h1, h2, h3⟩
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := h.eq_smul (funext h2) h0
        (funext fun y => (h.hessian_eq x y).trans (DFunLike.congr_fun hx y)) hw
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, rfl⟩
      refine ContinuousLinearMap.ext fun y => (h.hessian_eq _ y).symm.trans ?_
      rw [h.smul_apply, h2, mul_zero]
      rfl

private theorem det_eq_zero {e : ℝ × ℝ} (he : J.hessian e = 0) (he0 : e ≠ 0) : J.det = 0 := by
  have h1 := congrFun he J.normalVector
  rw [h.apply_normalVector] at h1
  refine (mul_eq_zero.1 h1).elim (fun h2 => ?_) id
  have h3 : e.2 ≠ 0 := fun h3 => he0 (Prod.ext h2 h3)
  have h4 := congrFun he (0, 1)
  have h5 := congrFun he (1, 0)
  simp only [h.apply, h2, Pi.zero_apply, zero_mul, mul_zero, mul_one, zero_add, add_zero,
    mul_eq_zero, h3, false_or] at h4 h5
  simp [CriticalData.det, h4, h5]

private theorem labelValue_mul_cubic (t : ℝ) (e : ℝ × ℝ) :
    labelValue J (t • e) * J.cubic (t • e) = t ^ 4 * (labelValue J e * J.cubic e) := by
  rw [h.cubic_eq, h.cubic_eq, thirdDerivative_smul]
  simp only [labelValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem exists_kernel_vector {e : ℝ × ℝ} (he : J.hessian e = 0)
    (hl : 0 < labelValue J e * J.cubic e) :
    ∃ t : ℝ, J.hessian (t • e) = 0 ∧ 0 < J.cubic (t • e) ∧ 0 < labelValue J (t • e) := by
  have h1 : 0 < labelValue J (labelValue J e • e) := by
    have e1 : labelValue J (labelValue J e • e) = labelValue J e * labelValue J e := by
      simp only [labelValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact e1 ▸ mul_self_pos.2 (left_ne_zero_of_mul hl.ne')
  refine ⟨labelValue J e, funext fun x => by rw [h.smul_apply, he]; simp, ?_, h1⟩
  refine pos_of_mul_pos_right (a := labelValue J (labelValue J e • e)) ?_ h1.le
  rw [h.labelValue_mul_cubic]
  have := left_ne_zero_of_mul hl.ne'
  positivity

private theorem mul_cubic_pos {e x w : ℝ × ℝ} (he : J.hessian e = 0) (he0 : e ≠ 0)
    (hw : J.hessian w w ≠ 0) (hx : J.hessian x = 0) (hx1 : 0 < J.cubic x)
    (hx2 : 0 < labelValue J x) : 0 < labelValue J e * J.cubic e := by
  obtain ⟨t, rfl⟩ := h.eq_smul he he0 hx hw
  have h1 := mul_pos hx2 hx1
  rw [h.labelValue_mul_cubic] at h1
  exact pos_of_mul_pos_right h1 (by positivity)

/-- **Births of a minimum and a saddle.** The births `CriticalData.IsBirthZeroOne` of the proofs are
the birth–death singularities with an official frame of one vector with which the label agrees. -/
theorem isBirthZeroOne_iff : J.IsBirthZeroOne ↔ ∃ v : Fin 1 → ℝ × ℝ,
    IsFramedBirthDeathPoint 𝓘(ℝ, ℝ × ℝ) f 0 v ∧ LabelAgrees J v := by
  simp only [h.isFramedBirthDeathPoint_iff]
  constructor
  · rintro ⟨hd, hJ⟩
    obtain ⟨e, he, hl, h1, w, hw⟩ : ∃ e, J.hessian e = 0 ∧ 0 < labelValue J e * J.cubic e ∧
        (∀ x, 0 ≤ J.hessian x x) ∧ ∃ w, J.hessian w w ≠ 0 := by
      rcases hJ with ⟨hp, hl⟩ | ⟨hp, hr, hl⟩
      · refine ⟨J.normalVector, h.normalVector_apply hd, by rwa [labelValue_normalVector],
          fun x => ?_, (0, 1), hp.ne'⟩
        have h1 := h.mul_apply_self x
        rw [hd, zero_mul, add_zero] at h1
        exact nonneg_of_mul_nonneg_right (h1 ▸ sq_nonneg _) hp
      · have hq : J.hessXV = 0 := by simpa [CriticalData.det, hp] using hd
        refine ⟨(0, 1), funext fun x => by simp [h.apply, hp, hq], by rwa [labelValue_second],
          fun x => ?_, (1, 0), hr.ne'⟩
        simp only [h.apply, hp, hq, mul_zero, add_zero]
        exact mul_nonneg (mul_self_nonneg _) hr.le
    obtain ⟨t, h2, h3, h4⟩ := h.exists_kernel_vector he hl
    exact ⟨fun _ => t • e, ⟨h.index_eq_zero h1, ⟨w, hw⟩, fun i => i.elim0, h2, h3⟩,
      fun _ => .inr ⟨h2, h4⟩⟩
  · rintro ⟨v, ⟨hi, ⟨w, hw⟩, -, h2, h3⟩, h4⟩
    have h5 := labelValue_pos h4 h2
    have h6 := ne_zero_of_labelValue_pos h5
    have hd := h.det_eq_zero h2 h6
    have h7 (x) : 0 ≤ J.hessian x x := by
      by_contra! h7
      have := h.index_eq_one h7 h6 (congrFun h2 _).ge
      omega
    refine ⟨hd, ?_⟩
    rcases (h7 (0, 1)).lt_or_eq with hp | hp
    · refine .inl ⟨hp, ?_⟩
      rw [← labelValue_normalVector]
      exact h.mul_cubic_pos (h.normalVector_apply hd) (normalVector_ne_zero hp.ne') hw h2 h3 h5
    · replace hp : J.hessVV = 0 := hp.symm
      have hq : J.hessXV = 0 := by simpa [CriticalData.det, hp] using hd
      refine .inr ⟨hp, (h7 (1, 0)).lt_of_ne fun hr => hw ?_, ?_⟩
      · replace hr : J.hessXX = 0 := hr.symm
        simp [h.apply, hp, hq, hr]
      · rw [← labelValue_second]
        exact h.mul_cubic_pos (funext fun x => by simp [h.apply, hp, hq]) (by simp) hw h2 h3 h5

/-- **Births of a saddle and a maximum.** The births `CriticalData.IsBirthOneTwo` of the proofs are
the birth–death singularities with an official frame of two vectors with which the label agrees. -/
theorem isBirthOneTwo_iff : J.IsBirthOneTwo ↔ ∃ v : Fin 2 → ℝ × ℝ,
    IsFramedBirthDeathPoint 𝓘(ℝ, ℝ × ℝ) f 0 v ∧ LabelAgrees J v := by
  simp only [h.isFramedBirthDeathPoint_iff]
  constructor
  · rintro ⟨hd, hp, ha, hl⟩
    have e0 := labelAxis_zero hp.le
    obtain ⟨s, h1, h2⟩ := h.exists_axis_vector (i := 0) (by rwa [e0])
      (by rwa [e0, labelValue_second])
    obtain ⟨t, h3, h4, h5⟩ := h.exists_kernel_vector (h.normalVector_apply hd)
      (by rwa [labelValue_normalVector])
    refine ⟨![s • labelAxis J 0, t • J.normalVector], ⟨h.index_eq_one (w := (0, 1)) hp
      (normalVector_ne_zero hp.ne) (congrFun (h.normalVector_apply hd) _).ge, ⟨(0, 1), hp.ne⟩,
      fun i j => ?_, h3, h4⟩, fun i => ?_⟩
    · rw [Subsingleton.elim i j, if_pos rfl, Subsingleton.elim j 0]
      exact h1
    · fin_cases i
      exacts [.inl h2, .inr ⟨h3, h5⟩]
  · rintro ⟨v, ⟨hi, ⟨w, hw⟩, h1, h2, h3⟩, h4⟩
    have h5 := labelValue_pos h4 h2
    have hd := h.det_eq_zero h2 (ne_zero_of_labelValue_pos h5)
    have h7 : J.hessian (v 0) (v 0) = -2 := h1 0 0
    have h8 := h.mul_apply_self (v 0)
    rw [h7, hd, zero_mul, add_zero] at h8
    have hp : J.hessVV ≤ 0 := by nlinarith [sq_nonneg ((v 0).1 * J.hessXV + (v 0).2 * J.hessVV)]
    have ha := labelValue_ne_zero h4 (i := 0) h7
    have hp' : J.hessVV < 0 := hp.lt_of_ne fun hp => by
      have hq : J.hessXV = 0 := by simpa [CriticalData.det, hp] using hd
      rcases h4 0 with h4 | h4
      · change J.hessian (v 0) (labelAxis J 0) * _ < 0 at h4
        rw [labelAxis_zero hp.le, h.apply, hp, hq] at h4
        simp at h4
      · simp [h4.1] at h7
    refine ⟨hd, hp', by simpa [labelAxis_zero hp, labelValue_second] using ha, ?_⟩
    rw [← labelValue_normalVector]
    exact h.mul_cubic_pos (h.normalVector_apply hd) (normalVector_ne_zero hp'.ne) hw h2 h3 h5

/-! ### The slope at a birth -/

omit h in
private theorem slope_normalVector {A : ℝ × ℝ →ₗ[ℝ] ℝ} (hA : J.slope = A) :
    J.normalSlope = A J.normalVector := by
  have e : J.normalVector = J.hessVV • ((1 : ℝ), (0 : ℝ)) - J.hessXV • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [CriticalData.normalVector]
  rw [e, map_sub, map_smul, map_smul, ← hA]
  rfl

private theorem mul_slope_pos_iff {A : ℝ × ℝ →ₗ[ℝ] ℝ} {e x w : ℝ × ℝ} (he : J.hessian e = 0)
    (he0 : e ≠ 0) (hw : J.hessian w w ≠ 0) (hx : J.hessian x = 0) (hx1 : 0 < labelValue J x) :
    0 < labelValue J e * A e ↔ 0 < A x := by
  obtain ⟨t, rfl⟩ := h.eq_smul he he0 hx hw
  have e1 : labelValue J (t • e) = t * labelValue J e := by
    simp only [labelValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have ht : t ≠ 0 := left_ne_zero_of_mul (e1 ▸ hx1).ne'
  have e2 : labelValue J (t • e) * A (t • e) = t ^ 2 * (labelValue J e * A e) := by
    rw [e1, map_smul, smul_eq_mul]
    ring
  exact ⟨fun h3 => pos_of_mul_pos_right (e2 ▸ mul_pos (sq_pos_of_ne_zero ht) h3) hx1.le,
    fun h3 => pos_of_mul_pos_right (e2 ▸ mul_pos hx1 h3) (sq_nonneg t)⟩

/-- **The slope at a birth of a minimum and a saddle.** At a birth with a frame with which the label
agrees, the condition `CriticalData.IsConeSlope` of the proofs says that the first time, whose
differential is `A`, grows along the frame. -/
theorem isConeSlope_iff {v : Fin 1 → ℝ × ℝ} (hv : IsFramedBirthDeathPoint 𝓘(ℝ, ℝ × ℝ) f 0 v)
    (hl : LabelAgrees J v) {A : ℝ × ℝ →ₗ[ℝ] ℝ} (hA : J.slope = A) :
    J.IsConeSlope ↔ 0 < A (v 0) := by
  obtain ⟨hd, hJ⟩ := h.isBirthZeroOne_iff.2 ⟨v, hv, hl⟩
  obtain ⟨-, ⟨w, hw⟩, -, hk, -⟩ := (h.isFramedBirthDeathPoint_iff v).1 hv
  have key {e : ℝ × ℝ} (he : J.hessian e = 0) (he0 : e ≠ 0) :=
    h.mul_slope_pos_iff (A := A) he he0 hw hk (labelValue_pos hl hk)
  change _ ↔ 0 < A (v (Fin.last 0))
  rcases hJ with ⟨hp, -⟩ | ⟨hp, hr, -⟩
  · rw [← key (h.normalVector_apply hd) (normalVector_ne_zero hp.ne'), labelValue_normalVector,
      ← slope_normalVector hA]
    refine ⟨fun h => (h.2.resolve_left fun h => h.1.not_gt hp).2, fun h => ⟨?_, .inr ⟨hp, h⟩⟩⟩
    refine pos_of_mul_pos_right (a := J.hessVV) ?_ hp.le
    have h1 : J.hessVV * J.slopeForm = J.normalSlope ^ 2 + J.det * J.slopeV ^ 2 := by
      rw [CriticalData.slopeForm, CriticalData.normalSlope, CriticalData.det]
      ring
    rw [h1, hd, zero_mul, add_zero]
    exact sq_pos_of_ne_zero (right_ne_zero_of_mul h.ne')
  · have hq : J.hessXV = 0 := by simpa [CriticalData.det, hp] using hd
    rw [← key (e := (0, 1)) (funext fun x => by simp [h.apply, hp, hq]) (by simp), labelValue_second,
      ← hA]
    change _ ↔ 0 < J.label.2 * J.slopeV
    refine ⟨fun h => (h.2.resolve_right fun h => h.1.ne' hp).2, fun h => ⟨?_, .inl ⟨hp.le, h⟩⟩⟩
    have h1 := sq_pos_of_ne_zero (right_ne_zero_of_mul h.ne')
    rw [CriticalData.slopeForm, hp, hq]
    linarith [mul_pos hr h1]

/-- **The slope at a birth of a saddle and a maximum.** At a birth with a frame with which the label
agrees, the condition `CriticalData.IsFoldSlope` of the proofs says that the first time, whose
differential is `A`, grows along the second vector of the frame, which spans the kernel of the
Hessian. -/
theorem isFoldSlope_iff {v : Fin 2 → ℝ × ℝ} (hv : IsFramedBirthDeathPoint 𝓘(ℝ, ℝ × ℝ) f 0 v)
    (hl : LabelAgrees J v) {A : ℝ × ℝ →ₗ[ℝ] ℝ} (hA : J.slope = A) :
    J.IsFoldSlope ↔ 0 < A (v 1) := by
  obtain ⟨hd, hp, -, -⟩ := h.isBirthOneTwo_iff.2 ⟨v, hv, hl⟩
  obtain ⟨-, ⟨w, hw⟩, -, hk, -⟩ := (h.isFramedBirthDeathPoint_iff v).1 hv
  change _ ↔ 0 < A (v (Fin.last 1))
  rw [← h.mul_slope_pos_iff (h.normalVector_apply hd) (normalVector_ne_zero hp.ne) hw hk
    (labelValue_pos hl hk), labelValue_normalVector, ← slope_normalVector hA]
  rfl

/-- **The critical points of framed functions.** The condition `CriticalData.IsFramed` of the proofs
holds exactly if the critical point has an official frame with which the label agrees. -/
theorem isFramed_iff : J.IsFramed ↔ ∃ (k : ℕ) (v : Fin k → ℝ × ℝ),
    IsFramedPoint 𝓘(ℝ, ℝ × ℝ) f 0 v ∧ LabelAgrees J v := by
  constructor
  · rintro (hJ | hJ | hJ | hJ | hJ)
    · exact ⟨0, Fin.elim0, (h.isMinimum_iff _).1 hJ, fun i => i.elim0⟩
    · obtain ⟨v, h1, h2⟩ := h.isSaddle_iff.1 hJ
      exact ⟨1, v, .inl h1, h2⟩
    · obtain ⟨v, h1, h2⟩ := h.isMaximum_iff.1 hJ
      exact ⟨2, v, .inl h1, h2⟩
    · obtain ⟨v, h1, h2⟩ := h.isBirthZeroOne_iff.1 hJ
      exact ⟨1, v, .inr h1, h2⟩
    · obtain ⟨v, h1, h2⟩ := h.isBirthOneTwo_iff.1 hJ
      exact ⟨2, v, .inr h1, h2⟩
  · rintro ⟨k, v, h1, h2⟩
    match k, v, h1, h2 with
    | 0, v, h1, h2 => exact .inl ((h.isMinimum_iff v).2 h1)
    | 1, v, .inl h1, h2 => exact .inr (.inl (h.isSaddle_iff.2 ⟨v, h1, h2⟩))
    | 2, v, .inl h1, h2 => exact .inr (.inr (.inl (h.isMaximum_iff.2 ⟨v, h1, h2⟩)))
    | 1, v, .inr h1, h2 => exact .inr (.inr (.inr (.inl (h.isBirthZeroOne_iff.2 ⟨v, h1, h2⟩))))
    | 2, v, .inr h1, h2 => exact .inr (.inr (.inr (.inr (h.isBirthOneTwo_iff.2 ⟨v, h1, h2⟩))))
    | k + 3, v, h1, h2 =>
      have h3 : LinearIndependent ℝ v := h1.elim (fun h1 => linearIndependent_of_frame h1.2.2)
        fun h1 => h1.linearIndependent
      have h4 := h3.fintype_card_le_finrank
      simp at h4

end IsDataOf

end Published2.Links.CobordismLow
