/-
Fields on sheets of the slice and their angles.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.SheetSurface
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps

/-!
# The angle of a field

A vector at a point of a sheet `G = 0` has a code in the plane, its increase of `G` and its
height; it is tangent to the sheet exactly when the code vanishes.  A field has the angle `θ` if
its code is a positive multiple of `(sin θ, cos θ)`.  Two fields whose angles agree on the edges
and which agree there are homotopic by one explicit formula.

## Main definitions and results

* `Lasagna.TwistModel.code G q`: the code of a vector.
* `Lasagna.TwistModel.HasAngle G N θ`: the angle of a field.
* `Lasagna.TwistModel.exists_fieldHomotopy`: the homotopy.
* `Lasagna.TwistModel.sheetField V G θ`: a field with a given angle, equal to `V` near the edges.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The code of a vector at a point of the slice. -/
def code (G : Slice → ℝ) (q : Slice) : ℂ × ℂ →L[ℝ] ℂ :=
  ((fderiv ℝ G q).comp proj).smulRight (1 : ℂ) + height.smulRight Complex.I

theorem code_apply (G : Slice → ℝ) (q : Slice) (X : ℂ × ℂ) :
    code G q X = ⟨fderiv ℝ G q (proj X), height X⟩ := by
  apply Complex.ext <;> simp [code]

/-- A vector without code is tangent. -/
theorem exists_eq_lift_of_code_eq_zero {G : Slice → ℝ} {q : Slice} {X : ℂ × ℂ}
    (h : code G q X = 0) : ∃ v, fderiv ℝ G q v = 0 ∧ X = lift v := by
  rw [code_apply] at h
  exact ⟨proj X, congrArg Complex.re h, (lift_proj (congrArg Complex.im h)).symm⟩

theorem isTransverse_iff {G : Slice → ℝ} {N : Slice → ℂ × ℂ} :
    IsTransverse G N ↔ ∀ q ∈ window G, code G q (N q) ≠ 0 := by
  refine ⟨fun h q hq h0 => ?_, fun h q hq v hv hN => h q hq ?_⟩
  · obtain ⟨v, hv, hX⟩ := exists_eq_lift_of_code_eq_zero h0
    exact h q hq v hv hX
  · rw [code_apply, hN, proj_lift, height_lift, hv]
    rfl

/-- The unit vector of the angle `θ`. -/
def angleDir (θ : ℝ) : ℂ := ⟨Real.sin θ, Real.cos θ⟩

theorem angleDir_ne_zero (θ : ℝ) : angleDir θ ≠ 0 := fun h => by
  have h1 : Real.sin θ = 0 := congrArg Complex.re h
  have h2 : Real.cos θ = 0 := congrArg Complex.im h
  simpa [h1, h2] using Real.sin_sq_add_cos_sq θ

theorem continuous_angleDir : Continuous angleDir :=
  Complex.equivRealProdCLM.symm.continuous.comp (Real.continuous_sin.prodMk Real.continuous_cos)

/-- The field `N` of the sheet of `G` has the continuous angle `θ`. -/
structure HasAngle (G : Slice → ℝ) (N : Slice → ℂ × ℂ) (θ : Slice → ℝ) : Prop where
  /-- The angle is continuous. -/
  continuousOn : ContinuousOn θ (window G)
  /-- The code points in its direction. -/
  code_eq : ∀ q ∈ window G, ∃ c : ℝ, 0 < c ∧ code G q (N q) = c • angleDir (θ q)

theorem HasAngle.isTransverse {G : Slice → ℝ} {N : Slice → ℂ × ℂ} {θ : Slice → ℝ}
    (h : HasAngle G N θ) : IsTransverse G N := isTransverse_iff.2 fun q hq h0 => by
  obtain ⟨c, hc, he⟩ := h.code_eq q hq
  exact smul_ne_zero hc.ne' (angleDir_ne_zero _) (he.symm.trans h0)

/-- A vector with a given code. -/
def codeLift (G : Slice → ℝ) (q : Slice) (c : ℂ) : ℂ × ℂ :=
  lift ((c.re / fderiv ℝ G q (gradient G q)) • gradient G q) + c.im • normalVec

theorem code_codeLift {G : Slice → ℝ} {q : Slice} (h : fderiv ℝ G q ≠ 0) (c : ℂ) :
    code G q (codeLift G q c) = c := by
  rw [code_apply, codeLift, proj_add_normalVec, height_add_normalVec, proj_lift, height_lift,
    map_smul, smul_eq_mul, div_mul_cancel₀ _ (fderiv_gradient_pos h).ne', zero_add]

theorem contDiff_gradient {G : Slice → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (gradient G) := by
  have h : ∀ v : Slice, ContDiff ℝ ∞ fun q => fderiv ℝ G q v := fun v =>
    (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((h _).prodMk (h _))).prodMk (h _)

theorem contDiff_fderiv_gradient {G : Slice → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun q => fderiv ℝ G q (gradient G q) :=
  (hG.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_gradient hG)

/-- **Homotopic fields.**  Fields with angles which agree on the edges, and which are equal there,
are joined by fields which are nowhere tangent and constant on the edges. -/
theorem exists_fieldHomotopy {G : Slice → ℝ} (hG : IsSheet G) {N₀ N₁ : Slice → ℂ × ℂ}
    (h₀ : ContinuousOn N₀ (window G)) (h₁ : ContinuousOn N₁ (window G)) {θ₀ θ₁ : Slice → ℝ}
    (a₀ : HasAngle G N₀ θ₀) (a₁ : HasAngle G N₁ θ₁)
    (he : ∀ q ∈ window G, windowFun q = 0 → N₀ q = N₁ q ∧ θ₀ q = θ₁ q) :
    ∃ H : ℝ → Slice → ℂ × ℂ, ContinuousOn (uncurry H) (Icc 0 1 ×ˢ window G) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsTransverse G (H t)) ∧
      (∀ q ∈ window G, H 0 q = N₀ q) ∧ (∀ q ∈ window G, H 1 q = N₁ q) ∧
      ∀ t, ∀ q ∈ window G, windowFun q = 0 → H t q = N₀ q := by
  let c₀ : Slice → ℂ := fun q => code G q (N₀ q)
  let c₁ : Slice → ℂ := fun q => code G q (N₁ q)
  let mid : ℝ → Slice → ℂ := fun t q =>
    ((1 - t) * ‖c₀ q‖ + t * ‖c₁ q‖) • angleDir ((1 - t) * θ₀ q + t * θ₁ q)
  let H : ℝ → Slice → ℂ × ℂ := fun t q => (1 - t) • (N₀ q - codeLift G q (c₀ q)) +
    t • (N₁ q - codeLift G q (c₁ q)) + codeLift G q (mid t q)
  have hreg : ∀ q ∈ window G, fderiv ℝ G q ≠ 0 := fun q hq => hG.regular q hq.1
  have hdir : ∀ {N : Slice → ℂ × ℂ} {θ : Slice → ℝ}, HasAngle G N θ → ∀ q ∈ window G,
      ‖code G q (N q)‖ • angleDir (θ q) = code G q (N q) := fun {N θ} ha q hq => by
    obtain ⟨c, hc, e⟩ := ha.code_eq q hq
    have h1 : ‖angleDir (θ q)‖ = 1 := by
      rw [angleDir, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.sin_sq_add_cos_sq,
        Real.sqrt_one]
    rw [e, norm_smul, h1, mul_one, Real.norm_of_nonneg hc.le]
  have hcode : ∀ t, ∀ q ∈ window G, code G q (H t q) = mid t q := fun t q hq => by
    simp only [H, map_add, map_smul, map_sub, code_codeLift (hreg q hq), c₀, c₁, sub_self,
      smul_zero, zero_add]
  have hsec : ∀ c : ℝ × Slice → ℂ, ContinuousOn c (Icc 0 1 ×ˢ window G) →
      ContinuousOn (fun p : ℝ × Slice => codeLift G p.2 (c p)) (Icc 0 1 ×ˢ window G) :=
    fun c hc => by
    refine (lift.continuous.comp_continuousOn ?_).add
      ((Complex.continuous_im.comp_continuousOn hc).smul continuousOn_const)
    exact ((Complex.continuous_re.comp_continuousOn hc).div
      ((contDiff_fderiv_gradient hG.contDiff).continuous.comp continuous_snd).continuousOn
      fun p hp => (fderiv_gradient_pos (hreg _ hp.2)).ne').smul
        ((contDiff_gradient hG.contDiff).continuous.comp continuous_snd).continuousOn
  have hcc : Continuous (code G) := by
    have h := hG.contDiff.continuous_fderiv (by simp)
    exact (((ContinuousLinearMap.smulRightL ℝ (ℂ × ℂ) ℂ).flip (1 : ℂ)).continuous.comp
      (h.clm_comp continuous_const)).add continuous_const
  have hsnd : MapsTo (Prod.snd : ℝ × Slice → Slice) (Icc 0 1 ×ˢ window G) (window G) :=
    fun p hp => hp.2
  have k₀ := h₀.comp continuousOn_snd hsnd
  have k₁ := h₁.comp continuousOn_snd hsnd
  have hc₀ := (hcc.comp continuous_snd).continuousOn.clm_apply k₀
  have hc₁ := (hcc.comp continuous_snd).continuousOn.clm_apply k₁
  have ht : ContinuousOn (Prod.fst : ℝ × Slice → ℝ) (Icc 0 1 ×ˢ window G) := continuousOn_fst
  refine ⟨H, ?_, fun t ht' => isTransverse_iff.2 fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
    fun t q hq hw => ?_⟩
  · refine (((continuousOn_const.sub ht).smul (k₀.sub (hsec _ hc₀))).add
      (ht.smul (k₁.sub (hsec _ hc₁)))).add (hsec _ ?_)
    exact (((continuousOn_const.sub ht).mul hc₀.norm).add (ht.mul hc₁.norm)).smul
      (continuous_angleDir.comp_continuousOn
        (((continuousOn_const.sub ht).mul (a₀.continuousOn.comp continuousOn_snd hsnd)).add
          (ht.mul (a₁.continuousOn.comp continuousOn_snd hsnd))))
  · rw [hcode t q hq]
    refine smul_ne_zero ?_ (angleDir_ne_zero _)
    have p₀ := norm_pos_iff.2 (isTransverse_iff.1 a₀.isTransverse q hq)
    have p₁ := norm_pos_iff.2 (isTransverse_iff.1 a₁.isTransverse q hq)
    rcases eq_or_lt_of_le ht'.1 with h | h
    · simpa [← h] using p₀.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht'.2]) p₀.le)
        (mul_pos h p₁)).ne'
  · simp [H, mid, c₀, -Complex.real_smul, hdir a₀ q hq]
  · simp [H, mid, c₁, -Complex.real_smul, hdir a₁ q hq]
  · obtain ⟨e, eθ⟩ := he q hq hw
    have em : mid t q = c₀ q := by
      simp only [mid, c₁, ← e, ← eθ]
      rw [← add_mul, sub_add_cancel, one_mul, ← add_mul, sub_add_cancel, one_mul]
      exact hdir a₀ q hq
    simp only [H, em, c₁, c₀, ← e]
    rw [← add_smul, sub_add_cancel, one_smul, sub_add_cancel]

/-- A field with the angle `θ`. -/
def turnVector (G : Slice → ℝ) (θ : Slice → ℝ) (q : Slice) : ℂ × ℂ :=
  lift (Real.sin (θ q) • gradient G q) +
    (Real.cos (θ q) * fderiv ℝ G q (gradient G q)) • normalVec

theorem code_turnVector (G : Slice → ℝ) (θ : Slice → ℝ) (q : Slice) :
    code G q (turnVector G θ q) = fderiv ℝ G q (gradient G q) • angleDir (θ q) := by
  rw [code_apply, turnVector, proj_add_normalVec, height_add_normalVec, proj_lift, height_lift,
    map_smul, angleDir]
  apply Complex.ext <;> simp [mul_comm]

/-- The weight of the edges. -/
def edgeWeight (u : ℝ) : ℝ :=
  fall (101 / 100) (1 / 200) u + rise (224 / 100) (1 / 200) u

theorem edgeWeight_mem_Icc (u : ℝ) : edgeWeight u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := fall_mem_Icc (b := 101 / 100) (w := 1 / 200) (u := u)
  obtain ⟨c, d⟩ := rise_mem_Icc (a := 224 / 100) (w := 1 / 200) (u := u)
  refine ⟨add_nonneg a c, ?_⟩
  rcases le_total u 2 with h | h
  · rw [edgeWeight, rise_eq_zero (by norm_num) (by linarith), add_zero]
    exact b
  · rw [edgeWeight, fall_eq_zero (by norm_num) (by linarith), zero_add]
    exact d

theorem edgeWeight_eq_one {u : ℝ} (h : u = 1 ∨ u = 9 / 4) : edgeWeight u = 1 := by
  rcases h with rfl | rfl
  · rw [edgeWeight, rise_eq_zero (by norm_num) (by norm_num), add_zero,
      fall_eq_one (by norm_num) (by norm_num)]
  · rw [edgeWeight, fall_eq_zero (by norm_num) (by norm_num), zero_add,
      rise_eq_one (by norm_num) (by norm_num)]

theorem edgeWeight_eq_zero {u : ℝ} (h₁ : 101 / 100 ≤ u) (h₂ : u ≤ 224 / 100) :
    edgeWeight u = 0 := by
  rw [edgeWeight, fall_eq_zero (by norm_num) h₁, rise_eq_zero (by norm_num) h₂, add_zero]

/-- The field with the angle `θ` which on the edges is `V` in the disc. -/
def sheetField (V : ℝ → ℂ) (G : Slice → ℝ) (θ : Slice → ℝ) (q : Slice) : ℂ × ℂ :=
  (1 - edgeWeight (‖q.1‖ ^ 2)) • turnVector G θ q + edgeWeight (‖q.1‖ ^ 2) • ((0 : ℂ), V q.2)

theorem contDiff_sheetField {V : ℝ → ℂ} {G θ : Slice → ℝ} (hV : ContDiff ℝ ∞ V)
    (hG : ContDiff ℝ ∞ G) (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (sheetField V G θ) := by
  have hw : ContDiff ℝ ∞ fun q : Slice => edgeWeight (‖q.1‖ ^ 2) :=
    (contDiff_fall.add contDiff_rise).comp ((contDiff_norm_sq ℝ).comp contDiff_fst)
  exact ((contDiff_const.sub hw).smul ((lift.contDiff.comp
    ((Real.contDiff_sin.comp hθ).smul (contDiff_gradient hG))).add
      (((Real.contDiff_cos.comp hθ).mul (contDiff_fderiv_gradient hG)).smul contDiff_const))).add
        (hw.smul (contDiff_const.prodMk (hV.comp contDiff_snd)))

/-- On the edges the field is `V`. -/
theorem sheetField_edge {V : ℝ → ℂ} {G θ : Slice → ℝ} {q : Slice} (h : windowFun q = 0) :
    sheetField V G θ q = ((0 : ℂ), V q.2) := by
  have hu : ‖q.1‖ ^ 2 = 1 ∨ ‖q.1‖ ^ 2 = 9 / 4 := by
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [sheetField, edgeWeight_eq_one hu, sub_self, zero_smul, zero_add, one_smul]

/-- Where the weight is positive the angle must be that of `V`. -/
theorem hasAngle_sheetField {V : ℝ → ℂ} {G θ : Slice → ℝ} (hG : IsSheet G)
    (hθ : ContinuousOn θ (window G))
    (hV : ∀ q ∈ window G, edgeWeight (‖q.1‖ ^ 2) ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ code G q ((0 : ℂ), V q.2) = c • angleDir (θ q)) :
    HasAngle G (sheetField V G θ) θ := by
  refine ⟨hθ, fun q hq => ?_⟩
  have hg := fderiv_gradient_pos (hG.regular q hq.1)
  obtain ⟨w0, w1⟩ := edgeWeight_mem_Icc (‖q.1‖ ^ 2)
  set w := edgeWeight (‖q.1‖ ^ 2) with hw
  rcases eq_or_ne w 0 with h | h
  · exact ⟨_, hg, by simp [sheetField, ← hw, h, code_turnVector]⟩
  · obtain ⟨c, hc, e⟩ := hV q hq (by rwa [← hw])
    refine ⟨(1 - w) * fderiv ℝ G q (gradient G q) + w * c,
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hg.le)
        (mul_pos (lt_of_le_of_ne w0 (Ne.symm h)) hc), ?_⟩
    rw [sheetField, map_add, map_smul, map_smul, code_turnVector, e, ← hw, smul_smul, smul_smul,
      ← add_smul]

end Lasagna.TwistModel

end
