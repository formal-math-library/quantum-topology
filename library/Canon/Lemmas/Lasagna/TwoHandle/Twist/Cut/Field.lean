/-
The field of the sheets with a tube is nowhere tangent.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.BornBand
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Sheets

/-!
# The field of the cut

A base of the cut is a strand at `-1` and a band between the lanes `0` and `1`, both straight
where `bump > 5/8`.  With the tube put in, the field is the one of the model on the tube, and off
it the parallel one on the band and the turning one on the strand; it is nowhere tangent.

## Main results

* `Lasagna.TwistModel.code_cutField_tube`: the code on the tube, from that of the model.
* `Lasagna.TwistModel.cutField_eq_base`: the field off the tube.
* `Lasagna.TwistModel.isTransverse_cutField`, `Lasagna.TwistModel.contDiff_cutField`.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}

/-! ### The vectors at the lanes -/

theorem laneVec_ne_zero (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) (x : ℝ) : laneVec Φ x ≠ 0 := fun e => by
  have h := fderiv_laneVec hΦ x
  rw [e, map_zero] at h
  exact Complex.I_ne_zero h.symm

theorem contDiff_laneVec (hΦ : ContDiff ℝ ∞ Φ) (hd : ∀ z, (fderiv ℝ Φ z).det ≠ 0) :
    ContDiff ℝ ∞ (laneVec Φ) := by
  have hinv : ∀ x : ℝ, laneVec Φ x = (fderiv ℝ Φ x).inverse Complex.I := fun x => by
    set e := (LinearMap.equivOfDetNeZero _ (hd x)).toContinuousLinearEquiv
    have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ Φ x := ContinuousLinearMap.ext fun _ => rfl
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.injective (((fderiv_laneVec hd x)).trans (e.apply_symm_apply Complex.I).symm)
  rw [funext hinv]
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set e := (LinearMap.equivOfDetNeZero _ (hd x)).toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ Φ x := ContinuousLinearMap.ext fun _ => rfl
  have h1 : ContDiffAt ℝ ∞ (fun y : ℝ => fderiv ℝ Φ y) x :=
    (((hΦ.fderiv_right (m := ∞) le_rfl)).comp Complex.ofRealCLM.contDiff).contDiffAt
  have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ Φ (x : ℂ)) :=
    he ▸ contDiffAt_map_inverse e
  exact (h2.comp x h1).clm_apply contDiffAt_const

/-- Half way along the band the vector leaves the slice. -/
theorem im_laneVec_half_ne_zero (hΦ : IsPairChart a Φ) : (laneVec Φ (1 / 2)).im ≠ 0 := fun h0 => by
  set V := laneVec Φ (1 / 2) with hV
  have h := fderiv_laneVec hΦ.det_ne (1 / 2)
  obtain ⟨α, c, b, hc, -, h1, -⟩ :=
    exists_fderiv_pairCoord (k := k) (i := a.1) (d := a.direction) ((1 / 2 : ℝ) : ℂ)
  have hline : ∀ f : ℂ → ℂ, Differentiable ℝ f → HasDerivAt (fun t : ℝ => f t)
      (fderiv ℝ f ((1 / 2 : ℝ) : ℂ) 1) (1 / 2) := fun f hf =>
    ((hf _).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
      (((hasDerivAt_id (1 / 2 : ℝ))).ofReal_comp)).congr_deriv (by simp)
  have hP : fderiv ℝ Φ ((1 / 2 : ℝ) : ℂ) 1 =
      fderiv ℝ (pairCoord k a.1 a.direction) ((1 / 2 : ℝ) : ℂ) 1 := by
    refine (hline _ (hΦ.contDiff.differentiable (by simp))).unique
      ((hline _ (contDiff_pairCoord.differentiable (by simp))).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    rw [pairCoord_ofReal a.direction_eq ht.1.le ht.2.le, hΦ.apply_ofReal t ⟨ht.1.le, ht.2.le⟩]
  rw [← hV, show V = V.re • (1 : ℂ) from Complex.ext (by simp) (by simp [h0]), map_smul, hP, h1,
    Complex.ofReal_re, pairArg_half, show Real.pi * (1 / 2) = Real.pi / 2 by ring] at h
  have hre : V.re * (a.direction * c) = 0 := by
    have := congrArg Complex.re h
    simp only [Complex.smul_re, smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.I_re] at this
    linear_combination this
  have hVre : V.re = 0 := (mul_eq_zero.1 hre).resolve_right
    (mul_ne_zero (by rcases a.direction_eq with e | e <;> rw [e] <;> norm_num) hc.ne')
  exact laneVec_ne_zero hΦ.det_ne (1 / 2) (Complex.ext hVre h0)

/-! ### The bases -/

/-- A base of the cut: the strand at `-1` and a band between `0` and `1`, straight about the
tube. -/
structure IsCutBase (B : Slice → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ B
  /-- Straight lanes about the tube. -/
  eq_cubic : ∀ q : Slice, 5 / 8 < bump q.1 → B q = q.2 ^ 3 - q.2
  /-- Along each line a strand times a band, the band ending before the strand is straightened. -/
  split : ∀ w : ℂ, ∃ e ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 ≤ r ∧ (0 < e → 2 ≤ r) ∧ ∀ x : ℝ,
    B (w, x) = (x + 1) * ((1 - e) * (x * (x - 1) + r) + e * ((x + 1) ^ 2 + 1))

theorem isCutBase_bornFn : IsCutBase bornFn where
  contDiff := contDiff_bornFn
  eq_cubic q h := bornFn_of_low (norm_sq_le_of_bump h.le)
  split w := by
    refine ⟨rise (43 / 20) (7 / 100) (‖w‖ ^ 2), rise_mem_Icc, bornTerm (‖w‖ ^ 2),
      bornTerm_nonneg _, fun h => two_le_bornTerm ?_, fun x => by rw [bornFn]; ring⟩
    by_contra hc
    exact h.ne' (rise_eq_zero (by norm_num) (by linarith))

theorem isCutBase_fingerFn : IsCutBase fingerFn where
  contDiff := contDiff_fingerFn
  eq_cubic q h := fingerFn_of_high h.le
  split w := ⟨0, ⟨le_rfl, zero_le_one⟩, fingerTerm w, (fingerTerm_mem_Icc w).1,
    fun h => absurd h (lt_irrefl 0), fun x => by rw [fingerFn]; ring⟩

/-- The differential across the lanes from the derivative along them. -/
theorem fderiv_line {G : Slice → ℝ} (hG : ContDiff ℝ ∞ G) {q : Slice} {c : ℝ} {f : ℝ → ℝ}
    (hf : (fun x => G (q.1, x)) = f) (h : HasDerivAt f c q.2) :
    fderiv ℝ G q ((0 : ℂ), (1 : ℝ)) = c :=
  ((hG.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl).unique
      (show HasDerivAt (fun x => G (q.1, x)) c q.2 from hf ▸ h)

/-- The code of a vector at a lane. -/
theorem code_vertical (G : Slice → ℝ) (q : Slice) (z : ℂ) :
    code G q ((0 : ℂ), z) = ⟨fderiv ℝ G q ((0 : ℂ), (1 : ℝ)) * z.re, z.im⟩ := by
  rw [code_apply]
  have e : proj ((0 : ℂ), z) = z.re • (((0 : ℂ), (1 : ℝ)) : Slice) := by simp [proj]
  rw [e, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The zeros of a function which is the base along their line: the strand, where it increases,
and the band, where the slope has the sign of `2x - 1` and vanishes only at `1/2`. -/
theorem IsCutBase.line_cases {B G : Slice → ℝ} (hB : IsCutBase B) (hG : ContDiff ℝ ∞ G)
    {q : Slice}
    (hGB : ∀ x : ℝ, G (q.1, x) = B (q.1, x)) (h : G q = 0) :
    (q.2 = -1 ∧ 0 < fderiv ℝ G q ((0 : ℂ), (1 : ℝ))) ∨
      (q.2 ∈ Icc (0 : ℝ) 1 ∧ (fderiv ℝ G q ((0 : ℂ), (1 : ℝ)) = 0 → q.2 = 1 / 2) ∧
        0 ≤ fderiv ℝ G q ((0 : ℂ), (1 : ℝ)) * (2 * q.2 - 1)) := by
  obtain ⟨e, ⟨e0, e1⟩, r, r0, r2, heq⟩ := hB.split q.1
  have hline : (fun x : ℝ => G (q.1, x)) =
      fun x => (x + 1) * ((1 - e) * (x * (x - 1) + r) + e * ((x + 1) ^ 2 + 1)) :=
    funext fun x => by rw [hGB, heq]
  have hd := fderiv_line hG hline (((hasDerivAt_id q.2).add_const 1).mul
    (((((hasDerivAt_id q.2).mul ((hasDerivAt_id q.2).sub_const 1)).add_const r).const_mul
      (1 - e)).add (((((hasDerivAt_id q.2).add_const 1).pow 2).add_const 1).const_mul e)))
  rw [show q = (q.1, q.2) from rfl, hGB, heq] at h
  rw [hd]
  simp only [id_eq]
  rcases mul_eq_zero.1 h with hx | hx
  · refine Or.inl ⟨by linarith, ?_⟩
    rw [show q.2 = -1 by linarith]
    norm_num
    nlinarith
  · have he : e = 0 := by
      by_contra hne
      have hep := lt_of_le_of_ne e0 (Ne.symm hne)
      have := r2 hep
      nlinarith [mul_pos hep (show 0 < (q.2 + 1) ^ 2 + 1 by positivity),
        mul_nonneg (sub_nonneg.2 e1) (show 0 ≤ q.2 * (q.2 - 1) + r by
          nlinarith [sq_nonneg (q.2 - 1 / 2)])]
    subst he
    have hx' : q.2 * (q.2 - 1) + r = 0 := by linear_combination hx
    refine Or.inr ⟨⟨?_, ?_⟩, fun hz => ?_, ?_⟩
    · nlinarith
    · nlinarith
    rotate_left
    · have hx0 : 0 ≤ q.2 := by nlinarith
      refine (mul_nonneg (show 0 ≤ q.2 + 1 by linarith) (sq_nonneg (2 * q.2 - 1))).trans_eq ?_
      linear_combination (1 - 2 * q.2) * hx'
    · norm_num at hz
      have hz' : (q.2 + 1) * (2 * q.2 - 1) = 0 := by linear_combination hz - hx'
      rcases mul_eq_zero.1 hz' with hz1 | hz1
      · exfalso; nlinarith
      · linarith

/-- The zeros off the tube: the strand, where the sheet increases, and the band, where the slope
has the sign of `2x - 1` and vanishes only at `1/2`. -/
theorem IsCutBase.zero_cases {B : Slice → ℝ} (hB : IsCutBase B) {q : Slice}
    (h : sheetOver B tubeProfile 1 q = 0) (hout : 3 / 4 < bump q.1 → 7 / 10 < q.2) :
    ((q.2 = -1 ∧ 0 < fderiv ℝ (sheetOver B tubeProfile 1) q ((0 : ℂ), (1 : ℝ))) ∨
      (q.2 ∈ Icc (0 : ℝ) 1 ∧
        (fderiv ℝ (sheetOver B tubeProfile 1) q ((0 : ℂ), (1 : ℝ)) = 0 → q.2 = 1 / 2) ∧
        0 ≤ fderiv ℝ (sheetOver B tubeProfile 1) q ((0 : ℂ), (1 : ℝ)) * (2 * q.2 - 1))) ∧
    (5 / 8 < bump q.1 → q.2 = -1 ∨ q.2 = 0 ∨ q.2 = 1) ∧
    (3 / 4 < bump q.1 → q.2 = 1) := by
  have hR := isNeckProfile_tubeProfile
  have hG := contDiff_sheetOver hB.contDiff hR.contDiff 1
  rcases le_or_gt (bump q.1) (5 / 8) with hlow | hlow
  · exact ⟨hB.line_cases hG (fun x => sheetOver_of_le (q := (q.1, x)) hlow) h,
      fun hc => absurd hc (by linarith), fun hc => absurd hc (by linarith)⟩
  obtain ⟨k0, k1⟩ := cutWeight_mem_Icc q.1
  rcases le_or_gt (bump q.1) (3 / 4) with hmid | hmid
  · suffices hs : (q.2 = -1 ∧ 0 < fderiv ℝ (sheetOver B tubeProfile 1) q ((0 : ℂ), (1 : ℝ))) ∨
        ((q.2 = 0 ∨ q.2 = 1) ∧
          0 < fderiv ℝ (sheetOver B tubeProfile 1) q ((0 : ℂ), (1 : ℝ)) * (2 * q.2 - 1)) by
      rcases hs with ⟨hx, hpos⟩ | ⟨hx, hne⟩
      · exact ⟨Or.inl ⟨hx, hpos⟩, fun _ => Or.inl hx, fun hc => absurd hc (by linarith)⟩
      · refine ⟨Or.inr ⟨?_, fun hz => absurd hz (left_ne_zero_of_mul hne.ne'), hne.le⟩,
          fun _ => Or.inr hx, fun hc => absurd hc (by linarith)⟩
        rcases hx with hx | hx <;> rw [hx] <;> norm_num
    have hline : (fun x : ℝ => sheetOver B tubeProfile 1 (q.1, x)) = fun x => (x - 1) *
        ((1 - cutWeight q.1) * (x * (x + 1)) +
          cutWeight q.1 * (tubeProfile (3 * x + 3 / 2) - 1)) := funext fun x => by
      rw [sheetOver, hB.eq_cubic (q.1, x) hlow, neckBump_eq_zero (by linarith)]
      ring
    have hRd : HasDerivAt (fun x => tubeProfile (3 * x + 3 / 2))
        (deriv tubeProfile (3 * q.2 + 3 / 2) * (3 * 1)) q.2 :=
      (hR.contDiff.differentiable (by simp) _).hasDerivAt.comp q.2
        (((hasDerivAt_id q.2).const_mul 3).add_const (3 / 2))
    have hd := fderiv_line hG hline (((hasDerivAt_id q.2).sub_const 1).mul
      ((((hasDerivAt_id q.2).mul ((hasDerivAt_id q.2).add_const 1)).const_mul
        (1 - cutWeight q.1)).add ((hRd.sub_const 1).const_mul (cutWeight q.1))))
    have h' : (q.2 - 1) * ((1 - cutWeight q.1) * (q.2 * (q.2 + 1)) +
        cutWeight q.1 * (tubeProfile (3 * q.2 + 3 / 2) - 1)) = 0 :=
      (congrFun hline q.2).symm.trans h
    rw [hd]
    simp only [id_eq]
    set k := cutWeight q.1
    have hmix : ∀ A C : ℝ, 0 < A → 0 < C → 0 < (1 - k) * A + k * C := fun A C hA hC => by
      rcases eq_or_lt_of_le k0 with e | e
      · rw [← e]; linarith
      · nlinarith [mul_pos e hC, mul_nonneg (sub_nonneg.2 k1) hA.le]
    rcases mul_eq_zero.1 h' with hx | hx
    · refine Or.inr ⟨Or.inr (by linarith), ?_⟩
      rw [show q.2 = 1 by linarith]
      norm_num
      have := hmix 2 (tubeProfile (9 / 2) - 1) two_pos
        (by linarith [hR.one_lt (X := 9 / 2) (by norm_num)])
      linarith
    · have habs : |3 * q.2 + 3 / 2| = 3 / 2 := by
        set X := 3 * q.2 + 3 / 2 with hX
        rw [show q.2 * (q.2 + 1) = (|X| ^ 2 - 9 / 4) / 9 by rw [hX, sq_abs]; ring] at hx
        rcases lt_trichotomy |X| (3 / 2) with hl | hl | hl
        · have := hmix (-((|X| ^ 2 - 9 / 4) / 9)) (1 - tubeProfile X)
            (by nlinarith [abs_nonneg X]) (by linarith [hR.lt_one_of_lt hl])
          linarith
        · exact hl
        · have := hmix ((|X| ^ 2 - 9 / 4) / 9) (tubeProfile X - 1) (by nlinarith)
            (by linarith [hR.one_lt hl])
          linarith
      rw [(hR.hasDerivAt (X := 3 * q.2 + 3 / 2) (by rw [habs]; norm_num)).deriv, habs,
        hR.eq_one habs]
      have := hmix 1 6 one_pos (by norm_num)
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).1 habs with e | e
      · refine Or.inr ⟨Or.inl (by linarith), ?_⟩
        rw [show q.2 = 0 by linarith]
        norm_num
        linarith
      · refine Or.inl ⟨by linarith, ?_⟩
        rw [show q.2 = -1 by linarith]
        norm_num
        linarith
  · have hx := hout hmid
    have hline : (fun x : ℝ => sheetOver B tubeProfile 1 (q.1, x)) = fun x =>
        (x - 1) * (tubeProfile (3 * x + 3 / 2) - 1 + 1 * neckBump q.1) :=
      funext fun x => sheetOver_of_ge (q := (q.1, x)) hmid.le
    have hK : 0 < tubeProfile (3 * q.2 + 3 / 2) - 1 + 1 * neckBump q.1 := by
      have := (neckBump_mem_Icc q.1).1
      have := hR.one_lt (X := 3 * q.2 + 3 / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      linarith
    have hone : q.2 = 1 := by
      have := (mul_eq_zero.1 ((congrFun hline q.2).symm.trans h)).resolve_right hK.ne'
      linarith
    have hRd : HasDerivAt (fun x => tubeProfile (3 * x + 3 / 2))
        (deriv tubeProfile (3 * q.2 + 3 / 2) * (3 * 1)) q.2 :=
      (hR.contDiff.differentiable (by simp) _).hasDerivAt.comp q.2
        (((hasDerivAt_id q.2).const_mul 3).add_const (3 / 2))
    have hd := fderiv_line hG hline (((hasDerivAt_id q.2).sub_const 1).mul
      ((hRd.sub_const 1).add_const (1 * neckBump q.1)))
    refine ⟨Or.inr ⟨?_, fun hz => ?_, ?_⟩, fun _ => Or.inr (Or.inr hone), fun _ => hone⟩
    · rw [hone]; norm_num
    rotate_left
    · rw [hd]
      simp only [id_eq]
      rw [hone] at hK ⊢
      norm_num at hK ⊢
      linarith
    · rw [hd] at hz
      simp only [id_eq] at hz
      rw [hone] at hz hK
      norm_num at hz hK
      linarith

/-! ### The model on the tube -/

/-- **The code of the model's field.** -/
theorem code_modelField {θ : Bool → ℝ} {v : Bool → ℂ} (hv : HasSideAngles θ v) {y : Slice}
    (h0 : modelFn tubeProfile 1 y = 0) (hreg : fderiv ℝ (modelFn tubeProfile 1) y ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ code (modelFn tubeProfile 1) y (modelField θ v y) =
      c • angleDir (modelAngle θ y) := by
  have hpos := fderiv_gradient_pos hreg
  set ρ := rise (1 / 4) (1 / 20) (‖y.1‖ ^ 2) with hρ
  rw [modelField, map_add, map_smul, map_smul, code_turnVector, ← hρ]
  rcases le_or_gt (‖y.1‖ ^ 2) (1 / 4) with hy | hy
  · refine ⟨_, hpos, ?_⟩
    rw [hρ, rise_eq_zero (by norm_num) hy, sub_zero, one_smul, zero_smul, add_zero]
  have he : modelFn tubeProfile 1 =ᶠ[𝓝 y] fun z => 1 - tubeProfile (4 * z.2) := by
    filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hy)] with z hz
    have hz' : 1 / 4 < ‖z.1‖ ^ 2 := hz
    rw [modelFn, capFun, rise_eq_zero (by norm_num) (by linarith)]
    ring
  have hR := isNeckProfile_tubeProfile
  have h1 : tubeProfile (4 * y.2) = 1 := by
    rw [he.self_of_nhds] at h0
    linarith
  have habs : |4 * y.2| = 3 / 2 := by
    rcases lt_trichotomy |4 * y.2| (3 / 2) with h | h | h
    · exact absurd h1 (hR.lt_one_of_lt h).ne
    · exact h
    · exact absurd h1 (hR.one_lt h).ne'
  have hd := fderiv_of_eventuallyEq_snd (f := fun x => 1 - tubeProfile (4 * x)) he
    (((hR.hasDerivAt (X := 4 * y.2) (by rw [habs]; norm_num)).comp y.2
      ((hasDerivAt_id y.2).const_mul 4)).const_sub 1)
  obtain ⟨β, hβ⟩ : ∃ β : Bool, y.2 = if β then 3 / 8 else -3 / 8 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).1 habs with e | e
    · exact ⟨true, by simp only [if_true]; linarith⟩
    · exact ⟨false, by simp only [Bool.false_eq_true, if_false]; linarith⟩
  obtain ⟨c, hc, hcv⟩ := hv β
  have hA : modelAngle θ y = θ β := by
    cases β <;> simp only [modelAngle, hβ, Bool.false_eq_true, if_false, if_true] <;> ring
  have hs : code (modelFn tubeProfile 1) y ((0 : ℂ), sideVec v y.2) = c • angleDir (θ β) := by
    rw [code_vertical, hd, ← hcv, habs]
    cases β <;> simp only [sideVec, hβ, Bool.false_eq_true, if_false, if_true] <;>
      apply Complex.ext <;> norm_num
  rw [hs, hA, smul_smul, smul_smul, ← add_smul]
  refine ⟨_, ?_, rfl⟩
  obtain ⟨r0, r1⟩ := rise_mem_Icc (a := 1 / 4) (w := 1 / 20) (u := ‖y.1‖ ^ 2)
  rcases eq_or_lt_of_le r0 with e | e
  · rw [hρ, ← e]; simpa using hpos
  · rw [hρ]; nlinarith [mul_pos e hc, mul_nonneg (sub_nonneg.2 r1) hpos.le]

theorem contDiff_modelFn_tube : ContDiff ℝ ∞ (modelFn tubeProfile 1) :=
  (contDiff_const.sub (isNeckProfile_tubeProfile.contDiff.comp
    (contDiff_const.mul contDiff_snd))).sub (contDiff_const.mul
      ((contDiff_id.mul contDiff_rise).comp (contDiff_const.sub
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)))))

/-- The differential of the chart's inverse undoes that of the chart. -/
theorem fderiv_neckCoord_fderiv_neckPoint {y : ℂ} (hy : ‖y‖ < 3 / 2) (v : ℂ) :
    fderiv ℝ neckCoord (neckPoint y) (fderiv ℝ neckPoint y v) = v := by
  have h1 := ((contDiffAt_neckCoord_neckPoint hy).differentiableAt (by simp)).hasFDerivAt.comp y
    ((contDiffAt_neckPoint hy).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (neckCoord ∘ neckPoint) (ContinuousLinearMap.id ℝ ℂ) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq (eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) fun x hx =>
        neckCoord_neckPoint (mem_ball_zero_iff.1 hx))
  exact DFunLike.congr_fun (h1.unique h2) v

/-- About the middle the sheet is the model in the chart. -/
theorem sheetOver_eventuallyEq_model {B : Slice → ℝ} {R : ℝ → ℝ} {τ : ℝ} {q : Slice}
    (h : 3 / 4 < bump q.1) : sheetOver B R τ =ᶠ[𝓝 q] fun y =>
      (1 - y.2) * modelFn R τ (neckCoord y.1, 3 / 4 * (y.2 + 1 / 2)) := by
  filter_upwards [(contDiff_bump.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds h)] with y hy
  have hy' : 3 / 4 < bump y.1 := hy
  obtain ⟨hp, -, hs⟩ := neckPoint_neckCoord (show 3 / 5 < bump y.1 by linarith)
  rw [sheetOver_of_ge hy'.le, modelFn, ← neckBump_neckPoint hs.le, hp]
  ring_nf

variable {B : Slice → ℝ} {ε : ℝ} {θ : Bool → ℝ} {p n : ℤ}

/-- **The code on the tube.** -/
theorem code_cutField_tube (hG : IsSheet (sheetOver B tubeProfile 1))
    (hv : HasSideAngles θ (cutVec Φ ε)) {q : Slice} (h : sheetOver B tubeProfile 1 q = 0)
    (hb : 3 / 4 < bump q.1) (hx : q.2 ≤ 7 / 10) :
    ∃ c : ℝ, 0 < c ∧ code (sheetOver B tubeProfile 1) q (cutField Φ ε θ p n q) =
      c • (⟨(1 - q.2) * Real.sin (modelAngle θ (neckCoord q.1, 3 / 4 * (q.2 + 1 / 2))),
        ε * Real.cos (modelAngle θ (neckCoord q.1, 3 / 4 * (q.2 + 1 / 2)))⟩ : ℂ) := by
  obtain ⟨hp, -, hs⟩ := neckPoint_neckCoord (show 3 / 5 < bump q.1 by linarith)
  have hy : ‖neckCoord q.1‖ < 3 / 2 := by nlinarith [norm_nonneg (neckCoord q.1)]
  set y : Slice := (neckCoord q.1, 3 / 4 * (q.2 + 1 / 2)) with hy'
  set M := modelFn tubeProfile 1
  have hM0 : M y = 0 := by
    rw [(sheetOver_eventuallyEq_model hb).self_of_nhds] at h
    exact (mul_eq_zero.1 h).resolve_left (by linarith)
  have hMd : DifferentiableAt ℝ M y :=
    (contDiff_modelFn_tube.differentiable (by simp)) y
  have hL : HasFDerivAt (fun z : Slice => ((neckCoord z.1, 3 / 4 * (z.2 + 1 / 2)) : Slice))
      (((fderiv ℝ neckCoord q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        ((3 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
    (((contDiffAt_neckCoord (show 3 / 5 < bump q.1 by linarith)).differentiableAt
      (by simp)).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
        ((hasFDerivAt_snd.add_const (1 / 2)).const_mul (3 / 4))
  have hF := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub 1).mul (hMd.hasFDerivAt.comp q hL)
  have hd : ∀ v : Slice, fderiv ℝ (sheetOver B tubeProfile 1) q v =
      (1 - q.2) * fderiv ℝ M y (fderiv ℝ neckCoord q.1 v.1, 3 / 4 * v.2) := fun v => by
    rw [(hF.congr_of_eventuallyEq (sheetOver_eventuallyEq_model hb)).fderiv]
    simp [M, hy'] at hM0 ⊢
    rw [hM0]
    simp
  have hreg : fderiv ℝ M y ≠ 0 := fun e => hG.regular q h
    (ContinuousLinearMap.ext fun v => by simp [hd, e])
  obtain ⟨c, hc, hcode⟩ := code_modelField hv hM0 hreg
  refine ⟨c, hc, ?_⟩
  have hμ : cutWeight q.1 * fall (9 / 10) (1 / 5) q.2 = 1 := by
    rw [cutWeight_eq_one hb.le, fall_eq_one (by norm_num) (by linarith), mul_one]
  rw [cutField, hμ, sub_self, zero_smul, zero_add, one_smul, code_apply, hd]
  rw [code_apply] at hcode
  have h1 := congrArg Complex.re hcode
  have h2 := congrArg Complex.im hcode
  simp [angleDir] at h1 h2
  set X := modelField θ (cutVec Φ ε) y with hX
  have e : fderiv ℝ neckCoord q.1 (fderiv ℝ neckPoint (neckCoord q.1) X.1) = X.1 := by
    have := fderiv_neckCoord_fderiv_neckPoint hy X.1
    rwa [hp] at this
  apply Complex.ext
  · simp only [pushModel, ← hy', ← hX, proj]
    simp [e]
    rw [show (3 / 4 : ℝ) * (4 / 3 * X.2.re) = X.2.re by ring]
    change fderiv ℝ M y (X.1, X.2.re) = _ at h1
    rw [h1]
    ring
  · simp only [pushModel, ← hy', ← hX, height]
    simp
    simp [height] at h2
    rw [h2]
    ring

/-- On a lane away from the waist the field is the parallel and turning one. -/
theorem cutField_lane (hε : ε = 1 ∨ ε = -1) {q : Slice} (hb : 5 / 8 < bump q.1)
    (hu : 3 / 10 ≤ ‖neckCoord q.1‖ ^ 2) (hx : q.2 = -1 ∨ q.2 = 0) :
    cutField Φ ε θ p n q = cutBaseField Φ p n q := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  suffices hpb : pushModel Φ ε θ q = cutBaseField Φ p n q by
    rw [cutField, hpb, ← add_smul, sub_add_cancel, one_smul]
  have hr : rise (1 / 4) (1 / 20) (‖neckCoord q.1‖ ^ 2) = 1 :=
    rise_eq_one (by norm_num) (by linarith)
  have hm : modelField θ (cutVec Φ ε) (neckCoord q.1, 3 / 4 * (q.2 + 1 / 2)) =
      ((0 : ℂ), sideVec (cutVec Φ ε) (3 / 4 * (q.2 + 1 / 2))) := by
    simp only [modelField, hr, sub_self, zero_smul, zero_add, one_smul]
  simp only [pushModel, hm, map_zero, cutBaseField]
  refine Prod.ext rfl ?_
  rcases hx with e | e
  · rw [e, rise_eq_zero (by norm_num) (by norm_num), strandVec,
      rise_eq_one (by norm_num) (by linarith)]
    apply Complex.ext <;> simp [sideVec, cutVec, angleDir] <;> norm_num [hεε]
  · rw [e, rise_eq_one (by norm_num) (by norm_num)]
    apply Complex.ext <;> simp [sideVec, cutVec] <;> norm_num
    · ring
    · rw [← mul_assoc, hεε, one_mul]

/-- **Off the tube the field is the parallel and turning one.** -/
theorem cutField_eq_base (hB : IsCutBase B) (hε : ε = 1 ∨ ε = -1) {q : Slice}
    (h : sheetOver B tubeProfile 1 q = 0) (hout : 3 / 4 < bump q.1 → 7 / 10 < q.2) :
    cutField Φ ε θ p n q = cutBaseField Φ p n q := by
  obtain ⟨-, hlanes, hone⟩ := hB.zero_cases h hout
  rcases le_or_gt (bump q.1) (5 / 8) with hlow | hlow
  · rw [cutField, cutWeight_eq_zero hlow, zero_mul, sub_zero, one_smul, zero_smul, add_zero]
  by_cases hx1 : q.2 = 1
  · rw [cutField, hx1, fall_eq_zero (by norm_num) (by norm_num), mul_zero, sub_zero, one_smul,
      zero_smul, add_zero]
  have hmid : bump q.1 ≤ 3 / 4 := not_lt.1 fun hc => hx1 (hone hc)
  refine cutField_lane hε hlow ?_ ((hlanes hlow).imp_right fun h => h.resolve_right hx1)
  rw [(neckPoint_neckCoord (show 3 / 5 < bump q.1 by linarith)).2.1]
  linarith

theorem strandVec_ne_zero (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) (p n : ℤ) (w : ℂ) :
    strandVec Φ p n w ≠ 0 := by
  refine smul_ne_zero ?_ (angleDir_ne_zero _)
  obtain ⟨t0, t1⟩ := rise_mem_Icc (a := 1 / 4) (w := 1 / 4) (u := bump w)
  have hV := norm_pos_iff.2 (laneVec_ne_zero hΦ (-1))
  rcases eq_or_lt_of_le t0 with e | e
  · rw [← e]; simpa using hV.ne'
  · nlinarith [mul_nonneg (sub_nonneg.2 t1) hV.le]

/-- On the strand and on the band the turning and parallel field is not tangent. -/
theorem code_cutBaseField_ne_zero (hΦ : IsPairChart a Φ) {G : Slice → ℝ} {q : Slice}
    (h : (q.2 = -1 ∧ 0 < fderiv ℝ G q ((0 : ℂ), (1 : ℝ))) ∨
      (q.2 ∈ Icc (0 : ℝ) 1 ∧ (fderiv ℝ G q ((0 : ℂ), (1 : ℝ)) = 0 → q.2 = 1 / 2) ∧
        0 ≤ fderiv ℝ G q ((0 : ℂ), (1 : ℝ)) * (2 * q.2 - 1))) :
    code G q (cutBaseField Φ p n q) ≠ 0 := fun h0 => by
  rw [cutBaseField, code_vertical] at h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  obtain ⟨hx, hd⟩ | ⟨⟨hx0, -⟩, hd, -⟩ := h
  · rw [hx, rise_eq_zero (by norm_num) (by norm_num)] at hre him
    simp [hd.ne'] at hre him
    exact strandVec_ne_zero hΦ.det_ne p n q.1 (Complex.ext hre him)
  · rw [rise_eq_one (by norm_num) (by linarith)] at hre him
    simp at hre him
    rcases hre with hre | hre
    · exact im_laneVec_half_ne_zero hΦ (by rw [← hd hre]; exact him)
    · exact laneVec_ne_zero hΦ.det_ne q.2 (Complex.ext hre him)

/-- **The field is nowhere tangent.** -/
theorem isTransverse_cutField (hB : IsCutBase B) (hG : IsSheet (sheetOver B tubeProfile 1))
    (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1) (hv : HasSideAngles θ (cutVec Φ ε)) :
    IsTransverse (sheetOver B tubeProfile 1) (cutField Φ ε θ p n) := by
  refine isTransverse_iff.2 fun q hq h0 => ?_
  by_cases hout : 3 / 4 < bump q.1 → 7 / 10 < q.2
  · rw [cutField_eq_base hB hε hq.1 hout] at h0
    exact code_cutBaseField_ne_zero hΦ (hB.zero_cases hq.1 hout).1 h0
  · rw [Classical.not_imp, not_lt] at hout
    obtain ⟨c, hc, he⟩ := code_cutField_tube (p := p) (n := n) hG hv hq.1 hout.1 hout.2
    rw [he] at h0
    set A := modelAngle θ (neckCoord q.1, 3 / 4 * (q.2 + 1 / 2))
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [hc.ne', show (1 - q.2) ≠ 0 by linarith [hout.2]] at hre him
    have : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    simp [this] at him
    simpa [hre, him] using Real.sin_sq_add_cos_sq A

theorem contDiff_cutBaseField (hΦ : IsPairChart a Φ) (p n : ℤ) :
    ContDiff ℝ ∞ (cutBaseField Φ p n) := by
  have ht : ContDiff ℝ ∞ fun w : ℂ => rise (1 / 4) (1 / 4) (bump w) :=
    contDiff_rise.comp contDiff_bump
  have hf : ContDiff ℝ ∞ fun w : ℂ => fall (3 / 2) (1 / 4) (‖w‖ ^ 2) :=
    contDiff_fall.comp (contDiff_norm_sq ℝ)
  have hdir : ContDiff ℝ ∞ angleDir :=
    Complex.equivRealProdCLM.symm.contDiff.comp (Real.contDiff_sin.prodMk Real.contDiff_cos)
  have hs : ContDiff ℝ ∞ (strandVec Φ p n) :=
    (((contDiff_const.sub ht).mul contDiff_const).add ht).smul (hdir.comp
      ((contDiff_const.sub ht).mul (contDiff_const.add (contDiff_const.mul
        ((hf.mul contDiff_const).add ((contDiff_const.sub hf).mul contDiff_const))))))
  have hl : ContDiff ℝ ∞ fun y : Slice => rise (-(3 / 4)) (1 / 2) y.2 :=
    contDiff_rise.comp contDiff_snd
  exact contDiff_const.prodMk (((contDiff_const.sub hl).smul (hs.comp contDiff_fst)).add
    (hl.smul ((contDiff_laneVec hΦ.contDiff hΦ.det_ne).comp contDiff_snd)))

theorem contDiff_modelField (θ : Bool → ℝ) (v : Bool → ℂ) :
    ContDiff ℝ ∞ (modelField θ v) := by
  have hu : ContDiff ℝ ∞ fun y : Slice => ‖y.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have hM := contDiff_modelFn_tube
  have hA : ContDiff ℝ ∞ (modelAngle θ) :=
    ((contDiff_const.add (contDiff_const.mul contDiff_snd)).mul contDiff_const).add
      ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).mul contDiff_const)
  have hV : ContDiff ℝ ∞ fun y : Slice => sideVec v y.2 :=
    ((contDiff_const.add (contDiff_const.mul contDiff_snd)).smul contDiff_const).add
      ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).smul contDiff_const)
  have hr : ContDiff ℝ ∞ fun y : Slice => rise (1 / 4) (1 / 20) (‖y.1‖ ^ 2) :=
    contDiff_rise.comp hu
  exact ((contDiff_const.sub hr).smul ((lift.contDiff.comp ((Real.contDiff_sin.comp hA).smul
    (contDiff_gradient hM))).add (((Real.contDiff_cos.comp hA).mul
      (contDiff_fderiv_gradient hM)).smul contDiff_const))).add
        (hr.smul (contDiff_const.prodMk hV))

/-- **The field is smooth.** -/
theorem contDiff_cutField (hΦ : IsPairChart a Φ) (ε : ℝ) (θ : Bool → ℝ) (p n : ℤ) :
    ContDiff ℝ ∞ (cutField Φ ε θ p n) := by
  have hbase := contDiff_cutBaseField hΦ p n
  have hμ : ContDiff ℝ ∞ fun y : Slice => cutWeight y.1 * fall (9 / 10) (1 / 5) y.2 :=
    (contDiff_cutWeight.comp contDiff_fst).mul (contDiff_fall.comp contDiff_snd)
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge (bump q.1) (5 / 8) with hlow | hhigh
  · refine hbase.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_bump.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hlow)] with y hy
    rw [cutField, cutWeight_eq_zero (le_of_lt hy), zero_mul, sub_zero, one_smul, zero_smul,
      add_zero]
  · obtain ⟨hp, -, hs⟩ := neckPoint_neckCoord (show 3 / 5 < bump q.1 by linarith)
    have hy : ‖neckCoord q.1‖ < 3 / 2 := by nlinarith [norm_nonneg (neckCoord q.1)]
    have hc : ContDiffAt ℝ ∞ (fun y : Slice => neckCoord y.1) q :=
      (contDiffAt_neckCoord (show 3 / 5 < bump q.1 by linarith)).comp q contDiffAt_fst
    have hm : ContDiffAt ℝ ∞ (fun y : Slice =>
        modelField θ (cutVec Φ ε) (neckCoord y.1, 3 / 4 * (y.2 + 1 / 2))) q :=
      (contDiff_modelField θ (cutVec Φ ε)).contDiffAt.comp q
        (hc.prodMk (contDiffAt_const.mul (contDiffAt_snd.add contDiffAt_const)))
    have hJ : ContDiffAt ℝ ∞ (fun y : Slice => fderiv ℝ neckPoint (neckCoord y.1)) q :=
      ((contDiffAt_neckPoint hy).fderiv_right (m := ∞) le_rfl).comp q hc
    have hpush : ContDiffAt ℝ ∞ (pushModel Φ ε θ) q :=
      (hJ.clm_apply (contDiffAt_fst.comp q hm)).prodMk
        (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q
          ((contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp q
            (contDiffAt_snd.comp q hm))).prodMk (contDiffAt_const.mul
              (Complex.imCLM.contDiff.contDiffAt.comp q (contDiffAt_snd.comp q hm)))))
    exact ((contDiffAt_const.sub hμ.contDiffAt).smul hbase.contDiffAt).add
      (hμ.contDiffAt.smul hpush)

end Lasagna.TwistModel

end
