/-
The framing number of a string of a framed string link by the chords from the string to its
push-off.
-/
import Canon.Lemmas.Kontsevich.PushOff.ClosedPushOff
import Canon.Lemmas.Kontsevich.PushOff.Integrable
import Canon.Lemmas.Tangle.Linking

/-!
# The framing number by the chords to the push-off

The integrals of the forms of the chords from a string to its small push-off along the framing add
up to half of the framing number of the string.

## Main results

* `Kontsevich.PushOff.eventually_sum_integral_letterForm`: the sum of the integrals.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set Filter Topology MeasureTheory GaussLinking

variable {m : ℕ} {F : FramedTangleB m 0} {M : StringPicture m} {a b : Fin M.c → ℝ} {i : Fin m}
  {ε : ℝ} {x : Fin m → ℝ}

/-- The push-off of a string link along a horizontal framing gives push-offs of its strings. -/
theorem eventually_isPushOver (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (i : Fin m) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPushOver F.toTangleB i ε (planar F.arc i) (planar (pushed F ε) i) := by
  obtain ⟨c, hc, ε₀, hε₀, hsep⟩ := exists_le_norm_sub_pushed F
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (F.arcFrame_contDiff i).continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hB1 : 0 < (B + 1)⁻¹ := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hB1)] with ε hε
  have hε1 : |ε| < ε₀ := by
    rw [abs_of_pos hε.1]
    exact hε.2.trans_le (min_le_left _ _)
  have hε2 : ε * (B + 1) < 1 := by
    have := hε.2.trans_le (min_le_right _ _)
    rwa [lt_inv_comm₀ hε.1 (by positivity), inv_eq_one_div, lt_div_iff₀ hε.1, mul_comm] at this
  refine ⟨contDiff_infty.1 (TangleB.contDiff_planar F.toTangleB i) 1, ?_, fun s hs t ht hh he => ?_,
    fun s hs t ht => ?_, ?_, ?_⟩
  · rw [funext (planar_pushed F ε i)]
    exact (contDiff_infty.1 (TangleB.contDiff_planar F.toTangleB i) 1).add
      (contDiff_const.mul (contDiff_infty.1 (contDiff_planar_arcFrame F i) 1))
  · have h1 := hsep ε hε1 i i t ht s hs
    have h2 : F.arc i t = pushed F ε i s := Prod.ext (congrArg Complex.re he).symm
      (Prod.ext (congrArg Complex.im he).symm (hh.symm.trans (height_pushed hF ε i hs).symm))
    rw [h2, sub_self, norm_zero, abs_of_pos hε.1] at h1
    have h3 := mul_pos hc (add_pos_of_nonneg_of_pos (norm_nonneg (pushed F ε i s - F.arc i s)) hε.1)
    exact absurd h1 h3.not_ge
  · have h1 := (F.toTangleB.arc_snd_fst_mem_Ioo i hs).2
    have h2 := (F.toTangleB.arc_snd_fst_mem_Ioo i ht).1
    have h3 : |(F.arcFrame i s).2.1| ≤ B :=
      ((norm_fst_le (F.arcFrame i s).2).trans (norm_snd_le (F.arcFrame i s))).trans (hB s hs)
    have h4 : ε * (F.arcFrame i s).2.1 < 1 :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h3.trans (by linarith))) hε.1.le).trans_lt
        hε2
    change (F.arc i s).2.1 + ε * (F.arcFrame i s).2.1 - 3 < (F.arc i t).2.1
    linarith
  · rw [planar_pushed]
    have h1 : planar F.arcFrame i 0 = -Complex.I := by
      rw [planar, F.arcFrame_zero]
      apply Complex.ext <;> simp
    rw [h1, mul_neg, sub_eq_add_neg]
  · rw [planar_pushed]
    have h1 : planar F.arcFrame i 1 = -Complex.I := by
      rw [planar, F.arcFrame_one]
      apply Complex.ext <;> simp
    rw [h1, mul_neg, sub_eq_add_neg]

/-- The linking integral of a string with its push-off in terms of the vertical half-lines. -/
theorem IsPushOver.arcLinking_eq_vertical {T : TangleB m 0} {ζ ξ : ℝ → ℂ}
    (h : IsPushOver T i ε ζ ξ) (hT : T.IsStringLink x) (hε : 0 < ε) :
    arcLinking (0, -1, 0) (0, -1, 0) 1 (closeUp (-3) (stringCurve T i ξ 1)) (stringCurve T i ζ 1) =
      arcLinking (0, 0, -1) (0, 0, 1) 1 (closeUp (-3) (stringCurve T i ξ 1))
        (stringCurve T i ζ 1) := by
  have h0 : T.arcHeight i 0 = T.height := congrArg (fun q => q.2.2) (hT.2 i).1
  have h1 : T.arcHeight i 1 = 0 := congrArg (fun q => q.2.2) (hT.2 i).2
  refine arcLinking_eq_of_quarter_turn
    (contDiff_closeUp (-3) (contDiff_stringCurve T i h.contDiff_push 1))
    (contDiff_stringCurve T i h.contDiff 1) (closeUp_periodic _ _)
    (fun u v hv => h.closeUp_ne hT hε one_pos u hv) (δ := 1) (Or.inl rfl)
    (fun u A B hA hB he => ?_) fun u A B hA hB he => ?_
  · rw [closeUp_stringCurve, stringCurve] at he
    have e2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
    have e3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
    simp only [Prod.snd_sub, Prod.fst_sub, one_mul] at e2 e3
    have h2 := (T.arcHeight_mem_Icc i (closeParam_mem_Icc u)).2
    have h3 := eq_zero_of_arcHeight hT (closeParam_mem_Icc u) (by linarith)
    rw [closedPush, h3, h.start] at e2
    simp at e2
    linarith [(closeOffset_mem_Icc u).1]
  · rw [closeUp_stringCurve, stringCurve] at he
    have e2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
    have e3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
    simp only [Prod.snd_sub, Prod.fst_sub, one_mul] at e2 e3
    have h2 := (T.arcHeight_mem_Icc i (closeParam_mem_Icc u)).1
    have h3 := eq_one_of_arcHeight hT (closeParam_mem_Icc u) (by linarith)
    rw [closedPush, h3, h.finish] at e2
    simp at e2
    linarith [(closeOffset_mem_Icc u).1]

/-- The forms of the chords from a string to its push-off as forms of the pairs of points of two
curves. -/
theorem letterForm_eq_curveForm (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (ε : ℝ) {q : Fin M.c × Fin M.c} (h1 : M.strand q.1 = i)
    (h2 : M.strand q.2 = i) (t : ℝ) :
    letterForm F M a b ε q t = (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      curveForm M F.toTangleB a b (planar (pushed F ε) i) (planar F.arc i) q.swap t := by
  by_cases ht : M.Alive q.1 t ∧ M.Alive q.2 t
  · obtain ⟨ht1, ht2⟩ := ht
    have hx := hP.edgeParam_mem ht2
    have hx' : edgeParam M F.toTangleB a b q.2 t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(hP.mem q.2).1.trans_lt hx.1, hx.2.trans_le (hP.mem q.2).2.2⟩
    have e1 : edgeSlope M F.toTangleB a b (planar F.arc i) q.1 t = deriv (M.pos q.1) t := by
      rw [← hP.slope_edgePoint ht1, ← h1]
      rfl
    have e2 : edgeSlope M F.toTangleB a b (planar (pushed F ε) i) q.2 t =
        deriv (M.pos q.2) t + ε * deriv (edgeFrame F M a b q.2) t := by
      rw [← slope_pushed hF hP ε ht2, ← h2, edgeSlope, ← deriv_height_pushed hF ε _ hx']
      rfl
    have e3 : planar F.arc i (edgeParam M F.toTangleB a b q.1 t) = M.pos q.1 t := by
      rw [← hP.planar_edgePoint ht1, ← h1]
      rfl
    have e4 : planar (pushed F ε) i (edgeParam M F.toTangleB a b q.2 t) =
        M.pos q.2 t + ε * edgeFrame F M a b q.2 t := by
      rw [planar_pushed, ← hP.planar_edgePoint ht2, ← h2]
      rfl
    rw [curveForm_of_alive _ _ (q := q.swap) ht2 ht1, Prod.fst_swap, Prod.snd_swap, e1, e2, e3, e4]
    refine (indicator_of_mem (s := {t | M.Alive q.1 t ∧ M.Alive q.2 t}) ⟨ht1, ht2⟩ _).trans ?_
    rw [pushForm, ← neg_div_neg_eq]
    ring_nf
  · rw [curveForm_of_not_alive _ _ (q := q.swap) fun h => ht h.symm, mul_zero]
    exact indicator_of_notMem (s := {t | M.Alive q.1 t ∧ M.Alive q.2 t}) ht _

/-- **The framing number by the chords to the push-off.** The integrals of the forms of the chords
from a string to its small push-off along a horizontal framing add up to half of the framing
number. -/
theorem eventually_sum_integral_letterForm
    (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) (hP : M.PresentsBy F.toTangleB a b)
    {p : Fin m → ℂ} (hM : M.IsMorseLike F.height p) (hT : F.toTangleB.IsStringLink x) (i : Fin m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ q with M.strand q.1 = i ∧ M.strand q.2 = i,
      ∫ t, letterForm F M a b ε q t = (F.framingNumber i : ℂ) / 2 := by
  obtain ⟨ε₀, hε₀, hval⟩ := F.exists_pos_forall_framingIntegral_eq i
  filter_upwards [eventually_isPushOver hF i, Ioc_mem_nhdsGT hε₀] with ε h hε
  set ζ := planar F.arc i with hζ
  set ξ := planar (pushed F ε) i with hξ
  set Z := ∑ q with M.strand q.1 = i ∧ M.strand q.2 = i,
    ∫ t, curveForm M F.toTangleB a b ξ ζ q t with hZ
  have e1 : stringCurve F.toTangleB i ζ 1 = F.arc i := by
    funext s
    exact Prod.ext rfl (Prod.ext rfl (one_mul _))
  have e2 : closeUp (-3) (stringCurve F.toTangleB i ξ 1) =
      closeUp (-3) fun t => F.arc i t + ε • F.arcFrame i t := by
    funext u
    rw [closeUp, closeUp]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl ((one_mul _).trans ?_))
    exact (height_pushed hF ε i (closeParam_mem_Icc u)).symm
  have him : Z.im = 2 * Real.pi * F.framingNumber i := by
    have h1 := h.arcLinking_eq_vertical hT hε.1
    rw [h.arcLinking_eq hT hε.1 hP hM, e1, e2] at h1
    have h2 := hval ε hε
    rw [FramedTangleB.framingIntegral, pushLinking, h1, ← hZ] at h2
    rw [← h2]
    field_simp
    ring
  have hre : Z.re = 0 := re_sum_integral_curveForm hP hM F.height_pos i h.contDiff_push h.contDiff
    h.ne (by rw [h.start, h.finish, sub_sub_cancel_left, sub_sub_cancel_left])
  have hZ' : Z = (2 * Real.pi * F.framingNumber i : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [hre, him]
  have hsum : ∑ q with M.strand q.1 = i ∧ M.strand q.2 = i, ∫ t, letterForm F M a b ε q t =
      (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * Z := by
    rw [hZ, Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun q => by simp [and_comm]) fun q hq => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hq
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => letterForm_eq_curveForm hF hP ε h1 h2 t)
  rw [hsum, hZ']
  have hpi := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp [Complex.I_ne_zero]
  ring

end Kontsevich.PushOff

end
