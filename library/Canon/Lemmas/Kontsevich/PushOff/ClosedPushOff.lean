/-
The linking integral of a string of a string link and its closed-up push-off for stretched heights.
-/
import Canon.Lemmas.Analysis.GaussLinking.StretchMonopole
import Canon.Lemmas.Kontsevich.PushOff.CurveForm
import Canon.Lemmas.Kontsevich.PushOff.Segments

/-!
# The linking integral of a string and its closed-up push-off

A plane curve `ζ` and a push-off `ξ` of it give two curves over a string of a string link. The
linking integral of the first curve and the closed-up second curve does not change when the heights
are stretched. In the limit only the pairs of points at equal heights of the two curves contribute.

## Main definitions

* `Kontsevich.PushOff.IsPushOver`: a plane curve and a push-off of it over a string.

## Main results

* `Kontsevich.PushOff.IsPushOver.arcLinking_eq`: the linking integral in terms of the pairs of edges
  of a string picture.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set Filter Topology MeasureTheory GaussLinking

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ} {i : Fin m} {ε S : ℝ}
  {ζ ξ : ℝ → ℂ} {x : Fin m → ℝ}

/-- The plane curve `ξ` is a push-off of the plane curve `ζ` over the string `i`: the two curves do
not meet at equal heights, `ξ` moved by `-3i` lies below `ζ`, and the ends of `ξ` are the ends of
`ζ` moved by `-εi`. -/
structure IsPushOver (T : TangleB m 0) (i : Fin m) (ε : ℝ) (ζ ξ : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 ζ
  contDiff_push : ContDiff ℝ 1 ξ
  ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, T.arcHeight i s = T.arcHeight i t → ξ s ≠ ζ t
  below : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (ξ s).im - 3 < (ζ t).im
  start : ξ 0 = ζ 0 - ε * Complex.I
  finish : ξ 1 = ζ 1 - ε * Complex.I

/-- The points of a string at the top of the box. -/
theorem eq_zero_of_arcHeight (hT : T.IsStringLink x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : T.arcHeight i s = T.arcHeight i 0) : s = 0 := by
  have h0 : T.arcHeight i 0 = T.height := congrArg (fun q => q.2.2) (hT.2 i).1
  have h1 : T.arcHeight i 1 = 0 := congrArg (fun q => q.2.2) (hT.2 i).2
  rcases eq_or_lt_of_le hs.1 with h2 | h2
  · exact h2.symm
  · rcases eq_or_lt_of_le hs.2 with h3 | h3
    · rw [h3, h1, h0] at h
      exact absurd h T.height_pos.ne
    · have h4 := (T.arcHeight_mem_Ioo i ⟨h2, h3⟩).2
      rw [h, h0] at h4
      exact absurd h4 (lt_irrefl _)

/-- The points of a string at the bottom of the box. -/
theorem eq_one_of_arcHeight (hT : T.IsStringLink x) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : T.arcHeight i s = T.arcHeight i 1) : s = 1 := by
  have h0 : T.arcHeight i 0 = T.height := congrArg (fun q => q.2.2) (hT.2 i).1
  have h1 : T.arcHeight i 1 = 0 := congrArg (fun q => q.2.2) (hT.2 i).2
  rcases eq_or_lt_of_le hs.2 with h3 | h3
  · exact h3
  · rcases eq_or_lt_of_le hs.1 with h2 | h2
    · rw [← h2, h1, h0] at h
      exact absurd h T.height_pos.ne'
    · have h4 := (T.arcHeight_mem_Ioo i ⟨h2, h3⟩).1
      rw [h, h1] at h4
      exact absurd h4 (lt_irrefl _)

/-- The point of the closed-up push-off over the plane. -/
def closedPush (ξ : ℝ → ℂ) (u : ℝ) : ℂ :=
  ξ (closeParam u) + (-3 * closeOffset u : ℝ) * Complex.I

theorem closeUp_stringCurve (T : TangleB m 0) (i : Fin m) (ξ : ℝ → ℂ) (S u : ℝ) :
    closeUp (-3) (stringCurve T i ξ S) u =
      ((closedPush ξ u).re, (closedPush ξ u).im, S * T.arcHeight i (closeParam u)) := by
  simp [closeUp, stringCurve, closedPush]

/-- The derivative of the parameter along the arc of a closed-up curve vanishes at the two ends of
the arc. -/
theorem deriv_closeParam_eq_zero {u : ℝ} (h : closeParam u = 0 ∨ closeParam u = 1) :
    deriv closeParam u = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by
      rw [h]; exact (closeParam_mem_Icc v).1)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => by
      rw [h]; exact (closeParam_mem_Icc v).2)

theorem hasDerivAt_closedPush (hξ : ContDiff ℝ 1 ξ) (u : ℝ) :
    HasDerivAt (closedPush ξ) (deriv closeParam u * deriv ξ (closeParam u) +
      (-3 * deriv closeOffset u : ℝ) * Complex.I) u := by
  have h1 := ((contDiff_infty.1 contDiff_closeParam 1).differentiable one_ne_zero u).hasDerivAt
  have h2 := ((contDiff_infty.1 contDiff_closeOffset 1).differentiable one_ne_zero u).hasDerivAt
  have h3 := HasDerivAt.scomp u (hξ.differentiable one_ne_zero _).hasDerivAt h1
  exact h3.add ((h2.const_mul (-3)).ofReal_comp.mul_const Complex.I)

/-- The velocity of the closed-up push-off. -/
theorem deriv_closeUp_stringCurve (T : TangleB m 0) (i : Fin m) (hξ : ContDiff ℝ 1 ξ) (S u : ℝ) :
    deriv (closeUp (-3) (stringCurve T i ξ S)) u =
      ((deriv (closedPush ξ) u).re, (deriv (closedPush ξ) u).im,
        S * deriv (fun u => T.arcHeight i (closeParam u)) u) := by
  have h1 := (hasDerivAt_closedPush hξ u).differentiableAt.hasDerivAt
  have h2 : Differentiable ℝ fun u => T.arcHeight i (closeParam u) :=
    ((contDiff_infty.1 (TangleB.contDiff_arcHeight T i) 1).differentiable one_ne_zero).comp
      ((contDiff_infty.1 contDiff_closeParam 1).differentiable one_ne_zero)
  rw [funext (closeUp_stringCurve T i ξ S)]
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h1).prodMk
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h1).prodMk
      ((h2 u).hasDerivAt.const_mul S))).deriv

namespace IsPushOver

/-- The closed-up push-off does not meet the curve at equal heights. -/
theorem closedPush_ne (h : IsPushOver T i ε ζ ξ) (hT : T.IsStringLink x) (hε : 0 < ε) (u : ℝ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hh : T.arcHeight i (closeParam u) = T.arcHeight i v) :
    closedPush ξ u ≠ ζ v := by
  have hP := closeParam_mem_Icc u
  have hO := closeOffset_mem_Icc u
  have him : (closedPush ξ u).im = (ξ (closeParam u)).im - 3 * closeOffset u := by
    simp [closedPush, sub_eq_add_neg]
  rcases closeOffset_or_closeParam u with h0 | h1 | h0 | h1
  · rw [closedPush, h0]
    simpa using h.ne _ hP v hv hh
  · intro he
    rw [he, h1] at him
    have := h.below _ hP v hv
    linarith
  · intro he
    rw [h0] at hh him
    rw [he, eq_zero_of_arcHeight hT hv hh.symm, h.start] at him
    simp at him
    linarith [hO.1]
  · intro he
    rw [h1] at hh him
    rw [he, eq_one_of_arcHeight hT hv hh.symm, h.finish] at him
    simp at him
    linarith [hO.1]

theorem closeUp_ne (h : IsPushOver T i ε ζ ξ) (hT : T.IsStringLink x) (hε : 0 < ε) (hS : 0 < S)
    (u : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    closeUp (-3) (stringCurve T i ξ S) u ≠ stringCurve T i ζ S v := by
  rw [closeUp_stringCurve]
  intro he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
  have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
  exact h.closedPush_ne hT hε u hv (mul_left_cancel₀ hS.ne' h3) (Complex.ext h1 h2)

/-- The Gauss integral of the closed-up push-off and the curve for stretched heights. -/
theorem tendsto_integral_gaussIntegrand (h : IsPushOver T i ε ζ ξ) (hT : T.IsStringLink x)
    (hε : 0 < ε) (hP : M.PresentsBy T a b) {p : Fin m → ℂ} (hM : M.IsMorseLike T.height p) :
    Tendsto (fun S => ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      gaussIntegrand (deriv (closeUp (-3) (stringCurve T i ξ S)) u) (deriv (stringCurve T i ζ S) v)
        (closeUp (-3) (stringCurve T i ξ S) u - stringCurve T i ζ S v)) atTop
      (𝓝 (2 * (∑ q with M.strand q.1 = i ∧ M.strand q.2 = i,
        ∫ t, curveForm M T a b ξ ζ q t).im)) := by
  have hmono := hM.strand_mono
  have hsurj := hM.strand_surj
  have hd : ContDiff ℝ 1 fun s => ξ s - 3 * Complex.I := h.contDiff_push.sub contDiff_const
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (ξ s - 3 * Complex.I).im < (ζ t).im :=
    fun s hs t ht => by simpa using h.below s hs t ht
  have t1 := tendsto_arcPairing hP hmono hsurj i h.contDiff_push h.contDiff h.ne
  have t2 := tendsto_arcPairing hP hmono hsurj i hd h.contDiff
    fun s hs t ht _ he => (hlt s hs t ht).ne (by rw [he])
  rw [sum_integral_curveForm_of_lt hP hM T.height_pos i hd h.contDiff hlt
    (by rw [h.start, h.finish]; ring), Complex.zero_im, mul_zero] at t2
  have t3 := tendsto_arcPairing_segment hP hmono hsurj i h.contDiff (x := ξ 1) (d := -3)
    (h₀ := T.arcHeight i 1) (fun v hv hh => by
      rw [eq_one_of_arcHeight hT hv hh, h.finish]; simp) fun s hs v hv hh => by
      rw [eq_one_of_arcHeight hT hv hh, h.finish]
      simp
      linarith [hs.1]
  have t4 := tendsto_arcPairing_segment hP hmono hsurj i h.contDiff (x := ξ 0) (d := -3)
    (h₀ := T.arcHeight i 0) (fun v hv hh => by
      rw [eq_zero_of_arcHeight hT hv hh, h.start]; simp) fun s hs v hv hh => by
      rw [eq_zero_of_arcHeight hT hv hh, h.start]
      simp
      linarith [hs.1]
  have key := (t1.sub t2).add (t3.sub t4)
  rw [sub_zero, sub_zero, add_zero] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  rw [integral_gaussIntegrand_closeUp (contDiff_stringCurve T i h.contDiff S)
    (contDiff_stringCurve T i h.contDiff_push S) (-3) fun u v hv => h.closeUp_ne hT hε hS u hv]
  have e2 : (fun s => stringCurve T i ξ S s + (0, -3, 0)) =
      stringCurve T i (fun s => ξ s - 3 * Complex.I) S := by
    funext s
    simp [stringCurve, sub_eq_add_neg]
  have e3 : ∀ e, (fun s => stringCurve T i ξ S e + (0, -3 * s, 0)) =
      segment (ξ e) (-3) (S * T.arcHeight i e) := fun e => by
    funext s
    simp [stringCurve, segment]
  rw [e2, e3, e3]

/-- The potential of the half-line at an end of the curve, along the closed-up push-off, for
stretched heights. -/
theorem tendsto_integral_monopole (h : IsPushOver T i ε ζ ξ) (hT : T.IsStringLink x) (hε : 0 < ε)
    {e δ : ℝ} (he : e = 0 ∧ δ = -1 ∨ e = 1 ∧ δ = 1) :
    Tendsto (fun S => ∫ u in (0 : ℝ)..1, monopole (0, 0, δ)
      (closeUp (-3) (stringCurve T i ξ S) u - stringCurve T i ζ S e)
      (deriv (closeUp (-3) (stringCurve T i ξ S)) u)) atTop (𝓝 0) := by
  have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hcP := contDiff_infty.1 contDiff_closeParam 1
  have hcO := contDiff_infty.1 contDiff_closeOffset 1
  have h0 : T.arcHeight i 0 = T.height := congrArg (fun q => q.2.2) (hT.2 i).1
  have h1 : T.arcHeight i 1 = 0 := congrArg (fun q => q.2.2) (hT.2 i).2
  have hend : ∀ u, T.arcHeight i (closeParam u) - T.arcHeight i e = 0 → closeParam u = e :=
    fun u hu => by
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact eq_zero_of_arcHeight hT (closeParam_mem_Icc u) (sub_eq_zero.1 hu)
      · exact eq_one_of_arcHeight hT (closeParam_mem_Icc u) (sub_eq_zero.1 hu)
  have hcont : Continuous (closedPush ξ) :=
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_closedPush h.contDiff_push u).continuousAt
  have hcont' : Continuous (deriv (closedPush ξ)) := by
    rw [funext fun u => (hasDerivAt_closedPush h.contDiff_push u).deriv]
    have h2 := hcP.continuous_deriv le_rfl
    have h3 := hcO.continuous_deriv le_rfl
    have h4 := (h.contDiff_push.continuous_deriv le_rfl).comp hcP.continuous
    exact ((Complex.continuous_ofReal.comp h2).mul h4).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul h3)).mul continuous_const)
  refine (tendsto_integral_monopole_stretch (δ := δ) (r := fun u => closedPush ξ u - ζ e)
    (η := deriv (closedPush ξ)) (k := fun u => T.arcHeight i (closeParam u) - T.arcHeight i e)
    (q := fun S u => S * deriv (fun u => T.arcHeight i (closeParam u)) u) ?_
    (hcont.sub continuous_const) hcont'
    (((TangleB.contDiff_arcHeight T i).continuous.comp hcP.continuous).sub continuous_const)
    (fun u => ?_) (fun u hu => ?_) fun u hu => ?_).congr fun S => ?_
  · rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  · have h2 := T.arcHeight_mem_Icc i (closeParam_mem_Icc u)
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0]
      linarith [h2.2]
    · rw [h1]
      linarith [h2.1]
  · exact sub_ne_zero.2 (h.closedPush_ne hT hε u hem (sub_eq_zero.1 hu))
  · have h2 := hend u hu
    have h3 : (closedPush ξ u - ζ e).re = 0 := by
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp [closedPush, h2, h.start]
      · simp [closedPush, h2, h.finish]
    have h4 : (deriv (closedPush ξ) u).re = 0 := by
      rw [(hasDerivAt_closedPush h.contDiff_push u).deriv, deriv_closeParam_eq_zero (by
        rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact Or.inl h2
        · exact Or.inr h2)]
      simp
    rw [Complex.mul_im, Complex.conj_re, h3, h4, zero_mul, mul_zero, add_zero]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [closeUp_stringCurve, deriv_closeUp_stringCurve T i h.contDiff_push, stringCurve,
      Prod.mk_sub_mk, Complex.sub_re, Complex.sub_im, mul_sub]

/-- **The linking integral of a string and its closed-up push-off** in terms of the pairs of edges
of a string picture. -/
theorem arcLinking_eq (h : IsPushOver T i ε ζ ξ) (hT : T.IsStringLink x) (hε : 0 < ε)
    (hP : M.PresentsBy T a b) {p : Fin m → ℂ} (hM : M.IsMorseLike T.height p) :
    arcLinking (0, 0, -1) (0, 0, 1) 1 (closeUp (-3) (stringCurve T i ξ 1)) (stringCurve T i ζ 1) =
      2 * (∑ q with M.strand q.1 = i ∧ M.strand q.2 = i, ∫ t, curveForm M T a b ξ ζ q t).im := by
  have h0 : T.arcHeight i 0 = T.height := congrArg (fun q => q.2.2) (hT.2 i).1
  have h1 : T.arcHeight i 1 = 0 := congrArg (fun q => q.2.2) (hT.2 i).2
  have hlim := ((h.tendsto_integral_gaussIntegrand hT hε hP hM).sub
    (h.tendsto_integral_monopole hT hε (Or.inr ⟨rfl, rfl⟩))).add
      (h.tendsto_integral_monopole hT hε (Or.inl ⟨rfl, rfl⟩))
  rw [sub_zero, add_zero] at hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_gt_atTop 0] with S hS
  have key := arcLinking_rescale (f := id) (g := fun z => S * z) contDiff_id
    (contDiff_const.mul contDiff_id) strictMono_id (fun _ _ hz => mul_lt_mul_of_pos_left hz hS)
    one_pos (contDiff_closeUp (-3) (contDiff_stringCurve T i h.contDiff_push 1))
    (contDiff_stringCurve T i h.contDiff 1) (closeUp_periodic _ _)
    (fun u v hv => h.closeUp_ne hT hε one_pos u hv) (Or.inr rfl) (Or.inl rfl) (fun u => ?_)
    fun u => ?_
  · have e1 : (fun u => (id (closeUp (-3) (stringCurve T i ξ 1) u).1,
        (closeUp (-3) (stringCurve T i ξ 1) u).2.1,
        S * (closeUp (-3) (stringCurve T i ξ 1) u).2.2)) = closeUp (-3) (stringCurve T i ξ S) := by
      funext u
      simp only [closeUp_stringCurve, one_mul, id]
    have e2 : (fun v => (id (stringCurve T i ζ 1 v).1, (stringCurve T i ζ 1 v).2.1,
        S * (stringCurve T i ζ 1 v).2.2)) = stringCurve T i ζ S := by
      funext v
      simp only [stringCurve, one_mul, id]
    rw [← key, e1, e2, arcLinking]
  · rw [closeUp_stringCurve, stringCurve, h0]
    linarith [(T.arcHeight_mem_Icc i (closeParam_mem_Icc u)).2]
  · rw [closeUp_stringCurve, stringCurve, h1]
    linarith [(T.arcHeight_mem_Icc i (closeParam_mem_Icc u)).1]

end IsPushOver

end Kontsevich.PushOff

end
