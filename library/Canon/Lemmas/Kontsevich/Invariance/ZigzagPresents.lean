/-
The picture with a zigzag presents the knot with a zigzag inserted.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture
import Canon.Lemmas.Kontsevich.Invariance.Window
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs
import Canon.Lemmas.Kontsevich.Invariance.ZigzagBranch

/-!
# The picture of a knot with a zigzag inserted

Let a picture `M` present a knot `K` that is a straight line, not horizontal, near a parameter
`s₁` of the arc of the edge `e₀`, and let `K'` be the knot `K` with a small zigzag of a profile
`Z` inserted at `s₁` (`Kontsevich.Invariance.IsInsert`).  This file proves that the picture with
a zigzag on the edge `e₀` (`Kontsevich.Invariance.Picture.zigzag`) presents `K'`.

The height of `K'` along the straight piece is the scaled profile, so its critical parameters
are those of `K` and the two critical parameters of the zigzag; these cut the arc of `e₀` into
the arcs of the three edges of the zigzag.  Inside the zigzag the points of `K'` are the points
of the branches of the inverse of the profile, and outside `K'` is `K`.

## Main definitions

* `Kontsevich.Invariance.zigzagParam`: the critical parameters of the knot with a zigzag.

## Main results

* `Kontsevich.Invariance.IsInsert.eq_of_forall_le`: the knot with a zigzag is the knot outside
  the zigzag.
* `Kontsevich.Invariance.Picture.PresentsBy.crit_zigzag`: the critical parameters of the knot
  with a zigzag.
* `Kontsevich.Invariance.Picture.PresentsBy.presentsBy_zigzag`,
  `Kontsevich.Invariance.Picture.PresentsBy.presents_zigzag`: the picture with a zigzag presents
  the knot with a zigzag.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

section straight

variable {K : Knot3} {s₁ ρ : ℝ} {V : EuclideanSpace ℝ (Fin 3)}

/-- The height of a knot along a straight piece. -/
theorem height_of_straight (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) {x : ℝ}
    (hx : |x - s₁| ≤ ρ) : K.height 0 x = K.height 0 s₁ + (x - s₁) * V 2 := by
  change K 0 x 2 = K 0 s₁ 2 + (x - s₁) * V 2
  rw [hstr x hx]
  simp

/-- The complex coordinate of a knot along a straight piece. -/
theorem planar_of_straight (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) {x : ℝ}
    (hx : |x - s₁| ≤ ρ) :
    integral.planar K 0 x = integral.planar K 0 s₁ + ((x - s₁ : ℝ) : ℂ) * ⟨V 0, V 1⟩ := by
  apply Complex.ext
  · simp [integral.planar, hstr x hx]
  · simp [integral.planar, hstr x hx]

/-- The derivative of the height of a knot inside a straight piece. -/
theorem deriv_height_of_straight (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V)
    {x : ℝ} (hx : |x - s₁| < ρ) : deriv (K.height 0) x = V 2 := by
  have hev : K.height 0 =ᶠ[𝓝 x] fun y => K.height 0 s₁ + (y - s₁) * V 2 := by
    have hopen : IsOpen {y : ℝ | |y - s₁| < ρ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact height_of_straight hstr (le_of_lt hy)
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun y : ℝ => K.height 0 s₁ + (y - s₁) * V 2) (1 * V 2) x :=
    (((hasDerivAt_id x).sub_const s₁).mul_const (V 2)).const_add _
  rw [h.deriv, one_mul]

/-- The height of a knot at the end of a shorter piece of a straight piece. -/
theorem height_add_of_straight (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V)
    {ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) :
    K.height 0 (s₁ + ε) = K.height 0 s₁ + ε * V 2 := by
  rw [height_of_straight hstr (by rw [add_sub_cancel_left, abs_of_nonneg hε]; exact hερ),
    add_sub_cancel_left]

/-- The height of a knot at the start of a shorter piece of a straight piece. -/
theorem height_sub_of_straight (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V)
    {ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) :
    K.height 0 (s₁ - ε) = K.height 0 s₁ - ε * V 2 := by
  rw [height_of_straight hstr (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hε]; exact hερ),
    sub_sub_cancel_left]
  ring

end straight

/-- The derivative of a profile vanishes exactly at its maximum and at its minimum. -/
theorem ZigzagProfile.deriv_eq_zero_iff (Z : ZigzagProfile) (y : ℝ) :
    deriv Z.toFun y = 0 ↔ y = Z.xP ∨ y = Z.xQ := by
  constructor
  · intro h
    by_contra hcon
    rw [not_or] at hcon
    rcases lt_or_gt_of_ne hcon.1 with h1 | h1
    · exact (Z.deriv_pos_of_lt y h1).ne' h
    · rcases lt_or_gt_of_ne hcon.2 with h2 | h2
      · exact (Z.deriv_neg y h1 h2).ne h
      · exact (Z.deriv_pos_of_gt y h2).ne' h
  · rintro (rfl | rfl)
    · exact Z.deriv_xP
    · exact Z.deriv_xQ

/-- Inside the zigzag and away from its two critical points, the values of a profile are
strictly between `-1` and `1`. -/
theorem ZigzagProfile.abs_apply_lt_one (Z : ZigzagProfile) {y : ℝ} (hy : |y| < 1)
    (hP : y ≠ Z.xP) (hQ : y ≠ Z.xQ) : |Z.toFun y| < 1 := by
  rw [abs_lt] at hy ⊢
  rcases lt_or_gt_of_ne hP with h1 | h1
  · have ha := Z.strictMonoOn_Iic (mem_Iic.2 (Z.neg_one_lt_xP.le.trans' (le_refl _)))
      (mem_Iic.2 h1.le) hy.1
    have hb := Z.strictMonoOn_Iic (mem_Iic.2 h1.le) self_mem_Iic h1
    rw [Z.eq_self (-1) (by simp)] at ha
    rw [Z.apply_xP] at hb
    exact ⟨ha, hb⟩
  · rcases lt_or_gt_of_ne hQ with h2 | h2
    · have h : Z.toFun y ∈ Ioo (-1 : ℝ) 1 := Z.apply_mem_heights (j := 1) ⟨h1, h2⟩
      exact h
    · have ha := Z.strictMonoOn_Ici self_mem_Ici (mem_Ici.2 h2.le) h2
      have hb := Z.strictMonoOn_Ici (mem_Ici.2 h2.le) (mem_Ici.2 Z.xQ_lt_one.le) hy.2
      rw [Z.apply_xQ] at ha
      rw [Z.eq_self 1 (by simp)] at hb
      exact ⟨ha, hb⟩

/-- A parameter of a period that is at distance at least `r` from a point `s₁`, itself at
distance at least `r` from the ends of the period, is at distance at least `r` from `s₁` up to
the period. -/
theorem le_abs_add_int_mul_sub {a s₁ r x : ℝ} (ha : a ≤ s₁ - r)
    (hb : s₁ + r ≤ a + 2 * Real.pi) (hx : x ∈ Icc a (a + 2 * Real.pi)) (hxr : r ≤ |x - s₁|)
    (k : ℤ) : r ≤ |x + k * (2 * Real.pi) - s₁| := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have := mul_le_mul_of_nonneg_right hk' hpi
    rw [abs_sub_comm]
    exact le_trans (by linarith [hx.2]) (le_abs_self _)
  · simpa using hxr
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk
    have := mul_le_mul_of_nonneg_right hk' hpi
    exact le_trans (by linarith [hx.1]) (le_abs_self _)

section insert

variable {Z : ZigzagProfile} {K K' : Knot3} {s₁ ρ ε : ℝ} {V : EuclideanSpace ℝ (Fin 3)}

/-- A knot with a zigzag inserted coincides with the knot at the parameters of the period around
the place of the insertion that are outside the zigzag. -/
theorem IsInsert.eq_of_le (hK' : IsInsert Z.toFun K s₁ ε K') (hε : 0 < ε) {x : ℝ}
    (hx : |x - s₁| ≤ Real.pi) (hxε : ε ≤ |x - s₁|) : K' 0 x = K 0 x := by
  obtain ⟨h0, h1, h2⟩ := hK' x hx
  have hy : 1 ≤ |(x - s₁) / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
    exact hxε
  rw [Z.eq_self _ hy, sub_self, mul_zero, add_zero] at h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A knot with a zigzag inserted coincides with the knot at the parameters that are outside the
zigzag up to the period. -/
theorem IsInsert.eq_of_forall_le (hK' : IsInsert Z.toFun K s₁ ε K') (hε : 0 < ε) {x : ℝ}
    (hx : ∀ k : ℤ, ε ≤ |x + k * (2 * Real.pi) - s₁|) : K' 0 x = K 0 x := by
  -- the parameter in the period around the place of the insertion
  have hyk : toIcoMod Real.two_pi_pos (s₁ - Real.pi) x =
      x + ((-toIcoDiv Real.two_pi_pos (s₁ - Real.pi) x : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul, Int.cast_neg]
    ring
  have hyI := toIcoMod_mem_Ico Real.two_pi_pos (s₁ - Real.pi) x
  rw [hyk] at hyI
  have hle : |x + ((-toIcoDiv Real.two_pi_pos (s₁ - Real.pi) x : ℤ) : ℝ) * (2 * Real.pi) - s₁|
      ≤ Real.pi := by
    rw [abs_le]
    constructor <;> linarith [hyI.1, hyI.2]
  have h := hK'.eq_of_le hε hle (hx _)
  rwa [(K'.periodic 0).int_mul _ x, (K.periodic 0).int_mul _ x] at h

/-- The complex coordinate of a knot with a zigzag inserted is that of the knot, over the period
around the place of the insertion. -/
theorem IsInsert.planar_eq (hK' : IsInsert Z.toFun K s₁ ε K') {x : ℝ}
    (hx : |x - s₁| ≤ Real.pi) : integral.planar K' 0 x = integral.planar K 0 x := by
  obtain ⟨h0, h1, -⟩ := hK' x hx
  unfold integral.planar
  rw [h0, h1]

/-- The height of a knot with a zigzag inserted in a straight piece, along the piece. -/
theorem IsInsert.height_straight (hK' : IsInsert Z.toFun K s₁ ε K') (hε : 0 < ε)
    (hρ : 0 < ρ) (hρπ : ρ ≤ Real.pi)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) {x : ℝ} (hx : |x - s₁| ≤ ρ) :
    K'.height 0 x = K.height 0 s₁ + ε * V 2 * Z.toFun ((x - s₁) / ε) := by
  obtain ⟨-, -, h2⟩ := hK' x (hx.trans hρπ)
  have hd : deriv (K.height 0) s₁ = V 2 := deriv_height_of_straight hstr (by simpa using hρ)
  have hh : K 0 x 2 = K.height 0 s₁ + (x - s₁) * V 2 := height_of_straight hstr hx
  change K' 0 x 2 = _
  rw [h2, hh, hd]
  field_simp
  ring

/-- The derivative of the height of a knot with a zigzag inserted in a straight piece, inside the
piece. -/
theorem IsInsert.deriv_height_straight (hK' : IsInsert Z.toFun K s₁ ε K') (hε : 0 < ε)
    (hρπ : ρ ≤ Real.pi) (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) {x : ℝ}
    (hx : |x - s₁| < ρ) : deriv (K'.height 0) x = V 2 * deriv Z.toFun ((x - s₁) / ε) := by
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hx
  have hev : K'.height 0 =ᶠ[𝓝 x]
      fun y => K.height 0 s₁ + ε * V 2 * Z.toFun ((y - s₁) / ε) := by
    have hopen : IsOpen {y : ℝ | |y - s₁| < ρ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hK'.height_straight hε hρ hρπ hstr (le_of_lt hy)
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun y : ℝ => (y - s₁) / ε) (1 / ε) x :=
    ((hasDerivAt_id x).sub_const s₁).div_const ε
  have h2 : HasDerivAt (fun y : ℝ => Z.toFun ((y - s₁) / ε))
      (deriv Z.toFun ((x - s₁) / ε) * (1 / ε)) x :=
    (Z.hasDerivAt ((x - s₁) / ε)).comp x h1
  have h3 := (h2.const_mul (ε * V 2)).const_add (K.height 0 s₁)
  rw [h3.deriv]
  field_simp

/-- The derivative of the height of a knot with a zigzag inserted is that of the knot, at the
parameters away from the zigzag up to the period. -/
theorem IsInsert.deriv_height_eq (hK' : IsInsert Z.toFun K s₁ ε K') (hε : 0 < ε) {r : ℝ}
    (hεr : ε < r) {x : ℝ} (hx : ∀ k : ℤ, r ≤ |x + k * (2 * Real.pi) - s₁|) :
    deriv (K'.height 0) x = deriv (K.height 0) x := by
  have hev : K'.height 0 =ᶠ[𝓝 x] K.height 0 := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.2 hεr)] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    change K' 0 y 2 = K 0 y 2
    rw [hK'.eq_of_forall_le hε]
    intro k
    have h1 := hx k
    have h2 := abs_sub_abs_le_abs_sub (x + k * (2 * Real.pi) - s₁) (y + k * (2 * Real.pi) - s₁)
    have h3 : x + k * (2 * Real.pi) - s₁ - (y + k * (2 * Real.pi) - s₁) = -(y - x) := by ring
    rw [h3, abs_neg] at h2
    linarith
  rw [hev.deriv_eq]

end insert
section param

variable {c : ℕ}

/-- The critical parameters of a knot with a zigzag: those of the knot, with the two critical
parameters `x₁` and `x₂` of the zigzag added after the critical parameter number `e₀`. -/
def zigzagParam (s : Fin (c + 1) → ℝ) (e₀ : Fin c) (x₁ x₂ : ℝ) (j : Fin (c + 2 + 1)) : ℝ :=
  if h : (j : ℕ) ≤ e₀ then s ⟨j, by omega⟩
  else if (j : ℕ) = e₀ + 1 then x₁
  else if (j : ℕ) = e₀ + 2 then x₂
  else s ⟨j - 2, by omega⟩

variable (s : Fin (c + 1) → ℝ) (e₀ : Fin c) (x₁ x₂ : ℝ)

/-- The critical parameter at the start of an edge of the knot with a zigzag. -/
theorem zigzagParam_castSucc (e : Fin (c + 2)) :
    zigzagParam s e₀ x₁ x₂ e.castSucc =
      if (e : ℕ) = e₀ + 1 then x₁ else if (e : ℕ) = e₀ + 2 then x₂
      else s (zigCollapse e₀ e).castSucc := by
  unfold zigzagParam zigCollapse
  simp only [Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

/-- The critical parameter at the end of an edge of the knot with a zigzag. -/
theorem zigzagParam_succ (e : Fin (c + 2)) :
    zigzagParam s e₀ x₁ x₂ e.succ =
      if (e : ℕ) = e₀ then x₁ else if (e : ℕ) = e₀ + 1 then x₂
      else s (zigCollapse e₀ e).succ := by
  unfold zigzagParam zigCollapse
  simp only [Fin.val_succ]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

/-- The first critical parameter of the knot with a zigzag. -/
theorem zigzagParam_zero : zigzagParam s e₀ x₁ x₂ 0 = s 0 := by
  unfold zigzagParam
  rw [dif_pos (by simp)]
  rfl

/-- The last critical parameter of the knot with a zigzag. -/
theorem zigzagParam_last : zigzagParam s e₀ x₁ x₂ (Fin.last (c + 2)) = s (Fin.last c) := by
  have h := e₀.2
  unfold zigzagParam
  rw [dif_neg (by simp only [Fin.val_last]; omega), if_neg (by simp only [Fin.val_last]; omega),
    if_neg (by simp only [Fin.val_last]; omega)]
  congr 1

variable {s e₀ x₁ x₂}

/-- The critical parameters of the knot with a zigzag increase. -/
theorem strictMono_zigzagParam (hs : StrictMono s) (h1 : s e₀.castSucc < x₁) (h2 : x₁ < x₂)
    (h3 : x₂ < s e₀.succ) : StrictMono (zigzagParam s e₀ x₁ x₂) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro e
  rw [zigzagParam_castSucc, zigzagParam_succ]
  by_cases ha : (e : ℕ) = e₀
  · have hc : zigCollapse e₀ e = e₀ := (zigCollapse_eq_self_iff e₀ e).2 ⟨by omega, by omega⟩
    rw [if_neg (by omega), if_neg (by omega), if_pos ha, hc]
    exact h1
  · by_cases hb : (e : ℕ) = e₀ + 1
    · rw [if_pos hb, if_neg ha, if_pos hb]
      exact h2
    · by_cases hd : (e : ℕ) = e₀ + 2
      · have hc : zigCollapse e₀ e = e₀ := (zigCollapse_eq_self_iff e₀ e).2 ⟨by omega, by omega⟩
        rw [if_neg hb, if_pos hd, if_neg ha, if_neg hb, hc]
        exact h3
      · rw [if_neg hb, if_neg hd, if_neg ha, if_neg hb]
        exact hs Fin.castSucc_lt_succ

end param

section presents

variable {K K' : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ} {Z : ZigzagProfile} {s₁ ρ ε : ℝ}
  {V : EuclideanSpace ℝ (Fin 3)} {e₀ : Fin M.c}

/-- The height has a critical point at the end of the arc of each edge. -/
theorem Picture.PresentsBy.deriv_height_succ (hP : M.PresentsBy K s) (e : Fin M.c) :
    deriv (K.height 0) (s e.succ) = 0 := by
  by_cases h : (e : ℕ) + 1 < M.c
  · have heq : e.succ = (⟨e + 1, h⟩ : Fin M.c).castSucc := Fin.ext rfl
    rw [heq]
    exact hP.deriv_height_castSucc _
  · have hlast : e.succ = Fin.last M.c := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
    rw [hlast, hP.last]
    refine (hP.crit _).2 ⟨⟨0, e.pos⟩, 1, ?_⟩
    have h0 : (⟨0, e.pos⟩ : Fin M.c).castSucc = 0 := Fin.ext rfl
    rw [h0, Int.cast_one, one_mul]

/-- A critical parameter of the height is at distance at least `ρ`, up to the period, from the
middle of a straight piece of radius `ρ` that is not horizontal. -/
theorem le_abs_sub_of_deriv_height_eq_zero
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0) {x : ℝ}
    (hx : deriv (K.height 0) x = 0) (k : ℤ) : ρ ≤ |x + k * (2 * Real.pi) - s₁| := by
  by_contra hlt
  have h := deriv_height_of_straight hstr (not_le.1 hlt)
  rw [(periodic_deriv_height K).int_mul k x, hx] at h
  exact hV h.symm

/-- The arc of an edge that contains the middle of a straight piece that is not horizontal
contains the piece: its start. -/
theorem Picture.PresentsBy.le_sub_of_straight (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ)) : s e₀.castSucc ≤ s₁ - ρ := by
  have h := le_abs_sub_of_deriv_height_eq_zero hstr hV (hP.deriv_height_castSucc e₀) 0
  rw [Int.cast_zero, zero_mul, add_zero, abs_of_neg (by linarith [he₀.1])] at h
  linarith

/-- The arc of an edge that contains the middle of a straight piece that is not horizontal
contains the piece: its end. -/
theorem Picture.PresentsBy.add_le_of_straight (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ)) : s₁ + ρ ≤ s e₀.succ := by
  have h := le_abs_sub_of_deriv_height_eq_zero hstr hV (hP.deriv_height_succ e₀) 0
  rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (by linarith [he₀.2])] at h
  linarith

/-- A straight piece that is not horizontal and lies in the arc of an edge has radius at most
half the period. -/
theorem Picture.PresentsBy.le_pi_of_straight (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ)) : ρ ≤ Real.pi := by
  have h1 := hP.le_sub_of_straight hstr hV he₀
  have h2 := hP.add_le_of_straight hstr hV he₀
  have h3 : s 0 ≤ s e₀.castSucc := hP.strictMono.monotone (Fin.zero_le _)
  have h4 : s e₀.succ ≤ s 0 + 2 * Real.pi := hP.last ▸ hP.strictMono.monotone (Fin.le_last _)
  linarith

/-- The critical parameters of a knot with a zigzag inserted in a straight piece of the arc of
an edge: those of the knot and the two critical parameters of the zigzag. -/
theorem Picture.PresentsBy.crit_zigzag (hP : M.PresentsBy K s) (Z : ZigzagProfile)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hK' : IsInsert Z.toFun K s₁ ε K') (x : ℝ) :
    deriv (K'.height 0) x = 0 ↔ ∃ (e : Fin (M.c + 2)) (k : ℤ),
      x = zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.castSucc + k * (2 * Real.pi) := by
  have hρπ : ρ ≤ Real.pi := hP.le_pi_of_straight hstr hV he₀
  have hcrit : ∀ y, deriv (K.height 0) y = 0 → deriv (K'.height 0) y = 0 := fun y hy => by
    rw [hK'.deriv_height_eq hε hερ (le_abs_sub_of_deriv_height_eq_zero hstr hV hy)]
    exact hy
  have hPlt : |Z.xP| < 1 := abs_lt.2 ⟨Z.neg_one_lt_xP, Z.xP_lt_xQ.trans Z.xQ_lt_one⟩
  have hQlt : |Z.xQ| < 1 := abs_lt.2 ⟨Z.neg_one_lt_xP.trans Z.xP_lt_xQ, Z.xQ_lt_one⟩
  have hx₁ : deriv (K'.height 0) (s₁ + ε * Z.xP) = 0 := by
    have hlt : |s₁ + ε * Z.xP - s₁| < ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
      nlinarith
    have hy : (s₁ + ε * Z.xP - s₁) / ε = Z.xP := by
      field_simp
      ring
    rw [hK'.deriv_height_straight hε hρπ hstr hlt, hy, Z.deriv_xP, mul_zero]
  have hx₂ : deriv (K'.height 0) (s₁ + ε * Z.xQ) = 0 := by
    have hlt : |s₁ + ε * Z.xQ - s₁| < ρ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
      nlinarith
    have hy : (s₁ + ε * Z.xQ - s₁) / ε = Z.xQ := by
      field_simp
      ring
    rw [hK'.deriv_height_straight hε hρπ hstr hlt, hy, Z.deriv_xQ, mul_zero]
  constructor
  · intro h0
    by_cases hnear : ∃ k : ℤ, |x + k * (2 * Real.pi) - s₁| < ρ
    · obtain ⟨k, hk⟩ := hnear
      have h1 : deriv (K'.height 0) (x + k * (2 * Real.pi)) = 0 := by
        rw [(periodic_deriv_height K').int_mul k x]
        exact h0
      rw [hK'.deriv_height_straight hε hρπ hstr hk] at h1
      rcases (Z.deriv_eq_zero_iff _).1 ((mul_eq_zero.1 h1).resolve_left hV) with h3 | h3
      · refine ⟨⟨e₀ + 1, by omega⟩, -k, ?_⟩
        rw [zigzagParam_castSucc, if_pos rfl, ← h3, Int.cast_neg]
        field_simp
        ring
      · refine ⟨⟨e₀ + 2, by omega⟩, -k, ?_⟩
        rw [zigzagParam_castSucc, if_neg (by simp), if_pos rfl, ← h3, Int.cast_neg]
        field_simp
        ring
    · simp only [not_exists, not_lt] at hnear
      rw [hK'.deriv_height_eq hε hερ hnear] at h0
      obtain ⟨e, k, hk⟩ := (hP.crit x).1 h0
      by_cases hle : (e : ℕ) ≤ e₀
      · refine ⟨⟨e, by omega⟩, k, ?_⟩
        have hc : zigCollapse e₀ (⟨e, by omega⟩ : Fin (M.c + 2)) = e := by
          unfold zigCollapse
          rw [dif_pos hle]
        rw [zigzagParam_castSucc, if_neg (by simp only; omega), if_neg (by simp only; omega), hc]
        exact hk
      · refine ⟨⟨e + 2, by omega⟩, k, ?_⟩
        have hc : zigCollapse e₀ (⟨e + 2, by omega⟩ : Fin (M.c + 2)) = e := by
          unfold zigCollapse
          rw [dif_neg (by simp only; omega), dif_neg (by simp only; omega)]
          exact Fin.ext (by simp)
        rw [zigzagParam_castSucc, if_neg (by simp only; omega), if_neg (by simp only; omega), hc]
        exact hk
  · rintro ⟨e, k, rfl⟩
    rw [(periodic_deriv_height K').int_mul k, zigzagParam_castSucc]
    split_ifs
    · exact hx₁
    · exact hx₂
    · exact hcrit _ (hP.deriv_height_castSucc _)

/-- An edge is ascending exactly if the straight piece in its arc ascends. -/
theorem Picture.PresentsBy.up_iff_of_straight (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hρ : 0 < ρ)
    (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ)) : M.up e₀ = true ↔ 0 < V 2 := by
  have hd : deriv (K.height 0) s₁ = V 2 := deriv_height_of_straight hstr (by simpa using hρ)
  cases hσ : M.up e₀
  · have h := hP.deriv_height_neg hσ he₀
    rw [hd] at h
    simp only [Bool.false_eq_true, false_iff, not_lt]
    exact h.le
  · have h := hP.deriv_height_pos hσ he₀
    rw [hd] at h
    simp only [true_iff]
    exact h

/-- The signed size of the zigzag of the picture with a zigzag, for a straight piece with the
velocity `V`. -/
theorem Picture.PresentsBy.signed_size_of_straight (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0) (hρ : 0 < ρ)
    (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ)) (ε : ℝ) :
    (if M.up e₀ = true then ε * |V 2| else -(ε * |V 2|)) = ε * V 2 := by
  by_cases h : M.up e₀ = true
  · rw [if_pos h, abs_of_pos ((hP.up_iff_of_straight hstr hρ he₀).1 h)]
  · have hneg : V 2 < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h' => h ((hP.up_iff_of_straight hstr hρ he₀).2 h')) hV
    rw [if_neg h, abs_of_neg hneg]
    ring

/-- The heights of the two ends of the arc of an ascending edge are below and above the heights
of a straight piece in the arc. -/
theorem Picture.PresentsBy.height_ends_of_up (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hσ : M.up e₀ = true) :
    K.height 0 (s e₀.castSucc) < K.height 0 s₁ - ε * V 2 ∧
      K.height 0 s₁ + ε * V 2 < K.height 0 (s e₀.succ) := by
  have hA := hP.le_sub_of_straight hstr hV he₀
  have hB := hP.add_le_of_straight hstr hV he₀
  have hmono := hP.strictMonoOn_height hσ
  have h1 := hmono ⟨le_refl _, by linarith⟩ (show s₁ - ε ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    (by linarith)
  have h2 := hmono (show s₁ + ε ∈ Icc _ _ from ⟨by linarith, by linarith⟩) ⟨by linarith, le_refl _⟩
    (by linarith)
  rw [height_sub_of_straight hstr hε.le hερ.le] at h1
  rw [height_add_of_straight hstr hε.le hερ.le] at h2
  exact ⟨h1, h2⟩

/-- The heights of the two ends of the arc of a descending edge are above and below the heights
of a straight piece in the arc. -/
theorem Picture.PresentsBy.height_ends_of_down (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hσ : M.up e₀ = false) :
    K.height 0 s₁ - ε * V 2 < K.height 0 (s e₀.castSucc) ∧
      K.height 0 (s e₀.succ) < K.height 0 s₁ + ε * V 2 := by
  have hA := hP.le_sub_of_straight hstr hV he₀
  have hB := hP.add_le_of_straight hstr hV he₀
  have hanti := hP.strictAntiOn_height hσ
  have h1 := hanti ⟨le_refl _, by linarith⟩ (show s₁ - ε ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    (by linarith)
  have h2 := hanti (show s₁ + ε ∈ Icc _ _ from ⟨by linarith, by linarith⟩) ⟨by linarith, le_refl _⟩
    (by linarith)
  rw [height_sub_of_straight hstr hε.le hερ.le] at h1
  rw [height_add_of_straight hstr hε.le hερ.le] at h2
  exact ⟨h1, h2⟩

/-- On the arc of the edge of a straight piece and outside the zigzag, the heights of the knot
are outside the heights of the zigzag. -/
theorem Picture.PresentsBy.le_abs_height_sub_of_straight (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ)) {x : ℝ}
    (hx : x ∈ Ioo (s e₀.castSucc) (s e₀.succ)) (hxε : ε ≤ |x - s₁|) :
    ε * |V 2| ≤ |K.height 0 x - K.height 0 s₁| := by
  have hA := hP.le_sub_of_straight hstr hV he₀
  have hB := hP.add_le_of_straight hstr hV he₀
  by_contra hlt
  rw [not_le] at hlt
  -- the parameter of the straight piece with the height of `x`
  have hu : |(K.height 0 x - K.height 0 s₁) / V 2| < ε := by
    rw [abs_div, div_lt_iff₀ (abs_pos.2 hV)]
    exact hlt
  have hu' := abs_lt.1 hu
  have hmem : s₁ + (K.height 0 x - K.height 0 s₁) / V 2 ∈ Ioo (s e₀.castSucc) (s e₀.succ) :=
    ⟨by linarith, by linarith⟩
  have hh : K.height 0 (s₁ + (K.height 0 x - K.height 0 s₁) / V 2) = K.height 0 x := by
    rw [height_of_straight hstr (by rw [add_sub_cancel_left]; exact (hu.trans hερ).le),
      add_sub_cancel_left]
    field_simp
    ring
  have heq := hP.injOn_height e₀ hmem hx hh
  rw [← heq, add_sub_cancel_left] at hxε
  exact absurd hu (not_lt.2 hxε)

/-- A knot with a zigzag inserted in a straight piece of the arc of an edge coincides with the
knot at the parameters of the period of the critical parameters that are outside the zigzag. -/
theorem Picture.PresentsBy.eq_of_isInsert (hP : M.PresentsBy K s)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hK' : IsInsert Z.toFun K s₁ ε K') {x : ℝ} (hx : x ∈ Icc (s 0) (s 0 + 2 * Real.pi))
    (hxε : ε ≤ |x - s₁|) : K' 0 x = K 0 x := by
  have hA := hP.le_sub_of_straight hstr hV he₀
  have hB := hP.add_le_of_straight hstr hV he₀
  have hs0 : s 0 ≤ s e₀.castSucc := hP.strictMono.monotone (Fin.zero_le _)
  have hsl : s e₀.succ ≤ s 0 + 2 * Real.pi := hP.last ▸ hP.strictMono.monotone (Fin.le_last _)
  exact hK'.eq_of_forall_le hε
    (le_abs_add_int_mul_sub (by linarith) (by linarith) hx hxε)

/-- Inside the zigzag, the point of the knot with a zigzag at a parameter of the `j`-th interval
of monotonicity has a height of the zigzag, and is the point of the `j`-th branch of the scaled
zigzag at that height. -/
theorem IsInsert.planar_eq_branch (hK' : IsInsert Z.toFun K s₁ ε K') (hε : 0 < ε) (hερ : ε < ρ)
    (hρπ : ρ ≤ Real.pi) (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V)
    (hV : V 2 ≠ 0) {j : Fin 3} {x : ℝ} (hxε : |x - s₁| < ε) (hy : (x - s₁) / ε ∈ Z.dom j) :
    |K'.height 0 x - K.height 0 s₁| < ε * |V 2| ∧
      integral.planar K 0 s₁ + (⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ) * ((ε * V 2 : ℝ) : ℂ) *
        ((Z.branch j ((K'.height 0 x - K.height 0 s₁) / (ε * V 2)) : ℝ) : ℂ) =
      integral.planar K' 0 x := by
  have hρ : 0 < ρ := hε.trans hερ
  have hxρ : |x - s₁| ≤ ρ := (hxε.trans hερ).le
  have hne : (x - s₁) / ε ≠ Z.xP ∧ (x - s₁) / ε ≠ Z.xQ := by
    fin_cases j
    · have h : (x - s₁) / ε < Z.xP := hy
      exact ⟨h.ne, (h.trans Z.xP_lt_xQ).ne⟩
    · have h : Z.xP < (x - s₁) / ε ∧ (x - s₁) / ε < Z.xQ := hy
      exact ⟨h.1.ne', h.2.ne⟩
    · have h : Z.xQ < (x - s₁) / ε := hy
      exact ⟨(Z.xP_lt_xQ.trans h).ne', h.ne'⟩
  have hy1 : |(x - s₁) / ε| < 1 := by
    rw [abs_div, abs_of_pos hε, div_lt_one hε]
    exact hxε
  have hp1 := Z.abs_apply_lt_one hy1 hne.1 hne.2
  have hsub : K'.height 0 x - K.height 0 s₁ = ε * V 2 * Z.toFun ((x - s₁) / ε) := by
    rw [hK'.height_straight hε hρ hρπ hstr hxρ]
    ring
  constructor
  · rw [hsub, abs_mul, abs_mul, abs_of_pos hε]
    have hpos : 0 < ε * |V 2| := mul_pos hε (abs_pos.2 hV)
    calc ε * |V 2| * |Z.toFun ((x - s₁) / ε)| < ε * |V 2| * 1 := mul_lt_mul_of_pos_left hp1 hpos
      _ = ε * |V 2| := mul_one _
  · have hdiv : (K'.height 0 x - K.height 0 s₁) / (ε * V 2) = Z.toFun ((x - s₁) / ε) := by
      rw [hsub]
      field_simp
    rw [hdiv, Z.branch_apply hy, hK'.planar_eq (hxρ.trans hρπ), planar_of_straight hstr hxρ]
    congr 1
    have hV' : ((V 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hV
    have hε' : ((ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    push_cast
    field_simp

/-- At a parameter inside the zigzag, on the `j`-th interval of monotonicity, the position of
the `j`-th edge of the zigzag of the picture with a zigzag at the height of the knot with a
zigzag is the complex coordinate of that knot. -/
theorem Picture.PresentsBy.zigzag_pos_inner (hP : M.PresentsBy K s) (Z : ZigzagProfile)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hK' : IsInsert Z.toFun K s₁ ε K') {e : Fin (M.c + 2)} (he : InZig e₀ e) {x : ℝ}
    (hxε : |x - s₁| < ε) (hy : (x - s₁) / ε ∈ Z.dom (zigPlace e₀ e)) :
    (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).pos e (K'.height 0 x) =
      integral.planar K' 0 x := by
  obtain ⟨h1, h2⟩ :=
    hK'.planar_eq_branch hε hερ (hP.le_pi_of_straight hstr hV he₀) hstr hV hxε hy
  simp only [Picture.zigzag]
  rw [if_pos ⟨he.1, he.2, h1⟩, hP.signed_size_of_straight hstr hV (hε.trans hερ) he₀ ε]
  exact h2

/-- At a parameter of the arc of the edge of the straight piece outside the zigzag, the position
of an edge of the zigzag of the picture with a zigzag at the height of the knot with a zigzag is
the complex coordinate of that knot. -/
theorem Picture.PresentsBy.zigzag_pos_outer (hP : M.PresentsBy K s) (Z : ZigzagProfile)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hK' : IsInsert Z.toFun K s₁ ε K') {e : Fin (M.c + 2)} (he : InZig e₀ e) {x : ℝ}
    (hx : x ∈ Ioo (s e₀.castSucc) (s e₀.succ)) (hxε : ε ≤ |x - s₁|) :
    (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).pos e (K'.height 0 x) =
      integral.planar K' 0 x := by
  have hs0 : s 0 ≤ s e₀.castSucc := hP.strictMono.monotone (Fin.zero_le _)
  have hsl : s e₀.succ ≤ s 0 + 2 * Real.pi := hP.last ▸ hP.strictMono.monotone (Fin.le_last _)
  have hK := hP.eq_of_isInsert hstr hV hε hερ he₀ hK' (x := x)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ hxε
  have hh : K'.height 0 x = K.height 0 x := by
    change K' 0 x 2 = K 0 x 2
    rw [hK]
  have hpl : integral.planar K' 0 x = integral.planar K 0 x := by
    unfold integral.planar
    rw [hK]
  have hfar := hP.le_abs_height_sub_of_straight hstr hV hερ he₀ hx hxε
  simp only [Picture.zigzag]
  rw [hh, if_neg fun h => absurd h.2.2 (not_lt.2 hfar), (zigCollapse_eq_self_iff e₀ e).2 he, hpl]
  exact hP.pos e₀ x hx

/-- The edges of the picture with a zigzag are the arcs of the knot with a zigzag between its
critical parameters. -/
theorem Picture.PresentsBy.zigzag_edge (hP : M.PresentsBy K s) (Z : ZigzagProfile)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hK' : IsInsert Z.toFun K s₁ ε K') (e : Fin (M.c + 2)) :
    ((M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
        ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).up e = true ↔
      K'.height 0 (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.castSucc) <
        K'.height 0 (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.succ)) ∧
    (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
        ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).lo e =
      min (K'.height 0 (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.castSucc))
        (K'.height 0 (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.succ)) ∧
    (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
        ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).hi e =
      max (K'.height 0 (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.castSucc))
        (K'.height 0 (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.succ)) ∧
    ∀ x ∈ Ioo (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.castSucc)
        (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) e.succ),
      (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
        ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).pos e (K'.height 0 x) =
        integral.planar K' 0 x := by
  have hρ : 0 < ρ := hε.trans hερ
  have hρπ : ρ ≤ Real.pi := hP.le_pi_of_straight hstr hV he₀
  have hA := hP.le_sub_of_straight hstr hV he₀
  have hB := hP.add_le_of_straight hstr hV he₀
  have hs0 : s 0 ≤ s e₀.castSucc := hP.strictMono.monotone (Fin.zero_le _)
  have hsl : s e₀.succ ≤ s 0 + 2 * Real.pi := hP.last ▸ hP.strictMono.monotone (Fin.le_last _)
  have hP1 := Z.neg_one_lt_xP
  have hPQ := Z.xP_lt_xQ
  have hQ1 := Z.xQ_lt_one
  have hεP : -ε < ε * Z.xP := by nlinarith
  have hεPQ : ε * Z.xP < ε * Z.xQ := mul_lt_mul_of_pos_left hPQ hε
  have hεQ : ε * Z.xQ < ε := by nlinarith
  -- the knot with a zigzag away from the zigzag
  have hfar : ∀ x ∈ Icc (s 0) (s 0 + 2 * Real.pi), ε ≤ |x - s₁| →
      K'.height 0 x = K.height 0 x ∧ integral.planar K' 0 x = integral.planar K 0 x := by
    intro x hx hxε
    have hK := hP.eq_of_isInsert hstr hV hε hερ he₀ hK' hx hxε
    constructor
    · change K' 0 x 2 = K 0 x 2
      rw [hK]
    · unfold integral.planar
      rw [hK]
  -- the heights at the two critical points of the zigzag
  have hx₁ : K'.height 0 (s₁ + ε * Z.xP) = K.height 0 s₁ + ε * V 2 := by
    rw [hK'.height_straight hε hρ hρπ hstr
      (by rw [add_sub_cancel_left, abs_le]; constructor <;> linarith), add_sub_cancel_left,
      mul_div_cancel_left₀ _ hε.ne', Z.apply_xP, mul_one]
  have hx₂ : K'.height 0 (s₁ + ε * Z.xQ) = K.height 0 s₁ - ε * V 2 := by
    rw [hK'.height_straight hε hρ hρπ hstr
      (by rw [add_sub_cancel_left, abs_le]; constructor <;> linarith), add_sub_cancel_left,
      mul_div_cancel_left₀ _ hε.ne', Z.apply_xQ]
    ring
  have hAK : K'.height 0 (s e₀.castSucc) = K.height 0 (s e₀.castSucc) :=
    (hfar _ ⟨hs0, by linarith⟩ (by rw [abs_of_neg (by linarith)]; linarith)).1
  have hDK : K'.height 0 (s e₀.succ) = K.height 0 (s e₀.succ) :=
    (hfar _ ⟨by linarith, hsl⟩ (by rw [abs_of_pos (by linarith)]; linarith)).1
  -- the two directions of the edge
  have hup : M.up e₀ = true →
      (K.height 0 (s e₀.castSucc) < K.height 0 s₁ - ε * V 2 ∧
        K.height 0 s₁ + ε * V 2 < K.height 0 (s e₀.succ)) ∧ |V 2| = V 2 ∧ 0 < ε * V 2 ∧
        M.lo e₀ = K.height 0 (s e₀.castSucc) ∧ M.hi e₀ = K.height 0 (s e₀.succ) := by
    intro hσ
    have h := hP.height_ends_of_up hstr hV hε hερ he₀ hσ
    have hV' : 0 < V 2 := (hP.up_iff_of_straight hstr hρ he₀).1 hσ
    have hεV : 0 < ε * V 2 := mul_pos hε hV'
    refine ⟨h, abs_of_pos hV', hεV, ?_, ?_⟩
    · rw [hP.lo e₀, min_eq_left (by linarith)]
    · rw [hP.hi e₀, max_eq_right (by linarith)]
  have hdown : M.up e₀ = false →
      (K.height 0 s₁ - ε * V 2 < K.height 0 (s e₀.castSucc) ∧
        K.height 0 (s e₀.succ) < K.height 0 s₁ + ε * V 2) ∧ |V 2| = -V 2 ∧ ε * V 2 < 0 ∧
        M.lo e₀ = K.height 0 (s e₀.succ) ∧ M.hi e₀ = K.height 0 (s e₀.castSucc) := by
    intro hσ
    have h := hP.height_ends_of_down hstr hV hε hερ he₀ hσ
    have hV' : V 2 < 0 := lt_of_le_of_ne
      (not_lt.1 fun h' => by simp [(hP.up_iff_of_straight hstr hρ he₀).2 h'] at hσ) hV
    have hεV : ε * V 2 < 0 := mul_neg_of_pos_of_neg hε hV'
    refine ⟨h, abs_of_neg hV', hεV, ?_, ?_⟩
    · rw [hP.lo e₀, min_eq_right (by linarith)]
    · rw [hP.hi e₀, max_eq_left (by linarith)]
  rw [zigzagParam_castSucc, zigzagParam_succ]
  by_cases hin : InZig e₀ e
  · have hc : zigCollapse e₀ e = e₀ := (zigCollapse_eq_self_iff e₀ e).2 hin
    have hin' := hin
    obtain ⟨hin1, hin2⟩ := hin'
    by_cases ha : (e : ℕ) = e₀
    · -- the first edge of the zigzag
      rw [if_neg (by omega), if_neg (by omega), if_pos ha, hc, hAK, hx₁]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Picture.zigzag, zigUp, hc]
        rw [if_neg (by omega)]
        cases hσ : M.up e₀
        · obtain ⟨h, -, hεV, -, -⟩ := hdown hσ
          exact iff_of_false Bool.false_ne_true (not_lt.2 (by linarith))
        · obtain ⟨h, -, hεV, -, -⟩ := hup hσ
          exact iff_of_true rfl (by linarith)
      · simp only [Picture.zigzag, hc]
        cases hσ : M.up e₀
        · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hdown hσ
          rw [if_neg Bool.false_ne_true, if_pos (by omega), min_eq_right (by linarith), habs]
          ring
        · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hup hσ
          rw [if_pos rfl, if_neg (by omega), min_eq_left (by linarith), hlo]
      · simp only [Picture.zigzag, hc]
        cases hσ : M.up e₀
        · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hdown hσ
          rw [if_neg Bool.false_ne_true, if_neg (by omega), max_eq_left (by linarith), hhi]
        · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hup hσ
          rw [if_pos rfl, if_pos (by omega), max_eq_right (by linarith), habs]
      · intro x hx
        by_cases hxε : |x - s₁| < ε
        · refine hP.zigzag_pos_inner Z hstr hV hε hερ he₀ hK' hin hxε ?_
          have hpl : zigPlace e₀ e = 0 := (zigPlace_eq_iff e₀ hin 0).2 (by simpa using ha)
          rw [hpl]
          change (x - s₁) / ε < Z.xP
          rw [div_lt_iff₀ hε]
          linarith [hx.2]
        · exact hP.zigzag_pos_outer Z hstr hV hε hερ he₀ hK' hin ⟨hx.1, by linarith [hx.2]⟩
            (not_lt.1 hxε)
    · by_cases hb : (e : ℕ) = e₀ + 1
      · -- the middle edge of the zigzag
        rw [if_pos hb, if_neg ha, if_pos hb, hx₁, hx₂]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [Picture.zigzag, zigUp, hc]
          rw [if_pos hb]
          cases hσ : M.up e₀
          · obtain ⟨h, -, hεV, -, -⟩ := hdown hσ
            exact iff_of_true rfl (by linarith)
          · obtain ⟨h, -, hεV, -, -⟩ := hup hσ
            exact iff_of_false (by simp) (not_lt.2 (by linarith))
        · simp only [Picture.zigzag, hc]
          cases hσ : M.up e₀
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hdown hσ
            rw [if_neg Bool.false_ne_true, if_pos (by omega), min_eq_left (by linarith), habs]
            ring
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hup hσ
            rw [if_pos rfl, if_pos (by omega), min_eq_right (by linarith), habs]
        · simp only [Picture.zigzag, hc]
          cases hσ : M.up e₀
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hdown hσ
            rw [if_neg Bool.false_ne_true, if_pos (by omega), max_eq_right (by linarith), habs]
            ring
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hup hσ
            rw [if_pos rfl, if_pos (by omega), max_eq_left (by linarith), habs]
        · intro x hx
          have hxε : |x - s₁| < ε := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
          refine hP.zigzag_pos_inner Z hstr hV hε hερ he₀ hK' hin hxε ?_
          have hpl : zigPlace e₀ e = 1 := (zigPlace_eq_iff e₀ hin 1).2 (by simpa using hb)
          rw [hpl]
          change Z.xP < (x - s₁) / ε ∧ (x - s₁) / ε < Z.xQ
          rw [lt_div_iff₀ hε, div_lt_iff₀ hε]
          constructor <;> linarith [hx.1, hx.2]
      · -- the last edge of the zigzag
        have hd : (e : ℕ) = e₀ + 2 := by omega
        rw [if_neg hb, if_pos hd, if_neg ha, if_neg hb, hc, hx₂, hDK]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [Picture.zigzag, zigUp, hc]
          rw [if_neg hb]
          cases hσ : M.up e₀
          · obtain ⟨h, -, hεV, -, -⟩ := hdown hσ
            exact iff_of_false Bool.false_ne_true (not_lt.2 (by linarith))
          · obtain ⟨h, -, hεV, -, -⟩ := hup hσ
            exact iff_of_true rfl (by linarith)
        · simp only [Picture.zigzag, hc]
          cases hσ : M.up e₀
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hdown hσ
            rw [if_neg Bool.false_ne_true, if_neg (by omega), min_eq_right (by linarith), hlo]
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hup hσ
            rw [if_pos rfl, if_pos (by omega), min_eq_left (by linarith), habs]
        · simp only [Picture.zigzag, hc]
          cases hσ : M.up e₀
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hdown hσ
            rw [if_neg Bool.false_ne_true, if_pos (by omega), max_eq_left (by linarith), habs]
            ring
          · obtain ⟨h, habs, hεV, hlo, hhi⟩ := hup hσ
            rw [if_pos rfl, if_neg (by omega), max_eq_right (by linarith), hhi]
        · intro x hx
          by_cases hxε : |x - s₁| < ε
          · refine hP.zigzag_pos_inner Z hstr hV hε hερ he₀ hK' hin hxε ?_
            have hpl : zigPlace e₀ e = 2 := (zigPlace_eq_iff e₀ hin 2).2 (by simpa using hd)
            rw [hpl]
            change Z.xQ < (x - s₁) / ε
            rw [lt_div_iff₀ hε]
            linarith [hx.1]
          · exact hP.zigzag_pos_outer Z hstr hV hε hερ he₀ hK' hin ⟨by linarith [hx.1], hx.2⟩
              (not_lt.1 hxε)
  · -- an edge outside the zigzag
    have hout : (e : ℕ) < e₀ ∨ (e₀ : ℕ) + 2 < e := by
      unfold InZig at hin
      omega
    obtain ⟨f, hf⟩ : ∃ f, zigCollapse e₀ e = f := ⟨_, rfl⟩
    have hfe : f ≠ e₀ := fun h => hin ((zigCollapse_eq_self_iff e₀ e).1 (hf.trans h))
    have hf0 : s 0 ≤ s f.castSucc := hP.strictMono.monotone (Fin.zero_le _)
    have hfl : s f.succ ≤ s 0 + 2 * Real.pi := hP.last ▸ hP.strictMono.monotone (Fin.le_last _)
    have hab : s f.castSucc < s f.succ := hP.strictMono Fin.castSucc_lt_succ
    have harc : ∀ x ∈ Icc (s f.castSucc) (s f.succ),
        K'.height 0 x = K.height 0 x ∧ integral.planar K' 0 x = integral.planar K 0 x := by
      intro x hx
      refine hfar x ⟨hf0.trans hx.1, hx.2.trans hfl⟩ ?_
      rcases lt_or_gt_of_ne hfe with hlt | hgt
      · have hle : s f.succ ≤ s e₀.castSucc :=
          hP.strictMono.monotone (Fin.le_def.2 (by
            simp only [Fin.val_succ, Fin.val_castSucc]
            exact Fin.lt_def.1 hlt))
        rw [abs_of_neg (by linarith [hx.2])]
        linarith [hx.2]
      · have hle : s e₀.succ ≤ s f.castSucc :=
          hP.strictMono.monotone (Fin.le_def.2 (by
            simp only [Fin.val_succ, Fin.val_castSucc]
            exact Fin.lt_def.1 hgt))
        rw [abs_of_pos (by linarith [hx.1])]
        linarith [hx.1]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hf,
      (harc _ (left_mem_Icc.2 hab.le)).1, (harc _ (right_mem_Icc.2 hab.le)).1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Picture.zigzag, zigUp]
      rw [if_neg (by omega), hf]
      exact hP.up f
    · simp only [Picture.zigzag]
      rw [if_neg fun h => hin ⟨h.1, h.2.1⟩, hf]
      exact hP.lo f
    · simp only [Picture.zigzag]
      rw [if_neg fun h => hin ⟨h.1, h.2.1⟩, hf]
      exact hP.hi f
    · intro x hx
      simp only [Picture.zigzag]
      rw [if_neg fun h => hin ⟨h.1, h.2.1⟩, hf, (harc x (Ioo_subset_Icc_self hx)).1,
        (harc x (Ioo_subset_Icc_self hx)).2]
      exact hP.pos f x hx

/-- The picture with a zigzag presents the knot with a zigzag with the critical parameters of
the knot and the two critical parameters of the zigzag. -/
theorem Picture.PresentsBy.presentsBy_zigzag (hP : M.PresentsBy K s) (Z : ZigzagProfile)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hK' : IsInsert Z.toFun K s₁ ε K') :
    (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).PresentsBy K'
      (zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ)) := by
  have hA := hP.le_sub_of_straight hstr hV he₀
  have hB := hP.add_le_of_straight hstr hV he₀
  have hP1 := Z.neg_one_lt_xP
  have hPQ := Z.xP_lt_xQ
  have hQ1 := Z.xQ_lt_one
  have h1 : s e₀.castSucc < s₁ + ε * Z.xP := by nlinarith
  have h2 : s₁ + ε * Z.xP < s₁ + ε * Z.xQ := by nlinarith
  have h3 : s₁ + ε * Z.xQ < s e₀.succ := by nlinarith
  have hedge := hP.zigzag_edge Z hstr hV hε hερ he₀ hK'
  have hlast : zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) (Fin.last (M.c + 2)) =
      zigzagParam s e₀ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ) 0 + 2 * Real.pi := by
    rw [zigzagParam_last, zigzagParam_zero, hP.last]
  exact
    { strictMono := strictMono_zigzagParam hP.strictMono h1 h2 h3
      last := hlast
      crit := hP.crit_zigzag Z hstr hV hε hερ he₀ hK'
      up := fun e => (hedge e).1
      lo := fun e => (hedge e).2.1
      hi := fun e => (hedge e).2.2.1
      pos := fun e => (hedge e).2.2.2 }

end presents

/-- Let the picture `M` present the knot `K` with the critical parameters `s`, and let `K` be
the straight line `x ↦ K s₁ + (x - s₁) V` with `V 2 ≠ 0` at the parameters within `ρ` of `s₁`,
a parameter of the arc of the edge `e₀`.  Then the picture with a zigzag of size `ε |V 2|` on
the edge `e₀` at the height of `s₁` presents every knot `K'` that is `K` with a zigzag of the
profile `Z` and the size `ε < ρ` inserted at `s₁`. -/
theorem Picture.PresentsBy.presents_zigzag {K K' : Knot3} {M : Picture}
    {s : Fin (M.c + 1) → ℝ} (hP : M.PresentsBy K s) (Z : ZigzagProfile) {s₁ ρ ε : ℝ}
    {V : EuclideanSpace ℝ (Fin 3)}
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hε : 0 < ε) (hερ : ε < ρ) {e₀ : Fin M.c} (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    (hK' : IsInsert Z.toFun K s₁ ε K') :
    (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) (ε * |V 2|)).Presents K' :=
  Picture.presents_iff.2 ⟨_, hP.presentsBy_zigzag Z hstr hV hε hερ he₀ hK'⟩

end Invariance

end Kontsevich

end
