/-
The integral over a small zigzag of a word with a chord that leaves the zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagFormBound
import Canon.Lemmas.Kontsevich.Invariance.WordBound
import Canon.Lemmas.Analysis.GuardedProduct
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A slab word with a foreign letter

In the picture with a zigzag of size `ε`, the integral over the heights of the zigzag of a word
of chords is scaled to an integral over decreasing sequences in `(-1, 1)`.  A chord between two
edges of the zigzag contributes the form of the open zigzag picture, which does not depend on
`ε`; a chord with a foot outside the zigzag contributes a factor `ε`, because its form stays
bounded, up to inverse square roots, while the slab has height `2 ε`.  Hence the integral of a
word with such a chord is `O(ε)`, as soon as the poles at the two critical points of the zigzag
are guarded.

## Main results

* `Kontsevich.Invariance.setIntegral_strictAnti_comp_affine`: the affine change of variables on
  the decreasing sequences.
* `Kontsevich.Invariance.Picture.IsMorseLike.exists_norm_zigzag_slab_wordIntegral_le`: the bound
  `K ε` for the integral over the zigzag of a word with a chord that does not join two edges of
  the zigzag.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter ChordDiagram PowerSingularity

noncomputable section

namespace Kontsevich

namespace Invariance

/-- An affine change of variables on the decreasing sequences: the heights `h + ε θ` with
`ε > 0` decrease exactly when the `θ` do, and the volume is multiplied by `ε ^ n`. -/
theorem setIntegral_strictAnti_comp_affine {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin n → ℝ) → E) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ τ in {τ : Fin n → ℝ | StrictAnti τ}, f τ =
      ε ^ n • ∫ θ in {θ : Fin n → ℝ | StrictAnti θ}, f fun j => h + ε * θ j := by
  have hS := measurableSet_strictAnti n
  rw [← integral_indicator hS, ← integral_indicator hS]
  set g := indicator {τ : Fin n → ℝ | StrictAnti τ} f with hg
  have h1 : ∫ τ, g (τ + fun _ => h) = ∫ τ, g τ := integral_add_right_eq_self g _
  have h2 := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ))
    (fun x => g (x + fun _ => h)) ε
  have h3 : ∀ θ : Fin n → ℝ,
      indicator {θ : Fin n → ℝ | StrictAnti θ} (fun θ => f fun j => h + ε * θ j) θ =
        g (ε • θ + fun _ => h) := by
    intro θ
    have hiff : StrictAnti (ε • θ + fun _ => h) ↔ StrictAnti θ := by
      constructor
      · intro hθ i j hij
        have := hθ hij
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_lt_add_iff_right] at this
        exact lt_of_mul_lt_mul_left this hε.le
      · intro hθ i j hij
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_lt_add_iff_right]
        exact mul_lt_mul_of_pos_left (hθ hij) hε
    have hfun : (fun j => h + ε * θ j) = ε • θ + fun _ => h := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    by_cases hθ : StrictAnti θ
    · rw [indicator_of_mem (by exact hθ), hg, indicator_of_mem (by exact hiff.2 hθ), hfun]
    · rw [indicator_of_notMem (by exact hθ), hg,
        indicator_of_notMem (by exact fun h' => hθ (hiff.1 h'))]
  simp only [h3]
  rw [h2, h1, Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hε n)), smul_smul,
    mul_inv_cancel₀ (pow_pos hε n).ne', one_smul]

/-- The sum of the inverse square roots of the distances to `1` and to `-1` is at least `1`
between `-1` and `1`. -/
theorem one_le_rpow_add_rpow {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) :
    1 ≤ |θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ) := by
  have h1 : 0 ≤ |θ - 1| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have h2 : 0 ≤ |θ + 1| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total 0 θ with h0 | h0
  · have h3 : 1 ≤ |θ - 1| ^ (-(1 / 2) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.2 (by linarith [hθ.2]))
        (by rw [abs_le]; constructor <;> linarith [hθ.2]) (by norm_num)
    linarith
  · have h3 : 1 ≤ |θ + 1| ^ (-(1 / 2) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.2 (by linarith [hθ.1]))
        (by rw [abs_le]; constructor <;> linarith [hθ.1]) (by norm_num)
    linarith

section zigzag

variable (M : Picture) (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ)

/-- A height of an edge of the slab of the picture with a zigzag lies in the slab. -/
theorem Picture.abs_sub_lt_of_alive_zigzag_slab {ε : ℝ} {k : Fin (M.c + 2)} {t : ℝ}
    (h : (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive k t) :
    |t - h₁| < ε := by
  obtain ⟨h1, h2⟩ := h
  have h1' : h₁ - ε < t := lt_of_le_of_lt (le_max_right _ _) h1
  have h2' : t < h₁ + ε := lt_of_lt_of_le h2 (min_le_right _ _)
  rw [abs_lt]
  constructor <;> linarith

/-- An edge outside the zigzag with a height in the slab comes from an edge of the picture
whose interval of heights contains the window. -/
theorem Picture.lt_of_alive_zigzag_slab {ε d : ℝ} (hεd : ε < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    {k : Fin (M.c + 2)} (hk : ¬ InZig e₀ k) {t : ℝ}
    (h : (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive k t) :
    M.lo (zigCollapse e₀ k) < h₁ - d ∧ h₁ + d < M.hi (zigCollapse e₀ k) := by
  have ht := abs_lt.1 (M.abs_sub_lt_of_alive_zigzag_slab Z e₀ h₁ z₀ w h)
  obtain ⟨h1, h2⟩ := h
  have hlo : (M.zigzag Z e₀ h₁ z₀ w ε).lo k = M.lo (zigCollapse e₀ k) :=
    if_neg fun h' => hk ⟨h'.1, h'.2.1⟩
  have hhi : (M.zigzag Z e₀ h₁ z₀ w ε).hi k = M.hi (zigCollapse e₀ k) :=
    if_neg fun h' => hk ⟨h'.1, h'.2.1⟩
  have h1' : M.lo (zigCollapse e₀ k) < t := hlo ▸ lt_of_le_of_lt (le_max_left _ _) h1
  have h2' : t < M.hi (zigCollapse e₀ k) := hhi ▸ lt_of_lt_of_le h2 (min_le_left _ _)
  obtain ⟨hw1, hw2⟩ := hwin (zigCollapse e₀ k)
  constructor
  · by_contra hcon
    exact hw1 ⟨not_lt.1 hcon, by linarith⟩
  · by_contra hcon
    exact hw2 ⟨by linarith, not_lt.1 hcon⟩

/-- The position of an edge outside the zigzag is its position in the picture without the
zigzag. -/
theorem Picture.zigzag_pos_of_not_inZig {ε : ℝ} {k : Fin (M.c + 2)} (hk : ¬ InZig e₀ k) :
    (M.zigzag Z e₀ h₁ z₀ w ε).pos k = M.pos (zigCollapse e₀ k) := by
  funext t
  exact if_neg fun h' => hk ⟨h'.1, h'.2.1⟩

/-- The position of an edge of the zigzag at a height of the slab. -/
theorem Picture.zigzag_pos_of_inZig {ε : ℝ} {k : Fin (M.c + 2)} (hk : InZig e₀ k) {t : ℝ}
    (ht : |t - h₁| < ε) :
    (M.zigzag Z e₀ h₁ z₀ w ε).pos k t =
      z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) ((t - h₁) / (if M.up e₀ then ε else -ε)) : ℂ) :=
  if_pos ⟨hk.1, hk.2, ht⟩

/-- The position of an edge of the zigzag at the height `h₁ + ε θ` of the slab. -/
theorem Picture.zigzag_pos_affine {ε : ℝ} (hε : 0 < ε) {k : Fin (M.c + 2)} (hk : InZig e₀ k)
    {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) :
    (M.zigzag Z e₀ h₁ z₀ w ε).pos k (h₁ + ε * θ) =
      z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ) : ℂ) := by
  have ht : |h₁ + ε * θ - h₁| < ε := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    have : |θ| < 1 := abs_lt.2 hθ
    nlinarith
  have hdiv : ε * θ / (if M.up e₀ then ε else -ε) = if M.up e₀ then θ else -θ := by
    have hε' := hε.ne'
    split_ifs <;> field_simp
  rw [M.zigzag_pos_of_inZig Z e₀ h₁ z₀ w hk ht, add_sub_cancel_left, hdiv]

/-- The velocity of an edge of the zigzag at the height `h₁ + ε θ` of the slab: `w` times the
slope of its branch. -/
theorem Picture.hasDerivAt_zigzag_pos {ε : ℝ} (hε : 0 < ε) {k : Fin (M.c + 2)}
    (hk : InZig e₀ k) {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt ((M.zigzag Z e₀ h₁ z₀ w ε).pos k)
      (w * ((deriv (Z.branch (zigPlace e₀ k)) (if M.up e₀ then θ else -θ) : ℝ) : ℂ))
      (h₁ + ε * θ) := by
  set lam : ℝ := if M.up e₀ then ε else -ε with hlam
  set u : ℝ := if M.up e₀ then θ else -θ with hu
  have hlam0 : lam ≠ 0 := by
    rw [hlam]
    split_ifs
    · exact hε.ne'
    · exact (neg_neg_of_pos hε).ne
  have hu1 : u ∈ Ioo (-1 : ℝ) 1 := by
    rw [hu]
    split_ifs
    · exact hθ
    · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hut : (h₁ + ε * θ - h₁) / lam = u := by
    rw [add_sub_cancel_left, hlam, hu]
    split_ifs
    · field_simp
    · field_simp
  have ht : |h₁ + ε * θ - h₁| < ε := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
    have : |θ| < 1 := abs_lt.2 hθ
    nlinarith
  have hb := (Z.hasDerivAt_branch (ZigzagProfile.mem_heights_of_mem_Ioo hu1 (zigPlace e₀ k)))
  have hb' : HasDerivAt (Z.branch (zigPlace e₀ k))
      (deriv (Z.branch (zigPlace e₀ k)) u) ((h₁ + ε * θ - h₁) / lam) := by
    rw [hut, hb.deriv]
    exact hb
  have hin : HasDerivAt (fun t : ℝ => (t - h₁) / lam) (1 / lam) (h₁ + ε * θ) :=
    ((hasDerivAt_id _).sub_const h₁).div_const lam
  have hcomp : HasDerivAt (fun t : ℝ => Z.branch (zigPlace e₀ k) ((t - h₁) / lam))
      (deriv (Z.branch (zigPlace e₀ k)) u * (1 / lam)) (h₁ + ε * θ) :=
    hb'.comp (h₁ + ε * θ) hin
  have hF : HasDerivAt (fun t : ℝ => z₀ + w * (lam : ℂ) *
      (Z.branch (zigPlace e₀ k) ((t - h₁) / lam) : ℂ))
      (w * (lam : ℂ) * ((deriv (Z.branch (zigPlace e₀ k)) u * (1 / lam) : ℝ) : ℂ))
      (h₁ + ε * θ) :=
    (hcomp.ofReal_comp.const_mul (w * (lam : ℂ))).const_add z₀
  have hval : w * (lam : ℂ) * ((deriv (Z.branch (zigPlace e₀ k)) u * (1 / lam) : ℝ) : ℂ) =
      w * ((deriv (Z.branch (zigPlace e₀ k)) u : ℝ) : ℂ) := by
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam0
    push_cast
    field_simp
  rw [hval] at hF
  refine hF.congr_of_eventuallyEq ?_
  have hopen : IsOpen {t : ℝ | |t - h₁| < ε} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds ht] with t ht'
  exact M.zigzag_pos_of_inZig Z e₀ h₁ z₀ w hk ht'

/-- A chord between two edges of the zigzag: in the scaled height its form, times `ε`, is at
most the form of the open zigzag picture. -/
theorem Picture.zigzag_form_inZig_le {ε : ℝ} (hε : 0 < ε) {k k' : Fin (M.c + 2)}
    (hk : InZig e₀ k) (hk' : InZig e₀ k') {θ : ℝ} (hθ : θ ∈ Ioo (-1 : ℝ) 1) :
    ε * ‖(M.zigzag Z e₀ h₁ z₀ w ε).form (k, k') (h₁ + ε * θ)‖ ≤
      ‖(Z.picture (M.up e₀)).form (zigPlace e₀ k, zigPlace e₀ k') θ‖ := by
  have hu1 : (if M.up e₀ then θ else -θ) ∈ Ioo (-1 : ℝ) 1 := by
    split_ifs
    · exact hθ
    · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hG : ∀ a : Fin 3, HasDerivAt ((Z.picture (M.up e₀)).pos a)
      ((deriv (Z.branch a) (if M.up e₀ then θ else -θ) *
        (if M.up e₀ then 1 else -1 : ℝ) : ℝ) : ℂ) θ := by
    intro a
    have hb := Z.hasDerivAt_branch (ZigzagProfile.mem_heights_of_mem_Ioo hu1 a)
    have hb' : HasDerivAt (Z.branch a) (deriv (Z.branch a) (if M.up e₀ then θ else -θ))
        (if M.up e₀ then θ else -θ) := by
      rw [hb.deriv]
      exact hb
    have hin : HasDerivAt (fun θ' : ℝ => if M.up e₀ then θ' else -θ')
        (if M.up e₀ then 1 else -1 : ℝ) θ := by
      cases M.up e₀
      · simp only [Bool.false_eq_true, if_false]
        exact (hasDerivAt_id' θ).neg
      · simp only [if_true]
        exact hasDerivAt_id' θ
    exact (hb'.comp θ hin).ofReal_comp
  set D : Fin 3 → ℝ := fun a => deriv (Z.branch a) (if M.up e₀ then θ else -θ) with hD
  set x : Fin 3 → ℝ := fun a => Z.branch a (if M.up e₀ then θ else -θ) with hx
  set lam : ℝ := if M.up e₀ then ε else -ε with hlam
  set σ : ℝ := if M.up e₀ then 1 else -1 with hσ
  have e1 : (M.zigzag Z e₀ h₁ z₀ w ε).form (k, k') (h₁ + ε * θ) =
      (w * ((D (zigPlace e₀ k) - D (zigPlace e₀ k') : ℝ) : ℂ)) /
        (w * ((lam * (x (zigPlace e₀ k) - x (zigPlace e₀ k')) : ℝ) : ℂ)) := by
    change (deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos k) (h₁ + ε * θ) -
        deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos k') (h₁ + ε * θ)) /
      ((M.zigzag Z e₀ h₁ z₀ w ε).pos k (h₁ + ε * θ) -
        (M.zigzag Z e₀ h₁ z₀ w ε).pos k' (h₁ + ε * θ)) = _
    rw [(M.hasDerivAt_zigzag_pos Z e₀ h₁ z₀ w hε hk hθ).deriv,
      (M.hasDerivAt_zigzag_pos Z e₀ h₁ z₀ w hε hk' hθ).deriv,
      M.zigzag_pos_affine Z e₀ h₁ z₀ w hε hk hθ, M.zigzag_pos_affine Z e₀ h₁ z₀ w hε hk' hθ]
    push_cast
    congr 1 <;> ring
  have e2 : (Z.picture (M.up e₀)).form (zigPlace e₀ k, zigPlace e₀ k') θ =
      (((D (zigPlace e₀ k) - D (zigPlace e₀ k')) * σ : ℝ) : ℂ) /
        ((x (zigPlace e₀ k) - x (zigPlace e₀ k') : ℝ) : ℂ) := by
    change (deriv ((Z.picture (M.up e₀)).pos (zigPlace e₀ k)) θ -
        deriv ((Z.picture (M.up e₀)).pos (zigPlace e₀ k')) θ) /
      (((x (zigPlace e₀ k) : ℝ) : ℂ) - ((x (zigPlace e₀ k') : ℝ) : ℂ)) = _
    rw [(hG _).deriv, (hG _).deriv]
    push_cast
    congr 1
    ring
  have hlam' : |lam| = ε := by
    rw [hlam]
    split_ifs
    · exact abs_of_pos hε
    · rw [abs_neg, abs_of_pos hε]
  have hσ' : |σ| = 1 := by
    rw [hσ]
    split_ifs <;> simp
  rw [e1, e2, norm_div, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, hlam', hσ', mul_one]
  rcases eq_or_ne w 0 with hw | hw
  · rw [hw, norm_zero, zero_mul, zero_div, mul_zero]
    exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [mul_div_mul_left _ _ (norm_ne_zero_iff.2 hw), ← mul_div_assoc,
      mul_div_mul_left _ _ hε.ne']

end zigzag

/-- In the picture of a Morse knot the form of two different edges is bounded on a window of
heights inside the intervals of heights of both edges. -/
theorem Picture.IsMorseLike.exists_norm_form_le_of_window {M : Picture} (hM : M.IsMorseLike)
    {h₁ d : ℝ} {g g' : Fin M.c} (hgg' : g ≠ g')
    (hg : M.lo g < h₁ - d ∧ h₁ + d < M.hi g) (hg' : M.lo g' < h₁ - d ∧ h₁ + d < M.hi g') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (h₁ - d) (h₁ + d), ‖M.form (g, g') t‖ ≤ C := by
  have hsub : Icc (h₁ - d) (h₁ + d) ⊆ {t | M.Alive g t ∧ M.Alive g' t} := fun t ht =>
    ⟨⟨hg.1.trans_le ht.1, ht.2.trans_lt hg.2⟩, ⟨hg'.1.trans_le ht.1, ht.2.trans_lt hg'.2⟩⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hM.continuousOn_form hgg').mono hsub)
  exact ⟨max C 0, le_max_right _ _, fun t ht => (hC t ht).trans (le_max_left _ _)⟩

/-- A chord between an edge of the zigzag and an edge `g` outside it: for small `ε` its form at
the scaled height `θ` of the slab is bounded by the inverse square roots of the distances of
`θ` to `1` and `-1`.  The edge `g` stays away from the zigzag, which shrinks to the point `z₀`,
and the slopes of the branches of the zigzag are bounded by these inverse square roots. -/
theorem Picture.IsMorseLike.exists_zigzag_form_foreign_le {M : Picture} (hM : M.IsMorseLike)
    (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ d : ℝ} (z₀ w : ℂ) (hd : 0 < d) (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    {g : Fin M.c} (hg : g ≠ e₀) (hgw : M.lo g < h₁ - d ∧ h₁ + d < M.hi g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : Fin (M.c + 2), InZig e₀ k →
      ∀ θ ∈ Ioo (-1 : ℝ) 1,
        ‖(deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos k) (h₁ + ε * θ) -
            deriv (M.pos g) (h₁ + ε * θ)) /
          ((M.zigzag Z e₀ h₁ z₀ w ε).pos k (h₁ + ε * θ) - M.pos g (h₁ + ε * θ))‖ ≤
          C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C₁, hC₁, hbr⟩ := Z.exists_deriv_branch_le
  have hz₀ : M.pos e₀ h₁ = z₀ := by
    rw [hstr h₁ ⟨by linarith, by linarith⟩, sub_self, Complex.ofReal_zero, mul_zero, add_zero]
  have hgal : M.Alive g h₁ := ⟨by linarith [hgw.1], by linarith [hgw.2]⟩
  have hne : M.pos g h₁ ≠ z₀ := hz₀ ▸ hM.pos_ne g e₀ h₁ hg hgal he₀
  have hρ : 0 < ‖M.pos g h₁ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set ρ : ℝ := ‖M.pos g h₁ - z₀‖ with hρdef
  have hsub : Icc (h₁ - d) (h₁ + d) ⊆ Ioo (M.lo g) (M.hi g) := fun t ht =>
    ⟨hgw.1.trans_le ht.1, ht.2.trans_lt hgw.2⟩
  have hdc : ContinuousOn (deriv (M.pos g)) (Ioo (M.lo g) (M.hi g)) :=
    (hM.smooth g).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdc.mono hsub)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD h₁ ⟨by linarith, by linarith⟩)
  have hca : ContinuousAt (M.pos g) h₁ :=
    (hM.smooth g).continuousOn.continuousAt (Ioo_mem_nhds hgal.1 hgal.2)
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.1 hca (ρ / 4) (by positivity)
  refine ⟨(‖w‖ * C₁ + D) * (2 / ρ), by positivity, ?_⟩
  have hε₁ : 0 < min (min δ d) (ρ / (4 * (‖w‖ + 1))) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε k hk θ hθ
  have hε0 : 0 < ε := hε.1
  have hεδ : ε < δ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεd : ε < d := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεw : ‖w‖ * ε ≤ ρ / 4 := by
    have h1 : ε < ρ / (4 * (‖w‖ + 1)) := hε.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg w]
  have hθ' : |θ| < 1 := abs_lt.2 hθ
  have ht : |h₁ + ε * θ - h₁| < ε := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε0]
    nlinarith
  have htw : h₁ + ε * θ ∈ Icc (h₁ - d) (h₁ + d) := by
    have := abs_lt.1 ht
    constructor <;> linarith
  have hu1 : (if M.up e₀ then θ else -θ) ∈ Ioo (-1 : ℝ) 1 := by
    split_ifs
    · exact hθ
    · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hS : |(if M.up e₀ then θ else -θ) - 1| ^ (-(1 / 2) : ℝ) +
      |(if M.up e₀ then θ else -θ) + 1| ^ (-(1 / 2) : ℝ) =
      |θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ) := by
    split_ifs
    · rfl
    · rw [show -θ - 1 = -(θ + 1) by ring, show -θ + 1 = -(θ - 1) by ring, abs_neg, abs_neg,
        add_comm]
  have hS1 := one_le_rpow_add_rpow hθ
  set S : ℝ := |θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ) with hSdef
  -- the numerator
  have hnum : ‖deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos k) (h₁ + ε * θ) -
      deriv (M.pos g) (h₁ + ε * θ)‖ ≤ ‖w‖ * (C₁ * S) + D := by
    rw [(M.hasDerivAt_zigzag_pos Z e₀ h₁ z₀ w hε0 hk hθ).deriv]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hD _ htw))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    have := hbr (zigPlace e₀ k) _ hu1
    rwa [hS] at this
  -- the denominator
  have hden : ρ / 2 ≤ ‖(M.zigzag Z e₀ h₁ z₀ w ε).pos k (h₁ + ε * θ) -
      M.pos g (h₁ + ε * θ)‖ := by
    rw [M.zigzag_pos_affine Z e₀ h₁ z₀ w hε0 hk hθ]
    have h1 : ‖w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ) : ℂ)‖ ≤ ρ / 4 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h2 : |(if M.up e₀ then ε else -ε : ℝ)| = ε := by
        split_ifs
        · exact abs_of_pos hε0
        · rw [abs_neg, abs_of_pos hε0]
      rw [h2]
      have h3 := (abs_lt.2 (Z.branch_mem_Ioo hu1 (zigPlace e₀ k))).le
      calc ‖w‖ * ε * |Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ)|
          ≤ ‖w‖ * ε * 1 :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (norm_nonneg w) hε0.le)
        _ ≤ ρ / 4 := by rw [mul_one]; exact hεw
    have h4 : ‖M.pos g (h₁ + ε * θ) - M.pos g h₁‖ < ρ / 4 := by
      have := hδball (show dist (h₁ + ε * θ) h₁ < δ by
        rw [Real.dist_eq]
        exact ht.trans hεδ)
      rwa [dist_eq_norm] at this
    have h5 : M.pos g h₁ - z₀ = (w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ) : ℂ)) -
        (M.pos g (h₁ + ε * θ) - M.pos g h₁) -
        (z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
          (Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ) : ℂ) -
          M.pos g (h₁ + ε * θ)) := by ring
    have h6 := norm_sub_le ((w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ) : ℂ)) -
        (M.pos g (h₁ + ε * θ) - M.pos g h₁))
        (z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
          (Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ) : ℂ) -
          M.pos g (h₁ + ε * θ))
    have h7 := norm_sub_le (w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) (if M.up e₀ then θ else -θ) : ℂ))
        (M.pos g (h₁ + ε * θ) - M.pos g h₁)
    rw [← h5, ← hρdef] at h6
    linarith
  rw [norm_div]
  have hnum0 : 0 ≤ ‖w‖ * (C₁ * S) + D := by positivity
  calc ‖deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos k) (h₁ + ε * θ) - deriv (M.pos g) (h₁ + ε * θ)‖ /
        ‖(M.zigzag Z e₀ h₁ z₀ w ε).pos k (h₁ + ε * θ) - M.pos g (h₁ + ε * θ)‖
      ≤ (‖w‖ * (C₁ * S) + D) / (ρ / 2) :=
        div_le_div₀ hnum0 hnum (by positivity) hden
    _ = (‖w‖ * (C₁ * S) + D) * (2 / ρ) := by
        field_simp
    _ ≤ (‖w‖ * C₁ + D) * (2 / ρ) * S := by
        have h8 : ‖w‖ * (C₁ * S) + D ≤ (‖w‖ * C₁ + D) * S := by nlinarith
        calc (‖w‖ * (C₁ * S) + D) * (2 / ρ) ≤ (‖w‖ * C₁ + D) * S * (2 / ρ) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (‖w‖ * C₁ + D) * (2 / ρ) * S := by ring

/-- A chord with a foot outside the zigzag: for small `ε` its form at the scaled height `θ` of
the slab is bounded by the inverse square roots of the distances of `θ` to `1` and `-1`,
uniformly in `ε`. -/
theorem Picture.IsMorseLike.exists_zigzag_slab_foreign_le {M : Picture} (hM : M.IsMorseLike)
    (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ d : ℝ} (z₀ w : ℂ) (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    (q : Fin (M.c + 2) × Fin (M.c + 2)) (hq : q.1 ≠ q.2)
    (hfor : ¬ (InZig e₀ q.1 ∧ InZig e₀ q.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ θ ∈ Ioo (-1 : ℝ) 1,
      (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive q.1
          (h₁ + ε * θ) →
        (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive q.2
          (h₁ + ε * θ) →
        ‖(M.zigzag Z e₀ h₁ z₀ w ε).form q (h₁ + ε * θ)‖ ≤
          C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) := by
  by_cases h1 : InZig e₀ q.1
  · have h2 : ¬ InZig e₀ q.2 := fun h => hfor ⟨h1, h⟩
    by_cases hal : M.lo (zigCollapse e₀ q.2) < h₁ - d ∧ h₁ + d < M.hi (zigCollapse e₀ q.2)
    · obtain ⟨C, hC, hB⟩ := hM.exists_zigzag_form_foreign_le Z e₀ z₀ w hd he₀ hstr
        ((zigCollapse_eq_self_iff e₀ q.2).not.2 h2) hal
      refine ⟨C, hC, ?_⟩
      filter_upwards [hB] with ε hBε θ hθ _ _
      have h3 := hBε q.1 h1 θ hθ
      change ‖(deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.1) (h₁ + ε * θ) -
          deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.2) (h₁ + ε * θ)) /
        ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.1 (h₁ + ε * θ) -
          (M.zigzag Z e₀ h₁ z₀ w ε).pos q.2 (h₁ + ε * θ))‖ ≤ _
      rw [M.zigzag_pos_of_not_inZig Z e₀ h₁ z₀ w h2]
      exact h3
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hd] with ε hε θ _ _ ha2
      exact absurd (M.lt_of_alive_zigzag_slab Z e₀ h₁ z₀ w hε.2 hwin h2 ha2) hal
  · by_cases h2 : InZig e₀ q.2
    · by_cases hal : M.lo (zigCollapse e₀ q.1) < h₁ - d ∧ h₁ + d < M.hi (zigCollapse e₀ q.1)
      · obtain ⟨C, hC, hB⟩ := hM.exists_zigzag_form_foreign_le Z e₀ z₀ w hd he₀ hstr
          ((zigCollapse_eq_self_iff e₀ q.1).not.2 h1) hal
        refine ⟨C, hC, ?_⟩
        filter_upwards [hB] with ε hBε θ hθ _ _
        have h3 := hBε q.2 h2 θ hθ
        change ‖(deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.1) (h₁ + ε * θ) -
            deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.2) (h₁ + ε * θ)) /
          ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.1 (h₁ + ε * θ) -
            (M.zigzag Z e₀ h₁ z₀ w ε).pos q.2 (h₁ + ε * θ))‖ ≤ _
        rw [M.zigzag_pos_of_not_inZig Z e₀ h₁ z₀ w h1, norm_div, norm_sub_rev,
          norm_sub_rev (M.pos (zigCollapse e₀ q.1) (h₁ + ε * θ)), ← norm_div]
        exact h3
      · refine ⟨0, le_rfl, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hd] with ε hε θ _ ha1 _
        exact absurd (M.lt_of_alive_zigzag_slab Z e₀ h₁ z₀ w hε.2 hwin h1 ha1) hal
    · have hgg' : zigCollapse e₀ q.1 ≠ zigCollapse e₀ q.2 := fun h =>
        hq ((zigCollapse_eq_iff_of_not_inZig e₀ h2 q.1).1 h)
      by_cases hal : (M.lo (zigCollapse e₀ q.1) < h₁ - d ∧ h₁ + d < M.hi (zigCollapse e₀ q.1)) ∧
          M.lo (zigCollapse e₀ q.2) < h₁ - d ∧ h₁ + d < M.hi (zigCollapse e₀ q.2)
      · obtain ⟨C, hC, hb⟩ := hM.exists_norm_form_le_of_window hgg' hal.1 hal.2
        refine ⟨C, hC, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hd] with ε hε θ hθ _ _
        have hθ' : |θ| < 1 := abs_lt.2 hθ
        have htw : h₁ + ε * θ ∈ Icc (h₁ - d) (h₁ + d) := by
          have h3 : |ε * θ| < d := by
            rw [abs_mul, abs_of_pos hε.1]
            nlinarith [hε.1, hε.2, abs_nonneg θ]
          have := abs_lt.1 h3
          constructor <;> linarith
        have hform : (M.zigzag Z e₀ h₁ z₀ w ε).form q (h₁ + ε * θ) =
            M.form (zigCollapse e₀ q.1, zigCollapse e₀ q.2) (h₁ + ε * θ) := by
          change (deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.1) (h₁ + ε * θ) -
              deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.2) (h₁ + ε * θ)) /
            ((M.zigzag Z e₀ h₁ z₀ w ε).pos q.1 (h₁ + ε * θ) -
              (M.zigzag Z e₀ h₁ z₀ w ε).pos q.2 (h₁ + ε * θ)) = _
          rw [M.zigzag_pos_of_not_inZig Z e₀ h₁ z₀ w h1,
            M.zigzag_pos_of_not_inZig Z e₀ h₁ z₀ w h2]
          rfl
        rw [hform]
        exact (hb _ htw).trans (le_mul_of_one_le_right hC (one_le_rpow_add_rpow hθ))
      · refine ⟨0, le_rfl, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hd] with ε hε θ _ ha1 ha2
        exact absurd ⟨M.lt_of_alive_zigzag_slab Z e₀ h₁ z₀ w hε.2 hwin h1 ha1,
          M.lt_of_alive_zigzag_slab Z e₀ h₁ z₀ w hε.2 hwin h2 ha2⟩ hal

/-- The middle edge of the zigzag runs against the edge `e₀`, its first edge with it. -/
theorem zigUp_of_val_eq {c : ℕ} (up : Fin c → Bool) (e₀ : Fin c) {k : Fin (c + 2)} :
    ((k : ℕ) = e₀ → zigUp up e₀ k = up e₀) ∧ ((k : ℕ) = e₀ + 1 → zigUp up e₀ k = !up e₀) := by
  constructor
  · intro hk
    unfold zigUp
    rw [if_neg (by omega), (zigCollapse_eq_self_iff e₀ k).2 ⟨by omega, by omega⟩]
  · intro hk
    unfold zigUp
    rw [if_pos hk]

/-- **A slab word with a foreign letter is `O(ε)`.**  In the picture of a Morse knot with a
zigzag of size `ε` on an edge that is straight near a regular level, consider a word of chords
one of which has a foot outside the three edges of the zigzag, and in which every chord joining
the two edges at a critical point of the zigzag has a guard.  Then the integral of the word
over the heights of the zigzag is at most `K ε` for all small `ε`. -/
theorem Picture.IsMorseLike.exists_norm_zigzag_slab_wordIntegral_le {M : Picture}
    (hM : M.IsMorseLike) (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ d : ℝ} (z₀ w : ℂ) (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    (z : List (Fin (M.c + 2) × Fin (M.c + 2))) (hz : ∀ q ∈ z, q.1 ≠ q.2)
    (hmix : ∃ q ∈ z, ¬ (InZig e₀ q.1 ∧ InZig e₀ q.2))
    (hg : ∀ (k : Fin (M.c + 2)) (j : Fin z.length), ((k : ℕ) = e₀ ∨ (k : ℕ) = e₀ + 1) →
      (z.get j = (k, finRotate (M.c + 2) k) ∨ z.get j = (finRotate (M.c + 2) k, k)) →
      ∃ i, (if zigUp M.up e₀ k then i < j else j < i) ∧
        ((z.get i).1 = k ∨ (z.get i).2 = k ∨ (z.get i).1 = finRotate (M.c + 2) k ∨
          (z.get i).2 = finRotate (M.c + 2) k) ∧
        ¬ (z.get i = (k, finRotate (M.c + 2) k) ∨ z.get i = (finRotate (M.c + 2) k, k))) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      ‖(((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral z.get‖ ≤
        K * ε := by
  classical
  obtain ⟨C₂, hC₂, hzig⟩ := Z.exists_form_picture_le (M.up e₀)
  obtain ⟨q₀, hq₀z, hq₀⟩ := hmix
  obtain ⟨j₀, rfl⟩ := List.get_of_mem hq₀z
  -- the constants of the letters with a foot outside the zigzag
  have hfor : ∀ j : Fin z.length, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ¬ (InZig e₀ (z.get j).1 ∧ InZig e₀ (z.get j).2) → ∀ θ ∈ Ioo (-1 : ℝ) 1,
        (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive (z.get j).1
            (h₁ + ε * θ) →
          (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive (z.get j).2
            (h₁ + ε * θ) →
          ‖(M.zigzag Z e₀ h₁ z₀ w ε).form (z.get j) (h₁ + ε * θ)‖ ≤
            C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) := by
    intro j
    by_cases hj : InZig e₀ (z.get j).1 ∧ InZig e₀ (z.get j).2
    · exact ⟨0, le_rfl, Eventually.of_forall fun ε h => absurd hj h⟩
    · obtain ⟨C, hC, h⟩ := hM.exists_zigzag_slab_foreign_le Z e₀ z₀ w hd hwin he₀ hstr (z.get j)
        (hz _ (List.get_mem z j)) hj
      exact ⟨C, hC, h.mono fun ε hε _ => hε⟩
  choose Cf hCf0 hCf using hfor
  have hsum0 : 0 ≤ ∑ j, Cf j := Finset.sum_nonneg fun j _ => hCf0 j
  set C : ℝ := C₂ + ∑ j, Cf j with hCdef
  have hC0 : 0 ≤ C := add_nonneg hC₂.le hsum0
  have hC₂C : C₂ ≤ C := le_add_of_nonneg_right hsum0
  have hCfC : ∀ j, Cf j ≤ C := fun j =>
    (Finset.single_le_sum (fun i _ => hCf0 i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left hC₂.le)
  -- the poles: a letter that consists of the two edges at a critical point of the zigzag
  set s : Finset (Fin z.length × Fin (M.c + 2)) := Finset.univ.filter fun p =>
    ((p.2 : ℕ) = e₀ ∨ (p.2 : ℕ) = e₀ + 1) ∧
      (z.get p.1 = (p.2, finRotate (M.c + 2) p.2) ∨ z.get p.1 = (finRotate (M.c + 2) p.2, p.2))
    with hs
  have hsmem : ∀ p : s, ((p.1.2 : ℕ) = e₀ ∨ (p.1.2 : ℕ) = e₀ + 1) ∧
      (z.get p.1.1 = (p.1.2, finRotate (M.c + 2) p.1.2) ∨
        z.get p.1.1 = (finRotate (M.c + 2) p.1.2, p.1.2)) := fun p =>
    (Finset.mem_filter.1 p.2).2
  have hgd : ∀ p : s, ∃ i, (if zigUp M.up e₀ p.1.2 then i < p.1.1 else p.1.1 < i) ∧
      ((z.get i).1 = p.1.2 ∨ (z.get i).2 = p.1.2 ∨ (z.get i).1 = finRotate (M.c + 2) p.1.2 ∨
        (z.get i).2 = finRotate (M.c + 2) p.1.2) ∧
      ¬ (z.get i = (p.1.2, finRotate (M.c + 2) p.1.2) ∨
        z.get i = (finRotate (M.c + 2) p.1.2, p.1.2)) := fun p =>
    hg p.1.2 p.1.1 (hsmem p).1 (hsmem p).2
  choose guard hgu1 _ hgu3 using hgd
  set letter : s → Fin z.length := fun p => p.1.1 with hletter
  set lev : s → ℝ := fun p => if zigUp M.up e₀ p.1.2 then 1 else -1 with hlev
  have hup0 : ∀ k : Fin (M.c + 2), (k : ℕ) = e₀ → zigUp M.up e₀ k = M.up e₀ := fun k =>
    (zigUp_of_val_eq M.up e₀).1
  have hup1 : ∀ k : Fin (M.c + 2), (k : ℕ) = e₀ + 1 → zigUp M.up e₀ k = !M.up e₀ := fun k =>
    (zigUp_of_val_eq M.up e₀).2
  -- the guard of a pole has no pole on the same level
  have hsep : ∀ p q : s, letter q = guard p → lev q ≠ lev p := by
    intro p q hqp
    have hq := (hsmem q).2
    rw [show q.1.1 = guard p from hqp] at hq
    have hkne : q.1.2 ≠ p.1.2 := by
      intro h
      rw [h] at hq
      exact hgu3 p hq
    have hup : zigUp M.up e₀ q.1.2 ≠ zigUp M.up e₀ p.1.2 := by
      rcases (hsmem p).1 with hp | hp <;> rcases (hsmem q).1 with hq' | hq'
      · exact absurd (Fin.ext (hq'.trans hp.symm)) hkne
      · rw [hup1 _ hq', hup0 _ hp]
        cases M.up e₀ <;> simp
      · rw [hup0 _ hq', hup1 _ hp]
        cases M.up e₀ <;> simp
      · exact absurd (Fin.ext (hq'.trans hp.symm)) hkne
    simp only [hlev]
    cases h1 : zigUp M.up e₀ q.1.2 <;> cases h2 : zigUp M.up e₀ p.1.2
    · exact absurd (h1.trans h2.symm) hup
    · norm_num
    · norm_num
    · exact absurd (h1.trans h2.symm) hup
  -- the guard of a pole is nearer to its level
  have hguard : ∀ p : s, ∀ τ ∈ {τ : Fin z.length → ℝ | StrictAnti τ},
      (∀ i, τ i ∈ Ioo (-1 : ℝ) 1) →
      0 < |τ (guard p) - lev p| ∧ |τ (guard p) - lev p| ≤ |τ (letter p) - lev p| := by
    intro p τ hτ hI
    have h1 := hgu1 p
    have hg1 := hI (guard p)
    have hl1 := hI p.1.1
    simp only [hlev, hletter]
    cases hu : zigUp M.up e₀ p.1.2
    · rw [hu] at h1
      simp only [Bool.false_eq_true, if_false] at h1 ⊢
      have h2 : τ (guard p) < τ p.1.1 := hτ h1
      rw [sub_neg_eq_add, sub_neg_eq_add, abs_of_pos (by linarith [hg1.1]),
        abs_of_pos (by linarith [hl1.1])]
      constructor <;> linarith [hg1.1]
    · rw [hu] at h1
      simp only [if_true] at h1 ⊢
      have h2 : τ p.1.1 < τ (guard p) := hτ h1
      rw [abs_of_neg (by linarith [hg1.2]), abs_of_neg (by linarith [hl1.2])]
      constructor <;> linarith [hg1.2]
  -- the majorant in the scaled heights
  set Φ : (Fin z.length → ℝ) → ℝ := fun θ =>
    ∏ j, poleBound C (Ioo (-1 : ℝ) 1) (![1, -1] : Fin 2 → ℝ) lev letter j (θ j) with hΦ
  have hΦint : IntegrableOn Φ {θ : Fin z.length → ℝ | StrictAnti θ} volume :=
    integrableOn_prod_poleBound (J := fun _ => Ioo (-1 : ℝ) 1) (fun _ => measurableSet_Ioo)
      (fun _ => Subset.rfl) (fun _ => (![1, -1] : Fin 2 → ℝ)) letter guard lev hC0
      (measurableSet_strictAnti _) hguard hsep
  have hΦ0 : ∀ θ, 0 ≤ Φ θ := fun θ =>
    Finset.prod_nonneg fun j _ => poleBound_nonneg hC0 _ _ _ _ _ _
  -- small `ε`
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ j : Fin z.length,
      ¬ (InZig e₀ (z.get j).1 ∧ InZig e₀ (z.get j).2) → ∀ θ ∈ Ioo (-1 : ℝ) 1,
        (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive (z.get j).1
            (h₁ + ε * θ) →
          (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive (z.get j).2
            (h₁ + ε * θ) →
          ‖(M.zigzag Z e₀ h₁ z₀ w ε).form (z.get j) (h₁ + ε * θ)‖ ≤
            Cf j * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ))) ∧ ε < 1 :=
    (eventually_all.2 hCf).and
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε h => h.2)
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨∫ θ in {θ : Fin z.length → ℝ | StrictAnti θ}, Φ θ, ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨hforε, hε1⟩ := hsub hε
  have hε0 : 0 < ε := hε.1
  -- the factor of a letter
  set cf : Fin z.length → ℝ := fun j =>
    if InZig e₀ (z.get j).1 ∧ InZig e₀ (z.get j).2 then 1 else ε with hcf
  have hcf0 : ∀ j, 0 ≤ cf j := by
    intro j
    simp only [hcf]
    split_ifs
    · exact zero_le_one
    · exact hε0.le
  have hcf1 : ∀ j, cf j ≤ 1 := by
    intro j
    simp only [hcf]
    split_ifs
    · exact le_rfl
    · exact hε1.le
  have hprodcf : ∏ j, cf j ≤ ε := by
    rw [← Finset.mul_prod_erase Finset.univ cf (Finset.mem_univ j₀)]
    have h1 : cf j₀ = ε := by
      simp only [hcf]
      rw [if_neg hq₀]
    rw [h1]
    exact mul_le_of_le_one_right hε0.le
      (Finset.prod_le_one (fun j _ => hcf0 j) fun j _ => hcf1 j)
  -- the bound of one letter
  have hstep : ∀ (j : Fin z.length) (θ : ℝ),
      ε * indicator {t | (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
            (h₁ + ε)).Alive (z.get j).1 t ∧
          (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
            (h₁ + ε)).Alive (z.get j).2 t}
        (fun t => ‖(((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).form (z.get j) t‖) (h₁ + ε * θ) ≤
        cf j * poleBound C (Ioo (-1 : ℝ) 1) (![1, -1] : Fin 2 → ℝ) lev letter j θ := by
    intro j θ
    have hR0 : 0 ≤ cf j * poleBound C (Ioo (-1 : ℝ) 1) (![1, -1] : Fin 2 → ℝ) lev letter j θ :=
      mul_nonneg (hcf0 j) (poleBound_nonneg hC0 _ _ _ _ _ _)
    by_cases hal : (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).Alive (z.get j).1 (h₁ + ε * θ) ∧
        (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).Alive (z.get j).2 (h₁ + ε * θ)
    swap
    · rw [indicator_of_notMem (by exact hal), mul_zero]
      exact hR0
    have hθ : θ ∈ Ioo (-1 : ℝ) 1 := by
      have h1 := M.abs_sub_lt_of_alive_zigzag_slab Z e₀ h₁ z₀ w hal.1
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hε0] at h1
      exact abs_lt.1 (lt_of_mul_lt_mul_left (by rwa [mul_one]) hε0.le)
    rw [indicator_of_mem (by exact hal)]
    have hpb : poleBound C (Ioo (-1 : ℝ) 1) (![1, -1] : Fin 2 → ℝ) lev letter j θ =
        C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) +
          ∑ p with letter p = j, C / |θ - lev p| := by
      unfold poleBound
      rw [indicator_of_mem hθ, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
    have hsumnn : 0 ≤ ∑ p with letter p = j, C / |θ - lev p| :=
      Finset.sum_nonneg fun p _ => div_nonneg hC0 (abs_nonneg _)
    have hSnn : 0 ≤ |θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ) :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [hpb]
    by_cases hj : InZig e₀ (z.get j).1 ∧ InZig e₀ (z.get j).2
    · -- a letter of the zigzag
      have hcfj : cf j = 1 := by
        simp only [hcf]
        rw [if_pos hj]
      rw [hcfj, one_mul]
      have hA := M.zigzag_form_inZig_le Z e₀ h₁ z₀ w hε0 hj.1 hj.2 hθ
      have hplace : zigPlace e₀ (z.get j).1 ≠ zigPlace e₀ (z.get j).2 := by
        intro h
        have h1 := (zigPlace_eq_iff e₀ hj.1 (zigPlace e₀ (z.get j).2)).1 h
        have h2 := (zigPlace_eq_iff e₀ hj.2 (zigPlace e₀ (z.get j).2)).1 rfl
        exact hz _ (List.get_mem z j) (Fin.ext (h1.trans h2.symm))
      have hZ := hzig _ _ hplace θ hθ
      -- a pole of the letter is a pole of the majorant
      have hpole : ∀ k : Fin (M.c + 2), ((k : ℕ) = e₀ ∨ (k : ℕ) = e₀ + 1) →
          (z.get j = (k, finRotate (M.c + 2) k) ∨ z.get j = (finRotate (M.c + 2) k, k)) →
          C₂ / |θ - (if zigUp M.up e₀ k then 1 else -1)| ≤
            ∑ p with letter p = j, C / |θ - lev p| := by
        intro k hk hpair
        have hmem : (j, k) ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hpair⟩
        have h1 : C / |θ - lev ⟨(j, k), hmem⟩| ≤ ∑ p with letter p = j, C / |θ - lev p| :=
          Finset.single_le_sum (f := fun p : s => C / |θ - lev p|)
            (fun p _ => div_nonneg hC0 (abs_nonneg _))
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        exact (div_le_div_of_nonneg_right hC₂C (abs_nonneg _)).trans h1
      have hrot : ∀ k k' : Fin (M.c + 2), (k : ℕ) ≤ e₀ + 1 → (k' : ℕ) = k + 1 →
          finRotate (M.c + 2) k = k' := by
        intro k k' hk hk'
        have hne : k ≠ Fin.last (M.c + 1) := by
          intro h
          have h' := congrArg Fin.val h
          rw [Fin.val_last] at h'
          have := e₀.2
          omega
        exact Fin.ext ((coe_finRotate_of_ne_last hne).trans hk'.symm)
      have hT : (if (zigPlace e₀ (z.get j).1 = 0 ∧ zigPlace e₀ (z.get j).2 = 1) ∨
            (zigPlace e₀ (z.get j).1 = 1 ∧ zigPlace e₀ (z.get j).2 = 0) then
            C₂ / |θ - (if M.up e₀ then 1 else -1)| else 0) +
          (if (zigPlace e₀ (z.get j).1 = 1 ∧ zigPlace e₀ (z.get j).2 = 2) ∨
            (zigPlace e₀ (z.get j).1 = 2 ∧ zigPlace e₀ (z.get j).2 = 1) then
            C₂ / |θ - (if M.up e₀ then -1 else 1)| else 0) ≤
          ∑ p with letter p = j, C / |θ - lev p| := by
        have hv : ∀ i : Fin 3, zigPlace e₀ (z.get j).1 = i → ((z.get j).1 : ℕ) = e₀ + i :=
          fun i => (zigPlace_eq_iff e₀ hj.1 i).1
        have hv' : ∀ i : Fin 3, zigPlace e₀ (z.get j).2 = i → ((z.get j).2 : ℕ) = e₀ + i :=
          fun i => (zigPlace_eq_iff e₀ hj.2 i).1
        have hlev1 : (if (!M.up e₀) = true then (1 : ℝ) else -1) = if M.up e₀ then -1 else 1 := by
          cases M.up e₀ <;> simp
        by_cases c₀ : (zigPlace e₀ (z.get j).1 = 0 ∧ zigPlace e₀ (z.get j).2 = 1) ∨
            (zigPlace e₀ (z.get j).1 = 1 ∧ zigPlace e₀ (z.get j).2 = 0)
        · have c₁ : ¬ ((zigPlace e₀ (z.get j).1 = 1 ∧ zigPlace e₀ (z.get j).2 = 2) ∨
              (zigPlace e₀ (z.get j).1 = 2 ∧ zigPlace e₀ (z.get j).2 = 1)) := by
            rcases c₀ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> decide
          rw [if_pos c₀, if_neg c₁, add_zero]
          rcases c₀ with ⟨h, h'⟩ | ⟨h, h'⟩
          · have h1 := hv 0 h
            have h2 := hv' 1 h'
            simp only [Fin.val_zero, Fin.val_one, add_zero] at h1 h2
            have h3 := hpole (z.get j).1 (Or.inl h1)
              (Or.inl (by rw [hrot _ (z.get j).2 (by omega) (by omega)]))
            rwa [hup0 _ h1] at h3
          · have h1 := hv 1 h
            have h2 := hv' 0 h'
            simp only [Fin.val_zero, Fin.val_one, add_zero] at h1 h2
            have h3 := hpole (z.get j).2 (Or.inl h2)
              (Or.inr (by rw [hrot _ (z.get j).1 (by omega) (by omega)]))
            rwa [hup0 _ h2] at h3
        · by_cases c₁ : (zigPlace e₀ (z.get j).1 = 1 ∧ zigPlace e₀ (z.get j).2 = 2) ∨
              (zigPlace e₀ (z.get j).1 = 2 ∧ zigPlace e₀ (z.get j).2 = 1)
          · rw [if_neg c₀, if_pos c₁, zero_add]
            rcases c₁ with ⟨h, h'⟩ | ⟨h, h'⟩
            · have h1 := hv 1 h
              have h2 := hv' 2 h'
              simp only [Fin.val_one, Fin.val_two] at h1 h2
              have h3 := hpole (z.get j).1 (Or.inr h1)
                (Or.inl (by rw [hrot _ (z.get j).2 (by omega) (by omega)]))
              rwa [hup1 _ h1, hlev1] at h3
            · have h1 := hv 2 h
              have h2 := hv' 1 h'
              simp only [Fin.val_one, Fin.val_two] at h1 h2
              have h3 := hpole (z.get j).2 (Or.inr h2)
                (Or.inr (by rw [hrot _ (z.get j).1 (by omega) (by omega)]))
              rwa [hup1 _ h2, hlev1] at h3
          · rw [if_neg c₀, if_neg c₁, add_zero]
            exact hsumnn
      have hCS : C₂ * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) ≤
          C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right hC₂C hSnn
      refine (hA.trans hZ).trans ?_
      linarith
    · -- a letter with a foot outside the zigzag
      have hcfj : cf j = ε := by
        simp only [hcf]
        rw [if_neg hj]
      rw [hcfj]
      have hF := hforε j hj θ hθ hal.1 hal.2
      refine mul_le_mul_of_nonneg_left (hF.trans ?_) hε0.le
      have h1 : Cf j * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) ≤
          C * (|θ - 1| ^ (-(1 / 2) : ℝ) + |θ + 1| ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hCfC j) hSnn
      linarith
  -- the bound of the integrand
  have hpt : ∀ θ : Fin z.length → ℝ,
      ε ^ z.length * ‖(((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
        (h₁ + ε)).wordIntegrand z.get fun j => h₁ + ε * θ j‖ ≤ ε * Φ θ := by
    intro θ
    rw [Picture.norm_wordIntegrand
      (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)) z.get]
    have hpow : ∀ F : Fin z.length → ℝ, ε ^ z.length * ∏ j, F j = ∏ j, ε * F j := by
      intro F
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    calc _ ≤ ∏ j, cf j * poleBound C (Ioo (-1 : ℝ) 1) (![1, -1] : Fin 2 → ℝ) lev letter j (θ j) :=
          Finset.prod_le_prod (fun j _ => mul_nonneg hε0.le
            (indicator_nonneg (fun _ _ => norm_nonneg _) _)) fun j _ => hstep j (θ j)
      _ = (∏ j, cf j) * Φ θ := Finset.prod_mul_distrib
      _ ≤ ε * Φ θ := mul_le_mul_of_nonneg_right hprodcf (hΦ0 θ)
  -- the integral
  change ‖∫ τ in {τ : Fin z.length → ℝ | StrictAnti τ},
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegrand z.get τ‖ ≤ _
  rw [setIntegral_strictAnti_comp_affine _ h₁ hε0, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hε0 _)]
  calc ε ^ z.length * ‖∫ θ in {θ : Fin z.length → ℝ | StrictAnti θ},
          (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegrand
            z.get fun j => h₁ + ε * θ j‖
      ≤ ε ^ z.length * ∫ θ in {θ : Fin z.length → ℝ | StrictAnti θ},
          ‖(((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegrand
            z.get fun j => h₁ + ε * θ j‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg hε0.le _)
    _ = ∫ θ in {θ : Fin z.length → ℝ | StrictAnti θ}, ε ^ z.length *
          ‖(((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegrand
            z.get fun j => h₁ + ε * θ j‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ θ in {θ : Fin z.length → ℝ | StrictAnti θ}, ε * Φ θ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun θ => mul_nonneg (pow_nonneg hε0.le _) (norm_nonneg _))
          (hΦint.const_mul ε) (Eventually.of_forall hpt)
    _ = (∫ θ in {θ : Fin z.length → ℝ | StrictAnti θ}, Φ θ) * ε := by
        rw [integral_const_mul, mul_comm]

end Invariance

end Kontsevich

end
