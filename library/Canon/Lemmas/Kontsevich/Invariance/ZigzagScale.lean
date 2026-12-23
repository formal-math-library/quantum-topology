/-
Scale invariance of the integrals of the words of chords of a zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture
import Canon.Lemmas.Kontsevich.Invariance.WordBound
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scale invariance of the zigzag words

In the picture with a zigzag of size `ε` the three edges of the zigzag are, at the heights within
`ε` of the level `h₁`, the image of the open zigzag picture of the profile under the map
`(x, θ) ↦ (z₀ + w * lam * x, h₁ + lam * θ)` with `lam = ± ε`.  The form of a pair of edges is
homogeneous of degree `-1` in the height and does not change under a similarity of the plane, so
the substitution `τ = h₁ + ε θ` in the iterated integral of a word of chords of the zigzag removes
the size: the factor `ε ^ n` of the volume cancels the `n` factors `1 / ε` of the forms.

## Main results

* `Kontsevich.Invariance.Picture.zigzag_form`: the form of two edges of the zigzag at a height
  of the zigzag is the form of the open zigzag picture, divided by the size.
* `Kontsevich.Invariance.Picture.zigzag_slab_wordIntegrand`: the integrand of a word of chords
  of the zigzag, in terms of the integrand of the open zigzag picture.
* `Kontsevich.Invariance.Picture.zigzag_slab_wordIntegral`: the integral over the zigzag of a
  word of chords of the zigzag is the integral of the word in the open zigzag picture.
-/

open scoped Topology

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The integral of a word read along a list of letters does not change when the letters are
first mapped: the word of the mapped list is the map of the word of the list. -/
theorem Picture.wordIntegral_get_map (P : Picture) {α : Type*} (F : α → Fin P.c × Fin P.c)
    (l : List α) : P.wordIntegral (l.map F).get = P.wordIntegral fun j => F (l.get j) := by
  have key : ∀ {m m' : ℕ} (h : m = m') (x : Fin m → Fin P.c × Fin P.c)
      (y : Fin m' → Fin P.c × Fin P.c), (∀ j, x j = y (Fin.cast h j)) →
      P.wordIntegral x = P.wordIntegral y := by
    intro m m' h x y hxy
    subst h
    congr 1
    funext j
    exact hxy j
  exact key (List.length_map F) _ _ fun j => by simp

/-- A decreasing sequence of heights stays decreasing under the substitution
`t ↦ (t - h) / ε` with `ε` positive, and conversely. -/
theorem strictAnti_sub_div_iff {m : ℕ} (τ : Fin m → ℝ) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    StrictAnti (fun j => (τ j - h) / ε) ↔ StrictAnti τ := by
  constructor
  · intro hτ i j hij
    have h1 := hτ hij
    have h2 := (div_lt_div_iff_of_pos_right hε).1 h1
    linarith
  · intro hτ i j hij
    have h1 := hτ hij
    exact (div_lt_div_iff_of_pos_right hε).2 (by linarith)

section zigzag

variable (M : Picture) (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ)

/-- The heights of an edge of the zigzag in the picture with a zigzag, cut off at the two ends
of the zigzag, are the heights of the zigzag. -/
theorem Picture.zigzag_slab_alive_iff {ε : ℝ} (hlo : M.lo e₀ ≤ h₁ - ε) (hhi : h₁ + ε ≤ M.hi e₀)
    {k : Fin (M.c + 2)} (hk : InZig e₀ k) (t : ℝ) :
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive k t ↔
      h₁ - ε < t ∧ t < h₁ + ε := by
  have hc : zigCollapse e₀ k = e₀ := (zigCollapse_eq_self_iff e₀ k).2 hk
  have h1 : max ((M.zigzag Z e₀ h₁ z₀ w ε).lo k) (h₁ - ε) = h₁ - ε := by
    apply max_eq_right
    simp only [Picture.zigzag, hc]
    split_ifs <;> first | exact le_refl _ | exact hlo
  have h2 : min ((M.zigzag Z e₀ h₁ z₀ w ε).hi k) (h₁ + ε) = h₁ + ε := by
    apply min_eq_right
    simp only [Picture.zigzag, hc]
    split_ifs <;> first | exact le_refl _ | exact hhi
  unfold Picture.Alive
  simp only [Picture.clipAbove, Picture.clipBelow]
  rw [h1, h2]

/-- The heights of an edge of the open zigzag picture. -/
theorem ZigzagProfile.picture_alive_iff (b : Bool) (j : Fin 3) (θ : ℝ) :
    (Z.picture b).Alive j θ ↔ -1 < θ ∧ θ < 1 :=
  Iff.rfl

/-- At a height of the zigzag, an edge of the zigzag is the image of its branch in the open
zigzag picture under the similarity `x ↦ z₀ + w * lam * x`, at the height `(t - h₁) / ε`. -/
theorem Picture.zigzag_pos {ε : ℝ} {k : Fin (M.c + 2)} (hk : InZig e₀ k) {t : ℝ}
    (ht : |t - h₁| < ε) :
    (M.zigzag Z e₀ h₁ z₀ w ε).pos k t =
      z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.picture (M.up e₀)).pos (zigPlace e₀ k) ((t - h₁) / ε) := by
  have h1 : (M.zigzag Z e₀ h₁ z₀ w ε).pos k t =
      z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.branch (zigPlace e₀ k) ((t - h₁) / (if M.up e₀ then ε else -ε)) : ℂ) := by
    simp only [Picture.zigzag]
    rw [if_pos ⟨hk.1, hk.2, ht⟩]
  have h2 : (Z.picture (M.up e₀)).pos (zigPlace e₀ k) ((t - h₁) / ε) =
      (Z.branch (zigPlace e₀ k) (if M.up e₀ then (t - h₁) / ε else -((t - h₁) / ε)) : ℂ) := rfl
  rw [h1, h2]
  cases M.up e₀
  · simp [div_neg]
  · simp

/-- The velocity of an edge of the zigzag at a height of the zigzag. -/
theorem Picture.zigzag_deriv_pos {ε : ℝ} {k : Fin (M.c + 2)} (hk : InZig e₀ k) {t : ℝ}
    (ht : |t - h₁| < ε) :
    deriv ((M.zigzag Z e₀ h₁ z₀ w ε).pos k) t =
      w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        ((ε : ℂ)⁻¹ * deriv ((Z.picture (M.up e₀)).pos (zigPlace e₀ k)) ((t - h₁) / ε)) := by
  have hopen : ∀ᶠ s in 𝓝 t, |s - h₁| < ε :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds ht
  have hev : (M.zigzag Z e₀ h₁ z₀ w ε).pos k =ᶠ[𝓝 t] fun s =>
      z₀ + w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) *
        (Z.picture (M.up e₀)).pos (zigPlace e₀ k) ((s - h₁) / ε) := by
    filter_upwards [hopen] with s hs
    exact M.zigzag_pos Z e₀ h₁ z₀ w hk hs
  have hd : deriv (fun s => (Z.picture (M.up e₀)).pos (zigPlace e₀ k) ((s - h₁) / ε)) t =
      (ε⁻¹ : ℝ) • deriv ((Z.picture (M.up e₀)).pos (zigPlace e₀ k)) ((t - h₁) / ε) := by
    have h1 := deriv_comp_sub_const
      (fun y => (Z.picture (M.up e₀)).pos (zigPlace e₀ k) (y / ε)) h₁ t
    have h2 := deriv_comp_mul_left ε⁻¹ ((Z.picture (M.up e₀)).pos (zigPlace e₀ k)) (t - h₁)
    simp only [div_eq_inv_mul] at h1 ⊢
    rw [h1, h2]
  rw [hev.deriv_eq, deriv_const_add, deriv_const_mul_field, hd, Complex.real_smul]
  push_cast
  ring

/-- The form of two edges of the zigzag at a height of the zigzag is the form of their branches
in the open zigzag picture at the height `(t - h₁) / ε`, divided by the size `ε`. -/
theorem Picture.zigzag_form {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0) {k k' : Fin (M.c + 2)}
    (hk : InZig e₀ k) (hk' : InZig e₀ k') {t : ℝ} (ht : |t - h₁| < ε) :
    (M.zigzag Z e₀ h₁ z₀ w ε).form (k, k') t =
      (Z.picture (M.up e₀)).form (zigPlace e₀ k, zigPlace e₀ k') ((t - h₁) / ε) / ε := by
  have ha : w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero hw ?_
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    cases M.up e₀
    · simpa using hε'
    · simpa using hε'
  unfold Picture.form
  simp only
  rw [M.zigzag_deriv_pos Z e₀ h₁ z₀ w hk ht, M.zigzag_deriv_pos Z e₀ h₁ z₀ w hk' ht,
    M.zigzag_pos Z e₀ h₁ z₀ w hk ht, M.zigzag_pos Z e₀ h₁ z₀ w hk' ht]
  set a : ℂ := w * ((if M.up e₀ then ε else -ε : ℝ) : ℂ) with ha_def
  set X := deriv ((Z.picture (M.up e₀)).pos (zigPlace e₀ k)) ((t - h₁) / ε)
  set X' := deriv ((Z.picture (M.up e₀)).pos (zigPlace e₀ k')) ((t - h₁) / ε)
  set Y := (Z.picture (M.up e₀)).pos (zigPlace e₀ k) ((t - h₁) / ε)
  set Y' := (Z.picture (M.up e₀)).pos (zigPlace e₀ k') ((t - h₁) / ε)
  have e1 : a * ((ε : ℂ)⁻¹ * X) - a * ((ε : ℂ)⁻¹ * X') = a * ((ε : ℂ)⁻¹ * (X - X')) := by ring
  have e2 : z₀ + a * Y - (z₀ + a * Y') = a * (Y - Y') := by ring
  rw [e1, e2, mul_div_mul_left _ _ ha]
  ring

/-- The integrand of a word of chords of the zigzag in the picture with a zigzag of size `ε`,
cut off at the two ends of the zigzag, is `ε ^ (-n)` times the integrand of the word of the
places of the chords in the open zigzag picture, at the heights `(τ j - h₁) / ε`. -/
theorem Picture.zigzag_slab_wordIntegrand {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0)
    (hlo : M.lo e₀ ≤ h₁ - ε) (hhi : h₁ + ε ≤ M.hi e₀) {m : ℕ}
    (x : Fin m → Fin (M.c + 2) × Fin (M.c + 2))
    (hx : ∀ j, InZig e₀ (x j).1 ∧ InZig e₀ (x j).2) (τ : Fin m → ℝ) :
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegrand x τ =
      ((ε : ℂ)⁻¹) ^ m * (Z.picture (M.up e₀)).wordIntegrand
        (fun j => Prod.map (zigPlace e₀) (zigPlace e₀) (x j)) fun j => (τ j - h₁) / ε := by
  refine (Picture.wordIntegrand_eq_prod_indicator
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)) x τ).trans ?_
  rw [Picture.wordIntegrand_eq_prod_indicator]
  have hfac : ∀ j : Fin m,
      indicator {t | (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive
          (x j).1 t ∧ (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).Alive
          (x j).2 t}
        ((((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).form (x j)) (τ j) =
      (ε : ℂ)⁻¹ * indicator {t | (Z.picture (M.up e₀)).Alive
          (Prod.map (zigPlace e₀) (zigPlace e₀) (x j)).1 t ∧ (Z.picture (M.up e₀)).Alive
          (Prod.map (zigPlace e₀) (zigPlace e₀) (x j)).2 t}
        ((Z.picture (M.up e₀)).form (Prod.map (zigPlace e₀) (zigPlace e₀) (x j)))
        ((τ j - h₁) / ε) := by
    intro j
    have hiff : (-1 < (τ j - h₁) / ε ∧ (τ j - h₁) / ε < 1) ↔
        (h₁ - ε < τ j ∧ τ j < h₁ + ε) := by
      rw [lt_div_iff₀ hε, div_lt_iff₀ hε]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    by_cases hs : h₁ - ε < τ j ∧ τ j < h₁ + ε
    · have hmem : τ j ∈ {t | (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).Alive (x j).1 t ∧ (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).Alive (x j).2 t} :=
        ⟨(M.zigzag_slab_alive_iff Z e₀ h₁ z₀ w hlo hhi (hx j).1 _).2 hs,
          (M.zigzag_slab_alive_iff Z e₀ h₁ z₀ w hlo hhi (hx j).2 _).2 hs⟩
      have hmem' : (τ j - h₁) / ε ∈ {t | (Z.picture (M.up e₀)).Alive
          (Prod.map (zigPlace e₀) (zigPlace e₀) (x j)).1 t ∧ (Z.picture (M.up e₀)).Alive
          (Prod.map (zigPlace e₀) (zigPlace e₀) (x j)).2 t} :=
        ⟨(Z.picture_alive_iff _ _ _).2 (hiff.2 hs), (Z.picture_alive_iff _ _ _).2 (hiff.2 hs)⟩
      have ht : |τ j - h₁| < ε := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [indicator_of_mem hmem, indicator_of_mem hmem']
      have hform : (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).form (x j)
          (τ j) = (M.zigzag Z e₀ h₁ z₀ w ε).form ((x j).1, (x j).2) (τ j) := rfl
      rw [hform, M.zigzag_form Z e₀ h₁ z₀ w hε hw (hx j).1 (hx j).2 ht]
      rw [div_eq_inv_mul]
      rfl
    · have hmem : τ j ∉ {t | (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).Alive (x j).1 t ∧ (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).Alive (x j).2 t} := fun h =>
        hs ((M.zigzag_slab_alive_iff Z e₀ h₁ z₀ w hlo hhi (hx j).1 _).1 h.1)
      have hmem' : (τ j - h₁) / ε ∉ {t | (Z.picture (M.up e₀)).Alive
          (Prod.map (zigPlace e₀) (zigPlace e₀) (x j)).1 t ∧ (Z.picture (M.up e₀)).Alive
          (Prod.map (zigPlace e₀) (zigPlace e₀) (x j)).2 t} := fun h =>
        hs (hiff.1 ((Z.picture_alive_iff _ _ _).1 h.1))
      rw [indicator_of_notMem hmem, indicator_of_notMem hmem', mul_zero]
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- The scale invariance for a word given as a function: the integral over the zigzag of a word
of chords of the zigzag is the integral of the word of the places of the chords in the open
zigzag picture. -/
theorem Picture.zigzag_slab_wordIntegral_of_forall {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0)
    (hlo : M.lo e₀ ≤ h₁ - ε) (hhi : h₁ + ε ≤ M.hi e₀) {m : ℕ}
    (x : Fin m → Fin (M.c + 2) × Fin (M.c + 2))
    (hx : ∀ j, InZig e₀ (x j).1 ∧ InZig e₀ (x j).2) :
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral x =
      (Z.picture (M.up e₀)).wordIntegral fun j => Prod.map (zigPlace e₀) (zigPlace e₀) (x j) := by
  set S : Set (Fin m → ℝ) := {τ | StrictAnti τ} with hS
  have hSm : MeasurableSet S := measurableSet_strictAnti m
  set Φ : (Fin m → ℝ) → ℂ := indicator S ((Z.picture (M.up e₀)).wordIntegrand
    fun j => Prod.map (zigPlace e₀) (zigPlace e₀) (x j)) with hΦ
  have hsub : ∀ τ : Fin m → ℝ, (ε⁻¹ • (τ - fun _ => h₁) : Fin m → ℝ) =
      fun j => (τ j - h₁) / ε := by
    intro τ
    funext j
    simp [div_eq_inv_mul]
  have hpt : ∀ τ : Fin m → ℝ,
      indicator S ((((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
        (h₁ + ε)).wordIntegrand x) τ = ((ε : ℂ)⁻¹) ^ m * Φ (ε⁻¹ • (τ - fun _ => h₁)) := by
    intro τ
    rw [hΦ, hsub]
    by_cases hτ : StrictAnti τ
    · have hτ' : (fun j => (τ j - h₁) / ε) ∈ S := (strictAnti_sub_div_iff τ h₁ hε).2 hτ
      rw [indicator_of_mem (show τ ∈ S from hτ), indicator_of_mem hτ',
        M.zigzag_slab_wordIntegrand Z e₀ h₁ z₀ w hε hw hlo hhi x hx]
    · have hτ' : (fun j => (τ j - h₁) / ε) ∉ S := fun h =>
        hτ ((strictAnti_sub_div_iff τ h₁ hε).1 h)
      rw [indicator_of_notMem (show τ ∉ S from hτ), indicator_of_notMem hτ', mul_zero]
  have hscale : |((ε⁻¹) ^ m)⁻¹| = ε ^ m := by
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hε m)]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  calc (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral x
      = ∫ τ, indicator S ((((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).wordIntegrand x) τ := (integral_indicator hSm).symm
    _ = ∫ τ : Fin m → ℝ, ((ε : ℂ)⁻¹) ^ m * Φ (ε⁻¹ • (τ - fun _ => h₁)) := by
        simp only [hpt]
    _ = ((ε : ℂ)⁻¹) ^ m * ∫ τ : Fin m → ℝ, Φ (ε⁻¹ • (τ - fun _ => h₁)) :=
        integral_const_mul _ _
    _ = ((ε : ℂ)⁻¹) ^ m * ∫ τ : Fin m → ℝ, Φ (ε⁻¹ • τ) := by
        rw [integral_sub_right_eq_self (fun τ : Fin m → ℝ => Φ (ε⁻¹ • τ)) fun _ => h₁]
    _ = ((ε : ℂ)⁻¹) ^ m * ((ε ^ m : ℝ) • ∫ θ : Fin m → ℝ, Φ θ) := by
        rw [Measure.integral_comp_smul volume Φ ε⁻¹, Module.finrank_fin_fun, hscale]
    _ = ∫ θ : Fin m → ℝ, Φ θ := by
        rw [Complex.real_smul, ← mul_assoc]
        push_cast
        rw [← mul_pow, inv_mul_cancel₀ hε', one_pow, one_mul]
    _ = (Z.picture (M.up e₀)).wordIntegral
          fun j => Prod.map (zigPlace e₀) (zigPlace e₀) (x j) := integral_indicator hSm

/-- The integral over the zigzag of a word of chords of the zigzag does not depend on
the size of the zigzag: it is the integral of the word in the open zigzag picture. -/
theorem Picture.zigzag_slab_wordIntegral {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0)
    (hlo : M.lo e₀ ≤ h₁ - ε) (hhi : h₁ + ε ≤ M.hi e₀)
    (z : List (Fin (M.c + 2) × Fin (M.c + 2))) (hz : IsZigWord e₀ z) :
    (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral z.get =
      (Z.picture (M.up e₀)).wordIntegral (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get := by
  rw [M.zigzag_slab_wordIntegral_of_forall Z e₀ h₁ z₀ w hε hw hlo hhi z.get
    fun j => hz _ (List.get_mem z j)]
  exact ((Z.picture (M.up e₀)).wordIntegral_get_map _ z).symm

end zigzag

end Invariance

end Kontsevich

end
