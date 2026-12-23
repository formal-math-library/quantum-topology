/-
The picture with a zigzag, above and below the zigzag: the iterated integrals of the words of
chords are those of the picture without the zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagScale

/-!
# The picture with a zigzag outside the zigzag

Let `N = M.zigzag Z e₀ h₁ z₀ w ε` be the picture in which the edge `e₀` of the picture `M` is
replaced, at the heights within `ε` of `h₁`, by a zigzag.  Above the level `h₁ + ε` the only edge
of the zigzag that is left is its upper end edge, which is there the edge `e₀` of `M`; below the
level `h₁ - ε` the only one is its lower end edge.

## Main results

* `Kontsevich.Invariance.Picture.zigzag_clipBelow_wordIntegral_eq_zero`,
  `Kontsevich.Invariance.Picture.zigzag_clipAbove_wordIntegral_eq_zero`: a word with a chord on
  another edge of the zigzag has no integral above, respectively below, the zigzag.
* `Kontsevich.Invariance.Picture.zigzag_clipBelow_wordIntegral`,
  `Kontsevich.Invariance.Picture.zigzag_clipAbove_wordIntegral`: the integral above, respectively
  below, the zigzag of a word of chords above, respectively below, the zigzag is the integral
  in `M` of the word with the edges of the zigzag collapsed to `e₀`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture

/-! ### Integrals of words in two pictures -/

/-- Two words of the same length in two pictures have the same iterated integral if, letter by
letter, the two edges have the same common heights in the two pictures and the forms agree at
these heights. -/
theorem wordIntegral_congr_of_alive (M N : Picture) {m : ℕ} (x : Fin m → Fin M.c × Fin M.c)
    (y : Fin m → Fin N.c × Fin N.c)
    (h : ∀ j t, ((M.Alive (x j).1 t ∧ M.Alive (x j).2 t) ↔
        (N.Alive (y j).1 t ∧ N.Alive (y j).2 t)) ∧
      (M.Alive (x j).1 t ∧ M.Alive (x j).2 t → M.form (x j) t = N.form (y j) t)) :
    M.wordIntegral x = N.wordIntegral y := by
  have hint : ∀ τ : Fin m → ℝ, M.wordIntegrand x τ = N.wordIntegrand y τ := by
    intro τ
    rw [wordIntegrand_eq_prod_indicator, wordIntegrand_eq_prod_indicator]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨h1, h2⟩ := h j (τ j)
    by_cases ha : M.Alive (x j).1 (τ j) ∧ M.Alive (x j).2 (τ j)
    · rw [indicator_of_mem (show τ j ∈ {t | M.Alive (x j).1 t ∧ M.Alive (x j).2 t} from ha),
        indicator_of_mem (show τ j ∈ {t | N.Alive (y j).1 t ∧ N.Alive (y j).2 t} from h1.1 ha)]
      exact h2 ha
    · rw [indicator_of_notMem (show τ j ∉ {t | M.Alive (x j).1 t ∧ M.Alive (x j).2 t} from ha),
        indicator_of_notMem (show τ j ∉ {t | N.Alive (y j).1 t ∧ N.Alive (y j).2 t} from
          fun h' => ha (h1.2 h'))]
  unfold wordIntegral
  simp only [hint]

/-! ### The edges of the picture with a zigzag -/

section zigzag

variable (M : Picture) (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ) (ε : ℝ)

/-- An edge outside the zigzag begins where the edge of the picture without the zigzag does. -/
theorem zigzag_lo_of_not_inZig {k : Fin (M.c + 2)} (hk : ¬InZig e₀ k) :
    (M.zigzag Z e₀ h₁ z₀ w ε).lo k = M.lo (zigCollapse e₀ k) :=
  if_neg fun h => hk ⟨h.1, h.2.1⟩

/-- An edge outside the zigzag ends where the edge of the picture without the zigzag does. -/
theorem zigzag_hi_of_not_inZig {k : Fin (M.c + 2)} (hk : ¬InZig e₀ k) :
    (M.zigzag Z e₀ h₁ z₀ w ε).hi k = M.hi (zigCollapse e₀ k) :=
  if_neg fun h => hk ⟨h.1, h.2.1⟩

/-- An edge of the zigzag other than its lower end edge begins at the bottom of the zigzag. -/
theorem zigzag_lo_of_ne {k : Fin (M.c + 2)} (hk : InZig e₀ k)
    (hne : (k : ℕ) ≠ if M.up e₀ then (e₀ : ℕ) else e₀ + 2) :
    (M.zigzag Z e₀ h₁ z₀ w ε).lo k = h₁ - ε :=
  if_pos ⟨hk.1, hk.2, hne⟩

/-- An edge of the zigzag other than its upper end edge ends at the top of the zigzag. -/
theorem zigzag_hi_of_ne {k : Fin (M.c + 2)} (hk : InZig e₀ k)
    (hne : (k : ℕ) ≠ if M.up e₀ then (e₀ : ℕ) + 2 else e₀) :
    (M.zigzag Z e₀ h₁ z₀ w ε).hi k = h₁ + ε :=
  if_pos ⟨hk.1, hk.2, hne⟩

/-- The lower end edge of the zigzag begins where the edge `e₀` does. -/
theorem zigzag_lo_of_eq {k : Fin (M.c + 2)} (hk : InZig e₀ k)
    (he : (k : ℕ) = if M.up e₀ then (e₀ : ℕ) else e₀ + 2) :
    (M.zigzag Z e₀ h₁ z₀ w ε).lo k = M.lo e₀ := by
  have h : (M.zigzag Z e₀ h₁ z₀ w ε).lo k = M.lo (zigCollapse e₀ k) := if_neg fun h => h.2.2 he
  rw [h, (zigCollapse_eq_self_iff e₀ k).2 hk]

/-- The upper end edge of the zigzag ends where the edge `e₀` does. -/
theorem zigzag_hi_of_eq {k : Fin (M.c + 2)} (hk : InZig e₀ k)
    (he : (k : ℕ) = if M.up e₀ then (e₀ : ℕ) + 2 else e₀) :
    (M.zigzag Z e₀ h₁ z₀ w ε).hi k = M.hi e₀ := by
  have h : (M.zigzag Z e₀ h₁ z₀ w ε).hi k = M.hi (zigCollapse e₀ k) := if_neg fun h => h.2.2 he
  rw [h, (zigCollapse_eq_self_iff e₀ k).2 hk]

/-- The upper end edge of the zigzag is not its lower end edge. -/
theorem zigzag_upper_ne_lower {k : ℕ} (he : k = if M.up e₀ then (e₀ : ℕ) + 2 else e₀) :
    k ≠ if M.up e₀ then (e₀ : ℕ) else e₀ + 2 := by
  by_cases hup : M.up e₀ = true
  · rw [if_pos hup] at he ⊢
    omega
  · rw [if_neg hup] at he ⊢
    omega

/-- The lower end edge of the zigzag is not its upper end edge. -/
theorem zigzag_lower_ne_upper {k : ℕ} (he : k = if M.up e₀ then (e₀ : ℕ) else e₀ + 2) :
    k ≠ if M.up e₀ then (e₀ : ℕ) + 2 else e₀ := by
  by_cases hup : M.up e₀ = true
  · rw [if_pos hup] at he ⊢
    omega
  · rw [if_neg hup] at he ⊢
    omega

/-- At the heights at the distance at least `ε` from the level `h₁` the positions of the edges
of the picture with a zigzag are those of the picture without it. -/
theorem zigzag_pos_of_le (k : Fin (M.c + 2)) {t : ℝ} (ht : ε ≤ |t - h₁|) :
    (M.zigzag Z e₀ h₁ z₀ w ε).pos k t = M.pos (zigCollapse e₀ k) t :=
  if_neg fun h => absurd h.2.2 (not_lt.2 ht)

/-- At the heights at the distance more than `ε` from the level `h₁` the forms of the picture
with a zigzag are those of the picture without it. -/
theorem zigzag_form_of_lt (q : Fin (M.c + 2) × Fin (M.c + 2)) {t : ℝ} (ht : ε < |t - h₁|) :
    (M.zigzag Z e₀ h₁ z₀ w ε).form q t =
      M.form (Prod.map (zigCollapse e₀) (zigCollapse e₀) q) t := by
  have hev : ∀ᶠ s in nhds t, ε < |s - h₁| :=
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)).mem_nhds ht
  have hpos : ∀ k : Fin (M.c + 2),
      (M.zigzag Z e₀ h₁ z₀ w ε).pos k =ᶠ[nhds t] M.pos (zigCollapse e₀ k) := fun k =>
    hev.mono fun s hs => zigzag_pos_of_le M Z e₀ h₁ z₀ w ε k hs.le
  unfold form
  rw [(hpos q.1).deriv_eq, (hpos q.2).deriv_eq, (hpos q.1).eq_of_nhds, (hpos q.2).eq_of_nhds]
  rfl

end zigzag

/-! ### Above and below the zigzag -/

section outer

variable (M : Picture) (Z : ZigzagProfile) (e₀ : Fin M.c) (h₁ : ℝ) (z₀ w : ℂ)

/-- A word with a chord that meets the zigzag in another edge than its upper end edge has no
integral above the zigzag: that edge ends at the top of the zigzag. -/
theorem zigzag_clipBelow_wordIntegral_eq_zero {ε : ℝ}
    (u : List (Fin (M.c + 2) × Fin (M.c + 2))) (hu : ¬ IsAboveWord M.up e₀ u) :
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral u.get = 0 := by
  unfold IsAboveWord at hu
  simp only [not_forall] at hu
  obtain ⟨q, hq, k, hk, hin, hne⟩ := hu
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hq
  refine wordIntegral_eq_zero_of_forall_not_alive
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)) u.get j fun t ht => ?_
  have hal : ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).Alive k t := by
    rcases hk with rfl | rfl
    · exact ht.1
    · exact ht.2
  have h1 : max ((M.zigzag Z e₀ h₁ z₀ w ε).lo k) (h₁ + ε) < t := hal.1
  have h2 : t < (M.zigzag Z e₀ h₁ z₀ w ε).hi k := hal.2
  rw [zigzag_hi_of_ne M Z e₀ h₁ z₀ w ε hin hne] at h2
  exact absurd (lt_of_le_of_lt (le_max_right _ _) h1) (not_lt.2 h2.le)

/-- A word with a chord that meets the zigzag in another edge than its lower end edge has no
integral below the zigzag: that edge begins at the bottom of the zigzag. -/
theorem zigzag_clipAbove_wordIntegral_eq_zero {ε : ℝ}
    (v : List (Fin (M.c + 2) × Fin (M.c + 2))) (hv : ¬ IsBelowWord M.up e₀ v) :
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral v.get = 0 := by
  unfold IsBelowWord at hv
  simp only [not_forall] at hv
  obtain ⟨q, hq, k, hk, hin, hne⟩ := hv
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hq
  refine wordIntegral_eq_zero_of_forall_not_alive
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)) v.get j fun t ht => ?_
  have hal : ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).Alive k t := by
    rcases hk with rfl | rfl
    · exact ht.1
    · exact ht.2
  have h1 : (M.zigzag Z e₀ h₁ z₀ w ε).lo k < t := hal.1
  have h2 : t < min ((M.zigzag Z e₀ h₁ z₀ w ε).hi k) (h₁ - ε) := hal.2
  rw [zigzag_lo_of_ne M Z e₀ h₁ z₀ w ε hin hne] at h1
  exact absurd (lt_of_lt_of_le h2 (min_le_right _ _)) (not_lt.2 h1.le)

/-- Above the zigzag the picture with a zigzag is the picture without it: the integral above
the level `h₁ + ε` of a word of chords above the zigzag is the integral of the word with the
edges of the zigzag collapsed to the edge `e₀`. -/
theorem zigzag_clipBelow_wordIntegral {ε : ℝ} (hε : 0 < ε) (hlo : M.lo e₀ ≤ h₁ + ε)
    (u : List (Fin (M.c + 2) × Fin (M.c + 2))) (hu : IsAboveWord M.up e₀ u) :
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral u.get =
      (M.clipBelow (h₁ + ε)).wordIntegral
        (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get := by
  refine (wordIntegral_congr_of_alive ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε))
    (M.clipBelow (h₁ + ε)) u.get
    (fun j => Prod.map (zigCollapse e₀) (zigCollapse e₀) (u.get j)) fun j t => ?_).trans
    ((M.clipBelow (h₁ + ε)).wordIntegral_get_map
      (Prod.map (zigCollapse e₀) (zigCollapse e₀)) u).symm
  have hq := hu (u.get j) (List.get_mem u j)
  have halive : ∀ k, (k = (u.get j).1 ∨ k = (u.get j).2) →
      (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).Alive k t ↔
        (M.clipBelow (h₁ + ε)).Alive (zigCollapse e₀ k) t) := by
    intro k hk
    have hiff : ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).Alive k t ↔
        max ((M.zigzag Z e₀ h₁ z₀ w ε).lo k) (h₁ + ε) < t ∧
          t < (M.zigzag Z e₀ h₁ z₀ w ε).hi k := Iff.rfl
    have hiff' : (M.clipBelow (h₁ + ε)).Alive (zigCollapse e₀ k) t ↔
        max (M.lo (zigCollapse e₀ k)) (h₁ + ε) < t ∧ t < M.hi (zigCollapse e₀ k) := Iff.rfl
    rw [hiff, hiff']
    by_cases hin : InZig e₀ k
    · have he := hq k hk hin
      rw [zigzag_hi_of_eq M Z e₀ h₁ z₀ w ε hin he,
        zigzag_lo_of_ne M Z e₀ h₁ z₀ w ε hin (zigzag_upper_ne_lower M e₀ he),
        (zigCollapse_eq_self_iff e₀ k).2 hin, max_eq_right (by linarith), max_eq_right hlo]
    · rw [zigzag_lo_of_not_inZig M Z e₀ h₁ z₀ w ε hin, zigzag_hi_of_not_inZig M Z e₀ h₁ z₀ w ε hin]
  refine ⟨and_congr (halive _ (Or.inl rfl)) (halive _ (Or.inr rfl)), fun ha => ?_⟩
  have h1 : max ((M.zigzag Z e₀ h₁ z₀ w ε).lo (u.get j).1) (h₁ + ε) < t := ha.1.1
  have ht : h₁ + ε < t := lt_of_le_of_lt (le_max_right _ _) h1
  exact zigzag_form_of_lt M Z e₀ h₁ z₀ w ε (u.get j) (lt_of_lt_of_le (by linarith) (le_abs_self _))

/-- Below the zigzag the picture with a zigzag is the picture without it: the integral below
the level `h₁ - ε` of a word of chords below the zigzag is the integral of the word with the
edges of the zigzag collapsed to the edge `e₀`. -/
theorem zigzag_clipAbove_wordIntegral {ε : ℝ} (hε : 0 < ε) (hhi : h₁ - ε ≤ M.hi e₀)
    (v : List (Fin (M.c + 2) × Fin (M.c + 2))) (hv : IsBelowWord M.up e₀ v) :
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral v.get =
      (M.clipAbove (h₁ - ε)).wordIntegral
        (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get := by
  refine (wordIntegral_congr_of_alive ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε))
    (M.clipAbove (h₁ - ε)) v.get
    (fun j => Prod.map (zigCollapse e₀) (zigCollapse e₀) (v.get j)) fun j t => ?_).trans
    ((M.clipAbove (h₁ - ε)).wordIntegral_get_map
      (Prod.map (zigCollapse e₀) (zigCollapse e₀)) v).symm
  have hq := hv (v.get j) (List.get_mem v j)
  have halive : ∀ k, (k = (v.get j).1 ∨ k = (v.get j).2) →
      (((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).Alive k t ↔
        (M.clipAbove (h₁ - ε)).Alive (zigCollapse e₀ k) t) := by
    intro k hk
    have hiff : ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).Alive k t ↔
        (M.zigzag Z e₀ h₁ z₀ w ε).lo k < t ∧
          t < min ((M.zigzag Z e₀ h₁ z₀ w ε).hi k) (h₁ - ε) := Iff.rfl
    have hiff' : (M.clipAbove (h₁ - ε)).Alive (zigCollapse e₀ k) t ↔
        M.lo (zigCollapse e₀ k) < t ∧ t < min (M.hi (zigCollapse e₀ k)) (h₁ - ε) := Iff.rfl
    rw [hiff, hiff']
    by_cases hin : InZig e₀ k
    · have he := hq k hk hin
      rw [zigzag_lo_of_eq M Z e₀ h₁ z₀ w ε hin he,
        zigzag_hi_of_ne M Z e₀ h₁ z₀ w ε hin (zigzag_lower_ne_upper M e₀ he),
        (zigCollapse_eq_self_iff e₀ k).2 hin, min_eq_right (by linarith), min_eq_right hhi]
    · rw [zigzag_lo_of_not_inZig M Z e₀ h₁ z₀ w ε hin, zigzag_hi_of_not_inZig M Z e₀ h₁ z₀ w ε hin]
  refine ⟨and_congr (halive _ (Or.inl rfl)) (halive _ (Or.inr rfl)), fun ha => ?_⟩
  have h2 : t < min ((M.zigzag Z e₀ h₁ z₀ w ε).hi (v.get j).1) (h₁ - ε) := ha.1.2
  have ht : t < h₁ - ε := lt_of_lt_of_le h2 (min_le_right _ _)
  exact zigzag_form_of_lt M Z e₀ h₁ z₀ w ε (v.get j)
    (lt_of_lt_of_le (by linarith) (neg_le_abs _))

end outer

end Picture

end Invariance

end Kontsevich
