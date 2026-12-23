/-
Iterated integrals of a picture above or below a level at which it is carried by another picture
or reduced to a cap or a cup.
-/
import Canon.Lemmas.Kontsevich.Invariance.PictureHolonomy
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Caps, cups and pictures that agree beyond a level

Three facts on the iterated integrals of the part of a picture above, or below, a level.

* If above the level the edges of a picture `M` are those of a picture `U`, along a map of the
  edges, the integrals of the words of `U` above the level are the integrals of their images in
  `M` (`Picture.listIntegral_clipBelow_map`, `Picture.listIntegral_clipAbove_map`).
* A word with a chord on an edge that does not reach beyond the level has integral zero there
  (`Picture.listIntegral_clipBelow_eq_zero`, `Picture.listIntegral_clipAbove_eq_zero`).
* If above the level the picture of a Morse knot is a cap, a maximum with its two edges, then a
  word without isolated chord has no chord above the level: its highest chord would join the two
  edges of the cap next to the maximum.  So its integral is its integral below the level
  (`Picture.IsMorseLike.listIntegral_clipAbove_of_cap`); likewise for a cup
  (`Picture.IsMorseLike.listIntegral_clipBelow_of_cup`).
-/

open MeasureTheory Set ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture

variable (M U : Picture) {h : ℝ}

/-- The heights of an edge of the part of a picture above a level. -/
theorem alive_clipBelow_iff (a : ℝ) (e : Fin M.c) (t : ℝ) :
    (M.clipBelow a).Alive e t ↔ M.Alive e t ∧ a < t := by
  simp only [Alive, clipBelow, max_lt_iff]
  tauto

/-- The heights of an edge of the part of a picture below a level. -/
theorem alive_clipAbove_iff (a : ℝ) (e : Fin M.c) (t : ℝ) :
    (M.clipAbove a).Alive e t ↔ M.Alive e t ∧ t < a := by
  simp only [Alive, clipAbove, lt_min_iff]
  tauto

/-- If on an open set of heights the edges of `M` are those of `U` along a map `ι` of the
edges, the forms of the pairs of edges of `U` are the forms of their images. -/
theorem form_map_of_mem {s : Set ℝ} (hs : IsOpen s) (ι : Fin U.c → Fin M.c)
    (hpos : ∀ i, ∀ t ∈ s, U.Alive i t → M.pos (ι i) t = U.pos i t) (x : Fin U.c × Fin U.c)
    {t : ℝ} (ht : t ∈ s) (h1 : U.Alive x.1 t) (h2 : U.Alive x.2 t) :
    M.form (Prod.map ι ι x) t = U.form x t := by
  have hd : ∀ i, U.Alive i t → deriv (M.pos (ι i)) t = deriv (U.pos i) t := by
    intro i hi
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hs.mem_nhds ht, Ioo_mem_nhds hi.1 hi.2] with t' ht' hi'
    exact hpos i t' ht' hi'
  unfold form
  simp only [Prod.map_fst, Prod.map_snd]
  rw [hd _ h1, hd _ h2, hpos _ t ht h1, hpos _ t ht h2]

/-- If above the level `h` the edges of `M` are those of `U` along a map `ι` of the edges, the
integrand above `h` of a word of `U` is the integrand of its image in `M`. -/
theorem wordIntegrand_clipBelow_map (ι : Fin U.c → Fin M.c)
    (halive : ∀ i t, h < t → (M.Alive (ι i) t ↔ U.Alive i t))
    (hpos : ∀ i t, h < t → U.Alive i t → M.pos (ι i) t = U.pos i t) {m : ℕ}
    (w : Fin m → Fin U.c × Fin U.c) (τ : Fin m → ℝ) :
    (M.clipBelow h).wordIntegrand (fun j => Prod.map ι ι (w j)) τ =
      (U.clipBelow h).wordIntegrand w τ := by
  classical
  refine (M.wordIntegrand_clipBelow h _ τ).trans
    (Eq.trans ?_ (U.wordIntegrand_clipBelow h w τ).symm)
  by_cases hτ : ∀ j, h < τ j
  · rw [if_pos hτ, if_pos hτ]
    unfold wordIntegrand
    refine Finset.prod_congr rfl fun j _ => ?_
    have e1 := halive (w j).1 (τ j) (hτ j)
    have e2 := halive (w j).2 (τ j) (hτ j)
    by_cases hal : U.Alive (w j).1 (τ j) ∧ U.Alive (w j).2 (τ j)
    · rw [if_pos hal, if_pos ⟨e1.2 hal.1, e2.2 hal.2⟩]
      exact M.form_map_of_mem U isOpen_Ioi ι hpos (w j) (hτ j) hal.1 hal.2
    · rw [if_neg hal, if_neg fun hal' => hal ⟨e1.1 hal'.1, e2.1 hal'.2⟩]
  · rw [if_neg hτ, if_neg hτ]

/-- If below the level `h` the edges of `M` are those of `U` along a map `ι` of the edges, the
integrand below `h` of a word of `U` is the integrand of its image in `M`. -/
theorem wordIntegrand_clipAbove_map (ι : Fin U.c → Fin M.c)
    (halive : ∀ i t, t < h → (M.Alive (ι i) t ↔ U.Alive i t))
    (hpos : ∀ i t, t < h → U.Alive i t → M.pos (ι i) t = U.pos i t) {m : ℕ}
    (w : Fin m → Fin U.c × Fin U.c) (τ : Fin m → ℝ) :
    (M.clipAbove h).wordIntegrand (fun j => Prod.map ι ι (w j)) τ =
      (U.clipAbove h).wordIntegrand w τ := by
  classical
  refine (M.wordIntegrand_clipAbove h _ τ).trans
    (Eq.trans ?_ (U.wordIntegrand_clipAbove h w τ).symm)
  by_cases hτ : ∀ j, τ j < h
  · rw [if_pos hτ, if_pos hτ]
    unfold wordIntegrand
    refine Finset.prod_congr rfl fun j _ => ?_
    have e1 := halive (w j).1 (τ j) (hτ j)
    have e2 := halive (w j).2 (τ j) (hτ j)
    by_cases hal : U.Alive (w j).1 (τ j) ∧ U.Alive (w j).2 (τ j)
    · rw [if_pos hal, if_pos ⟨e1.2 hal.1, e2.2 hal.2⟩]
      exact M.form_map_of_mem U isOpen_Iio ι hpos (w j) (hτ j) hal.1 hal.2
    · rw [if_neg hal, if_neg fun hal' => hal ⟨e1.1 hal'.1, e2.1 hal'.2⟩]
  · rw [if_neg hτ, if_neg hτ]

/-- The iterated integral of the image of a list of chords under a map of the edges is that of
the word of the images of its letters. -/
theorem listIntegral_map {c : ℕ} (ι : Fin c → Fin M.c) (l : List (Fin c × Fin c)) :
    M.listIntegral (l.map (Prod.map ι ι)) = M.wordIntegral fun j => Prod.map ι ι (l.get j) :=
  M.wordIntegral_congr_cast (List.length_map _) _ _ fun i => by simp

/-- If above the level `h` the edges of `M` are those of `U` along a map `ι` of the edges, the
integral above `h` of a word of `U` is the integral of its image in `M`. -/
theorem listIntegral_clipBelow_map (ι : Fin U.c → Fin M.c)
    (halive : ∀ i t, h < t → (M.Alive (ι i) t ↔ U.Alive i t))
    (hpos : ∀ i t, h < t → U.Alive i t → M.pos (ι i) t = U.pos i t)
    (l : List (Fin U.c × Fin U.c)) :
    (M.clipBelow h).listIntegral (l.map (Prod.map ι ι)) = (U.clipBelow h).listIntegral l := by
  rw [(M.clipBelow h).listIntegral_map ι l]
  unfold listIntegral wordIntegral
  exact congrArg _ (funext fun τ => M.wordIntegrand_clipBelow_map U ι halive hpos l.get τ)

/-- If below the level `h` the edges of `M` are those of `U` along a map `ι` of the edges, the
integral below `h` of a word of `U` is the integral of its image in `M`. -/
theorem listIntegral_clipAbove_map (ι : Fin U.c → Fin M.c)
    (halive : ∀ i t, t < h → (M.Alive (ι i) t ↔ U.Alive i t))
    (hpos : ∀ i t, t < h → U.Alive i t → M.pos (ι i) t = U.pos i t)
    (l : List (Fin U.c × Fin U.c)) :
    (M.clipAbove h).listIntegral (l.map (Prod.map ι ι)) = (U.clipAbove h).listIntegral l := by
  rw [(M.clipAbove h).listIntegral_map ι l]
  unfold listIntegral wordIntegral
  exact congrArg _ (funext fun τ => M.wordIntegrand_clipAbove_map U ι halive hpos l.get τ)

/-- A word with a chord on an edge that does not reach above the level `h` has integral zero
above `h`. -/
theorem listIntegral_clipBelow_eq_zero (l : List (Fin M.c × Fin M.c)) {x : Fin M.c × Fin M.c}
    (hx : x ∈ l)
    (hdead : (∀ t, h < t → ¬ M.Alive x.1 t) ∨ ∀ t, h < t → ¬ M.Alive x.2 t) :
    (M.clipBelow h).listIntegral l = 0 := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
  refine (M.clipBelow h).wordIntegral_eq_zero_of_forall_not_alive l.get j fun t ht => ?_
  rw [alive_clipBelow_iff, alive_clipBelow_iff] at ht
  rcases hdead with hd | hd
  · exact hd t ht.1.2 ht.1.1
  · exact hd t ht.1.2 ht.2.1

/-- A word with a chord on an edge that does not reach below the level `h` has integral zero
below `h`. -/
theorem listIntegral_clipAbove_eq_zero (l : List (Fin M.c × Fin M.c)) {x : Fin M.c × Fin M.c}
    (hx : x ∈ l)
    (hdead : (∀ t, t < h → ¬ M.Alive x.1 t) ∨ ∀ t, t < h → ¬ M.Alive x.2 t) :
    (M.clipAbove h).listIntegral l = 0 := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
  refine (M.clipAbove h).wordIntegral_eq_zero_of_forall_not_alive l.get j fun t ht => ?_
  rw [alive_clipAbove_iff, alive_clipAbove_iff] at ht
  rcases hdead with hd | hd
  · exact hd t ht.1.2 ht.1.1
  · exact hd t ht.1.2 ht.2.1

variable {M}

/-- **A cap carries no chord.**  Let the picture of a Morse knot be a cap above the level `h`:
only the two edges at the maximum number `e` reach above `h`.  Then the iterated integral of a
word of increasing chords without isolated chord is its integral below `h`. -/
theorem IsMorseLike.listIntegral_clipAbove_of_cap (hM : M.IsMorseLike) (e : Fin M.c)
    (he : M.up e = true)
    (hcap : ∀ j, j ≠ e → j ≠ M.succ e → ∀ t, h < t → ¬ M.Alive j t)
    (l : List (Fin M.c × Fin M.c)) (hl : ∀ x ∈ l, x.1 < x.2)
    (hD : ¬ (wordDiagram M.up l.get).HasIsolatedChord) :
    (M.clipAbove h).listIntegral l = M.listIntegral l := by
  have hint := hM.integrableOn_wordIntegrand l.get (fun j => hl _ (List.get_mem l j)) hD
  rw [M.listIntegral_split l h hint, Finset.sum_eq_single 0]
  · have e1 : (M.clipBelow h).listIntegral (List.take 0 l) = 1 := listIntegral_nil _
    have e2 : (M.clipAbove h).listIntegral (List.drop 0 l) = (M.clipAbove h).listIntegral l :=
      rfl
    exact ((congrArg₂ (· * ·) e1 e2).trans (one_mul _)).symm
  · intro i hi hi0
    have hi' : i ≤ l.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hpos : 0 < l.length := by omega
    -- the highest chord does not join the two edges of the cap
    have hx : l.get ⟨0, hpos⟩ ∈ l.take i := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by rw [List.length_take]; omega, by simp⟩
    have hdead : (∀ t, h < t → ¬ M.Alive (l.get ⟨0, hpos⟩).1 t) ∨
        ∀ t, h < t → ¬ M.Alive (l.get ⟨0, hpos⟩).2 t := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨t₁, ht₁, ha₁⟩, ⟨t₂, ht₂, ha₂⟩⟩ := hcon
      have h1 : (l.get ⟨0, hpos⟩).1 = e ∨ (l.get ⟨0, hpos⟩).1 = M.succ e := by
        by_contra hne
        push Not at hne
        exact hcap _ hne.1 hne.2 t₁ ht₁ ha₁
      have h2 : (l.get ⟨0, hpos⟩).2 = e ∨ (l.get ⟨0, hpos⟩).2 = M.succ e := by
        by_contra hne
        push Not at hne
        exact hcap _ hne.1 hne.2 t₂ ht₂ ha₂
      have hne : (l.get ⟨0, hpos⟩).1 ≠ (l.get ⟨0, hpos⟩).2 := (hl _ (List.get_mem l _)).ne
      refine hD (hasIsolatedChord_wordDiagram_of_tip M.up l.get e ⟨0, hpos⟩ (hM.up_succ e) ?_
        (fun i hi => ?_) fun i => (hl _ (List.get_mem l i)).ne)
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
        · exact absurd (h1.trans h2.symm) hne
      · rw [if_pos he] at hi
        exact absurd hi (Nat.not_lt_zero _)
    exact mul_eq_zero_of_left (M.listIntegral_clipBelow_eq_zero (l.take i) hx hdead) _
  · intro h0
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0

/-- **A cup carries no chord.**  Let the picture of a Morse knot be a cup below the level `h`:
only the two edges at the minimum number `e` reach below `h`.  Then the iterated integral of a
word of increasing chords without isolated chord is its integral above `h`. -/
theorem IsMorseLike.listIntegral_clipBelow_of_cup (hM : M.IsMorseLike) (e : Fin M.c)
    (he : M.up e = false)
    (hcup : ∀ j, j ≠ e → j ≠ M.succ e → ∀ t, t < h → ¬ M.Alive j t)
    (l : List (Fin M.c × Fin M.c)) (hl : ∀ x ∈ l, x.1 < x.2)
    (hD : ¬ (wordDiagram M.up l.get).HasIsolatedChord) :
    (M.clipBelow h).listIntegral l = M.listIntegral l := by
  have hint := hM.integrableOn_wordIntegrand l.get (fun j => hl _ (List.get_mem l j)) hD
  rw [M.listIntegral_split l h hint, Finset.sum_eq_single l.length]
  · have e1 : (M.clipBelow h).listIntegral (List.take l.length l) =
        (M.clipBelow h).listIntegral l :=
      congrArg (M.clipBelow h).listIntegral List.take_length
    have e2 : (M.clipAbove h).listIntegral (List.drop l.length l) = 1 :=
      (congrArg (M.clipAbove h).listIntegral List.drop_length).trans (listIntegral_nil _)
    exact ((congrArg₂ (· * ·) e1 e2).trans (mul_one _)).symm
  · intro i hi hil
    have hi' : i < l.length :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hil
    have hlast : l.length - 1 < l.length := by omega
    -- the lowest chord does not join the two edges of the cup
    have hx : l.get ⟨l.length - 1, hlast⟩ ∈ l.drop i := by
      rw [List.mem_iff_getElem]
      refine ⟨l.length - 1 - i, by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      show l[i + (l.length - 1 - i)] = l[l.length - 1]
      congr 1
      omega
    have hdead : (∀ t, t < h → ¬ M.Alive (l.get ⟨l.length - 1, hlast⟩).1 t) ∨
        ∀ t, t < h → ¬ M.Alive (l.get ⟨l.length - 1, hlast⟩).2 t := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨t₁, ht₁, ha₁⟩, ⟨t₂, ht₂, ha₂⟩⟩ := hcon
      have h1 : (l.get ⟨l.length - 1, hlast⟩).1 = e ∨
          (l.get ⟨l.length - 1, hlast⟩).1 = M.succ e := by
        by_contra hne
        push Not at hne
        exact hcup _ hne.1 hne.2 t₁ ht₁ ha₁
      have h2 : (l.get ⟨l.length - 1, hlast⟩).2 = e ∨
          (l.get ⟨l.length - 1, hlast⟩).2 = M.succ e := by
        by_contra hne
        push Not at hne
        exact hcup _ hne.1 hne.2 t₂ ht₂ ha₂
      have hne : (l.get ⟨l.length - 1, hlast⟩).1 ≠ (l.get ⟨l.length - 1, hlast⟩).2 :=
        (hl _ (List.get_mem l _)).ne
      refine hD (hasIsolatedChord_wordDiagram_of_tip M.up l.get e ⟨l.length - 1, hlast⟩
        (hM.up_succ e) ?_ (fun i hi => ?_) fun i => (hl _ (List.get_mem l i)).ne)
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
        · exact absurd (h1.trans h2.symm) hne
      · rw [if_neg (by rw [he]; exact Bool.false_ne_true)] at hi
        have hi2 : l.length - 1 < (i : ℕ) := hi
        have := i.2
        omega
    exact mul_eq_zero_of_right _ (M.listIntegral_clipAbove_eq_zero (l.drop i) hx hdead)
  · intro h0
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h0

end Picture

end Invariance

end Kontsevich

end
