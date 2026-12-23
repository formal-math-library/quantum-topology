/-
Every web in a strip is a sum of shifts of a ladder.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.OpenLadders
import Canon.Lemmas.FoamCategories.Sl2.Webs.Columns
import Canon.Lemmas.FoamCategories.Sl2.Webs.SlopeOne
import Canon.Lemmas.FoamCategories.Sl2.Webs.Transfer

/-!
# Webs are sums of shifted ladders

A web in a strip is first stretched, so that it changes at one brick from row to row.  With circles
labelled `2` on its left, its height rises by the number of columns.  Then it is a ladder with
further uprights, so a sum of shifts of one that does not touch them, and the circles can be taken
away.

* `FoamCat.Sl2.IsWeb.exists_isSumOfShifts`: **every web is the direct sum of shifts of a ladder.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m k e n : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ ℓ' : Labels m}
  {W V : ℤ × ℤ → ℤ}

/-- Moved sums of shifts. -/
theorem StripMultiple.comp_add (h : StripMultiple φ V W n) (v : ℤ × ℤ) :
    StripMultiple φ (fun z => V (v + z)) (fun z => W (v + z)) n := by
  induction h with
  | iso hW h => exact .iso (hW.comp_add v) (h.comp_add v)
  | split hW h _ ih => exact .split (hW.comp_add v) (h.comp_add v) ih

/-- The sums of labels beside each other. -/
theorem labelSum_append (a : Labels k) (b : Labels e) (i : ℕ) :
    labelSum (Fin.append a b : Labels (k + e)) i = labelSum a i + labelSum b (i - k) := by
  simp only [labelSum, Finset.sum_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  exact Finset.sum_congr rfl fun s _ => if_congr (by omega) rfl rfl

/-- The web of a ladder beside further uprights. -/
theorem ladderWeb_padLabels {v : List (Rung m)} (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (a : Labels k) (b : Labels e) (i j : ℤ) :
    ladderWeb (padLabels a ℓ b) ((v.map (padRung k e)).map some) (i, j) = labelSum a i.toNat +
      ladderWeb ℓ (v.map some) (i - k, j) + labelSum b (i.toNat - (k + m)) := by
  have hdrop : ∀ {n : ℕ} (u : List (Rung n)), ((u.map some).drop j.toNat).reduceOption =
      u.drop j.toNat := fun u => by rw [← List.map_drop, reduceOption_map_some]
  obtain ⟨ν, hν⟩ := exists_wordAct_drop (w := v.map some) (by rwa [reduceOption_map_some]) j.toNat
  have h : levelLabels (padLabels a ℓ b) ((v.map (padRung k e)).map some) j =
      padLabels a (levelLabels ℓ (v.map some) j) b := by
    rw [hdrop] at hν
    rw [levelLabels, levelLabels, hdrop, hdrop, ← List.map_drop, wordAct_map_padRung hν, hν]
    rfl
  rw [ladderWeb, ladderWeb, h, padLabels, labelSum_append, labelSum_append]
  congr 3
  omega

/-- The labels of a web that is a sum of shifts are at most `2`. -/
theorem StripMultiple.isPlaneWeb (h : StripMultiple φ V W n) : IsPlaneWeb W := by
  cases h with
  | iso hW _ => exact hW
  | split hW _ _ => exact hW

/-- A web with a part that is a sum of shifts of another one. -/
theorem StripMultiple.exists_replace (h : StripMultiple φ V W n) : ∃ N : ℕ,
    (∀ z ∉ box N, V z = W z) ∧ ∀ U : ℤ × ℤ → ℤ, IsPlaneWeb U → (∀ z ∈ box (N + 1), U z = W z) →
      StripMultiple φ (fun z => U z + (V z - W z)) U n := by
  induction h with
  | iso hW h =>
    obtain ⟨N, hN, h⟩ := h
    exact ⟨N, hN, fun U hU hUW => .iso hU ⟨N, fun z hz => by simp [hN z hz],
      fun H H' c hb hH hH' => h H H' c hb (fun z hz => by rw [hH z hz, hUW z hz])
        fun z => by rw [hH' z]; ring⟩⟩
  | @split W W' n hW h h' ih =>
    obtain ⟨N, hN, h⟩ := h
    obtain ⟨N', hN', ih⟩ := ih
    have b₁ := box_mono (le_max_left N N')
    have b₂ := box_mono (le_max_right N N')
    have b₃ := box_mono (Nat.add_le_add_right (le_max_left N N') 1)
    have b₄ := box_mono (Nat.add_le_add_right (le_max_right N N') 1)
    refine ⟨max N N', fun z hz => (hN' z fun h => hz (b₂ h)).trans (hN z fun h => hz (b₁ h)),
      fun U hU hUW => ?_⟩
    have hU' : IsPlaneWeb fun z => U z + (W' z - W z) := fun s => by
      simp only
      by_cases hs : leftBrick s ∈ box N ∨ rightBrick s ∈ box N
      · obtain ⟨h₁, h₂⟩ := mem_box_of_segment s hs
        have := h'.isPlaneWeb s
        rwa [hUW _ (b₃ h₁), hUW _ (b₃ h₂), add_sub_cancel, add_sub_cancel]
      · have := hU s
        rwa [hN _ fun h => hs (.inl h), hN _ fun h => hs (.inr h), sub_self, sub_self, add_zero,
          add_zero]
    have e := ih _ hU' fun z hz => by rw [hUW z (b₄ hz), add_sub_cancel]
    simp only [add_assoc, sub_add_sub_cancel'] at e
    exact .split hU ⟨N, fun z hz => by simp [hN z hz],
      fun H H' c hb hH hH' => h H H' c hb (fun z hz => by rw [hH z hz, hUW z (b₃ hz)])
        fun z => by rw [hH' z]; ring⟩ e

/-- Labels `2` and then labels `0`. -/
theorem exists_evenLabels (k e : ℕ) : ∃ a : Labels (k + e), (∀ s, a s ≠ 1) ∧
    ∀ i : ℕ, labelSum a i = 2 * min (i : ℤ) k := by
  refine ⟨Fin.append (fun _ => 2) fun _ => 0, fun s => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s <;> simp
  · rw [labelSum_append]
    simp [labelSum, Fin.card_filter_val_lt, mul_comm, min_comm]

/-- A web with even heights subtracted where nothing is drawn. -/
theorem IsPlaneWeb.sub_two_mul {t : ℤ × ℤ → ℤ} {x : ℤ} (hW : IsPlaneWeb W)
    (h : ∀ i j, i ≤ x → W (i, j) = 0) (h₀ : ∀ i j, x ≤ i → t (i, j) = 0)
    (ht : ∀ s, (t (rightBrick s) - t (leftBrick s)).natAbs ≤ 1) :
    IsPlaneWeb fun z => W z - 2 * t z := fun s => by
  have e := leftBrick_cases s
  have h₁ := hW s
  have h₂ := ht s
  obtain ⟨⟨i, j⟩, hr⟩ : ∃ z, rightBrick s = z := ⟨_, rfl⟩
  obtain ⟨⟨i', j'⟩, hl⟩ : ∃ z, leftBrick s = z := ⟨_, rfl⟩
  rw [hr, hl] at h₁ h₂ e ⊢
  simp only [Prod.ext_iff] at e
  simp only
  rcases le_or_gt i x with hi | hi
  · have := h i j hi
    have := h i' j' (by omega)
    omega
  · have := h₀ i j hi.le
    have := h₀ i' j' (by omega)
    omega

variable {r s : ℕ}

/-- **A web that changes at one brick from row to row** is a sum of shifts of a ladder. -/
theorem exists_stripMultiple_of_columns (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hV : IsPlaneWeb V) (hr : m ≤ r) (h₁ : ∀ i j : ℤ, i < -r → V (i, j) = 0)
    (h₂ : ∀ i j : ℤ, r < i → V (i, j) = labelSum ℓ m)
    (h₃ : ∀ i j : ℤ, j ≤ -s → V (i, j) = labelSum ℓ' i.toNat)
    (h₄ : ∀ i j : ℤ, s ≤ j → V (i, j) = labelSum ℓ i.toNat)
    (h₅ : ∀ j : ℤ, ∃ i₀, ∀ i ≠ i₀, V (i, j + 1) = V (i, j)) :
    ∃ (v : List (Rung m)) (n : ℕ), wordAct Rung.act v (some ℓ) = some ℓ' ∧
      StripMultiple φ (ladderWeb ℓ (v.map some)) V n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, labelSum ℓ m = S := ⟨∑ s, (ℓ s : ℕ), by simp [labelSum]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 * (r + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e + m = r + 1 + S := ⟨r + 1 + S - m, by omega⟩
  obtain ⟨a, ha, ha'⟩ := exists_evenLabels k (r + 1)
  obtain ⟨b, hb, hb'⟩ := exists_evenLabels 0 e
  have hb₀ : ∀ i : ℕ, labelSum b i = 0 := fun i => by rw [hb']; simp
  -- the web moved to the right, and the circles on its left
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = k + (r + 1) := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ℤ × ℤ → ℤ, ∀ i j, V₀ (i, j) = V (i - d, j) :=
    ⟨fun z => V (z.1 - d, z.2), fun _ _ => rfl⟩
  have hV₁ : IsPlaneWeb V₀ := by
    rw [show V₀ = fun z => V ((-d, 0) + z) from funext fun ⟨i, j⟩ => by simp [hV₀, sub_eq_neg_add]]
    exact hV.comp_add (-d, 0)
  have hV₂ : ∀ i j : ℤ, i ≤ k → V₀ (i, j) = 0 := fun i j hi => by rw [hV₀, h₁ _ _ (by omega)]
  obtain ⟨U, hU⟩ : ∃ U : ℤ × ℤ → ℤ, ∀ i j, U (i, j) = V₀ (i, j) - 2 * max 0 (min (k - i) (k + i)) :=
    ⟨fun z => V₀ z - 2 * max 0 (min (k - z.1) (k + z.1)), fun _ _ => rfl⟩
  have hU₁ : IsPlaneWeb U := by
    rw [show U = fun z => V₀ z - 2 * max 0 (min (k - z.1) (k + z.1)) from funext fun _ => hU _ _]
    refine hV₁.sub_two_mul (t := fun z => max 0 (min (k - z.1) (k + z.1))) hV₂ (fun i j hi => ?_)
      fun s => ?_
    · simp only
      omega
    · have e := leftBrick_cases s
      simp only [Prod.ext_iff] at e
      omega
  have hpad : ∀ (ℓ : Labels m) (i : ℕ), labelSum (padLabels a ℓ b) i =
      2 * min (i : ℤ) k + labelSum ℓ (i - (k + (r + 1))) := fun ℓ i => by
    rw [padLabels, labelSum_append, labelSum_append, ha', hb₀, add_zero]
  have hsl : IsSloped (padLabels a ℓ b) (padLabels a ℓ' b) s U := by
    have h₀ : ∀ j, U (0, j) = -2 * k := fun j => by
      rw [hU, hV₂ _ _ (by omega)]
      omega
    refine ⟨fun j => by rw [h₀, h₀], fun j => ?_, fun i j hi hi' hj => ?_, fun i j hi hi' hj => ?_,
      fun j => ?_⟩
    · rw [h₀, hU, hV₀, h₂ _ _ (by push_cast; omega), hS]
      push_cast
      omega
    · rw [h₀, hU, hV₀, h₃ _ _ hj, hpad, show (i - d).toNat = i.toNat - (k + (r + 1)) by omega]
      omega
    · rw [h₀, hU, hV₀, h₄ _ _ hj, hpad, show (i - d).toNat = i.toNat - (k + (r + 1)) by omega]
      omega
    · obtain ⟨i₀, hi₀⟩ := h₅ j
      exact ⟨i₀ + d, fun i _ _ hi => by rw [hU, hU, hV₀, hV₀, hi₀ _ (by omega)]⟩
  obtain ⟨w, hw, hUw⟩ := hsl.exists_stripIso hφ h0 hU₁
  obtain ⟨v, hv, hvw⟩ := exists_isMultiple_pad ha hb hw
  obtain ⟨n, hn⟩ := hvw.exists_stripMultiple hφ h0 (wordAct_map_padRung hv) hU₁
    ⟨hsl.left, fun j => by rw [hsl.right, hsl.labelSum_eq.1]⟩
  obtain ⟨N, hN, hrep⟩ := (hn.of_iso hU₁ hUw).exists_replace
  -- finitely many circles, and the ladder beside them
  obtain ⟨t, ht⟩ : ∃ t : ℤ × ℤ → ℤ, ∀ i j, t (i, j) =
      max 0 (min (min (k - i) (k + i)) (min (N + 1 + k - j) (N + 1 + k + j))) :=
    ⟨fun z => max 0 (min (min (k - z.1) (k + z.1)) (min (N + 1 + k - z.2) (N + 1 + k + z.2))),
      fun _ _ => rfl⟩
  have ht₁ : ∀ i j : ℤ, k ≤ i → t (i, j) = 0 := fun i j hi => by
    rw [ht]
    omega
  have ht₂ : ∀ s, (t (rightBrick s) - t (leftBrick s)).natAbs ≤ 1 := fun s => by
    have e := leftBrick_cases s
    simp only [Prod.ext_iff] at e
    rw [← Prod.mk.eta (p := rightBrick s), ← Prod.mk.eta (p := leftBrick s), ht, ht]
    omega
  have ht₃ : ∀ z ∉ box (N + 1 + k), t z = 0 := fun z hz => by
    rw [mem_box] at hz
    rw [← Prod.mk.eta (p := z), ht]
    omega
  obtain ⟨L, hL⟩ : ∃ L : ℤ × ℤ → ℤ, ∀ i j, L (i, j) = ladderWeb ℓ (v.map some) (i - d, j) :=
    ⟨fun z => ladderWeb ℓ (v.map some) (z.1 - d, z.2), fun _ _ => rfl⟩
  have hv' : wordAct Rung.act (v.map some).reduceOption (some ℓ) = some ℓ' := by
    rwa [reduceOption_map_some]
  have hL₁ : IsPlaneWeb L := by
    rw [show L = fun z => ladderWeb ℓ (v.map some) ((-d, 0) + z) from
      funext fun ⟨i, j⟩ => by simp [hL, sub_eq_neg_add]]
    exact (isPlaneWeb_ladderWeb hv').comp_add (-d, 0)
  have hL₂ : ∀ i j : ℤ, i ≤ k → L (i, j) = 0 := fun i j hi => by
    rw [hL, ladderWeb_of_nonpos _ _ (by omega)]
  have hmul : StripMultiple φ L V₀ n := by
    refine (StripMultiple.of_iso hV₁ (stripIso_of_modEq hφ (hV₁.sub_two_mul hV₂ ht₁ ht₂)
      (fun z => ⟨-t z, by ring⟩) fun z hz => by rw [ht₃ z hz]; ring) ?_).iso_trans
        (hL₁.sub_two_mul hL₂ ht₁ ht₂) (stripIso_of_modEq hφ hL₁ (fun z => ⟨t z, by ring⟩)
          fun z hz => by rw [ht₃ z hz]; ring)
    have h := hrep _ (hV₁.sub_two_mul hV₂ ht₁ ht₂) fun z hz => by
      rw [mem_box] at hz
      rw [← Prod.mk.eta (p := z), hU, ht]
      omega
    convert h using 1
    funext ⟨i, j⟩
    have h₀ : U (0, 0) = -2 * k := by
      rw [hU, hV₂ _ _ (by omega)]
      omega
    rw [withLadder]
    split_ifs with hi
    · simp only at hi
      rw [h₀, ladderWeb_padLabels hv, ha', hb₀, hU, hL, hd]
      push_cast
      omega
    · simp only at hi
      push_cast at hi
      suffices L (i, j) = V₀ (i, j) by rw [this]; ring
      rcases le_or_gt i 0 with hi' | hi'
      · rw [hL₂ _ _ (by omega), hV₂ _ _ (by omega)]
      · rw [hL, hV₀, ladderWeb_of_le hv' (by omega), h₂ _ _ (by omega)]
  have h := hmul.comp_add (d, 0)
  refine ⟨v, n, hv, ?_⟩
  simpa [hL, hV₀] using h

/-- **Every web is a sum of shifts of a ladder** by the matrices of foams. -/
theorem IsWeb.exists_stripMultiple (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hW : IsWeb ℓ ℓ' W) : ∃ (v : List (Rung m)) (n : ℕ), wordAct Rung.act v (some ℓ) = some ℓ' ∧
      StripMultiple φ (ladderWeb ℓ (v.map some)) W n := by
  obtain ⟨r, s, V, hr, hV, hWV, h₁, h₂, h₃, h₄, h₅⟩ := hW.exists_columns hφ
  obtain ⟨v, n, hv, h⟩ := exists_stripMultiple_of_columns hφ h0 hV hr h₁ h₂ h₃ h₄ h₅
  exact ⟨v, n, hv, h.of_iso hW.isPlaneWeb hWV⟩

/-- **Every web is the direct sum of shifts of a ladder**, by combinations of composites of
membranes and dots. -/
theorem IsWeb.exists_isSumOfShifts (hW : IsWeb ℓ ℓ' W) :
    ∃ (v : List (Rung m)) (n : ℕ) (t : Fin n → ℤ), wordAct Rung.act v (some ℓ) = some ℓ' ∧
      IsSumOfShifts W (ladderWeb ℓ (v.map some)) t := by
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  obtain ⟨v, n, hv, h⟩ := hW.exists_stripMultiple hφ h0
  obtain ⟨t, ht⟩ := h.exists_isSumOfShifts hθ hφθ hφ hW
  exact ⟨v, _, t, hv, ht⟩

end FoamCat.Sl2
