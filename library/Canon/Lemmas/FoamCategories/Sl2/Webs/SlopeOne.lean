/-
Webs whose heights rise by one from column to column on average.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderRows
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderSums
import Canon.Lemmas.FoamCategories.Sl2.Webs.Lifts

/-!
# Making a web into a ladder

A web in `M` columns whose height rises by `M` becomes a ladder if the height in the column `i` is
replaced by `i` or `i + 1`, whichever is congruent to it modulo two.  For this the labels at the ends
have to be rearranged by invertible ladders.

* `FoamCat.Sl2.IsSloped.exists_stripIso`: **every such web is isomorphic to a ladder.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {W V : ℤ × ℤ → ℤ}

/-- Webs that are congruent modulo two and the same outside a square are isomorphic. -/
theorem stripIso_of_modEq (hφ : φ (X 0) ≠ φ (X 1)) (hV : IsPlaneWeb V)
    (hd : ∀ z, (2 : ℤ) ∣ V z - W z) {N : ℕ} (hN : ∀ z ∉ box N, V z = W z) : StripIso φ W V :=
  ⟨N, hN, fun H H' c hb hH hH' => webIso_of_modEq hφ hb (hV.isBounded hN hb hH hH')
    (fun z => by rw [hH', add_sub_cancel_left]; exact hd z)
      fun z hz => by rw [hH', hN z hz, sub_self, add_zero]⟩

/-- A web moved down, with a constant added. -/
theorem IsPlaneWeb.add_comp (hW : IsPlaneWeb W) (c t : ℤ) :
    IsPlaneWeb fun z => c + W (z.1, z.2 - t) := fun s => by
  have e : ∀ z : ℤ × ℤ, (z.1, z.2 - t) = (0, -t) + z := fun z => by
    simp [Prod.ext_iff, sub_eq_neg_add]
  rw [add_sub_add_left_eq_sub, e, e]
  exact hW.comp_add (0, -t) s

/-- The web `W` with a rectangle from the web `V`. -/
def patch (a b c d : ℤ) (V W : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℤ :=
  if a < z.1 ∧ z.1 < b ∧ c < z.2 ∧ z.2 < d then V z else W z

/-- On the rectangle with its border the web is the given one. -/
theorem patch_eq {a b c d : ℤ} (h : ∀ z : ℤ × ℤ, a ≤ z.1 → z.1 ≤ b → c ≤ z.2 → z.2 ≤ d →
    (z.1 = a ∨ z.1 = b ∨ z.2 = c ∨ z.2 = d) → V z = W z) {z : ℤ × ℤ} (h₁ : a ≤ z.1) (h₂ : z.1 ≤ b)
    (h₃ : c ≤ z.2) (h₄ : z.2 ≤ d) : patch a b c d V W z = V z := by
  rw [patch]
  split_ifs with hz
  · rfl
  · exact (h z h₁ h₂ h₃ h₄ (by omega)).symm

/-- The web with a rectangle put in has labels at most `2`. -/
theorem IsPlaneWeb.patch {a b c d : ℤ} (hV : IsPlaneWeb V) (hW : IsPlaneWeb W)
    (h : ∀ z : ℤ × ℤ, a ≤ z.1 → z.1 ≤ b → c ≤ z.2 → z.2 ≤ d →
      (z.1 = a ∨ z.1 = b ∨ z.2 = c ∨ z.2 = d) → V z = W z) :
    IsPlaneWeb (patch a b c d V W) := fun s => by
  have e := leftBrick_cases s
  simp only [Prod.ext_iff] at e
  by_cases hs : (a < (leftBrick s).1 ∧ (leftBrick s).1 < b ∧ c < (leftBrick s).2 ∧
      (leftBrick s).2 < d) ∨ a < (rightBrick s).1 ∧ (rightBrick s).1 < b ∧ c < (rightBrick s).2 ∧
        (rightBrick s).2 < d
  · rw [patch_eq h (by omega) (by omega) (by omega) (by omega),
      patch_eq h (by omega) (by omega) (by omega) (by omega)]
    exact hV s
  · rw [Sl2.patch, Sl2.patch, if_neg fun h => hs (.inr h), if_neg fun h => hs (.inl h)]
    exact hW s

/-- The height in the column `i` that is `i` or `i + 1`, up to the constant `c`, and congruent to
`W`. -/
def slopeWeb (c : ℤ) (W : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℤ := c + z.1 + (W z - c - z.1) % 2

/-- These heights have labels at most `2`. -/
theorem isPlaneWeb_slopeWeb (c : ℤ) (W : ℤ × ℤ → ℤ) : IsPlaneWeb (slopeWeb c W) := fun s => by
  have e := leftBrick_cases s
  simp only [Prod.ext_iff] at e
  rw [slopeWeb, slopeWeb]
  omega

/-- The labels with the same parities of heights whose sums are `i` or `i + 1`. -/
def slopeLabels (ℓ : Labels m) : Labels m := fun s =>
  ⟨(1 + (labelSum ℓ (s + 1) - (s + 1)) % 2 - (labelSum ℓ s - s) % 2).toNat, by omega⟩

/-- The sums of these labels. -/
theorem labelSum_slopeLabels (ℓ : Labels m) {i : ℕ} (hi : i ≤ m) :
    labelSum (slopeLabels ℓ) i = i + (labelSum ℓ i - i) % 2 := by
  induction i with
  | zero => simp [labelSum]
  | succ i ih =>
    have h := labelSum_succ (slopeLabels ℓ) ⟨i, hi⟩
    simp only [slopeLabels] at h ih ⊢
    rw [h, ih (by omega)]
    push_cast
    omega

/-- These labels are a rearrangement. -/
theorem slopeLabels_spec {ℓ : Labels m} (h : labelSum ℓ m = m) :
    ones ℓ = ones (slopeLabels ℓ) ∧ ∑ s, (ℓ s : ℕ) = ∑ s, (slopeLabels ℓ s : ℕ) := by
  have hsum : ∀ ν : Labels m, labelSum ν m = (∑ s, (ν s : ℕ) : ℕ) := fun ν => by
    rw [labelSum, Finset.filter_true_of_mem fun s _ => s.2]
    push_cast
    rfl
  constructor
  · rw [ones, ones]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, slopeLabels]
    have := labelSum_succ ℓ s
    have := (ℓ s).isLt
    simp only [Fin.val_one]
    omega
  · have h₁ := labelSum_slopeLabels ℓ le_rfl
    rw [h, hsum] at h₁
    rw [hsum] at h
    omega

/-- On the border of a ladder from the labels `B` to themselves the heights are those of straight
lines. -/
theorem ladderWeb_border {B : Labels m} {p : Rows m}
    (hp : wordAct Rung.act p.reduceOption (some B) = some B) {i j : ℤ} (hi : 0 ≤ i) (hi' : i ≤ m)
    (h : i = 0 ∨ i = m ∨ j ≤ 0 ∨ p.length ≤ j) : ladderWeb B p (i, j) = labelSum B i.toNat := by
  rcases h with rfl | rfl | h | h
  · rw [ladderWeb_of_nonpos _ _ le_rfl]
    simp [labelSum]
  · rw [ladderWeb_of_le hp le_rfl, Int.toNat_natCast]
  · rw [ladderWeb, levelLabels_of_nonpos hp h]
  · rw [ladderWeb, levelLabels_of_length_le h]

/-- **Rearranging the labels and back** does not change a web where it is straight. -/
theorem exists_rearranged [FoamRelations m] (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    {B : Labels m} (hB : labelSum B m = m) : ∃ (p : Rows m) (k : ℕ), k ≤ p.length ∧
      wordAct Rung.act p.reduceOption (some B) = some B ∧ levelLabels B p k = slopeLabels B ∧
        ∀ (t c : ℤ) (W : ℤ × ℤ → ℤ), (∀ i j : ℤ, 0 ≤ i → i ≤ m → t ≤ j → j ≤ t + p.length →
          W (i, j) = c + labelSum B i.toNat) → StripIso φ W
            (patch 0 m t (t + p.length) (fun z => c + ladderWeb B p (z.1, z.2 - t)) W) := by
  obtain ⟨h₁, h₂⟩ := slopeLabels_spec hB
  obtain ⟨Q, Q', hQ⟩ := exists_inversePair h₁ h₂
  have hact := wordAct_append_of_eq hQ.act hQ.act'
  obtain ⟨N, hN⟩ := hQ.iso.symm.exists_stripIso hφ h0 rfl hact
  have hred : ((Q' ++ Q).map some ++ List.replicate N none).reduceOption = Q' ++ Q := by
    rw [List.reduceOption_append, List.reduceOption_replicate_none, List.append_nil,
      reduceOption_map_some]
  have hp : wordAct Rung.act ((Q' ++ Q).map some ++ List.replicate N none).reduceOption (some B) =
      some B := by rw [hred, hact]
  refine ⟨(Q' ++ Q).map some ++ List.replicate N none, Q'.length, by simp, hp, ?_,
    fun t c W hW => ?_⟩
  · refine Option.some_injective _ ((wordAct_drop_eq hp _).symm.trans ?_)
    rw [List.map_append, List.append_assoc, List.drop_left' (by simp), List.reduceOption_append,
      List.reduceOption_replicate_none, List.append_nil, reduceOption_map_some, hQ.act]
  · set p := (Q' ++ Q).map some ++ List.replicate N none
    have hb : ∀ z : ℤ × ℤ, 0 ≤ z.1 → z.1 ≤ m → t ≤ z.2 → z.2 ≤ t + p.length →
        (z.1 = 0 ∨ z.1 = m ∨ z.2 = t ∨ z.2 = t + p.length) →
          c + ladderWeb B p (z.1, z.2 - t) = W z := fun z h₁ h₂ h₃ h₄ h₅ => by
      rw [ladderWeb_border hp h₁ h₂ (by omega), ← hW z.1 z.2 h₁ h₂ h₃ h₄]
    refine hN (List.replicate p.length none) p (0, t) _ _ (by simp) hred (by simp [p]; omega)
      ⟨by simp, ⟨c, fun i j h₁ h₂ h₃ h₄ => ⟨?_, ?_⟩⟩, fun i j hij => ?_⟩
    · rw [List.length_replicate] at h₄
      rw [show ((0 : ℤ), t) + (i, j) = (i, t + j) by simp, hW i _ h₁ h₂ (by omega) (by omega)]
      simp [ladderWeb, levelLabels]
    · rw [List.length_replicate] at h₄
      rw [show ((0 : ℤ), t) + (i, j) = (i, t + j) by simp, patch_eq hb h₁ h₂ (by simp only; omega)
        (by simp only; omega), add_sub_cancel_left]
    · rw [List.length_replicate] at hij
      rw [patch, if_neg]
      simp only [Prod.fst_add, Prod.snd_add]
      omega

/-- The web `W` rises by `m` in the columns `0, …, m`, changes at one brick from row to row, and has
straight ends with the labels `A` below and `A'` above. -/
structure IsSloped (A A' : Labels m) (s : ℕ) (W : ℤ × ℤ → ℤ) : Prop where
  /-- The height on the left. -/
  left : ∀ j, W (0, j) = W (0, 0)
  /-- The height on the right. -/
  right : ∀ j, W (m, j) = W (0, 0) + m
  /-- The upper end. -/
  above : ∀ i j : ℤ, 0 ≤ i → i ≤ m → j ≤ -s → W (i, j) = W (0, 0) + labelSum A' i.toNat
  /-- The lower end. -/
  below : ∀ i j : ℤ, 0 ≤ i → i ≤ m → s ≤ j → W (i, j) = W (0, 0) + labelSum A i.toNat
  /-- The changes from row to row. -/
  change : ∀ j, ∃ i₀, ∀ i : ℤ, 0 ≤ i → i ≤ m → i ≠ i₀ → W (i, j + 1) = W (i, j)

/-- The sums of the labels at the ends. -/
theorem IsSloped.labelSum_eq {A A' : Labels m} {s : ℕ} (h : IsSloped A A' s W) :
    labelSum A m = m ∧ labelSum A' m = m := by
  have h₁ := h.above m (-s) (by omega) le_rfl le_rfl
  have h₂ := h.below m s (by omega) le_rfl le_rfl
  have h₃ := h.right (-s)
  have h₄ := h.right s
  rw [Int.toNat_natCast] at h₁ h₂
  omega

/-- **Every web that rises by the number of its columns** and changes at one brick from row to row
is isomorphic to a ladder. -/
theorem IsSloped.exists_stripIso [FoamRelations m] (hφ : φ (X 0) ≠ φ (X 1))
    (h0 : φ (X 0) + φ (X 1) = 0) {A A' : Labels m} {s : ℕ} (hW : IsPlaneWeb W)
    (h : IsSloped A A' s W) : ∃ w : List (Rung m), wordAct Rung.act w (some A) = some A' ∧
      StripIso φ W (withLadder A (w.map some) W) := by
  obtain ⟨hA, hA'⟩ := h.labelSum_eq
  obtain ⟨p', k', hk', hp', hl', hs'⟩ := exists_rearranged (φ := φ) hφ h0 hA'
  obtain ⟨p, k, hk, hp, hl, hs⟩ := exists_rearranged (φ := φ) hφ h0 hA
  obtain ⟨c, hc⟩ : ∃ c, c = W (0, 0) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t + p'.length = -s := ⟨-s - p'.length, by ring⟩
  -- the labels are rearranged above and below
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = patch 0 m t (t + p'.length)
    (fun z => c + ladderWeb A' p' (z.1, z.2 - t)) W := ⟨_, rfl⟩
  obtain ⟨W₂, hW₂⟩ : ∃ W₂, W₂ = patch 0 m s (s + p.length)
    (fun z => c + ladderWeb A p (z.1, z.2 - s)) W₁ := ⟨_, rfl⟩
  have e₁ : StripIso φ W W₁ := hW₁ ▸ hs' t c W fun i j h₁ h₂ h₃ h₄ =>
    hc ▸ h.above i j h₁ h₂ (by omega)
  have hW₁' : ∀ i j : ℤ, -s ≤ j → W₁ (i, j) = W (i, j) := fun i j hj => by
    rw [hW₁, patch, if_neg (by simp only; omega)]
  have e₂ : StripIso φ W₁ W₂ := hW₂ ▸ hs s c W₁ fun i j h₁ h₂ h₃ h₄ => by
    rw [hW₁' i j (by omega), hc, h.below i j h₁ h₂ h₃]
  have b₁ : ∀ z : ℤ × ℤ, 0 ≤ z.1 → z.1 ≤ m → t ≤ z.2 → z.2 ≤ t + p'.length →
      (z.1 = 0 ∨ z.1 = m ∨ z.2 = t ∨ z.2 = t + p'.length) →
        c + ladderWeb A' p' (z.1, z.2 - t) = W z := fun z h₁ h₂ h₃ h₄ h₅ => by
    rw [ladderWeb_border hp' h₁ h₂ (by omega), hc, ← h.above z.1 z.2 h₁ h₂ (by omega)]
  have b₂ : ∀ z : ℤ × ℤ, 0 ≤ z.1 → z.1 ≤ m → s ≤ z.2 → z.2 ≤ s + p.length →
      (z.1 = 0 ∨ z.1 = m ∨ z.2 = s ∨ z.2 = s + p.length) →
        c + ladderWeb A p (z.1, z.2 - s) = W₁ z := fun z h₁ h₂ h₃ h₄ h₅ => by
    rw [ladderWeb_border hp h₁ h₂ (by omega), hc, ← h.below z.1 z.2 h₁ h₂ h₃]
    exact (hW₁' z.1 z.2 (by omega)).symm
  have q₁ : IsPlaneWeb W₁ := hW₁ ▸ IsPlaneWeb.patch
    ((isPlaneWeb_ladderWeb hp').add_comp c t) hW b₁
  have q₂ : IsPlaneWeb W₂ := hW₂ ▸ IsPlaneWeb.patch
    ((isPlaneWeb_ladderWeb hp).add_comp c s) q₁ b₂
  -- the heights in all rows
  have f₁ : ∀ i j : ℤ, 0 ≤ i → i ≤ m → j ≤ -s → W₂ (i, j) = c + ladderWeb A' p' (i, j - t) :=
    fun i j h₁ h₂ h₃ => by
      rw [hW₂, patch, if_neg (by simp only; omega), hW₁]
      rcases le_or_gt t j with h₄ | h₄
      · exact patch_eq b₁ h₁ h₂ h₄ (by simp only; omega)
      · rw [patch, if_neg (by simp only; omega), ladderWeb_border hp' h₁ h₂ (by omega), hc,
          h.above i j h₁ h₂ h₃]
  have f₂ : ∀ i j : ℤ, -s ≤ j → j ≤ s → W₂ (i, j) = W (i, j) := fun i j h₁ h₂ => by
    rw [hW₂, patch, if_neg (by simp only; omega), hW₁' i j h₁]
  have f₃ : ∀ i j : ℤ, 0 ≤ i → i ≤ m → s ≤ j → W₂ (i, j) = c + ladderWeb A p (i, j - s) :=
    fun i j h₁ h₂ h₃ => by
      rw [hW₂]
      rcases le_or_gt j (s + p.length) with h₄ | h₄
      · exact patch_eq b₂ h₁ h₂ h₃ h₄
      · rw [patch, if_neg (by simp only; omega), ladderWeb_border hp h₁ h₂ (by omega), hc,
          hW₁' i j (by omega), h.below i j h₁ h₂ h₃]
  have f₄ : ∀ z : ℤ × ℤ, z.1 ≤ 0 ∨ m ≤ z.1 → W₂ z = W z := fun z hz => by
    rw [hW₂, patch, if_neg (by omega), hW₁, patch, if_neg (by omega)]
  have slope : ∀ {B : Labels m} {w : Rows m} {n : ℕ} {i : ℤ}, levelLabels B w n = slopeLabels B →
      0 ≤ i → i ≤ m → ∃ r, ladderWeb B w (i, n) = i + r % 2 := fun {B w n i} e h₁ h₂ => by
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h₁
    rw [ladderWeb, e, Int.toNat_natCast, labelSum_slopeLabels B (by omega)]
    exact ⟨_, rfl⟩
  have b₃ : ∀ z : ℤ × ℤ, 0 ≤ z.1 → z.1 ≤ m → t + k' ≤ z.2 → z.2 ≤ s + k →
      (z.1 = 0 ∨ z.1 = m ∨ z.2 = t + k' ∨ z.2 = s + k) → slopeWeb c W₂ z = W₂ z := by
    rintro ⟨i, j⟩ h₁ h₂ h₃ h₄ (h₅ | h₅ | h₅ | h₅) <;> simp only at h₁ h₂ h₃ h₄ h₅ <;> subst h₅ <;>
      rw [slopeWeb]
    · rw [f₄ _ (.inl le_rfl), h.left]
      simp only
      omega
    · rw [f₄ _ (.inr le_rfl), h.right]
      simp only
      omega
    · obtain ⟨r, hr⟩ := slope hl' h₁ h₂
      rw [f₁ _ _ h₁ h₂ (by omega), show t + k' - t = k' by ring, hr]
      simp only
      omega
    · obtain ⟨r, hr⟩ := slope hl h₁ h₂
      rw [f₃ _ _ h₁ h₂ (by omega), show (s : ℤ) + k - s = k by ring, hr]
      simp only
      omega
  obtain ⟨W₃, hW₃⟩ : ∃ W₃, W₃ = patch 0 m (t + k') (s + k) (slopeWeb c W₂) W₂ := ⟨_, rfl⟩
  have q₃ : IsPlaneWeb W₃ := hW₃ ▸ (isPlaneWeb_slopeWeb c W₂).patch q₂ b₃
  have e₃ : StripIso φ W₂ W₃ := stripIso_of_modEq hφ q₃ (fun z => by
    rw [hW₃, patch]
    split_ifs
    · rw [slopeWeb]
      omega
    · simp) (N := m + t.natAbs + k' + s + k) fun z hz => by
      rw [hW₃, patch, if_neg fun h' => hz ?_]
      simp only [mem_box, Nat.cast_add]
      omega
  -- the heights after the change
  have g₁ : ∀ i j : ℤ, 0 ≤ i → i ≤ m → j ≤ t + k' → W₃ (i, j) = c + ladderWeb A' p' (i, j - t) :=
    fun i j h₁ h₂ h₃ => by
      rw [hW₃, patch, if_neg (by simp only; omega), f₁ i j h₁ h₂ (by omega)]
  have g₂ : ∀ i j : ℤ, 0 ≤ i → i ≤ m → t + k' ≤ j → j ≤ s + k → W₃ (i, j) = slopeWeb c W₂ (i, j) :=
    fun i j h₁ h₂ h₃ h₄ => by rw [hW₃, patch_eq b₃ h₁ h₂ h₃ h₄]
  have g₃ : ∀ i j : ℤ, 0 ≤ i → i ≤ m → s + k ≤ j → W₃ (i, j) = c + ladderWeb A p (i, j - s) :=
    fun i j h₁ h₂ h₃ => by
      rw [hW₃, patch, if_neg (by simp only; omega), f₃ i j h₁ h₂ (by omega)]
  have g₄ : ∀ z : ℤ × ℤ, z.1 ≤ 0 ∨ m ≤ z.1 → W₃ z = W z := fun z hz => by
    rw [hW₃, patch, if_neg (by omega), f₄ z hz]
  have change : ∀ j, ∃ i₀, ∀ i : ℤ, 0 ≤ i → i ≤ m → i ≠ i₀ → W₂ (i, j + 1) = W₂ (i, j) := fun j => by
    rcases lt_or_ge j (-s) with h₁ | h₁
    · obtain ⟨i₀, d, -, hd⟩ := exists_ladderWeb_succ hp' (j - t)
      refine ⟨i₀, fun i h₂ h₃ h₄ => ?_⟩
      rw [f₁ i _ h₂ h₃ (by omega), f₁ i _ h₂ h₃ h₁.le, hd i, if_neg h₄, add_zero]
      congr 3
      ring
    rcases lt_or_ge j s with h₂ | h₂
    · obtain ⟨i₀, hi₀⟩ := h.change j
      exact ⟨i₀, fun i h₃ h₄ h₅ => by
        rw [f₂ i _ (by omega) (by omega), f₂ i _ h₁ h₂.le, hi₀ i h₃ h₄ h₅]⟩
    · obtain ⟨i₀, d, -, hd⟩ := exists_ladderWeb_succ hp (j - s)
      refine ⟨i₀, fun i h₃ h₄ h₅ => ?_⟩
      rw [f₃ i _ h₃ h₄ (by omega), f₃ i _ h₃ h₄ h₂, hd i, if_neg h₅, add_zero]
      congr 3
      ring
  obtain ⟨L, hL⟩ : ∃ L : ℕ, t + L = s + p.length := ⟨(s + p.length - t).toNat, by omega⟩
  have rise : ∀ i j : ℤ, 0 ≤ i → i < m → W₃ (i, j) ≤ W₃ (i + 1, j) ∧
      W₃ (i + 1, j) ≤ W₃ (i, j) + 2 := fun i j h₁ h₂ => by
    rcases le_or_gt j (t + k') with h₃ | h₃
    · have := ladderWeb_rise hp' i (j - t)
      rw [g₁ i j h₁ h₂.le h₃, g₁ (i + 1) j (by omega) (by omega) h₃]
      omega
    rcases le_or_gt j (s + k) with h₄ | h₄
    · rw [g₂ i j h₁ h₂.le h₃.le h₄, g₂ (i + 1) j (by omega) (by omega) h₃.le h₄, slopeWeb, slopeWeb]
      simp only
      omega
    · have := ladderWeb_rise hp i (j - s)
      rw [g₃ i j h₁ h₂.le h₄.le, g₃ (i + 1) j (by omega) (by omega) h₄.le]
      omega
  have change' : ∀ j, ∃ i₀, ∀ i : ℤ, 0 ≤ i → i ≤ m → i ≠ i₀ → W₃ (i, j + 1) = W₃ (i, j) :=
    fun j => by
      obtain ⟨i₀, hi₀⟩ := change j
      refine ⟨i₀, fun i h₁ h₂ h₃ => ?_⟩
      have e := hi₀ i h₁ h₂ h₃
      rcases lt_or_ge j (t + k') with h₄ | h₄
      · rw [g₁ i _ h₁ h₂ (by omega), g₁ i _ h₁ h₂ h₄.le, ← f₁ i _ h₁ h₂ (by omega),
          ← f₁ i _ h₁ h₂ (by omega), e]
      rcases lt_or_ge j (s + k) with h₅ | h₅
      · rw [g₂ i _ h₁ h₂ (by omega) (by omega), g₂ i _ h₁ h₂ h₄ h₅.le, slopeWeb, slopeWeb, e]
      · rw [g₃ i _ h₁ h₂ (by omega), g₃ i _ h₁ h₂ h₅, ← f₃ i _ h₁ h₂ (by omega),
          ← f₃ i _ h₁ h₂ (by omega), e]
  obtain ⟨ℓ, ℓ', w, hw, hact, hw'⟩ := exists_ladderWeb (m := m) (L := L)
    (W := fun z => W₃ (z.1, z.2 + t)) (fun i j h₁ h₂ => rise i _ h₁ h₂)
    (fun j => by rw [g₄ _ (.inl le_rfl), g₄ _ (.inl le_rfl), h.left, h.left (0 + t)])
    (fun j => by rw [g₄ _ (.inr le_rfl), g₄ _ (.inr le_rfl), h.right, h.right (0 + t)])
    (fun j => by
      obtain ⟨i₀, hi₀⟩ := change' (j + t)
      exact ⟨i₀, fun i h₁ h₂ h₃ => by rw [← hi₀ i h₁ h₂ h₃, add_right_comm]⟩)
    (fun i j h₁ h₂ h₃ => by
      rw [g₁ i _ h₁ h₂ (by omega), g₁ i _ h₁ h₂ (by omega), ladderWeb_border hp' h₁ h₂ (by omega),
        ladderWeb_border hp' h₁ h₂ (by omega)])
    (fun i j h₁ h₂ h₃ => by
      rw [g₃ i _ h₁ h₂ (by omega), g₃ i _ h₁ h₂ (by omega), ladderWeb_border hp h₁ h₂ (by omega),
        ladderWeb_border hp h₁ h₂ (by omega)])
  have h₀ : W₃ (0, 0 + t) = c := by rw [g₄ _ (.inl le_rfl), h.left, hc]
  simp only [h₀] at hw'
  obtain rfl : ℓ = A := labels_ext fun i hi => by
    have e := hw' i L (by omega) (by omega)
    rw [g₃ i _ (by omega) (by omega) (by omega), ladderWeb_border hp (by omega) (by omega) (by omega),
      ladderWeb, levelLabels_of_length_le (by simp only; omega), Int.toNat_natCast] at e
    exact (add_left_cancel e).symm
  obtain rfl : ℓ' = A' := labels_ext fun i hi => by
    have e := hw' i 0 (by omega) (by omega)
    rw [g₁ i _ (by omega) (by omega) (by omega), ladderWeb_border hp' (by omega) (by omega)
      (by omega), ladderWeb, levelLabels_of_nonpos hact le_rfl, Int.toNat_natCast] at e
    exact (add_left_cancel e).symm
  have hr : HasRoom ℓ W := ⟨h.left, fun j => by rw [h.right, hA]⟩
  have hact' : wordAct Rung.act (w.reduceOption.map some).reduceOption (some ℓ) = some ℓ' := by
    rwa [reduceOption_map_some]
  obtain ⟨N, hN⟩ := (LadderIso.refl (some ℓ) w.reduceOption).exists_stripIso (φ := φ) hφ h0 hact hact
  obtain ⟨q, q', x, hq, hq', hl, hs⟩ := exists_shownAt (W := W₃)
    (W' := withLadder ℓ (w.reduceOption.map some) W) (a := t) (b := 0) (c := c) hact hact'
    (fun i j h₁ h₂ => ⟨by rw [← hw' i _ h₁ h₂, sub_add_cancel], by
      rw [withLadder, if_pos ⟨h₁, h₂⟩, hc, sub_zero]⟩)
    (fun z hz => (hr.withLadder_eq hact' hz).trans (g₄ z hz).symm) N
  exact ⟨w.reduceOption, hact, ((e₁.trans q₁ e₂).trans q₂ e₃).trans q₃
    (hN q q' x _ _ hq (hq'.trans (reduceOption_map_some _)) hl hs)⟩

end FoamCat.Sl2
