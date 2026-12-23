/-
Webs on the whole plane that are isomorphic wherever they are seen.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Existence
import Canon.Lemmas.FoamCategories.Sl2.Webs.Movies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebResidue

/-!
# Webs in a strip

A web in a strip is given by heights on all bricks of the plane, where its ends go on for ever.  It
is seen in a closed web if the heights are the same in a large square of bricks.

* `FoamCat.Sl2.IsWeb`: the webs from one sequence of labels to another.
* `FoamCat.Sl2.ladderWeb`: the web of a ladder.
* `FoamCat.Sl2.StripIso`, `FoamCat.Sl2.StripSplits`: isomorphic webs, and a web that is the sum of
  two shifts of another one, in all closed webs in which they are seen.
* `FoamCat.Sl2.StripMultiple`: sums of shifts of another web.
-/

open PresentedBicategory GlFoam GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}

/-- The bricks with coordinates of absolute value at most `n`. -/
def box (n : ℕ) : Set (ℤ × ℤ) := {p | |p.1| ≤ n ∧ |p.2| ≤ n}

/-- The heights `W` on all bricks are those of a web with labels `1` and `2`. -/
def IsPlaneWeb (W : ℤ × ℤ → ℤ) : Prop := ∀ s, (W (rightBrick s) - W (leftBrick s)).natAbs ≤ 2

/-- The labels of the uprights of a ladder over the row `j`. -/
def levelLabels (ℓ : Labels m) (w : Rows m) (j : ℤ) : Labels m :=
  (wordAct Rung.act (w.drop j.toNat).reduceOption (some ℓ)).getD ℓ

/-- The web of the ladder with the rows `w` over the labels `ℓ`, with uprights that go on for ever
above and below. -/
def ladderWeb (ℓ : Labels m) (w : Rows m) (p : ℤ × ℤ) : ℤ :=
    labelSum (levelLabels ℓ w p.2) p.1.toNat

/-- The heights `W` are those of a web from the labels `ℓ` to the labels `ℓ'`, with edges labelled
`1` and `2`: outside a square it consists of straight lines with these labels. -/
structure IsWeb (ℓ ℓ' : Labels m) (W : ℤ × ℤ → ℤ) : Prop where
  /-- The labels are at most `2`. -/
  isPlaneWeb : IsPlaneWeb W
  /-- The labels have the same sum. -/
  sum_eq : ∑ s, (ℓ s : ℕ) = ∑ s, (ℓ' s : ℕ)
  /-- The ends are straight. -/
  straight : ∃ r : ℕ, ∀ p ∉ box r, W p = labelSum (if p.2 < 0 then ℓ' else ℓ) p.1.toNat

/-- Two webs on the whole plane are isomorphic by foams in a square, in every closed web in which
the first one is seen there. -/
def StripIso (φ : MvPolynomial (Fin 2) ℤ →+* K) (W W' : ℤ × ℤ → ℤ) : Prop :=
  ∃ N : ℕ, (∀ p ∉ box N, W' p = W p) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
    (∀ p ∈ box (N + 1), H p = c + W p) → (∀ p, H' p = H p + (W' p - W p)) → WebIso φ (box N) H H'

/-- The web `W` is the sum of the shifts by `1` and `-1` of the web `W'` by foams in a square, in
every closed web in which it is seen there. -/
def StripSplits (φ : MvPolynomial (Fin 2) ℤ →+* K) (W W' : ℤ × ℤ → ℤ) : Prop :=
  ∃ N : ℕ, (∀ p ∉ box N, W' p = W p) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
    (∀ p ∈ box (N + 1), H p = c + W p) → (∀ p, H' p = H p + (W' p - W p)) →
      WebSplits φ (box N) H H'

/-- The web `W` is a sum of `2 ^ n` shifts of the web `V`. -/
inductive StripMultiple (φ : MvPolynomial (Fin 2) ℤ →+* K) (V : ℤ × ℤ → ℤ) :
    (ℤ × ℤ → ℤ) → ℕ → Prop
  /-- An isomorphic web. -/
  | iso {W : ℤ × ℤ → ℤ} (hW : IsPlaneWeb W) (h : StripIso φ W V) : StripMultiple φ V W 0
  /-- A web that splits. -/
  | split {W W' : ℤ × ℤ → ℤ} {n : ℕ} (hW : IsPlaneWeb W) (h : StripSplits φ W W')
      (h' : StripMultiple φ V W' n) : StripMultiple φ V W (n + 1)

/-! ### Seeing a web -/

variable {W W' W'' V : ℤ × ℤ → ℤ} {N n : ℕ} {H H' : ℤ × ℤ →₀ ℤ} {c : ℤ}

/-- Larger squares. -/
theorem box_mono (h : N ≤ n) : box N ⊆ box n := fun p hp => by
  have h₁ := hp.1
  have h₂ := hp.2
  constructor <;> omega

/-- The bricks with coordinates between two bounds. -/
theorem mem_box {p : ℤ × ℤ} : p ∈ box n ↔ (-(n : ℤ) ≤ p.1 ∧ p.1 ≤ n) ∧ -(n : ℤ) ≤ p.2 ∧ p.2 ≤ n :=
  and_congr abs_le abs_le

/-- The bricks beside a segment. -/
theorem leftBrick_cases (s : Segment) : leftBrick s = ((rightBrick s).1, (rightBrick s).2 + 1) ∨
    leftBrick s = ((rightBrick s).1 - 1, (rightBrick s).2) ∨
      leftBrick s = ((rightBrick s).1 - 1, (rightBrick s).2 + 1) := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  fin_cases k <;> simp [leftBrick, rightBrick]

/-- The bricks beside a segment are neighbours. -/
theorem mem_box_of_segment (s : Segment) (h : leftBrick s ∈ box N ∨ rightBrick s ∈ box N) :
    leftBrick s ∈ box (N + 1) ∧ rightBrick s ∈ box (N + 1) := by
  rcases leftBrick_cases s with e | e | e <;> rw [e] at h ⊢ <;> simp only [mem_box] at h ⊢ <;>
    push_cast <;> omega

/-- A closed web in which a web is seen has labels at most `2` if it is replaced by another one. -/
theorem IsPlaneWeb.isBounded (hW' : IsPlaneWeb W') (hN : ∀ p ∉ box N, W' p = W p)
    (hb : IsBounded 2 H) (hH : ∀ p ∈ box (N + 1), H p = c + W p)
    (hH' : ∀ p, H' p = H p + (W' p - W p)) : IsBounded 2 H' := fun s => by
  by_cases h : leftBrick s ∈ box N ∨ rightBrick s ∈ box N
  · obtain ⟨h₁, h₂⟩ := mem_box_of_segment s h
    have := hW' s
    rw [jump, hH', hH', hH _ h₁, hH _ h₂]
    omega
  · have := hb s
    rw [jump] at this ⊢
    rw [hH', hH', hN _ fun h' => h (.inl h'), hN _ fun h' => h (.inr h')]
    simpa using this

/-- A web is isomorphic to itself. -/
theorem StripIso.refl (W : ℤ × ℤ → ℤ) : StripIso φ W W :=
  ⟨0, fun _ _ => rfl, fun H H' _ _ _ h => by
    rw [show H' = H from Finsupp.ext fun p => by simp [h]]
    exact WebIso.refl H⟩

/-- Isomorphisms are symmetric. -/
theorem StripIso.symm (hW : IsPlaneWeb W) (h : StripIso φ W W') : StripIso φ W' W := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, fun p hp => (hN p hp).symm, fun H H' c hb hH hH' => (h H' H c ?_ ?_ ?_).symm⟩
  · exact hW.isBounded (fun p hp => (hN p hp).symm) hb hH hH'
  · intro p hp
    rw [hH', hH p hp]
    ring
  · intro p
    rw [hH']
    ring

/-- The closed web in which a web is replaced by another one. -/
theorem exists_replaced (H : ℤ × ℤ →₀ ℤ) (hN : ∀ p ∉ box N, W' p = W p) :
    ∃ G : ℤ × ℤ →₀ ℤ, ∀ p, G p = H p + (W' p - W p) := by
  have hfin : (Function.support fun p => W' p - W p).Finite := by
    refine Set.Finite.subset (((Set.finite_Icc (-(N : ℤ)) N).prod
      (Set.finite_Icc (-(N : ℤ)) N))) fun p hp => ?_
    by_contra hp'
    exact hp (sub_eq_zero.2 (hN p fun h => hp' ⟨abs_le.1 h.1, abs_le.1 h.2⟩))
  exact ⟨H + Finsupp.ofSupportFinite _ hfin, fun p => rfl⟩

/-- Two relations between webs, one after the other, in a common square. -/
theorem exists_common_box {P P' : Set (ℤ × ℤ) → (ℤ × ℤ →₀ ℤ) → (ℤ × ℤ →₀ ℤ) → Prop}
    (hP : ∀ {R R' H H'}, R ⊆ R' → P R H H' → P R' H H')
    (hP' : ∀ {R R' H H'}, R ⊆ R' → P' R H H' → P' R' H H') (hW' : IsPlaneWeb W')
    (h : ∃ N : ℕ, (∀ p ∉ box N, W' p = W p) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
      (∀ p ∈ box (N + 1), H p = c + W p) → (∀ p, H' p = H p + (W' p - W p)) → P (box N) H H')
    (h' : ∃ N : ℕ, (∀ p ∉ box N, W'' p = W' p) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
      (∀ p ∈ box (N + 1), H p = c + W' p) → (∀ p, H' p = H p + (W'' p - W' p)) →
        P' (box N) H H') :
    ∃ N : ℕ, (∀ p ∉ box N, W'' p = W p) ∧ ∀ (H H'' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
      (∀ p ∈ box (N + 1), H p = c + W p) → (∀ p, H'' p = H p + (W'' p - W p)) →
        ∃ H', P (box N) H H' ∧ P' (box N) H' H'' := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨N', hN', h'⟩ := h'
  have h₁ := box_mono (le_max_left N N')
  have h₂ := box_mono (le_max_right N N')
  have h₃ := box_mono (Nat.add_le_add_right (le_max_left N N') 1)
  have h₄ := box_mono (Nat.add_le_add_right (le_max_right N N') 1)
  refine ⟨max N N', fun p hp => (hN' p fun h => hp (h₂ h)).trans (hN p fun h => hp (h₁ h)),
    fun H H'' c hb hH hH'' => ?_⟩
  obtain ⟨G, hG⟩ := exists_replaced H hN
  refine ⟨G, hP h₁ (h H G c hb (fun p hp => hH p (h₃ hp)) hG), hP' h₂ (h' G H'' c
    (hW'.isBounded hN hb (fun p hp => hH p (h₃ hp)) hG) (fun p hp => ?_) fun p => ?_)⟩
  · rw [hG, hH p (h₄ hp)]
    ring
  · rw [hG, hH'']
    ring

/-- Isomorphisms compose. -/
theorem StripIso.trans (hW' : IsPlaneWeb W') (h : StripIso φ W W') (h' : StripIso φ W' W'') :
    StripIso φ W W'' := by
  obtain ⟨N, hN, e⟩ := exists_common_box (P := WebIso φ) (P' := WebIso φ) (fun hR h => h.mono hR)
    (fun hR h => h.mono hR) hW' h h'
  exact ⟨N, hN, fun H H'' c hb hH hH'' => by
    obtain ⟨G, h₁, h₂⟩ := e H H'' c hb hH hH''
    exact h₁.trans h₂⟩

/-- A web that is isomorphic to a sum of two shifts is one. -/
theorem StripIso.splits (hW' : IsPlaneWeb W') (h : StripIso φ W W') (h' : StripSplits φ W' W'') :
    StripSplits φ W W'' := by
  obtain ⟨N, hN, e⟩ := exists_common_box (P := WebIso φ) (P' := WebSplits φ) (fun hR h => h.mono hR)
    (fun hR h => h.mono hR) hW' h h'
  exact ⟨N, hN, fun H H'' c hb hH hH'' => by
    obtain ⟨G, h₁, h₂⟩ := e H H'' c hb hH hH''
    exact h₁.splits h₂⟩

/-- A web that is isomorphic to a sum of shifts is one. -/
theorem StripMultiple.of_iso (hW : IsPlaneWeb W) (h : StripIso φ W W')
    (h' : StripMultiple φ V W' n) :
    StripMultiple φ V W n := by
  cases h' with
  | iso hW' h' => exact .iso hW (h.trans hW' h')
  | split hW' h' h'' => exact .split hW (h.splits hW' h') h''

/-- A sum of shifts of a web is one of every isomorphic web. -/
theorem StripMultiple.iso_trans (hV : IsPlaneWeb V) (h : StripMultiple φ V W n)
    (h' : StripIso φ V W') : StripMultiple φ W' W n := by
  induction h with
  | iso hW h => exact .iso hW (h.trans hV h')
  | split hW h _ ih => exact .split hW h ih

end FoamCat.Sl2
