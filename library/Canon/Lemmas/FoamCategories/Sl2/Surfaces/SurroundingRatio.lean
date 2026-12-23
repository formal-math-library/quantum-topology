/-
The entries of a piece of foam round a drawn ladder in two surroundings.
-/
import Canon.Lemmas.FloerLinks.Locality.AllVertices
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LadderDiscs
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Vanishing
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickSplitting

/-!
# Pieces of foams round a ladder in two surroundings

A piece of foam in a disc round two ladders can be put into several surroundings of them.  Its
entries join colourings that are equal outside.  From one surrounding to another they change by a
factor that depends on the coloured ladders, but not on the piece.

* `FoamCat.Sl2.IsStraight.isOutside`: the entries join colourings that are equal outside.
* `FoamCat.Sl2.SameRows.exists_ratio`: **one factor between two surroundings.**
* `FoamCat.Sl2.IsSurrounding.exists_ratio`: the same for coloured ladders.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween FloerLinks.OneLine
open FloerLinks.RootValue FloerLinks.Locality
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m L a : ℕ} {ℓ : Labels m} {p q : Rows m} {U : Set (ℝ × ℝ)} {H₀ H G₀ G : ℤ × ℤ →₀ ℤ}

section Families

variable {N : ℕ} {b : Fin N → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily H b) (x : Fin N)
include hb

/-- Where a height does not change in a column, neither do the heights of a family. -/
theorem _root_.GlFoam.Brick.IsHeightFamily.apply_eq {i j k c r s : ℤ}
    (h : ∀ r, j ≤ r → r ≤ k → H (i, r) = c) (hr : j ≤ r) (hr' : r ≤ k) (hs : j ≤ s) (hs' : s ≤ k) :
    b x (i, r) = b x (i, s) := by
  have key : ∀ r, j ≤ r → r ≤ k → b x (i, r) = b x (i, j) := fun r hr => by
    induction r, hr using Int.leInduction with
    | base => exact fun _ => rfl
    | succ r hr ih =>
      intro hk
      have hs := hb.2 x ((i, r + 1), 0)
      simp only [jump, leftBrick, rightBrick, add_sub_cancel_right] at hs
      rw [h (r + 1) (by omega) hk, h r hr (by omega), sub_self, Int.sign_zero, or_self] at hs
      rw [← ih (by omega)]
      omega
  rw [key r hr hr', key s hs hs']

/-- The heights of a family go straight on where the height does. -/
theorem IsStraight.family (h : IsStraight m L a H) : IsStraight m L a (b x) where
  left _ hj hj' := hb.apply_eq x h.left hj hj' (by omega) (by omega)
  right _ hj hj' := hb.apply_eq x h.right hj hj' (by omega) (by omega)
  above i _ hi hi' hj hj' := hb.apply_eq x (h.above i · hi hi') hj hj' (by omega) le_rfl
  below i _ hi hi' hj hj' := hb.apply_eq x (h.below i · hi hi') hj hj' le_rfl (by omega)

end Families

/-- Families with the same path have the same heights in the ladder up to a constant. -/
theorem sub_eq_of_rowPath_eq (hH : Shows ℓ p H) (hG : Shows ℓ p G) {b : HeightFamily H 2}
    {c : HeightFamily G 2} (h : rowPath b.1 p 0 = rowPath c.1 p 0) (x : Fin 2) {i j : ℤ}
    (hi : 0 ≤ i) (hi' : i ≤ m) (hj : 0 ≤ j) (hj' : j ≤ p.length) :
    b.1 x (i, j) - b.1 x (0, 0) = c.1 x (i, j) - c.1 x (0, 0) := by
  have side : ∀ {H : ℤ × ℤ →₀ ℤ} (_ : Shows ℓ p H) (b : HeightFamily H 2),
      b.1 x (0, j) = b.1 x (0, 0) := fun hH b =>
    b.2.apply_eq x (fun r hr hr' => (hH.side_eq hr hr').1) hj hj' le_rfl (by omega)
  rw [← side hH b, ← side hG c]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  clear hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h₁ := apply_succ b.2 hH (j := j) (by omega) x ⟨i, by omega⟩
    have h₂ := apply_succ c.2 hG (j := j) (by omega) x ⟨i, by omega⟩
    rw [levelColouring_eq_of_rowPath_eq hH hG h (by omega)] at h₁
    have := ih (by omega)
    push_cast at h₁ h₂ ⊢
    omega

/-- A segment that two webs share is one segment of the grid. -/
theorem segmentOf_eq {e : Fin (web H).numEdges} {e' : Fin (web G).numEdges}
    (ht : (web G).tail e' = (web H).tail e) (hh : (web G).head e' = (web H).head e) :
    segmentOf G e' = segmentOf H e := by
  have key : ∀ s t : Segment, start s = finish t → finish s ≠ start t := by
    rintro ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
    fin_cases k <;> fin_cases k' <;> simp [start, finish, Prod.ext_iff] <;> omega
  rcases tail_head_eq H e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases tail_head_eq G e' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩ <;>
    rw [h₁, h₁'] at ht <;> rw [h₂, h₂'] at hh <;>
    replace ht := point_injective ht <;> replace hh := point_injective hh
  exacts [segment_ext ht hh, (key _ _ hh ht).elim, (key _ _ ht hh).elim, segment_ext hh ht]

/-- Families that are the same in the rows up to a constant have the same pigments in the disc. -/
theorem SameRows.sameInnerColours (hU : IsLadderDisc m L a U) (h : SameRows m L a H G)
    {b : HeightFamily H 2} {c : HeightFamily G 2} (hbc : ∀ x, ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j →
      j ≤ L → b.1 x (i, j) - b.1 x (0, 0) = c.1 x (i, j) - c.1 x (0, 0)) :
    SameInnerColours U (Γ := web H) (Δ := web G) (familyColouring H b.1)
      (familyColouring G c.1) := by
  intro e e' h₁ h₂ ht hh
  ext x
  obtain ⟨hs, hs'⟩ := tail_head_mem.1 ⟨h₁, h₂⟩
  rw [mem_familyColouring, mem_familyColouring, segmentOf_eq ht hh,
    (h.straight.family b.2 x).jump_eq hU (h.straight'.family c.2 x) (hbc x) hs hs']

/-- Families that are equal outside the ladder have the same pigments outside the disc. -/
theorem sameOuterColours (hU : IsLadderDisc m L a U) {b₀ : HeightFamily H₀ 2} {b : HeightFamily H 2}
    (h : IsOutside m L b₀.1 b.1) : SameOuterColours U (Γ := web H₀) (Γ' := web H)
      (familyColouring H₀ b₀.1) (familyColouring H b.1) := by
  intro e e' he ht hh
  ext x
  have h' : AgreeOutside m L (b₀.1 x) (b.1 x) := h x
  rw [mem_familyColouring, mem_familyColouring, segmentOf_eq ht hh,
    h'.jump_eq hU (not_and_or.1 fun hs => not_and_or.2 he (tail_head_mem.2 hs))]

/-- A height vanishes somewhere along each sequence of bricks. -/
theorem exists_apply_eq_zero (d : ℤ × ℤ →₀ ℤ) {f : ℕ → ℤ × ℤ} (hf : Function.Injective f) :
    ∃ n, d (f n) = 0 := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (d.support.preimage f hf.injOn)
  exact ⟨n, by simpa using hn⟩

/-- **The entries of a piece** join only families that are equal outside the rows. -/
theorem IsStraight.isOutside (hU : IsLadderDisc m L a U) (hH : IsStraight m L a H₀)
    (hagree : AgreeOutside m L H₀ H) {P : LocalTerm 2} {W : FoamBetween (web H₀) (web H)}
    (hW : P.IsRealizedBy U W) {b₀ : HeightFamily H₀ 2} {b : HeightFamily H 2}
    (h : colourMatrix 2 W (familyColouring H₀ b₀.1) (familyColouring H b.1) ≠ 0) :
    IsOutside m L b₀.1 b.1 := by
  obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨hb₀, hb⟩ := hy
  intro x
  -- the heights of both families jump alike across a horizontal segment outside the ladder
  have hjump : ∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j ≤ L) →
      (b.1 x - b₀.1 x) (i, j) = (b.1 x - b₀.1 x) (i, j - 1) := fun i j hij => by
    have e : jump (b.1 x) ((i, j), 0) = jump (b₀.1 x) ((i, j), 0) := by
      have hHH : jump H ((i, j), 0) = jump H₀ ((i, j), 0) := by
        simp only [jump, leftBrick, rightBrick]
        rw [hagree i j (by omega), hagree i (j - 1) (by omega)]
      have hb' := b.2.2 x ((i, j), 0)
      have hb₀' := b₀.2.2 x ((i, j), 0)
      rw [hHH] at hb'
      by_cases h0 : jump H₀ ((i, j), 0) = 0
      · rw [h0, Int.sign_zero, or_self] at hb' hb₀'
        rw [hb', hb₀']
      obtain ⟨e, he⟩ : ∃ e : Fin (web H₀).numEdges, segmentOf H₀ e = ((i, j), 0) :=
        exists_segmentOf_eq h0
      obtain ⟨e', he', ht, hh, -⟩ := exists_segment_eq (G := H) (e := e) (by rw [he, hHH])
      have hl : LeavesDisc U (web H₀) e := by
        refine not_and_or.1 fun hin => ?_
        obtain ⟨h₁, h₂⟩ := tail_head_mem.1 hin
        rw [he] at h₁ h₂
        have b₁ := hU.bounds h₁
        have b₂ := hU.bounds h₂
        have := hH.cases h0
        omega
      have key := bottomPigments_eq_topPigments hU.strictConvex hU.isClosed hW y ht hh hl
      rw [hb₀, hb] at key
      have key' : x ∈ familyColouring H₀ b₀.1 e ↔ x ∈ familyColouring H b.1 e' := by rw [key]
      rw [mem_familyColouring, mem_familyColouring, he', he] at key'
      by_cases hx : jump (b₀.1 x) ((i, j), 0) = 0
      · rw [hx, not_not.1 fun hc => key'.2 hc hx]
      · rw [hb₀'.resolve_left hx, hb'.resolve_left (key'.1 hx)]
    simp only [jump, leftBrick, rightBrick] at e
    simp only [Finsupp.sub_apply]
    omega
  refine fun i j hij => sub_eq_zero.1 (?_ : (b.1 x - b₀.1 x) (i, j) = 0)
  rcases lt_or_ge j L with hj | hj
  · have hdown : ∀ n : ℕ, (b.1 x - b₀.1 x) (i, j) = (b.1 x - b₀.1 x) (i, j - n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, hjump i (j - n) (by omega)]
        push_cast
        rw [sub_sub]
    obtain ⟨n, hn⟩ := exists_apply_eq_zero (b.1 x - b₀.1 x) (f := fun n => (i, j - n))
      fun r s h => by simpa using h
    rw [hdown n, hn]
  · have hup : ∀ n : ℕ, (b.1 x - b₀.1 x) (i, j + n) = (b.1 x - b₀.1 x) (i, j) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, hjump i _ (by push_cast; omega)]
        push_cast
        rw [← add_assoc, add_sub_cancel_right]
    obtain ⟨n, hn⟩ := exists_apply_eq_zero (b.1 x - b₀.1 x) (f := fun n => (i, j + n))
      fun r s h => by simpa using h
    rw [← hup n, hn]

/-- **One factor between two surroundings.**  The entries of all pieces between the same families in
the rows differ by one factor, which has a value where the two variables are different. -/
theorem SameRows.exists_ratio (hU : IsLadderDisc m L a U) (hH : AgreeOutside m L H₀ H)
    (hG : AgreeOutside m L G₀ G) (hHG₀ : SameRows m L a H₀ G₀) (hHG : SameRows m L a H G)
    {b₀ : HeightFamily H₀ 2} {b : HeightFamily H 2} {c₀ : HeightFamily G₀ 2} {c : HeightFamily G 2}
    (hb : IsOutside m L b₀.1 b.1) (hc : IsOutside m L c₀.1 c.1)
    (h₀ : ∀ x, ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ L →
      b₀.1 x (i, j) - b₀.1 x (0, 0) = c₀.1 x (i, j) - c₀.1 x (0, 0))
    (h : ∀ x, ∀ i j : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ L →
      b.1 x (i, j) - b.1 x (0, 0) = c.1 x (i, j) - c.1 x (0, 0)) :
    ∃ κ : RatFunInt 2, (∀ {K : Type} [Field K] (φ : MvPolynomial (Fin 2) ℤ →+* K),
        φ (X 0) ≠ φ (X 1) → IsSpecialUnit φ κ) ∧
      ∀ (P : LocalTerm 2) (W : FoamBetween (web H₀) (web H)) (V : FoamBetween (web G₀) (web G)),
        P.IsRealizedBy U W → P.IsRealizedBy U V →
          colourMatrix 2 V (familyColouring G₀ c₀.1) (familyColouring G c.1) =
            κ * colourMatrix 2 W (familyColouring H₀ b₀.1) (familyColouring H b.1) := by
  have fill : ∀ {H : ℤ × ℤ →₀ ℤ} (b : HeightFamily H 2),
      IsFillable (Γ := web H) (familyColouring H b.1) := fun b =>
    (hasIntegralSplitting_web 2 _).isFillable b.2.isColouring
  obtain ⟨κ, hκ, hent⟩ := IsContext.exists_ratio
    { strict := hU.strictConvex
      closed := hU.isClosed
      arcs := hHG₀.straight.isArcEnd hU
      arcsTop := hHG.straight.isArcEnd hU
      arcs' := hHG₀.straight'.isArcEnd hU
      arcsTop' := hHG.straight'.isArcEnd hU
      inner := hHG₀.innerSegments_eq hU
      innerTop := hHG.innerSegments_eq hU
      outer := outerSegments_eq hU hH
      outer' := outerSegments_eq hU hG
      fillable := fill b₀
      fillableTop := fill b
      fillable' := fill c₀
      fillableTop' := fill c
      colours := hHG₀.sameInnerColours hU h₀
      coloursTop := hHG.sameInnerColours hU h
      coloursOuter := sameOuterColours hU hb
      coloursOuter' := sameOuterColours hU hc }
  exact ⟨κ, fun φ hφ => hκ (injective_of_ne hφ), hent⟩

/-- **Coloured ladders in two surroundings**: the entries of all pieces between them differ by one
factor. -/
theorem IsSurrounding.exists_ratio (hU : IsLadderDisc m p.length a U) (hpq : p.length = q.length)
    (hH : IsSurrounding ℓ p q a H₀ H) (hG : IsSurrounding ℓ p q a G₀ G) {b₀ : HeightFamily H₀ 2}
    {b : HeightFamily H 2} {c₀ : HeightFamily G₀ 2} {c : HeightFamily G 2}
    (hb : IsOutside m p.length b₀.1 b.1) (hc : IsOutside m p.length c₀.1 c.1)
    (h₀ : rowPath c₀.1 p 0 = rowPath b₀.1 p 0) (h : rowPath c.1 q 0 = rowPath b.1 q 0) :
    ∃ κ : RatFunInt 2, (∀ {K : Type} [Field K] (φ : MvPolynomial (Fin 2) ℤ →+* K),
        φ (X 0) ≠ φ (X 1) → IsSpecialUnit φ κ) ∧
      ∀ (P : LocalTerm 2) (W : FoamBetween (web H₀) (web H)) (V : FoamBetween (web G₀) (web G)),
        P.IsRealizedBy U W → P.IsRealizedBy U V →
          colourMatrix 2 V (familyColouring G₀ c₀.1) (familyColouring G c.1) =
            κ * colourMatrix 2 W (familyColouring H₀ b₀.1) (familyColouring H b.1) :=
  SameRows.exists_ratio hU hH.agree hG.agree (hH.sameRows hpq hG).1 (hH.sameRows hpq hG).2 hb hc
    (fun x _ _ => sub_eq_of_rowPath_eq hH.shows hG.shows h₀.symm x)
    fun x _ _ hi hi' hj hj' => sub_eq_of_rowPath_eq hH.showsTop hG.showsTop h.symm x hi hi' hj
      (hpq ▸ hj')

end FoamCat.Sl2
