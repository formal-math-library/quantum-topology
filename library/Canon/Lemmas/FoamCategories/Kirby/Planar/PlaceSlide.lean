/-
Slides of dots between numbered places below and above stacks and pieces.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.DotStack

/-!
# Slides between places

An end of a strand is a place below or a place above, counted from the left.  A slide between two
places is one up to the parity of a number of crossings; these numbers add up along a stack, and
for a piece they are one on the crossing strands and nothing on all others.

## Main definitions

* `FoamCat.SlidesPlaces`: a slide between two places.

## Main results

* `FoamCat.SlidesPlaces.stack_up`, `FoamCat.SlidesPlaces.stack_below`,
  `FoamCat.SlidesPlaces.stack_above`: strands through a stack and turning in it.
* `FoamCat.slidesPlaces_cross`, `FoamCat.slidesPlaces_cup`, `FoamCat.slidesPlaces_cap`: pieces.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {a b c n : ℕ}

/-- Dots slide from the place `u` to the place `v`, places below on the left and above on the
right, with the sign of `e` crossings. -/
def SlidesPlaces (X : TangleKom k (a + b)) (u v : ℕ ⊕ ℕ) (e : ℕ) : Prop :=
  ∃ u' v' : Fin a ⊕ Fin b, Sum.map Fin.val Fin.val u' = u ∧ Sum.map Fin.val Fin.val v' = v ∧
    DotSlides X (boundaryEquiv a b u') (boundaryEquiv a b v') ((-1) ^ e)

/-- A place is one point. -/
theorem place_injective {u u' : Fin a ⊕ Fin b}
    (h : Sum.map Fin.val Fin.val u = Sum.map Fin.val Fin.val u') : u = u' :=
  Sum.map_injective.2 ⟨Fin.val_injective, Fin.val_injective⟩ h

/-- The place below of a stack is the one of its lower factor. -/
theorem stackPair_bottom (i : Fin a) :
    (stackArcs a b c).pair (Sum.inl (boundaryEquiv a c (Sum.inl i))) =
      Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩ :=
  (dif_pos i.isLt).trans (congrArg (fun z : Fin (stackSizes a b c 1) =>
    (Sum.inr ⟨1, z⟩ : ArcEnd (Fin 2) (stackSizes a b c) (a + c))) (Fin.ext rfl))

/-- The place above of a stack is the one of its upper factor. -/
theorem stackPair_top (l : Fin c) :
    (stackArcs a b c).pair (Sum.inl (boundaryEquiv a c (Sum.inr l))) =
      Sum.inr ⟨0, boundaryEquiv b c (Sum.inr l)⟩ := by
  have hv : ∀ m, (boundaryEquiv m c (Sum.inr l) : ℕ) = m + (c - (l + 1)) := fun m => by
    rw [val_boundaryEquiv]
    simp [TemperleyLiebB.boundaryPos]
    omega
  refine (dif_neg (by rw [hv]; omega)).trans (congrArg (fun z : Fin (stackSizes a b c 0) =>
    (Sum.inr ⟨0, z⟩ : ArcEnd (Fin 2) (stackSizes a b c) (a + c))) (Fin.ext ?_))
  change b + ((boundaryEquiv a c (Sum.inr l) : ℕ) - a) = _
  rw [hv, hv]
  omega

/-- At the seam a place below the upper factor is the one above the lower. -/
theorem stackPair_seam (m : Fin b) :
    (stackArcs a b c).pair (Sum.inr ⟨0, boundaryEquiv b c (Sum.inl m)⟩) =
      Sum.inr ⟨1, boundaryEquiv a b (Sum.inr m)⟩ := by
  refine (dif_pos m.isLt).trans (congrArg (fun z : Fin (stackSizes a b c 1) =>
    (Sum.inr ⟨1, z⟩ : ArcEnd (Fin 2) (stackSizes a b c) (a + c))) (Fin.ext ?_))
  change a + (b - 1 - (m : ℕ)) = _
  rw [val_boundaryEquiv]
  simp [TemperleyLiebB.boundaryPos]

/-- The sign of crossings squares to one. -/
theorem negOnePow_mul_self (e : ℕ) : ((-1 : ℤ) ^ e) * (-1) ^ e = 1 := by
  rw [← mul_pow]
  simp

variable {u v w : ℕ ⊕ ℕ} {e f g : ℕ} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}

/-- Slides can be read backwards. -/
theorem SlidesPlaces.symm (hd : SlidesPlaces Y u v e) : SlidesPlaces Y v u e :=
  let ⟨u', v', hu, hv, h⟩ := hd
  ⟨v', u', hv, hu, h.symm (negOnePow_mul_self e)⟩

/-- Only the parity of the crossings matters. -/
theorem SlidesPlaces.congr (hd : SlidesPlaces Y u v e) (h : e % 2 = f % 2) :
    SlidesPlaces Y u v f := by
  obtain ⟨u', v', hu, hv, hs⟩ := hd
  refine ⟨u', v', hu, hv, ?_⟩
  rwa [neg_one_pow_eq_pow_mod_two, ← h, ← neg_one_pow_eq_pow_mod_two]

/-- A moved complex has the same slides. -/
theorem SlidesPlaces.shift (hd : SlidesPlaces Y u v e) (h q : ℤ) :
    SlidesPlaces (Y.shift h q) u v e :=
  let ⟨u', v', hu, hv, hs⟩ := hd
  ⟨u', v', hu, hv, hs.shift h q⟩

/-- **A strand through a stack.** -/
theorem SlidesPlaces.stack_up {i m l : ℕ} (hY : SlidesPlaces Y (.inl i) (.inr m) e)
    (hX : SlidesPlaces X (.inl m) (.inr l) f) :
    SlidesPlaces (X.stack Y) (.inl i) (.inr l) (e + f) := by
  obtain ⟨i' | _, _ | m', hi, hm, hY⟩ := hY <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hi hm
  obtain ⟨m'' | _, _ | l', hm', hl, hX⟩ := hX <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hm' hl
  obtain rfl : m'' = m' := Fin.ext (hm'.trans hm.symm)
  refine ⟨.inl i', .inr l', congrArg Sum.inl hi, congrArg Sum.inr hl, ?_⟩
  rw [pow_add]
  exact hY.stack_through hX (stackPair_seam m'') (stackPair_bottom i') (stackPair_top l')

/-- A strand that turns back in the lower factor. -/
theorem SlidesPlaces.stack_lower {i j : ℕ} (hY : SlidesPlaces Y (.inl i) (.inl j) e) :
    SlidesPlaces (X.stack Y) (.inl i) (.inl j) e := by
  obtain ⟨i' | _, j' | _, hi, hj, hY⟩ := hY <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at hi hj
  exact ⟨.inl i', .inl j', congrArg Sum.inl hi, congrArg Sum.inl hj,
    hY.stack_lower (stackPair_bottom i') (stackPair_bottom j')⟩

/-- A strand that turns back in the upper factor. -/
theorem SlidesPlaces.stack_upper {l l₁ : ℕ} (hX : SlidesPlaces X (.inr l) (.inr l₁) e) :
    SlidesPlaces (X.stack Y) (.inr l) (.inr l₁) e := by
  obtain ⟨_ | l', _ | l₁', hl, hl₁, hX⟩ := hX <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at hl hl₁
  exact ⟨.inr l', .inr l₁', congrArg Sum.inr hl, congrArg Sum.inr hl₁,
    hX.stack_upper (stackPair_top l') (stackPair_top l₁')⟩

/-- **A strand from below that turns back in the upper factor.** -/
theorem SlidesPlaces.stack_below {i j m m₁ : ℕ} (h₁ : SlidesPlaces Y (.inl i) (.inr m) e)
    (h₂ : SlidesPlaces Y (.inl j) (.inr m₁) f) (h₃ : SlidesPlaces X (.inl m) (.inl m₁) g) :
    SlidesPlaces (X.stack Y) (.inl i) (.inl j) (e + g + f) := by
  obtain ⟨i' | _, _ | m', hi, hm, h₁⟩ := h₁ <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hi hm
  obtain ⟨j' | _, _ | m₁', hj, hm₁, h₂⟩ := h₂ <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hj hm₁
  obtain ⟨M | _, M₁ | _, hM, hM₁, h₃⟩ := h₃ <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at hM hM₁
  obtain rfl : M = m' := Fin.ext (hM.trans hm.symm)
  obtain rfl : M₁ = m₁' := Fin.ext (hM₁.trans hm₁.symm)
  refine ⟨.inl i', .inl j', congrArg Sum.inl hi, congrArg Sum.inl hj, fun H Q => ?_⟩
  rw [← lowerDotClass_of_outer (X := X) (Y := Y) (stackPair_bottom i') H Q,
    ← lowerDotClass_of_outer (X := X) (Y := Y) (stackPair_bottom j') H Q,
    h₁.lowerDotClass_eq H Q, ← upperDotClass_eq_lower (stackPair_seam M) H Q,
    h₃.upperDotClass_eq H Q, upperDotClass_eq_lower (stackPair_seam M₁) H Q,
    (h₂.symm (negOnePow_mul_self f)).lowerDotClass_eq H Q, smul_smul, smul_smul, ← pow_add,
    ← pow_add]

/-- **A strand from above that turns back in the lower factor.** -/
theorem SlidesPlaces.stack_above {l l₁ m m₁ : ℕ} (h₁ : SlidesPlaces X (.inl m) (.inr l) e)
    (h₂ : SlidesPlaces X (.inl m₁) (.inr l₁) f) (h₃ : SlidesPlaces Y (.inr m) (.inr m₁) g) :
    SlidesPlaces (X.stack Y) (.inr l) (.inr l₁) (e + g + f) := by
  obtain ⟨m' | _, _ | l', hm, hl, h₁⟩ := h₁ <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hl hm
  obtain ⟨m₁' | _, _ | l₁', hm₁, hl₁, h₂⟩ := h₂ <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hl₁ hm₁
  obtain ⟨_ | M, _ | M₁, hM, hM₁, h₃⟩ := h₃ <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at hM hM₁
  obtain rfl : M = m' := Fin.ext (hM.trans hm.symm)
  obtain rfl : M₁ = m₁' := Fin.ext (hM₁.trans hm₁.symm)
  refine ⟨.inr l', .inr l₁', congrArg Sum.inr hl, congrArg Sum.inr hl₁, fun H Q => ?_⟩
  rw [← upperDotClass_of_outer (X := X) (Y := Y) (stackPair_top l') H Q,
    ← upperDotClass_of_outer (X := X) (Y := Y) (stackPair_top l₁') H Q,
    (h₁.symm (negOnePow_mul_self e)).upperDotClass_eq H Q,
    upperDotClass_eq_lower (stackPair_seam M) H Q, h₃.lowerDotClass_eq H Q,
    ← upperDotClass_eq_lower (stackPair_seam M₁) H Q, h₂.upperDotClass_eq H Q, smul_smul,
    smul_smul, ← pow_add, ← pow_add]

/-- Through straight strands nothing changes. -/
theorem slidesPlaces_straight (h₀ q₀ : ℤ) {j : ℕ} (hj : j < n) :
    SlidesPlaces (a := n) (b := n) (shiftedStraightKom k n h₀ q₀) (.inl j) (.inr j) 0 :=
  ⟨.inl ⟨j, hj⟩, .inr ⟨j, hj⟩, rfl, rfl,
    dotSlides_ofDiagram (Diagram.id n) h₀ q₀ (Sum.inl ⟨j, hj⟩)⟩

/-- **A crossing**: its two strands change the sign, all others do not. -/
theorem slidesPlaces_cross {i : ℕ} (hi : i + 1 < n) (o : Bool) {j : ℕ} (hj : j < n) :
    SlidesPlaces (a := n) (b := n) (pieceComplex k n (PlanarPiece.cross i o)) (.inl j)
      (.inr (if j = i then i + 1 else if j = i + 1 then i else j))
      (if j = i ∨ j = i + 1 then 1 else 0) := by
  rcases (show j = i ∨ j = i + 1 ∨ (j ≠ i ∧ j ≠ i + 1) by omega) with rfl | rfl | ⟨h₁, h₂⟩
  · rw [if_pos rfl, if_pos (Or.inl rfl)]
    exact ⟨.inl ⟨_, hj⟩, .inr ⟨_, hi⟩, rfl, rfl, by rw [pow_one]; exact dotSlides_cross k o hi⟩
  · rw [if_neg (by omega), if_pos rfl, if_pos (Or.inr rfl)]
    exact ⟨.inl ⟨_, hj⟩, .inr ⟨_, Nat.lt_of_succ_lt hi⟩, rfl, rfl,
      by rw [pow_one]; exact dotSlides_cross' k o hi⟩
  · rw [if_neg h₁, if_neg h₂, if_neg (by omega)]
    exact ⟨.inl ⟨j, hj⟩, .inr ⟨j, hj⟩, rfl, rfl, by rw [pow_zero]; exact dotSlides_cross_away k o hi h₁ h₂⟩

/-- The two legs of a cup carry one dot. -/
theorem slidesPlaces_cup {i : ℕ} (hi : i ≤ n) :
    SlidesPlaces (a := n) (b := n + 2) (pieceComplex k n (PlanarPiece.cup i)) (.inr i)
        (.inr (i + 1)) 0 ∧
      ∀ j < n, SlidesPlaces (a := n) (b := n + 2) (pieceComplex k n (PlanarPiece.cup i)) (.inl j)
        (.inr (if j < i then j else j + 2)) 0 := by
  refine ⟨⟨.inr ⟨i, by omega⟩, _, rfl, ?_, dotSlides_cup hi _⟩,
    fun j hj => ⟨.inl ⟨j, hj⟩, _, rfl, ?_, dotSlides_cup hi _⟩⟩
  · change Sum.map Fin.val Fin.val (TemperleyLiebB.flipPartner
      (TemperleyLiebB.capAtPartner i hi) (Sum.inr ⟨i, _⟩)) = _
    simp [TemperleyLiebB.flipPartner, TemperleyLiebB.capAtPartner]
  · change Sum.map Fin.val Fin.val (TemperleyLiebB.flipPartner
      (TemperleyLiebB.capAtPartner i hi) (Sum.inl ⟨j, hj⟩)) = _
    simp [TemperleyLiebB.flipPartner, TemperleyLiebB.capAtPartner, TemperleyLiebB.skipTwo_val]

/-- The two feet of a cap carry one dot. -/
theorem slidesPlaces_cap {i : ℕ} (hi : i + 1 < n) :
    SlidesPlaces (a := n) (b := n - 2) (pieceComplex k n (PlanarPiece.cap i)) (.inl i)
        (.inl (i + 1)) 0 ∧
      ∀ j < n, j ≠ i → j ≠ i + 1 →
        SlidesPlaces (a := n) (b := n - 2) (pieceComplex k n (PlanarPiece.cap i)) (.inl j)
          (.inr (if j < i then j else j - 2)) 0 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨⟨.inl ⟨i, by omega⟩, _, rfl, ?_, dotSlides_cap hi _⟩,
    fun j hj h₁ h₂ => ⟨.inl ⟨j, hj⟩, _, rfl, ?_, dotSlides_cap hi _⟩⟩
  · change Sum.map Fin.val Fin.val
      (TemperleyLiebB.capAtPartner i (show i ≤ n by omega) (Sum.inl ⟨i, _⟩)) = _
    simp [TemperleyLiebB.capAtPartner]
  · change Sum.map Fin.val Fin.val
      (TemperleyLiebB.capAtPartner i (show i ≤ n by omega) (Sum.inl ⟨j, hj⟩)) = _
    by_cases h : j < i <;> simp [TemperleyLiebB.capAtPartner, h₁, h₂, h]

end FoamCat

end
