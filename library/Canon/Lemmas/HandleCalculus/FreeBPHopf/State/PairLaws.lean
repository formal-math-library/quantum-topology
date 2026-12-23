/-
The identities of morphisms behind the laws of layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Ops

/-!
# Identities of the chord operations on few chords

Each law of layered states which is not a matter of positions alone comes down to one identity of
morphisms on at most four factors.  In each field the chords are written at their positions before
the shift caused by a maximum, the higher chord having the first factor.

* `HandleCalculus.FreeBP.middleMap`: a morphism of two factors on the middle ones of four.
* `HandleCalculus.FreeBP.OpsLaws`: the identities.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- A morphism of two factors on the middle two of four. -/
def middleMap (f : X ⊗ X ⟶ X ⊗ X) : (X ⊗ X) ⊗ (X ⊗ X) ⟶ (X ⊗ X) ⊗ (X ⊗ X) :=
  (α_ X X (X ⊗ X)).hom ≫ X ◁ frontTwo f ≫ (α_ X X (X ⊗ X)).inv

/-- The identities of morphisms from which the laws of layered states follow. -/
structure OpsLaws (d : OpsData X) : Prop where
  /-- Two chords joined at `i` and crossed at `k`, the one at `i` over. -/
  merge_flip_left : ∀ {o i k a b}, IsPair a b → i + 2 ≤ k ∨ k + 2 ≤ i → Has a i →
    Has b (i + 1) → Has a (upper o k) → Has b (lower o k) →
    d.merge i a b ≫ d.flipMap o = d.merge i (relabel k a) (relabel k b)
  /-- Two chords joined at `i` and crossed at `k`, the one at `i + 1` over. -/
  merge_flip_right : ∀ {o i k a b}, IsPair a b → i + 2 ≤ k ∨ k + 2 ≤ i → Has a i →
    Has b (i + 1) → Has b (upper o k) → Has a (lower o k) →
    d.merge i a b ≫ d.flipMap o =
      d.exch a b ≫ d.exch (relabel k b) (relabel k a) ≫ d.merge i (relabel k a) (relabel k b)
  /-- Joining three chords, the middle one the right one at `i`. -/
  merge_assoc_right_left : ∀ {i j a b e}, IsPair a b → IsPair a e → IsPair b e → i + 2 ≤ j →
    Has a i → Has b (i + 1) → Has b j → Has e (j + 1) →
    (α_ X X X).inv ≫ d.merge i a b ▷ X ≫ d.merge j (joinChord i a b) e =
      X ◁ d.merge j b e ≫ d.merge i a (joinChord j b e)
  /-- Joining three chords, the middle one the left one at `i`. -/
  merge_assoc_left_right : ∀ {i j a b c}, IsPair a b → IsPair c a → IsPair c b → i + 2 ≤ j →
    Has a i → Has b (i + 1) → Has c j → Has a (j + 1) →
    X ◁ d.merge i a b ≫ d.merge j c (joinChord i a b) =
      (α_ X X X).inv ≫ d.merge j c a ▷ X ≫ d.merge i (joinChord j c a) b
  /-- Joining three chords, one of them on the left twice. -/
  merge_assoc_left : ∀ {i j a b e}, IsPair a b → IsPair a e → IsPair b e → i + 2 ≤ j →
    Has a i → Has b (i + 1) → Has a j → Has e (j + 1) →
    (α_ X X X).inv ≫ d.merge i a b ▷ X ≫ d.merge j (joinChord i a b) e =
      X ◁ d.exch b e ≫ (α_ X X X).inv ≫ d.merge j a e ▷ X ≫ d.merge i (joinChord j a e) b
  /-- Joining three chords, one of them on the right twice. -/
  merge_assoc_right : ∀ {i j a b c}, IsPair a b → IsPair c a → IsPair c b → i + 2 ≤ j →
    Has a i → Has b (i + 1) → Has c j → Has b (j + 1) →
    X ◁ d.merge i a b ≫ d.merge j c (joinChord i a b) =
      frontTwo (d.exch c a) ≫ X ◁ d.merge j c b ≫ d.merge i a (joinChord j c b)
  /-- Two chords joined into a closed one, the same chord on the left twice. -/
  merge_close_same : ∀ {i j a b}, IsPair a b → i + 2 ≤ j → Has a i → Has b (i + 1) → Has a j →
    Has b (j + 1) → d.merge i a b ≫ d.close = d.merge j a b ≫ d.close
  /-- Two chords joined into a closed one, each on the left once. -/
  merge_close_turn : ∀ {i j a b}, IsPair a b → i + 2 ≤ j → Has a i → Has b (i + 1) → Has b j →
    Has a (j + 1) → d.merge i a b ≫ d.close = d.exch a b ≫ d.merge j b a ≫ d.close
  /-- A maximum slides over the right chord it joins. -/
  slide_right_over : ∀ {i a}, IsPair a (i + 1, i + 2) → Has a i →
    X ◁ d.flipMap true ≫ d.merge (i + 1) (relabel i a) (i, i + 2) = d.merge i a (i + 1, i + 2)
  /-- A maximum slides under the right chord it joins. -/
  slide_right_under : ∀ {i a}, IsPair a (i + 1, i + 2) → Has a i →
    X ◁ d.flipMap false ≫ d.exch a (i + 1, i + 2) ≫ d.exch (i, i + 2) (relabel i a) ≫
      d.merge (i + 1) (relabel i a) (i, i + 2) = d.merge i a (i + 1, i + 2)
  /-- A maximum slides over the left chord it joins. -/
  slide_left_over : ∀ {i b}, IsPair (i, i + 2) b → Has b (i + 1) →
    d.exch (i, i + 2) b ≫ X ◁ d.flipMap true ≫ d.exch (relabel (i + 1) b) (i, i + 1) ≫
      d.merge (i + 1) (i, i + 1) (relabel (i + 1) b) = d.merge i (i, i + 2) b
  /-- A maximum slides under the left chord it joins. -/
  slide_left_under : ∀ {i b}, IsPair (i, i + 2) b → Has b (i + 1) →
    d.flipMap false ▷ X ≫ d.merge (i + 1) (i, i + 1) (relabel (i + 1) b) =
      d.merge i (i, i + 2) b
  /-- The unit is neutral on the left. -/
  unit_merge : ∀ {i c}, IsPair (i, i + 1) c → Has c (i + 2) →
    (λ_ X).inv ≫ d.unit ▷ X ≫ d.merge (i + 1) (i, i + 1) c = 𝟙 X
  /-- The unit is neutral on the right. -/
  merge_unit : ∀ {i c}, IsPair c (i + 1, i + 2) → Has c i →
    (ρ_ X).inv ≫ X ◁ d.unit ≫ d.merge i c (i + 1, i + 2) = 𝟙 X
  /-- The two kinks agree. -/
  kink : ∀ {i c}, IsPair c (i, i + 2) → Has c (i + 1) →
    (ρ_ X).inv ≫ X ◁ d.unit ≫ d.merge (i + 1) c (i, i + 2) =
      (λ_ X).inv ≫ d.unit ▷ X ≫ d.merge i (i, i + 2) c
  /-- The closed integral element. -/
  integral_close : d.integral ≫ d.close = 𝟙 (𝟙_ C)
  /-- The integral element absorbs a joined chord. -/
  integral_absorb : ∀ i : ℕ,
    (λ_ X).inv ≫ d.integral ▷ X ≫ d.merge (i + 2) (i + 1, i + 2) (i, i + 3) =
      d.counit ≫ d.integral
  /-- The integral element turns around. -/
  integral_turn : ∀ i : ℕ,
    d.unit ≫ (ρ_ X).inv ≫ X ◁ d.integral ≫ d.merge i (i, i + 3) (i + 1, i + 2) = d.integral
  /-- The doubled unit. -/
  unit_comul : d.unit ≫ d.comul = d.unit ≫ (ρ_ X).inv ≫ X ◁ d.unit
  /-- Doubling is coassociative. -/
  comul_assoc : d.comul ≫ d.comul ▷ X ≫ (α_ X X X).hom = d.comul ≫ X ◁ d.comul
  /-- The copies may exchange their heights. -/
  comul_twist : ∀ {p q : ℕ}, p < q → d.comul ≫ d.exch (p, q + 2) (p + 1, q + 1) = d.comul
  /-- The copies joined at their left ends. -/
  comul_merge_left : ∀ {p q : ℕ}, p < q →
    d.comul ≫ d.merge p (p, q + 2) (p + 1, q + 1) = d.counit ≫ d.unit
  /-- The copies joined at their right ends. -/
  comul_merge_right : ∀ {p q : ℕ}, p < q →
    d.comul ≫ d.exch (p, q + 2) (p + 1, q + 1) ≫ d.merge (q + 1) (p + 1, q + 1) (p, q + 2) =
      d.counit ≫ d.unit
  /-- The inner copy closed. -/
  comul_close : d.comul ≫ X ◁ d.close ≫ (ρ_ X).hom = d.close ≫ d.unit
  /-- The outer copy erased. -/
  comul_counit_left : d.comul ≫ d.counit ▷ X ≫ (λ_ X).hom = 𝟙 X
  /-- The inner copy erased. -/
  comul_counit_right : d.comul ≫ X ◁ d.counit ≫ (ρ_ X).hom = 𝟙 X
  /-- The erased unit. -/
  unit_counit : d.unit ≫ d.counit = 𝟙 (𝟙_ C)
  /-- Doubling a joined chord, for the three shapes with some end leaving to the right. -/
  merge_comul : ∀ {i a b}, IsPair a b → Has a i → Has b (i + 1) →
    a.1 = i ∧ (b.2 = i + 1 ∨ b.2 < a.2) ∨ a.2 = i ∧ b.1 = i + 1 →
    d.merge i a b ≫ d.comul =
      (d.comul ⊗ₘ d.comul) ≫ middleMap (d.exch a b) ≫ (d.merge i a b ⊗ₘ d.merge i a b)
  /-- Erasing a joined chord. -/
  merge_counit : ∀ {i a b}, IsPair a b → Has a i → Has b (i + 1) →
    a.1 = i ∧ (b.2 = i + 1 ∨ b.2 < a.2) ∨ a.2 = i ∧ b.1 = i + 1 →
    d.merge i a b ≫ d.counit = d.counit ▷ X ≫ (λ_ X).hom ≫ d.counit

end HandleCalculus.FreeBP
