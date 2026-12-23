/-
Closed braids of two and three strands in a skein theory, and the caps that close them.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.SkeinFunctional
import Canon.Lemmas.Pivotal.CyclicTrace

/-!
# Closed braids of two and three strands

A sink next to a source of valency `2` or `3` is a combination of positive braids.  The values of
this combination, with one or two strands closed, follow from the relations of the skein theory.

The braids are closed by caps: between nested cups of `P ⊗ Y` and a second copy of `P ⊗ Y` the caps
`joinCaps` close the strands of `Y` or those of `P`, according to the side of the nested cups.

## Main definitions

* `FurtherTheorems.SLnInjective.pairSum`, `FurtherTheorems.SLnInjective.braidSum`: the combinations of
  braids of two and of three strands.
* `FurtherTheorems.SLnInjective.joinCaps`: the caps.

## Main results

* `FurtherTheorems.SLnInjective.IsSkeinFunctional.pairSum_closed`, `braidSum_closed`: their values with
  the last strand closed.
* `FurtherTheorems.SLnInjective.cups_left_joinCaps`, `cups_right_joinCaps`: nested cups under the caps.
-/

open CategoryTheory MonoidalCategory Pivotal

namespace FurtherTheorems.SLnInjective

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

/-! ### Caps between two copies of a product -/

section Planar

variable {C : Type*} [Category C] [MonoidalCategory C] (P P' Y Y' : C)

/-- The caps that join the strands of `Y` in `P ⊗ Y` to `Y'`, and `P'` to the strands of `P` in a
second copy of `P ⊗ Y`. -/
def joinCaps [ExactPairing P P'] [ExactPairing Y' Y] :
    (P ⊗ Y) ⊗ ((Y' ⊗ P') ⊗ (P ⊗ Y)) ⟶ P ⊗ Y :=
  𝟙 _ ⊗≫ P ◁ ε_ Y' Y ▷ (P' ⊗ (P ⊗ Y)) ⊗≫ P ◁ ε_ P P' ▷ Y ⊗≫ 𝟙 _

/-- Under the caps a morphism `h` on the left ends of nested cups on the left is closed along
`Y`. -/
theorem cups_left_joinCaps [ExactPairing P P'] [ExactPairing Y Y'] [ExactPairing Y' Y]
    (h : P ⊗ Y ⟶ P ⊗ Y) :
    (λ_ (P ⊗ Y)).inv ≫ (η_ (P ⊗ Y) (Y' ⊗ P') ≫ h ▷ (Y' ⊗ P')) ▷ (P ⊗ Y) ≫ (α_ _ _ _).hom ≫
      joinCaps P P' Y Y' = rightPartialTrace Y Y' h ▷ Y := by
  rw [ExactPairing.tensor_coevaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ P P' ▷ (P ⊗ Y) ⊗≫ P ◁ η_ Y Y' ▷ (P' ⊗ (P ⊗ Y)) ⊗≫ h ▷ (Y' ⊗ P' ⊗ (P ⊗ Y)) ⊗≫
        P ◁ ε_ Y' Y ▷ (P' ⊗ (P ⊗ Y)) ⊗≫ P ◁ ε_ P P' ▷ Y ⊗≫ 𝟙 _ := by
      dsimp only [joinCaps]
      monoidal
    _ = 𝟙 _ ⊗≫ η_ P P' ▷ (P ⊗ Y) ⊗≫ (rightPartialTrace Y Y' h ▷ ((P' ⊗ P) ⊗ Y) ≫
        P ◁ ε_ P P' ▷ Y) ⊗≫ 𝟙 _ := by
      dsimp only [rightPartialTrace]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ P P' ▷ P ⊗≫ P ◁ ε_ P P') ▷ Y ⊗≫ rightPartialTrace Y Y' h ▷ Y := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- Under the caps a morphism `k` on the left ends of nested cups on the right is closed along `P'`
and turned. -/
theorem cups_right_joinCaps [ExactPairing P P'] [ExactPairing P' P] [ExactPairing Y' Y]
    (k : Y' ⊗ P' ⟶ Y' ⊗ P') :
    (ρ_ (P ⊗ Y)).inv ≫ (P ⊗ Y) ◁ (η_ (Y' ⊗ P') (P ⊗ Y) ≫ k ▷ (P ⊗ Y)) ≫ joinCaps P P' Y Y' =
      P ◁ rightMate Y' Y Y' Y (rightPartialTrace P' P k) := by
  rw [ExactPairing.tensor_coevaluation]
  dsimp only [joinCaps, rightMate, rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (P ⊗ Y) ◁ η_ Y' Y ⊗≫ (P ⊗ Y) ◁ Y' ◁ η_ P' P ▷ Y ⊗≫ P ◁ (Y ◁ k ▷ (P ⊗ Y)) ⊗≫
        P ◁ (ε_ Y' Y ▷ ((P' ⊗ P) ⊗ Y) ≫ 𝟙_ C ◁ ε_ P P' ▷ Y) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

end Planar

/-! ### The values of closed braids -/

section Closing

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X X' : C}
  [ExactPairing X X'] [ExactPairing X' X] {p : Rˣ} {z κ δ : R}

/-- The sum over the two positive braids of two strands, `b` the crossing, with the coefficients of
a sink next to a source at `c = q^(1/2)`. -/
def pairSum {D : Type*} [Category D] {T : D} (c : R) (b : T ⟶ T) (m : (T ⟶ T) → Q) : Q :=
  -c ^ 2 • m (𝟙 T) + c • m b

/-- The sum over the positive braids of the six permutations of three strands, `b₁` and `b₂` the
crossings of neighbours, with the coefficients of a sink next to a source at `c = q^(1/3)`. -/
def braidSum {D : Type*} [Category D] {T : D} (c : R) (b₁ b₂ : T ⟶ T) (m : (T ⟶ T) → Q) : Q :=
  -c ^ 9 • m (𝟙 T) + c ^ 7 • (m b₁ + m b₂) - c ^ 5 • (m (b₁ ≫ b₂) + m (b₂ ≫ b₁)) +
    c ^ 3 • m (b₁ ≫ b₂ ≫ b₁)

variable (X) in
/-- The crossing of the last two of three strands. -/
abbrev lastCrossing : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X :=
  (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv

namespace IsSkeinFunctional

/-- A strand that is closed without crossings is a circle. -/
theorem closed_id {V W : C} {l : (V ⟶ W) → Q} (h : IsSkeinFunctional X X' p z κ δ l)
    (f : V ⟶ W) : l (Pivotal.rightPartialTrace X X' (f ▷ X)) = δ • l f := by
  have h1 := h.circle (f ≫ (ρ_ W).inv) (ρ_ W).hom
  rw [← Category.comp_id (f ▷ X), rightPartialTrace_comp_left, rightPartialTrace_id]
  simpa using h1

/-- A strand that is closed after one crossing is a kink. -/
theorem closed_crossing {l : (X ⊗ X ⟶ X ⊗ X) → Q} (h : IsSkeinFunctional X X' p z κ δ l)
    (f g : X ⊗ X ⟶ X ⊗ X) :
    l (Pivotal.rightPartialTrace X X' (f ▷ X ≫ lastCrossing X ≫ g ▷ X)) = κ • l (f ≫ g) := by
  rw [rightPartialTrace_comp_left, rightPartialTrace_comp_right, rightPartialTrace_whiskerLeft]
  exact h.kink f g

/-- The square of a crossing. -/
theorem crossing_sq {l : (X ⊗ X ⟶ X ⊗ X) → Q} (h : IsSkeinFunctional X X' p z κ δ l) :
    (p : R) • l ((β_ X X).hom ≫ (β_ X X).hom) =
      z • l (β_ X X).hom + ((p⁻¹ : Rˣ) : R) • l (𝟙 _) := by
  have h1 := h.crossing (λ_ _).inv ((λ_ _).hom ≫ (β_ X X).hom)
  simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at h1
  rw [← h1]
  abel

/-- The combination of the two braids with the last strand closed is a strand. -/
theorem pairSum_closed {l : (X ⟶ X) → Q}
    (h : IsSkeinFunctional X X' p ((p : R) ^ 2 - ((p⁻¹ : Rˣ) : R) ^ 2) (-(p : R) ^ 3)
      (-((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2)) l) :
    pairSum (p : R) (β_ X X).hom (fun t => l (Pivotal.rightPartialTrace X X' t)) = l (𝟙 _) := by
  have hp2 : (p : R) ^ 2 * ((p⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, p.mul_inv, one_pow]
  have h0 := h.closed_id (𝟙 X)
  rw [id_whiskerRight] at h0
  rw [pairSum, h.kink_id, h0]
  match_scalars
  linear_combination hp2

/-- The same combination after one more crossing. -/
theorem pairSum_crossing_closed {l : (X ⟶ X) → Q}
    (h : IsSkeinFunctional X X' p ((p : R) ^ 2 - ((p⁻¹ : Rˣ) : R) ^ 2) (-(p : R) ^ 3)
      (-((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2)) l) :
    pairSum (p : R) (β_ X X).hom
        (fun t => l (Pivotal.rightPartialTrace X X' ((β_ X X).hom ≫ t))) =
      -((p⁻¹ : Rˣ) : R) ^ 3 • l (𝟙 _) := by
  have hp : (p : R) * ((p⁻¹ : Rˣ) : R) = 1 := p.mul_inv
  have hp2 : (p : R) ^ 2 * ((p⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hp, one_pow]
  have h0 := h.closed_id (𝟙 X)
  rw [id_whiskerRight] at h0
  rw [pairSum, Category.comp_id, (h.rightPartialTrace X X').crossing_sq, h.kink_id, h0]
  match_scalars
  linear_combination (p : R) * hp2 - (p : R) * hp

/-- The combination of the six braids with the last strand closed. -/
theorem braidSum_closed {l : (X ⊗ X ⟶ X ⊗ X) → Q}
    (h : IsSkeinFunctional X X' p ((p : R) ^ 3 - ((p⁻¹ : Rˣ) : R) ^ 3) ((p : R) ^ 8)
      ((p : R) ^ 6 + 1 + ((p⁻¹ : Rˣ) : R) ^ 6) l) :
    braidSum (p : R) ((β_ X X).hom ▷ X) (lastCrossing X)
        (fun t => l (Pivotal.rightPartialTrace X X' t)) =
      (p : R) • l (β_ X X).hom - (p : R) ^ 3 • l (𝟙 _) := by
  have hp : (p : R) * ((p⁻¹ : Rˣ) : R) = 1 := p.mul_inv
  have hp3 : (p : R) ^ 3 * ((p⁻¹ : Rˣ) : R) ^ 3 = 1 := by rw [← mul_pow, hp, one_pow]
  have hp6 : (p : R) ^ 6 * ((p⁻¹ : Rˣ) : R) ^ 6 = 1 := by rw [← mul_pow, hp, one_pow]
  have h0 := h.closed_id (𝟙 (X ⊗ X))
  have h1 := h.closed_id (β_ X X).hom
  have h2 := h.closed_crossing (𝟙 (X ⊗ X)) (𝟙 _)
  have h3 := h.closed_crossing (β_ X X).hom (𝟙 _)
  have h4 := h.closed_crossing (𝟙 _) (β_ X X).hom
  have h5 := h.closed_crossing (β_ X X).hom (β_ X X).hom
  simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at h0 h1 h2 h3 h4 h5
  have h6 : ((p : R) ^ 3 * (p : R) ^ 8) • l ((β_ X X).hom ≫ (β_ X X).hom) =
      (p : R) ^ 10 • ((p : R) • l ((β_ X X).hom ≫ (β_ X X).hom)) := by
    rw [smul_smul]
    ring_nf
  rw [braidSum, h0, h1, h2, h3, h4, h5, smul_smul ((p : R) ^ 3), h6, h.crossing_sq]
  match_scalars
  · linear_combination (p : R) ^ 9 * hp - (p : R) ^ 3 * hp6
  · linear_combination (p : R) * hp6 - (p : R) ^ 7 * hp3

/-- The combination of the six braids with the last two strands closed. -/
theorem braidSum_closed_closed {l : (X ⟶ X) → Q}
    (h : IsSkeinFunctional X X' p ((p : R) ^ 3 - ((p⁻¹ : Rˣ) : R) ^ 3) ((p : R) ^ 8)
      ((p : R) ^ 6 + 1 + ((p⁻¹ : Rˣ) : R) ^ 6) l) :
    braidSum (p : R) ((β_ X X).hom ▷ X) (lastCrossing X)
        (fun t => l (Pivotal.rightPartialTrace X X' (Pivotal.rightPartialTrace X X' t))) =
      -((p : R) ^ 3 + ((p⁻¹ : Rˣ) : R) ^ 3) • l (𝟙 _) := by
  have hp3 : (p : R) ^ 3 * ((p⁻¹ : Rˣ) : R) ^ 3 = 1 := by rw [← mul_pow, p.mul_inv, one_pow]
  have h0 := h.closed_id (𝟙 X)
  rw [id_whiskerRight] at h0
  rw [(h.rightPartialTrace X X').braidSum_closed, h.kink_id, h0]
  match_scalars
  linear_combination -((p⁻¹ : Rˣ) : R) ^ 3 * hp3

end IsSkeinFunctional

end Closing

end FurtherTheorems.SLnInjective
