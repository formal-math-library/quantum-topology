/-
Functors between the categories of tensor powers of self-dual objects from homomorphisms of
endomorphism algebras.
-/
import Canon.Lemmas.KazhdanWenzl.PowerMatch
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tensor powers of self-dual objects

Let `X` be an object with an exact pairing `(i, d)` with itself, with loop value `i ≫ d = δ ≠ 0`.
The unit object is then a retract of the second tensor power, and a homomorphism of the endomorphism
algebras of the tensor powers of two such objects that carries the cup–caps `d ≫ i` to one another
extends to a functor between the categories of tensor powers, if there are no nonzero morphisms
between powers whose exponents have different parity.

* `KazhdanWenzl.cupTwo`, `KazhdanWenzl.capTwo`: the morphisms `i` and `d` at the second power.
* `KazhdanWenzl.capTwo_comp_cupTwo`, `KazhdanWenzl.shiftL_capTwo_comp_whiskerRight_cupTwo`: the
  cup–cap, and the morphism `(X ⊗ d) ≫ (i ⊗ X)`, through placed endomorphisms.
* `KazhdanWenzl.EndHom.exists_powerHom_of_pairing`: the extension of a homomorphism.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u v' u'

section SelfDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} (p : ExactPairing X X)

/-- The coevaluation of a self-pairing, into the second tensor power. -/
def cupTwo : 𝟙_ C ⟶ lpow X 2 :=
  p.coevaluation' ≫ (λ_ X).inv ▷ X

/-- The evaluation of a self-pairing, from the second tensor power. -/
def capTwo : lpow X 2 ⟶ 𝟙_ C :=
  (λ_ X).hom ▷ X ≫ p.evaluation'

/-- An endomorphism of `X ⊗ X` on the two factors of the second tensor power. -/
theorem lastTwo_tensorUnit (f : X ⊗ X ⟶ X ⊗ X) :
    lastTwo f (𝟙_ C) = (λ_ X).hom ▷ X ≫ f ≫ (λ_ X).inv ▷ X := by
  simp only [lastTwo]
  monoidal

/-- The cap followed by the cup is the cup–cap placed on the second tensor power. -/
theorem capTwo_comp_cupTwo :
    capTwo p ≫ cupTwo p = lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X 0) := by
  rw [lastTwo_tensorUnit, capTwo, cupTwo]
  simp

/-- A cup added on the right and a cap taken on the left cancel. -/
theorem shiftL_cupTwo_comp_capTwo_whiskerRight :
    shiftL (b := 0) (b' := 2) (cupTwo p) ≫ capTwo p ▷ X = 𝟙 (lpow X 1) :=
  calc shiftL (b := 0) (b' := 2) (cupTwo p) ≫ capTwo p ▷ X
      = (λ_ X).hom ≫ (ρ_ X).inv ≫ (X ◁ p.coevaluation' ≫ (α_ X X X).inv ≫
          p.evaluation' ▷ X) := by
        change ((lpowSucc' X 0).inv ≫ X ◁ (p.coevaluation' ≫ (λ_ X).inv ▷ X) ≫
          (lpowSucc' X 2).hom) ≫ ((λ_ X).hom ▷ X ≫ p.evaluation') ▷ X = _
        simp only [lpowSucc', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        monoidal
    _ = 𝟙 (lpow X 1) := by
        rw [ExactPairing.coevaluation_evaluation', Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- A cap taken on the right followed by a cup added on the left is the product of the two
cup–caps of the third tensor power. -/
theorem shiftL_capTwo_comp_whiskerRight_cupTwo :
    shiftL (b := 2) (b' := 0) (capTwo p) ≫ cupTwo p ▷ X =
      lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X 1) ≫
        lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X 0) ▷ X := by
  rw [← shiftL_lastTwo, ← capTwo_comp_cupTwo p, shiftL_comp (b' := 0), comp_whiskerRight,
    Category.assoc, ← Category.assoc (shiftL (b := 0) (b' := 2) (cupTwo p)),
    shiftL_cupTwo_comp_capTwo_whiskerRight p, Category.id_comp]

end SelfDual

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']
  {X : C} {e : X ⊗ X ⟶ X ⊗ X} {X' : C'} {e' : X' ⊗ X' ⟶ X' ⊗ X'}

/-- **Extension of a homomorphism for self-dual objects.** A homomorphism of the endomorphism
algebras of the tensor powers of two objects with self-pairings of the same loop value `δ ≠ 0`
extends to a functor between the categories of tensor powers, consisting of bijections when the
homomorphism does and powers of the second object have no nonzero morphisms between exponents of
different parity, when it carries the cup–caps to one another and powers of the first object with
exponents of different parity have no nonzero morphisms between them. -/
theorem EndHom.exists_powerHom_of_pairing (Ψ : EndHom k e e') (p : ExactPairing X X)
    (p' : ExactPairing X' X') {δ : k} (hδ : δ ≠ 0)
    (hp : p.coevaluation' ≫ p.evaluation' = δ • 𝟙 (𝟙_ C))
    (hp' : p'.coevaluation' ≫ p'.evaluation' = δ • 𝟙 (𝟙_ C'))
    (hzero : ∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hE : ∀ m, Ψ.hom (m + 2) (lastTwo (p.evaluation' ≫ p.coevaluation') (lpow X m)) =
      lastTwo (p'.evaluation' ≫ p'.coevaluation') (lpow X' m)) :
    ∃ Φ : PowerHom k X X', (∀ m (a : lpow X m ⟶ lpow X m), Φ.hom m m a = Ψ.hom m a) ∧
      ((∀ m, Function.Bijective (Ψ.hom m)) →
        (∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0) →
        ∀ m m', Function.Bijective (Φ.hom m m')) := by
  have hν : cupTwo p ≫ (δ⁻¹ • capTwo p) = 𝟙 (𝟙_ C) := by
    simp [cupTwo, capTwo, hp, smul_smul, inv_mul_cancel₀ hδ]
  have hμ : cupTwo p' ≫ (δ⁻¹ • capTwo p') = 𝟙 (𝟙_ C') := by
    simp [cupTwo, capTwo, hp', smul_smul, inv_mul_cancel₀ hδ]
  have hz : Ψ.hom 2 ((δ⁻¹ • capTwo p) ≫ cupTwo p) = (δ⁻¹ • capTwo p') ≫ cupTwo p' := by
    simp only [Linear.smul_comp, capTwo_comp_cupTwo]
    exact (map_smul (Ψ.hom 2) δ⁻¹ _).trans (congrArg (δ⁻¹ • ·) (hE 0))
  have h₁ : Ψ.hom 3 (shiftL (b := 2) (b' := 0) (δ⁻¹ • capTwo p) ≫ cupTwo p ▷ X) =
      shiftL (b := 2) (b' := 0) (δ⁻¹ • capTwo p') ≫ cupTwo p' ▷ X' := by
    simp only [shiftL_smul k δ⁻¹, Linear.smul_comp, shiftL_capTwo_comp_whiskerRight_cupTwo]
    refine (map_smul (Ψ.hom 3) δ⁻¹ _).trans (congrArg (δ⁻¹ • ·) ?_)
    exact (Ψ.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (hE 1) ((Ψ.map_whiskerRight _).trans (congrArg (· ▷ X') (hE 0))))
  obtain ⟨Φ, h, -, -, h'⟩ := Ψ.exists_powerHom two_pos hν hμ hzero hz h₁
  exact ⟨Φ, h, h'⟩

end KazhdanWenzl
