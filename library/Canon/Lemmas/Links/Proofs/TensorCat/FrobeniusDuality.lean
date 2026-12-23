/-
The self-duality of a Frobenius algebra from a form and a copairing.
-/
import Canon.Lemmas.Bimod.FreeDual
import Canon.Published.TensorCategory.FrobeniusDuality

/-!
# The self-duality of a Frobenius algebra

A Frobenius algebra in a monoidal category is its own dual. The duality is defined in two ways:
`Published.TensorCategory.frobeniusExactPairing` starts from the structure maps of a Frobenius
object, `TensorCat.FreeBimod.frobeniusExactPairing` from an algebra `A` with a form `φ : A ⟶ 𝟙` and
a central copairing `b : 𝟙 ⟶ A ⊗ A`, inverse to each other on both sides.

For an algebra `A` these are the same data: the form is the counit, the copairing is the unit
followed by the comultiplication, and the comultiplication is `a ↦ b₁ ⊗ b₂ a`. Under this bijection
the two dualities are equal.

## Main definitions and results

* `Published.Links.FrobeniusDuality.frobeniusEquiv`: the bijection.
* `Published.Links.FrobeniusDuality.frobeniusExactPairing_eq`,
  `Published.Links.FrobeniusDuality.frobeniusExactPairing_eq_of_frobeniusObj`: the two dualities are
  equal, for every form with its copairing and for every Frobenius object.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj

namespace Published.Links.FrobeniusDuality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The form `φ` and the copairing `b` of the algebra `A` are inverse to each other on both sides,
and `b` is central: these are the hypotheses of `TensorCat.FreeBimod.frobeniusExactPairing`. -/
structure IsFormPair {A : C} [MonObj A] (φ : A ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ A ⊗ A) : Prop where
  right : b ≫ A ◁ φ = η[A] ≫ (ρ_ A).inv
  left : b ≫ φ ▷ A = η[A] ≫ (λ_ A).inv
  central : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
    (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A

/-- The comultiplication of a copairing `b` of an algebra: `a ↦ b₁ ⊗ b₂ a`. -/
def comulOf {A : C} [MonObj A] (b : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

variable {A : C} [MonObj A] {φ : A ⟶ 𝟙_ C} {b : 𝟙_ C ⟶ A ⊗ A}

/-- The comultiplication of a copairing after the unit is the copairing. -/
theorem one_comulOf (b : 𝟙_ C ⟶ A ⊗ A) : η[A] ≫ comulOf b = b := by
  calc η[A] ≫ comulOf b = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η[A] ≫ b ▷ A) ⊗≫ A ◁ μ[A] := by
        simp only [comulOf]; monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (b ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η[A]) ⊗≫ A ◁ μ[A] := by rw [whisker_exchange]
    _ = b ⊗≫ A ◁ (A ◁ η[A] ≫ μ[A]) := by monoidal
    _ = b := by rw [MonObj.mul_one]; monoidal

/-- The counit law on the left. -/
theorem IsFormPair.comulOf_counit_left (h : IsFormPair φ b) :
    comulOf b ≫ φ ▷ A = (λ_ A).inv := by
  calc comulOf b ≫ φ ▷ A = (λ_ A).inv ≫ b ▷ A ⊗≫ (A ◁ μ[A] ≫ φ ▷ A) := by
        simp only [comulOf]; monoidal
    _ = (λ_ A).inv ≫ b ▷ A ⊗≫ (φ ▷ (A ⊗ A) ≫ 𝟙_ C ◁ μ[A]) := by rw [← whisker_exchange]
    _ = (λ_ A).inv ≫ (b ≫ φ ▷ A) ▷ A ⊗≫ μ[A] ≫ (λ_ A).inv := by monoidal
    _ = (λ_ A).inv ≫ (η[A] ▷ A ≫ μ[A]) ≫ (λ_ A).inv := by rw [h.left]; monoidal
    _ = (λ_ A).inv := by rw [MonObj.one_mul]; monoidal

/-- The counit law on the right. -/
theorem IsFormPair.comulOf_counit_right (h : IsFormPair φ b) :
    comulOf b ≫ A ◁ φ = (ρ_ A).inv := by
  calc comulOf b ≫ A ◁ φ = (ρ_ A).inv ≫ A ◁ b ⊗≫ (μ[A] ▷ A ≫ A ◁ φ) := by
        rw [comulOf, h.central]; monoidal
    _ = (ρ_ A).inv ≫ A ◁ b ⊗≫ ((A ⊗ A) ◁ φ ≫ μ[A] ▷ 𝟙_ C) := by rw [whisker_exchange]
    _ = (ρ_ A).inv ≫ A ◁ (b ≫ A ◁ φ) ⊗≫ μ[A] ≫ (ρ_ A).inv := by monoidal
    _ = (ρ_ A).inv ≫ (A ◁ η[A] ≫ μ[A]) ≫ (ρ_ A).inv := by rw [h.right]; monoidal
    _ = (ρ_ A).inv := by rw [MonObj.mul_one]; monoidal

/-- The comultiplication of a copairing is linear on the right. -/
theorem mul_comulOf (b : 𝟙_ C ⟶ A ⊗ A) :
    μ[A] ≫ comulOf b = comulOf b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
  calc μ[A] ≫ comulOf b = (λ_ (A ⊗ A)).inv ≫ (𝟙_ C ◁ μ[A] ≫ b ▷ A) ⊗≫ A ◁ μ[A] := by
        simp only [comulOf]; monoidal
    _ = (λ_ (A ⊗ A)).inv ≫ (b ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ μ[A]) ⊗≫ A ◁ μ[A] := by
        rw [whisker_exchange]
    _ = (λ_ (A ⊗ A)).inv ≫ b ▷ (A ⊗ A) ⊗≫ A ◁ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) := by
        monoidal
    _ = (λ_ (A ⊗ A)).inv ≫ b ▷ (A ⊗ A) ⊗≫ A ◁ (μ[A] ▷ A ≫ μ[A]) := by rw [MonObj.mul_assoc]
    _ = comulOf b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by simp only [comulOf]; monoidal

/-- The comultiplication of a central copairing is linear on the left. -/
theorem IsFormPair.mul_comulOf' (h : IsFormPair φ b) :
    μ[A] ≫ comulOf b = A ◁ comulOf b ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  have e : comulOf b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A := h.central
  calc μ[A] ≫ comulOf b = (ρ_ (A ⊗ A)).inv ≫ (μ[A] ▷ 𝟙_ C ≫ A ◁ b) ⊗≫ μ[A] ▷ A := by
        rw [e]; monoidal
    _ = (ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ b ≫ μ[A] ▷ (A ⊗ A)) ⊗≫ μ[A] ▷ A := by
        rw [whisker_exchange]
    _ = (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ b ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ A := by monoidal
    _ = (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ b ⊗≫ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ▷ A := by
        rw [MonObj.mul_assoc]
    _ = A ◁ comulOf b ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by rw [e]; monoidal

/-- The comultiplication of a central copairing is coassociative. -/
theorem IsFormPair.comulOf_assoc (h : IsFormPair φ b) :
    comulOf b ≫ A ◁ comulOf b = comulOf b ≫ comulOf b ▷ A ≫ (α_ A A A).hom := by
  have e : comulOf b = (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A := h.central
  calc comulOf b ≫ A ◁ comulOf b
      = (λ_ A).inv ≫ b ▷ A ⊗≫ A ◁ (μ[A] ≫ comulOf b) := by
        nth_rw 1 [comulOf]; monoidal
    _ = (λ_ A).inv ≫ b ▷ A ⊗≫ A ◁ (A ◁ comulOf b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) := by
        rw [h.mul_comulOf']
    _ = (λ_ A).inv ≫ (b ▷ A ≫ (A ⊗ A) ◁ comulOf b) ⊗≫ A ◁ μ[A] ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = (λ_ A).inv ≫ (𝟙_ C ◁ comulOf b ≫ b ▷ (A ⊗ A)) ⊗≫ A ◁ μ[A] ▷ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = comulOf b ≫ comulOf b ▷ A ≫ (α_ A A A).hom := by
        nth_rw 3 [comulOf]; monoidal

/-- The Frobenius structure of a form and a central copairing that are inverse to each other. -/
@[instance_reducible]
def IsFormPair.frobeniusObj (h : IsFormPair φ b) : FrobeniusObj A where
  counit := φ
  comul := comulOf b
  counit_comul := h.comulOf_counit_left
  comul_counit := h.comulOf_counit_right
  comul_assoc := h.comulOf_assoc
  mul_comul := mul_comulOf b
  mul_comul' := h.mul_comulOf'

/-- The comultiplication of a Frobenius object is that of its copairing. -/
theorem comulOf_one_comul (X : C) [FrobeniusObj X] : comulOf (η[X] ≫ Δ[X]) = Δ[X] := by
  calc comulOf (η[X] ≫ Δ[X])
      = (λ_ X).inv ≫ η[X] ▷ X ≫ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]) := by
        simp only [comulOf]; monoidal
    _ = (λ_ X).inv ≫ (η[X] ▷ X ≫ μ[X]) ≫ Δ[X] := by
        rw [← FrobeniusObj.mul_comul X, Category.assoc]
    _ = Δ[X] := by rw [MonObj.one_mul, Iso.inv_hom_id_assoc]

/-- The counit of a Frobenius object and the unit followed by the comultiplication are a form and a
central copairing that are inverse to each other. -/
theorem isFormPair (X : C) [FrobeniusObj X] : IsFormPair ε[X] (η[X] ≫ Δ[X]) where
  right := by rw [Category.assoc, comul_counit]
  left := by rw [Category.assoc, counit_comul]
  central := by
    refine (comulOf_one_comul X).trans (Eq.symm ?_)
    calc (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ μ[X] ▷ X
        = (ρ_ X).inv ≫ X ◁ η[X] ≫ (X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X) := by monoidal
      _ = (ρ_ X).inv ≫ (X ◁ η[X] ≫ μ[X]) ≫ Δ[X] := by
          rw [← FrobeniusObj.mul_comul' X, Category.assoc]
      _ = Δ[X] := by rw [MonObj.mul_one, Iso.inv_hom_id_assoc]

/-- Two Frobenius structures with the same structure maps are equal. -/
theorem frobeniusObj_ext {X : C} {S T : FrobeniusObj X} (h : S.toMonObj = T.toMonObj)
    (h₁ : S.toComonObj.counit = T.toComonObj.counit)
    (h₂ : S.toComonObj.comul = T.toComonObj.comul) : S = T := by
  obtain @⟨M, ⟨e, d, _, _, _⟩, _, _⟩ := S
  obtain @⟨N, ⟨e', d', _, _, _⟩, _, _⟩ := T
  cases h
  cases h₁
  cases h₂
  rfl

/-- The Frobenius structures on an algebra `A` are the forms `φ : A ⟶ 𝟙` with a central copairing
`b : 𝟙 ⟶ A ⊗ A` inverse to them: the form is the counit and the copairing is the unit followed by
the comultiplication. -/
def frobeniusEquiv (A : C) [M : MonObj A] :
    {S : FrobeniusObj A // S.toMonObj = M} ≃
      {p : (A ⟶ 𝟙_ C) × (𝟙_ C ⟶ A ⊗ A) // IsFormPair p.1 p.2} where
  toFun S := ⟨(S.1.toComonObj.counit, η[A] ≫ S.1.toComonObj.comul), by
    obtain ⟨S, rfl⟩ := S
    exact isFormPair A⟩
  invFun p := ⟨p.2.frobeniusObj, rfl⟩
  left_inv S := by
    obtain ⟨S, rfl⟩ := S
    exact Subtype.ext (frobeniusObj_ext rfl rfl (comulOf_one_comul A))
  right_inv p := Subtype.ext (Prod.ext rfl (one_comulOf p.1.2))

/-- The duality `TensorCat.FreeBimod.frobeniusExactPairing` of a form and a central copairing that
are inverse to each other is the duality `Published.TensorCategory.frobeniusExactPairing` of the
Frobenius structure that they define. -/
theorem frobeniusExactPairing_eq (h : IsFormPair φ b) :
    TensorCat.FreeBimod.frobeniusExactPairing φ b h.right h.left h.central =
      @TensorCategory.frobeniusExactPairing C _ _ A h.frobeniusObj := by
  unfold TensorCat.FreeBimod.frobeniusExactPairing TensorCategory.frobeniusExactPairing
  congr 1
  exact (one_comulOf b).symm

/-- The duality `Published.TensorCategory.frobeniusExactPairing` of a Frobenius object is the
duality `TensorCat.FreeBimod.frobeniusExactPairing` of its counit and of its unit followed by its
comultiplication. -/
theorem frobeniusExactPairing_eq_of_frobeniusObj (X : C) [FrobeniusObj X] :
    TensorCategory.frobeniusExactPairing X =
      TensorCat.FreeBimod.frobeniusExactPairing ε[X] (η[X] ≫ Δ[X]) (isFormPair X).right
        (isFormPair X).left (isFormPair X).central :=
  rfl

end Published.Links.FrobeniusDuality
