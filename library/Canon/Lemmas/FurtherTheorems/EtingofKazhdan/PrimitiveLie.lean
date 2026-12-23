/-
The Lie bialgebra of primitive elements of a co-Poisson bimonoid.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Commutator

/-!
# The Lie bialgebra of primitive elements

The primitive elements of a co-Poisson bimonoid in a preadditive symmetric monoidal category form a
Lie bialgebra: the bracket is the commutator and the cobracket is the co-Poisson bracket.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.PrimitivePart.lieBialgObj`: the Lie bialgebra.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped ComonObj MonObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The exchange of the first two of three factors is natural. -/
theorem tensorHom_swapLeft {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ g ⊗ₘ h) ≫ swapLeft X' Y' Z' = swapLeft X Y Z ≫ (g ⊗ₘ f ⊗ₘ h) := by
  rw [swapLeft, swapLeft, associator_inv_naturality_assoc, Category.assoc, Category.assoc,
    ← associator_naturality, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, Category.comp_id,
    Category.id_comp]

variable [Preadditive C] {B V : C} [BimonObj B]

/-- On primitive elements the comultiplication is `x ↦ x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_of_primitiveDefect {X : C} {f : X ⟶ B} (h : f ≫ primitiveDefect B = 0) :
    f ≫ Δ[B] = f ≫ inl B + f ≫ inr B := by
  rw [primitiveDefect, sub_sub, Preadditive.comp_sub, Preadditive.comp_add] at h
  exact sub_eq_zero.mp h

section CoPoisson

variable [CoPoissonObj B]

/-- The co-Poisson bracket of a product, in terms of the monoid `B ⊗ B`. -/
theorem mul_cobracket' : μ[B] ≫ CoPoissonObj.cobracket =
    (CoPoissonObj.cobracket ⊗ₘ Δ[B]) ≫ μ[B ⊗ B] + (Δ[B] ⊗ₘ CoPoissonObj.cobracket) ≫ μ[B ⊗ B] := by
  rw [CoPoissonObj.mul_cobracket, Preadditive.add_comp, MonObj.tensorObj.mul_def]

/-- The co-Poisson bracket vanishes at the unit. -/
theorem one_cobracket : η[B] ≫ CoPoissonObj.cobracket = 0 := by
  have h := congrArg (((λ_ (𝟙_ C)).inv ≫ (η[B] ⊗ₘ η[B])) ≫ ·) (mul_cobracket' (B := B))
  have h1 : (λ_ (𝟙_ C)).inv ≫ (η[B] ⊗ₘ η[B]) ≫ μ[B] = η[B] := by
    simp [tensorHom_def']
  have h2 : (λ_ (𝟙_ C)).inv ≫ ((η[B] ≫ CoPoissonObj.cobracket) ⊗ₘ η[B ⊗ B]) ≫ μ[B ⊗ B] =
      η[B] ≫ CoPoissonObj.cobracket := by
    rw [unitors_inv_equal]
    exact Mathlib.Tactic.MonTauto.rightUnitor_inv_tensor_one_mul _
  have h3 : (λ_ (𝟙_ C)).inv ≫ (η[B ⊗ B] ⊗ₘ (η[B] ≫ CoPoissonObj.cobracket)) ≫ μ[B ⊗ B] =
      η[B] ≫ CoPoissonObj.cobracket :=
    Mathlib.Tactic.MonTauto.leftUnitor_inv_one_tensor_mul _
  simp only [Category.assoc, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc,
    BimonObj.one_comul, h2, h3, reassoc_of% h1] at h
  exact left_eq_add.mp h

/-- The co-Poisson bracket of a commutator. -/
theorem commutator_cobracket : commutator B ≫ CoPoissonObj.cobracket =
    (𝟙 (B ⊗ B) - (β_ B B).hom) ≫ (Δ[B] ⊗ₘ CoPoissonObj.cobracket) ≫ commutator (B ⊗ B) := by
  have h1 : (β_ B B).hom ≫ (CoPoissonObj.cobracket ⊗ₘ Δ[B]) =
      (Δ[B] ⊗ₘ CoPoissonObj.cobracket) ≫ (β_ (B ⊗ B) (B ⊗ B)).hom :=
    (BraidedCategory.braiding_naturality _ _).symm
  have h2 : (β_ B B).hom ≫ (Δ[B] ⊗ₘ CoPoissonObj.cobracket) ≫ (β_ (B ⊗ B) (B ⊗ B)).hom =
      CoPoissonObj.cobracket ⊗ₘ Δ[B] := by
    rw [← h1, SymmetricCategory.symmetry_assoc]
  rw [commutator, Preadditive.sub_comp, Category.assoc, mul_cobracket', commutator]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_add, Category.id_comp,
    reassoc_of% h1, reassoc_of% h2]
  abel

variable [MonoidalPreadditive C]

/-- The co-Poisson bracket of a primitive element is primitive in the second factor. -/
theorem cobracket_whiskerLeft_primitiveDefect {X : C} {f : X ⟶ B}
    (hf : f ≫ primitiveDefect B = 0) :
    (f ≫ CoPoissonObj.cobracket) ≫ B ◁ primitiveDefect B = 0 := by
  have h1 : inl B ≫ CoPoissonObj.cobracket ▷ B ≫ (α_ B B B).hom =
      CoPoissonObj.cobracket ≫ B ◁ inl B :=
    calc
      _ = 𝟙 _ ⊗≫ (B ◁ η[B] ≫ CoPoissonObj.cobracket ▷ B) ⊗≫ 𝟙 _ := by
        rw [inl]
        monoidal
      _ = _ := by
        rw [whisker_exchange, inl]
        monoidal
  have h2 : inr B ≫ CoPoissonObj.cobracket ▷ B = 0 := by
    rw [inr, Category.assoc, ← comp_whiskerRight, one_cobracket,
      MonoidalPreadditive.zero_whiskerRight, comp_zero]
  have h3 : inl B ≫ B ◁ CoPoissonObj.cobracket = 0 := by
    rw [inl, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, one_cobracket,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  have h4 : inr B ≫ B ◁ CoPoissonObj.cobracket ≫ swapLeft B B B =
      CoPoissonObj.cobracket ≫ B ◁ inr B := by
    have h : η[B] ▷ B ≫ (β_ B B).hom = (λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ η[B] := by
      rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (η[B] ▷ B ≫ B ◁ CoPoissonObj.cobracket) ⊗≫ (β_ B B).hom ▷ B ⊗≫ 𝟙 _ := by
        rw [inr, swapLeft]
        monoidal
      _ = CoPoissonObj.cobracket ⊗≫ (η[B] ▷ B ≫ (β_ B B).hom) ▷ B ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [h, inr]
        monoidal
  have h5 := congrArg (f ≫ ·) (CoPoissonObj.cobracket_comul (B := B))
  simp only [Preadditive.comp_add, reassoc_of% comul_of_primitiveDefect hf, Preadditive.add_comp,
    Category.assoc, h1, reassoc_of% h2, reassoc_of% h3, h4, zero_comp, comp_zero, add_zero,
    zero_add] at h5
  rw [primitiveDefect, sub_sub, whiskerLeft_sub, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.comp_sub, Preadditive.comp_add, Category.assoc, Category.assoc, Category.assoc, h5,
    sub_self]

/-- The co-Poisson bracket of a primitive element is primitive in the first factor. -/
theorem cobracket_whiskerRight_primitiveDefect {X : C} {f : X ⟶ B}
    (hf : f ≫ primitiveDefect B = 0) :
    (f ≫ CoPoissonObj.cobracket) ≫ primitiveDefect B ▷ B = 0 := by
  have h := cobracket_whiskerLeft_primitiveDefect hf
  have h1 : CoPoissonObj.cobracket = -(CoPoissonObj.cobracket ≫ (β_ B B).hom) := by
    rw [CoPoissonObj.cobracket_symm, neg_neg]
  rw [h1, Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc, Category.assoc,
    ← BraidedCategory.braiding_naturality_right, ← Category.assoc, ← Category.assoc, h, zero_comp,
    neg_zero]

end CoPoisson

namespace PrimitivePart

variable (P : PrimitivePart B V)

/-- The inclusion of pairs of primitive elements has a left inverse. -/
theorem tensorHom_incl_proj : (P.incl ⊗ₘ P.incl) ≫ (P.proj ⊗ₘ P.proj) = 𝟙 (V ⊗ V) := by
  rw [tensorHom_comp_tensorHom, P.incl_proj, id_tensorHom_id]

/-- The inclusion of triples of primitive elements has a left inverse. -/
theorem tensorHom_tensorHom_incl_proj :
    (P.incl ⊗ₘ P.incl ⊗ₘ P.incl) ≫ (P.proj ⊗ₘ P.proj ⊗ₘ P.proj) = 𝟙 (V ⊗ V ⊗ V) := by
  rw [tensorHom_comp_tensorHom, P.incl_proj, P.tensorHom_incl_proj, id_tensorHom_id]

/-- The inclusion of the primitive elements is a monomorphism. -/
theorem mono_incl : Mono P.incl :=
  mono_of_mono_fac P.incl_proj

/-- The inclusion of pairs of primitive elements is a monomorphism. -/
theorem mono_tensorHom_incl : Mono (P.incl ⊗ₘ P.incl) :=
  mono_of_mono_fac P.tensorHom_incl_proj

/-- The inclusion of triples of primitive elements is a monomorphism. -/
theorem mono_tensorHom_tensorHom_incl : Mono (P.incl ⊗ₘ P.incl ⊗ₘ P.incl) :=
  mono_of_mono_fac P.tensorHom_tensorHom_incl_proj

/-- The bracket of primitive elements is their commutator. -/
def bracket : V ⊗ V ⟶ V :=
  (P.incl ⊗ₘ P.incl) ≫ commutator B ≫ P.proj

/-- The cobracket of primitive elements is their co-Poisson bracket. -/
def cobracket [CoPoissonObj B] : V ⟶ V ⊗ V :=
  P.incl ≫ CoPoissonObj.cobracket ≫ (P.proj ⊗ₘ P.proj)

variable [MonoidalPreadditive C]

/-- The inclusion sends the bracket to the commutator. -/
theorem bracket_incl : P.bracket ≫ P.incl = (P.incl ⊗ₘ P.incl) ≫ commutator B := by
  have h := P.comp_proj_incl (f := (P.incl ⊗ₘ P.incl) ≫ commutator B)
    ((Category.assoc _ _ _).trans (commutator_primitiveDefect P.incl_defect P.incl_defect))
  rwa [Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc _ _ P.proj] at h

/-- The inclusion sends the cobracket to the co-Poisson bracket. -/
theorem cobracket_incl [CoPoissonObj B] :
    P.cobracket ≫ (P.incl ⊗ₘ P.incl) = P.incl ≫ CoPoissonObj.cobracket := by
  have h := P.comp_proj_incl_tensorHom (cobracket_whiskerRight_primitiveDefect P.incl_defect)
    (cobracket_whiskerLeft_primitiveDefect P.incl_defect)
  simpa only [cobracket, Category.assoc] using h

/-- The bracket of the last two of three primitive elements. -/
theorem whiskerLeft_bracket_incl : V ◁ P.bracket ≫ (P.incl ⊗ₘ P.incl) =
    (P.incl ⊗ₘ P.incl ⊗ₘ P.incl) ≫ B ◁ commutator B := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    P.bracket_incl, Category.id_comp, Category.comp_id]

/-- The bracket of the first two of three primitive elements. -/
theorem bracket_whiskerRight_incl : P.bracket ▷ V ≫ (P.incl ⊗ₘ P.incl) =
    ((P.incl ⊗ₘ P.incl) ⊗ₘ P.incl) ≫ commutator B ▷ B := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    P.bracket_incl, Category.id_comp, Category.comp_id]

/-- The Lie bialgebra of primitive elements of a co-Poisson bimonoid. -/
@[instance_reducible]
def lieBialgObj [CoPoissonObj B] : LieBialgObj V where
  bracket := P.bracket
  cobracket := P.cobracket
  bracket_symm := by
    rw [bracket, ← BraidedCategory.braiding_naturality_assoc, reassoc_of% braiding_commutator,
      Preadditive.neg_comp, Preadditive.comp_neg]
  cobracket_symm := by
    rw [cobracket, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality,
      reassoc_of% CoPoissonObj.cobracket_symm, Preadditive.neg_comp, Preadditive.comp_neg]
  leibniz := by
    have := P.mono_incl
    rw [← cancel_mono P.incl]
    simp only [Preadditive.add_comp, Category.assoc, P.bracket_incl,
      reassoc_of% P.whiskerLeft_bracket_incl, reassoc_of% P.bracket_whiskerRight_incl]
    conv_lhs => rw [commutator_leibniz, Preadditive.comp_add]
    rw [← associator_inv_naturality_assoc, reassoc_of% tensorHom_swapLeft]
  coleibniz := by
    have := P.mono_tensorHom_tensorHom_incl
    have h1 : V ◁ P.cobracket ≫ (P.incl ⊗ₘ P.incl ⊗ₘ P.incl) =
        (P.incl ⊗ₘ P.incl) ≫ B ◁ CoPoissonObj.cobracket := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        P.cobracket_incl, Category.id_comp, Category.comp_id]
    have h2 : P.cobracket ▷ V ≫ ((P.incl ⊗ₘ P.incl) ⊗ₘ P.incl) =
        (P.incl ⊗ₘ P.incl) ≫ CoPoissonObj.cobracket ▷ B := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        P.cobracket_incl, Category.id_comp, Category.comp_id]
    rw [← cancel_mono (P.incl ⊗ₘ P.incl ⊗ₘ P.incl)]
    simp only [Preadditive.add_comp, Category.assoc, ← tensorHom_swapLeft, reassoc_of% h1,
      ← associator_naturality, reassoc_of% h2, reassoc_of% P.cobracket_incl, h1]
    rw [CoPoissonObj.coleibniz, Preadditive.comp_add]
  cocycle := by
    have := P.mono_tensorHom_incl
    rw [← cancel_mono (P.incl ⊗ₘ P.incl)]
    have h1 : (P.incl ⊗ₘ P.incl) ≫ (𝟙 (B ⊗ B) - (β_ B B).hom) =
        (𝟙 (V ⊗ V) - (β_ V V).hom) ≫ (P.incl ⊗ₘ P.incl) := by
      rw [Preadditive.comp_sub, Preadditive.sub_comp, BraidedCategory.braiding_naturality,
        Category.comp_id, Category.id_comp]
    have h2 : (P.incl ⊗ₘ P.incl) ≫ (Δ[B] ⊗ₘ CoPoissonObj.cobracket) =
        V ◁ P.cobracket ≫ (P.incl ⊗ₘ P.incl ⊗ₘ P.incl) ≫ (inl B + inr B) ▷ (B ⊗ B) := by
      rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, P.cobracket_incl,
        comul_of_primitiveDefect P.incl_defect, Preadditive.comp_add]
    have h3 : (P.bracket ≫ P.cobracket) ≫ (P.incl ⊗ₘ P.incl) =
        (P.incl ⊗ₘ P.incl) ≫ commutator B ≫ CoPoissonObj.cobracket := by
      rw [Category.assoc, P.cobracket_incl, reassoc_of% P.bracket_incl]
    rw [h3, commutator_cobracket, reassoc_of% h1, reassoc_of% h2,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, inl_commutator, inr_commutator]
    simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
      P.whiskerLeft_bracket_incl, P.bracket_whiskerRight_incl, ← associator_inv_naturality_assoc,
      reassoc_of% tensorHom_swapLeft]

end PrimitivePart

end FurtherTheorems.EtingofKazhdan
