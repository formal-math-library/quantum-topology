/-
The object of primitive elements of a cocommutative bimonoid.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Structures

/-!
# Primitive elements of a cocommutative bimonoid

In a preadditive braided monoidal category the primitive elements of a bimonoid `B` are the kernel
of `x ↦ Δ x - x ⊗ 1 - 1 ⊗ x`.  The file treats the case in which this kernel is a direct summand,
so that it is kept by tensor products with other objects.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.primitiveDefect`: the morphism `x ↦ Δ x - x ⊗ 1 - 1 ⊗ x`.
* `FurtherTheorems.EtingofKazhdan.PrimitivePart`: an object of primitive elements.

## Main results

* `FurtherTheorems.EtingofKazhdan.exists_primitivePart`: a criterion for cocommutative bimonoids, with
  the eigenvalues of the doubling map `x ↦ x₁ x₂`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped ComonObj MonObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `x ↦ x ⊗ 1` of a monoid. -/
def inl (A : C) [MonObj A] : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ A ◁ η[A]

/-- The morphism `x ↦ 1 ⊗ x` of a monoid. -/
def inr (A : C) [MonObj A] : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ η[A] ▷ A

variable [BraidedCategory C]

/-- The fourfold comultiplication of a commutative comonoid does not change under the exchange of
the middle factors. -/
theorem comul_comul_tensorμ (B : C) [ComonObj B] [IsCommComonObj B] :
    Δ[B] ≫ (Δ[B] ⊗ₘ Δ[B]) ≫ tensorμ B B B B = Δ[B] ≫ (Δ[B] ⊗ₘ Δ[B]) := by
  have h : Δ[B] ≫ (Δ[B] ⊗ₘ Δ[B]) ≫ (α_ B B (B ⊗ B)).hom = Δ[B] ≫ B ◁ (Δ[B] ≫ B ◁ Δ[B]) := by
    rw [tensorHom_def, Category.assoc, associator_naturality_right, ← ComonObj.comul_assoc_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  have h' : Δ[B] ≫ B ◁ Δ[B] ≫ (α_ B B B).inv ≫ (β_ B B).hom ▷ B ≫ (α_ B B B).hom =
      Δ[B] ≫ B ◁ Δ[B] := by
    rw [ComonObj.comul_assoc_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      IsCommComonObj.comul_comm, ← ComonObj.comul_assoc]
  rw [tensorμ, reassoc_of% h]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]
  rw [h', ← Category.assoc, ← h]
  simp

/-- The doubling map `x ↦ x₁ x₂` of a cocommutative bimonoid respects the comultiplication. -/
theorem comul_mul_comul (B : C) [BimonObj B] [IsCommComonObj B] :
    (Δ[B] ≫ μ[B]) ≫ Δ[B] = Δ[B] ≫ ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) := by
  rw [Category.assoc, BimonObj.mul_comul, reassoc_of% comul_comul_tensorμ,
    tensorHom_comp_tensorHom]

/-- The doubling map `x ↦ x₁ x₂` of a bimonoid respects the unit. -/
theorem one_comul_mul (B : C) [BimonObj B] : η[B] ≫ Δ[B] ≫ μ[B] = η[B] := by
  rw [Bimon.one_comul_assoc]
  simp [tensorHom_def, unitors_inv_equal]

variable [Preadditive C]

/-- The morphism `x ↦ Δ x - x ⊗ 1 - 1 ⊗ x` of a bimonoid.  Its kernel consists of the primitive
elements. -/
def primitiveDefect (B : C) [BimonObj B] : B ⟶ B ⊗ B :=
  Δ[B] - inl B - inr B

section Counit

variable (B : C) [BimonObj B]

/-- The value of `primitiveDefect` followed by the multiplication is `x₁ x₂ - 2 x`. -/
theorem primitiveDefect_mul : primitiveDefect B ≫ μ[B] = Δ[B] ≫ μ[B] - (2 : ℤ) • 𝟙 B := by
  simp only [primitiveDefect, inl, inr, Preadditive.sub_comp, Category.assoc, MonObj.mul_one,
    MonObj.one_mul, Iso.inv_hom_id]
  rw [two_zsmul]
  abel

/-- The counit on the first factor of `primitiveDefect`. -/
theorem primitiveDefect_counit_left :
    primitiveDefect B ≫ ε[B] ▷ B = -(ε[B] ≫ (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[B]) := by
  have h : (ρ_ B).inv ≫ B ◁ η[B] ≫ ε[B] ▷ B = ε[B] ≫ (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[B] := by
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
  have h' : (λ_ B).inv ≫ η[B] ▷ B ≫ ε[B] ▷ B = (λ_ B).inv := by
    rw [← comp_whiskerRight, BimonObj.one_counit, id_whiskerRight, Category.comp_id]
  simp only [primitiveDefect, inl, inr, Preadditive.sub_comp, Category.assoc, h, h',
    ComonObj.counit_comul]
  abel

/-- The counit on the second factor of `primitiveDefect`. -/
theorem primitiveDefect_counit_right :
    primitiveDefect B ≫ B ◁ ε[B] = -(ε[B] ≫ (λ_ (𝟙_ C)).inv ≫ η[B] ▷ 𝟙_ C) := by
  have h : (λ_ B).inv ≫ η[B] ▷ B ≫ B ◁ ε[B] = ε[B] ≫ (λ_ (𝟙_ C)).inv ≫ η[B] ▷ 𝟙_ C := by
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have h' : (ρ_ B).inv ≫ B ◁ η[B] ≫ B ◁ ε[B] = (ρ_ B).inv := by
    rw [← MonoidalCategory.whiskerLeft_comp, BimonObj.one_counit, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  simp only [primitiveDefect, inl, inr, Preadditive.sub_comp, Category.assoc, h, h',
    ComonObj.comul_counit]
  abel

/-- The counit on both factors of `primitiveDefect`. -/
theorem primitiveDefect_counit :
    primitiveDefect B ≫ (ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom = -ε[B] := by
  rw [tensorHom_def, Category.assoc, reassoc_of% primitiveDefect_counit_left B,
    Preadditive.neg_comp]
  have h : (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by rw [unitors_equal, Iso.inv_hom_id]
  simp [h]

/-- The doubling map `x ↦ x₁ x₂` of a cocommutative bimonoid respects `primitiveDefect`. -/
theorem comul_mul_primitiveDefect [IsCommComonObj B] :
    (Δ[B] ≫ μ[B]) ≫ primitiveDefect B =
      primitiveDefect B ≫ ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) := by
  have h : (ρ_ B).inv ≫ B ◁ η[B] ≫ ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) =
      (Δ[B] ≫ μ[B]) ≫ (ρ_ B).inv ≫ B ◁ η[B] := by
    rw [tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, one_comul_mul,
      whisker_exchange, rightUnitor_inv_naturality_assoc]
  have h' : (λ_ B).inv ≫ η[B] ▷ B ≫ ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) =
      (Δ[B] ≫ μ[B]) ≫ (λ_ B).inv ≫ η[B] ▷ B := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, one_comul_mul, ← whisker_exchange,
      leftUnitor_inv_naturality_assoc]
  simp only [primitiveDefect, inl, inr, Preadditive.sub_comp, Preadditive.comp_sub]
  rw [comul_mul_comul]
  simp only [Category.assoc, h, h']

end Counit

/-- An object of primitive elements of a bimonoid `B`: the kernel of `primitiveDefect B`, given as
a direct summand of `B` on whose complement `primitiveDefect B` has a left inverse. -/
structure PrimitivePart (B V : C) [BimonObj B] where
  /-- The inclusion of the primitive elements. -/
  incl : V ⟶ B
  /-- A projection onto the primitive elements. -/
  proj : B ⟶ V
  /-- The left inverse on the complement. -/
  compl : B ⊗ B ⟶ B
  incl_proj : incl ≫ proj = 𝟙 V
  incl_defect : incl ≫ primitiveDefect B = 0
  proj_incl_add : proj ≫ incl + primitiveDefect B ≫ compl = 𝟙 B

/-- A criterion for the existence of an object of primitive elements in a cocommutative bimonoid
`B`: a morphism `j` from `V` to `B` with a left inverse `r`, up to corrections, such that the
doubling map `x ↦ x₁ x₂` has no eigenvalue `2` on a complement of `j` and on `B ⊗ B`. -/
theorem exists_primitivePart {B V : C} [BimonObj B] [IsCommComonObj B] (j : V ⟶ B) (r : B ⟶ V)
    (s : B ⊗ B ⟶ B) (T : B ≅ B) (R : B ⊗ B ≅ B ⊗ B) (hj : j ≫ ε[B] = 0)
    (hs : s = μ[B] - (2 : ℤ) • ((ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom ≫ η[B]))
    (hT : T.hom = primitiveDefect B ≫ s + r ≫ j)
    (hR : R.hom = ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) - (2 : ℤ) • 𝟙 (B ⊗ B) +
      (2 : ℤ) • ((ε[B] ≫ η[B]) ▷ B) + (2 : ℤ) • (B ◁ (ε[B] ≫ η[B])))
    (hK : IsIso ((j - j ≫ primitiveDefect B ≫ R.inv ≫ s) ≫ r)) :
    ∃ P : PrimitivePart B V, P.incl = j ≫ T.inv ∧ P.proj = r := by
  set φ := primitiveDefect B with hφ
  have hε : φ ≫ (ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom = -ε[B] := primitiveDefect_counit B
  -- `T` preserves the counit
  have hTε : T.hom ≫ ε[B] = ε[B] := by
    have h : φ ≫ μ[B] ≫ ε[B] = -ε[B] := by rw [Bimon.mul_counit, hε]
    have h' : φ ≫ ((ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom ≫ η[B]) ≫ ε[B] = -ε[B] := by
      rw [Category.assoc, Category.assoc, BimonObj.one_counit, Category.comp_id, hε]
    rw [hT, Preadditive.add_comp, Category.assoc, Category.assoc, hj, comp_zero, add_zero, hs,
      Preadditive.sub_comp, Preadditive.comp_sub, h, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, h', two_zsmul]
    abel
  obtain ⟨i, hi⟩ : ∃ i, i = j ≫ T.inv := ⟨_, rfl⟩
  have hiε : i ≫ ε[B] = 0 := by
    rw [hi, Category.assoc, ← hTε, Iso.inv_hom_id_assoc, hj]
  obtain ⟨c, hc⟩ : ∃ c, c = 𝟙 V - i ≫ r := ⟨_, rfl⟩
  have hiT : i ≫ φ ≫ s = c ≫ j := by
    have h : i ≫ T.hom = j := by rw [hi, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hT, Preadditive.comp_add] at h
    rw [hc, Preadditive.sub_comp, Category.id_comp, Category.assoc, eq_sub_iff_add_eq, h]
  have hiμ : i ≫ φ ≫ μ[B] = c ≫ j := by
    have h : i ≫ φ ≫ (ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom ≫ η[B] = 0 := by
      have h' := congrArg (i ≫ · ≫ η[B]) hε
      simp only [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg, reassoc_of% hiε,
        zero_comp, neg_zero] at h'
      exact h'
    rw [← hiT, hs, Preadditive.comp_sub, Preadditive.comp_sub, Preadditive.comp_zsmul,
      Preadditive.comp_zsmul, h, smul_zero, sub_zero]
  have hyR : (i ≫ φ) ≫ R.hom = c ≫ j ≫ φ := by
    have h1 : (i ≫ φ) ≫ (ε[B] ≫ η[B]) ▷ B = 0 := by
      rw [comp_whiskerRight, Category.assoc, reassoc_of% primitiveDefect_counit_left B]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, reassoc_of% hiε,
        zero_comp, neg_zero]
    have h2 : (i ≫ φ) ≫ B ◁ (ε[B] ≫ η[B]) = 0 := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        reassoc_of% primitiveDefect_counit_right B]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, reassoc_of% hiε,
        zero_comp, neg_zero]
    have h3 : (i ≫ φ) ≫ ((Δ[B] ≫ μ[B]) ⊗ₘ (Δ[B] ≫ μ[B])) = c ≫ j ≫ φ + (2 : ℤ) • (i ≫ φ) := by
      have h4 : Δ[B] ≫ μ[B] = φ ≫ μ[B] + (2 : ℤ) • 𝟙 B := by
        rw [hφ, primitiveDefect_mul, sub_add_cancel]
      rw [Category.assoc, hφ, ← comul_mul_primitiveDefect, h4, ← hφ, Preadditive.add_comp,
        Preadditive.comp_add, Category.assoc, reassoc_of% hiμ, Preadditive.zsmul_comp,
        Category.id_comp, Preadditive.comp_zsmul]
    rw [hR, Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_sub, h3,
      Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.comp_zsmul, h1, h2,
      Category.comp_id, smul_zero, add_zero, add_zero, add_sub_cancel_right]
  have hy : i ≫ φ = c ≫ j ≫ φ ≫ R.inv := by
    rw [← Category.comp_id (i ≫ φ), ← R.hom_inv_id, ← Category.assoc, hyR]
    simp only [Category.assoc]
  have hc0 : c = 0 := by
    have h : c ≫ (j - j ≫ φ ≫ R.inv ≫ s) ≫ r = 0 := by
      have h' : c ≫ j ≫ φ ≫ R.inv ≫ s = c ≫ j := by rw [← hiT, ← Category.assoc i φ, hy]; simp
      rw [← Category.assoc, Preadditive.comp_sub, h', sub_self, zero_comp]
    rw [← cancel_mono ((j - j ≫ φ ≫ R.inv ≫ s) ≫ r), h, zero_comp]
  refine ⟨⟨i, r, s ≫ T.inv, ?_, ?_, ?_⟩, hi, rfl⟩
  · exact (sub_eq_zero.mp (hc.symm.trans hc0)).symm
  · rw [← hφ, hy, hc0, zero_comp]
  · rw [← T.hom_inv_id, hT, Preadditive.add_comp, hi, Category.assoc, Category.assoc, add_comm]

namespace PrimitivePart

variable {B V : C} [BimonObj B] (P : PrimitivePart B V)

/-- A primitive morphism factors through the object of primitive elements. -/
theorem comp_proj_incl {X : C} {f : X ⟶ B} (hf : f ≫ primitiveDefect B = 0) :
    f ≫ P.proj ≫ P.incl = f := by
  have h := congrArg (f ≫ ·) P.proj_incl_add
  simpa only [Preadditive.comp_add, reassoc_of% hf, zero_comp, add_zero, Category.comp_id] using h

/-- The counit vanishes at the primitive elements. -/
theorem incl_counit : P.incl ≫ ε[B] = 0 := by
  rw [← neg_eq_zero, ← Preadditive.comp_neg, ← primitiveDefect_counit,
    reassoc_of% P.incl_defect, zero_comp]

variable [MonoidalPreadditive C]

/-- A morphism that is primitive in the first of two factors. -/
theorem comp_proj_incl_whiskerRight {X Z : C} {f : X ⟶ B ⊗ Z}
    (hf : f ≫ primitiveDefect B ▷ Z = 0) : f ≫ (P.proj ≫ P.incl) ▷ Z = f := by
  have h := congrArg (fun e => f ≫ e ▷ Z) P.proj_incl_add
  simpa only [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, comp_whiskerRight,
    reassoc_of% hf, zero_comp, add_zero, id_whiskerRight, Category.comp_id] using h

/-- A morphism that is primitive in the second of two factors. -/
theorem comp_proj_incl_whiskerLeft {X Z : C} {f : X ⟶ Z ⊗ B}
    (hf : f ≫ Z ◁ primitiveDefect B = 0) : f ≫ Z ◁ (P.proj ≫ P.incl) = f := by
  have h := congrArg (fun e => f ≫ Z ◁ e) P.proj_incl_add
  simpa only [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
    MonoidalCategory.whiskerLeft_comp, reassoc_of% hf, zero_comp, add_zero,
    MonoidalCategory.whiskerLeft_id, Category.comp_id] using h

/-- A morphism that is primitive in both of two factors. -/
theorem comp_proj_incl_tensorHom {X : C} {f : X ⟶ B ⊗ B} (hf : f ≫ primitiveDefect B ▷ B = 0)
    (hf' : f ≫ B ◁ primitiveDefect B = 0) :
    f ≫ (P.proj ⊗ₘ P.proj) ≫ (P.incl ⊗ₘ P.incl) = f := by
  rw [tensorHom_comp_tensorHom, tensorHom_def, ← Category.assoc, P.comp_proj_incl_whiskerRight hf,
    P.comp_proj_incl_whiskerLeft hf']

end PrimitivePart

end FurtherTheorems.EtingofKazhdan
