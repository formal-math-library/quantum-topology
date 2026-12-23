import Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid

/-!
# Morphisms into the canonical algebra of a braided category

Let `L = ⨁ᵢ E (X' i, X i)` be the canonical algebra of a braided category `B` for a monoidal functor
`E : B × B ⥤ P` (`Canon.Lemmas.TensorCat.CanonicalAlgebra.Monoid`). A morphism `f : x ⊗ y ⟶ 𝟙` of
`B` gives a morphism `toCoend f : E (x, y) ⟶ L`.

* `tensorHom_comp_iota`: the canonical morphisms of `L` are of this form.
* `toCoend_surjective`, `toCoend_injective`: every morphism from `E (x, y)` to `L` is of this form
  for exactly one `f`, when every morphism between values of `E` is a sum of values of `E`, and
  these vanish only if one of the two morphisms does.
* `toCoend_tensorHom_mul`: the multiplication of `L` in these terms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Functor.LaxMonoidal

namespace Published3.GluingAlgebra

open TensorCat TensorCat.CanonicalAlgebra

universe w v₁ v₂ u₁ u₂ w'

section Bend

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A morphism `x ⊗ y ⟶ 𝟙` with its second variable bent up. -/
def bend {x y : C} (y' : C) [ExactPairing y y'] (f : x ⊗ y ⟶ 𝟙_ C) : x ⟶ y' :=
  (ρ_ x).inv ≫ x ◁ η_ y y' ≫ (α_ x y y').inv ≫ f ▷ y' ≫ (λ_ y').hom

theorem bend_tensorHom_comp_evaluation {x y Z Z' : C} (y' : C) [ExactPairing y y']
    [ExactPairing Z Z'] (u : x ⟶ Z') (v : y ⟶ Z) :
    bend y' ((u ⊗ₘ v) ≫ ε_ Z Z') = u ≫ rightMate y y' Z Z' v := by
  calc bend y' ((u ⊗ₘ v) ≫ ε_ Z Z')
      = 𝟙 x ⊗≫ (x ◁ η_ y y' ≫ u ▷ (y ⊗ y')) ⊗≫ Z' ◁ v ▷ y' ⊗≫ ε_ Z Z' ▷ y' ⊗≫ 𝟙 y' := by
        rw [bend, tensorHom_def]
        monoidal
    _ = _ := by
        rw [whisker_exchange, rightMate]
        monoidal

theorem bend_tensorHom_id_comp_evaluation {x y : C} (y' : C) [ExactPairing y y']
    (f : x ⊗ y ⟶ 𝟙_ C) : (bend y' f ⊗ₘ 𝟙 y) ≫ ε_ y y' = f := by
  calc (bend y' f ⊗ₘ 𝟙 y) ≫ ε_ y y'
      = 𝟙 (x ⊗ y) ⊗≫ x ◁ η_ y y' ▷ y ⊗≫ (f ▷ (y' ⊗ y) ≫ 𝟙_ C ◁ ε_ y y') ⊗≫ 𝟙 (𝟙_ C) := by
        rw [bend, tensorHom_id]
        monoidal
    _ = 𝟙 (x ⊗ y) ⊗≫ x ◁ (η_ y y' ▷ y ⊗≫ y ◁ ε_ y y') ⊗≫ f := by
        rw [← whisker_exchange]
        monoidal
    _ = f := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- An object slides past a pairing. -/
theorem braiding_comp_evaluation [BraidedCategory C] (y z z' : C) [ExactPairing z z'] :
    z' ◁ (β_ y z).hom ≫ (α_ z' z y).inv ≫ ε_ z z' ▷ y ≫ (λ_ y).hom =
      (α_ z' y z).inv ≫ (β_ y z').inv ▷ z ≫ (α_ y z' z).hom ≫ y ◁ ε_ z z' ≫ (ρ_ y).hom := by
  have h1 := BraidedCategory.braiding_naturality_right y (ε_ z z')
  rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom] at h1
  rw [← cancel_epi ((β_ y z').hom ▷ z ≫ (α_ z' y z).hom), ← cancel_epi (α_ y z' z).inv]
  have h2 := h1 =≫ (λ_ y).hom
  simp only [Category.assoc] at h2 ⊢
  rw [← h2]
  simp

/-- The nested pairing of two duals with two objects, after the braiding of the objects, is the
product of the two pairings, after the inverse braiding has brought the partners together. -/
theorem tensorHom_braiding_comp_evaluation [BraidedCategory C] (y z y' z' : C) [ExactPairing y y']
    [ExactPairing z z'] :
    (𝟙 (y' ⊗ z') ⊗ₘ (β_ y z).hom) ≫ ε_ (z ⊗ y) (y' ⊗ z') =
      (@tensorμ C _ _ (reverseBraiding C) y' z' y z) ≫ (ε_ y y' ⊗ₘ ε_ z z') ≫ (λ_ (𝟙_ C)).hom := by
  have h1 : ε_ (z ⊗ y) (y' ⊗ z') = 𝟙 _ ⊗≫ y' ◁ (ε_ z z' ▷ y) ⊗≫ ε_ y y' := rfl
  have h2 : @tensorμ C _ _ (reverseBraiding C) y' z' y z =
      (α_ y' z' (y ⊗ z)).hom ≫ (y' ◁ (α_ z' y z).inv) ≫ (y' ◁ (β_ y z').inv ▷ z) ≫
        (y' ◁ (α_ y z' z).hom) ≫ (α_ y' y (z' ⊗ z)).inv := rfl
  calc (𝟙 (y' ⊗ z') ⊗ₘ (β_ y z).hom) ≫ ε_ (z ⊗ y) (y' ⊗ z')
      = (α_ y' z' (y ⊗ z)).hom ≫ y' ◁ (z' ◁ (β_ y z).hom ≫ (α_ z' z y).inv ≫ ε_ z z' ▷ y ≫
          (λ_ y).hom) ≫ ε_ y y' := by
        rw [h1, id_tensorHom]
        monoidal
    _ = _ := by
        rw [braiding_comp_evaluation, h2, tensorHom_def']
        monoidal

end Bend

section Coend

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B] [RightRigidCategory B]
  {P : Type u₂} [Category.{v₂} P] [Preadditive P] [Linear k P]
  {E : B × B ⥤ P} {ι : Type w'} {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')] (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

variable (E) in
/-- The morphism from `E (x, y)` to the canonical algebra that is given by a morphism from `x ⊗ y`
to the unit object. -/
noncomputable def toCoend {x y : B} (f : x ⊗ y ⟶ 𝟙_ B) : E.obj (x, y) ⟶ coendObj E X X' :=
  emap E (bend yᘁ f) (𝟙 y) ≫ iota E X' h y yᘁ

include hE

theorem tensorHom_comp_iota {x y Z Z' : B} [ExactPairing Z Z'] (u : x ⟶ Z') (v : y ⟶ Z) :
    emap E u v ≫ iota E X' h Z Z' = toCoend E X' h ((u ⊗ₘ v) ≫ ε_ Z Z') := by
  rw [toCoend, bend_tensorHom_comp_evaluation, ← Category.comp_id (𝟙 y), ← emap_comp_assoc,
    iota_dinatural X' hE h, emap_comp_assoc, Category.comp_id, Category.id_comp]

/-- A morphism from the canonical algebra is determined by its composites with the morphisms that
are given by morphisms of `B`. -/
theorem coendObj_hom_ext [Fintype ι] {Z : P} {u v : coendObj E X X' ⟶ Z}
    (huv : ∀ (x y : B) (f : x ⊗ y ⟶ 𝟙_ B), toCoend E X' h f ≫ u = toCoend E X' h f ≫ v) :
    u = v := by
  refine map_coendObj_hom_ext X' (𝟭 P) fun i => ?_
  have h1 := tensorHom_comp_iota X' hE h (𝟙 (X' i)) (𝟙 (X i))
  rw [emap_id, Category.id_comp, iota_family X' hE h] at h1
  change inj E X X' i ≫ u = inj E X X' i ≫ v
  rw [h1, huv]

/-- The morphisms to the canonical algebra are natural. -/
theorem toCoend_natural {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') (f : x' ⊗ y' ⟶ 𝟙_ B) :
    toCoend E X' h ((a ⊗ₘ b) ≫ f) = emap E a b ≫ toCoend E X' h f := by
  conv_rhs => rw [toCoend]
  rw [emap_comp_assoc, Category.comp_id, tensorHom_comp_iota X' hE h]
  congr 1
  conv_lhs => rw [← bend_tensorHom_id_comp_evaluation y'ᘁ f]
  rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]

omit [MonoidalLinear k B] in
/-- The morphism to the canonical algebra is additive in the morphism of `B`. -/
theorem toCoend_add {x y : B} (f g : x ⊗ y ⟶ 𝟙_ B) :
    toCoend E X' h (f + g) = toCoend E X' h f + toCoend E X' h g := by
  have h1 : bend yᘁ (f + g) = bend yᘁ f + bend yᘁ g := by
    simp [bend]
  rw [toCoend, h1, emap_add_left hE, Preadditive.add_comp, toCoend, toCoend]

/-- Every morphism of values of `E` to the canonical algebra comes from a morphism of `B`, if the
morphisms between values of `E` are sums of values of `E`. -/
theorem toCoend_surjective [Fintype ι]
    (hf : ∀ {x x' y y' : B} (g : E.obj (x, y) ⟶ E.obj (x', y')),
      g ∈ AddSubgroup.closure {g | ∃ a b, emap E a b = g}) {x y : B} :
    Function.Surjective (toCoend E X' h (x := x) (y := y)) := by
  let T : (x ⊗ y ⟶ 𝟙_ B) →+ (E.obj (x, y) ⟶ coendObj E X X') :=
    AddMonoidHom.mk' (toCoend E X' h) (toCoend_add X' hE h)
  intro g
  change g ∈ T.range
  rw [← Category.comp_id g, ← prj_inj_total E X X', Preadditive.comp_sum]
  refine sum_mem fun i _ => ?_
  rw [← Category.assoc]
  have h0 := hf (g ≫ prj E X X' i)
  generalize g ≫ prj E X X' i = u at h0 ⊢
  induction h0 using AddSubgroup.closure_induction with
  | mem _ h1 =>
    obtain ⟨a, b, h1⟩ := h1
    rw [← h1, ← iota_family X' hE h i, tensorHom_comp_iota X' hE h]
    exact ⟨_, rfl⟩
  | zero => exact zero_comp (f := inj E X X' i) ▸ zero_mem _
  | add u v _ _ h1 h2 => exact Preadditive.add_comp _ _ _ u v (inj E X X' i) ▸ add_mem h1 h2
  | neg u _ h1 => exact Preadditive.neg_comp u (inj E X X' i) ▸ neg_mem h1

/-- Different morphisms of `B` give different morphisms to the canonical algebra, if the values of
`E` at two nonzero morphisms are not zero. -/
theorem toCoend_injective
    (hf : ∀ {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y'), emap E a b = 0 → a = 0 ∨ b = 0) {x y : B} :
    Function.Injective (toCoend E X' h (x := x) (y := y)) := by
  let T : (x ⊗ y ⟶ 𝟙_ B) →+ (E.obj (x, y) ⟶ coendObj E X X') :=
    AddMonoidHom.mk' (toCoend E X' h) (toCoend_add X' hE h)
  refine (injective_iff_map_eq_zero T).2 fun f h1 => ?_
  have h1 : toCoend E X' h f = 0 := h1
  obtain ⟨D⟩ := h.decomp y
  have h2 (j) : (𝟙 x ⊗ₘ D.ι j) ≫ f = 0 := by
    have h3 := toCoend_natural X' hE h (𝟙 x) (D.ι j) f
    rw [h1, comp_zero, ← bend_tensorHom_id_comp_evaluation (X' (D.idx j)) ((𝟙 x ⊗ₘ D.ι j) ≫ f),
      ← tensorHom_comp_iota X' hE h, iota_family X' hE h] at h3
    have h4 := h3 =≫ prj E X X' (D.idx j)
    rw [Category.assoc, biproduct.ι_π_self, Category.comp_id, zero_comp] at h4
    rw [← bend_tensorHom_id_comp_evaluation (X' (D.idx j)) ((𝟙 x ⊗ₘ D.ι j) ≫ f)]
    obtain h5 | h5 := hf _ _ h4
    · rw [h5, MonoidalPreadditive.zero_tensor, zero_comp]
    · rw [h5, MonoidalPreadditive.tensor_zero, zero_comp]
  calc f = (𝟙 x ⊗ₘ 𝟙 y) ≫ f := by simp
    _ = ∑ j, (𝟙 x ⊗ₘ D.π j) ≫ (𝟙 x ⊗ₘ D.ι j) ≫ f := by
      rw [← D.total, tensor_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by
        rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h2, comp_zero]

end Coend

section Algebra

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B] [RightRigidCategory B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P] {E : B × B ⥤ P} [E.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')] (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)

include hE

omit [BraidedCategory B] [MonoidalPreadditive P] [Fintype ι] in
/-- The unit of the canonical algebra. -/
theorem ε_comp_toCoend : ε E ≫ toCoend E X' h (λ_ (𝟙_ B)).hom = one E X' h := by
  have h1 := tensorHom_comp_iota X' hE h (𝟙 (𝟙_ B)) (𝟙 (𝟙_ B))
  rw [emap_id, Category.id_comp, id_tensorHom_id, Category.id_comp] at h1
  rw [one, h1, MonoidalCategory.unitors_equal]
  rfl

/-- The multiplication of the canonical algebra: the product of the morphisms of `B`, after the
inverse braiding has brought the variables together. -/
theorem toCoend_tensorHom_mul {x x' y y' : B} (f : x ⊗ y ⟶ 𝟙_ B) (g : x' ⊗ y' ⟶ 𝟙_ B) :
    (toCoend E X' h f ⊗ₘ toCoend E X' h g) ≫ mul E X' h =
      μ E (x, y) (x', y') ≫ toCoend E X' h ((@tensorμ B _ _ (reverseBraiding B) x x' y y') ≫
        (f ⊗ₘ g) ≫ (λ_ (𝟙_ B)).hom) := by
  have h1 : (emap E (bend yᘁ f) (𝟙 y) ⊗ₘ emap E (bend y'ᘁ g) (𝟙 y')) ≫ μ E (yᘁ, y) (y'ᘁ, y') =
      μ E (x, y) (x', y') ≫ emap E (bend yᘁ f ⊗ₘ bend y'ᘁ g) (𝟙 y ⊗ₘ 𝟙 y') :=
    μ_natural E (Prod.mkHom (bend yᘁ f) (𝟙 y)) (Prod.mkHom (bend y'ᘁ g) (𝟙 y'))
  have h2 := @tensorμ_natural B _ _ (reverseBraiding B) _ _ _ _ _ _ _ _ (bend yᘁ f) (bend y'ᘁ g)
    (𝟙 y) (𝟙 y')
  rw [toCoend, toCoend, ← tensorHom_comp_tensorHom_assoc, iota_tensorHom_iota_mul X' hE h, mulIota,
    reassoc_of% h1, emap_comp_assoc, Category.comp_id, id_tensorHom_id, Category.id_comp,
    tensorHom_comp_iota X' hE h]
  congr 2
  calc ((bend yᘁ f ⊗ₘ bend y'ᘁ g) ⊗ₘ (β_ y y').hom) ≫ ε_ (y' ⊗ y) (yᘁ ⊗ y'ᘁ)
      = ((bend yᘁ f ⊗ₘ bend y'ᘁ g) ⊗ₘ (𝟙 y ⊗ₘ 𝟙 y')) ≫
          (𝟙 (yᘁ ⊗ y'ᘁ) ⊗ₘ (β_ y y').hom) ≫ ε_ (y' ⊗ y) (yᘁ ⊗ y'ᘁ) := by
        rw [tensorHom_comp_tensorHom_assoc, Category.comp_id, id_tensorHom_id, Category.id_comp]
    _ = _ := by
        rw [tensorHom_braiding_comp_evaluation, reassoc_of% h2, tensorHom_comp_tensorHom_assoc,
          bend_tensorHom_id_comp_evaluation, bend_tensorHom_id_comp_evaluation]

end Algebra

end Published3.GluingAlgebra
