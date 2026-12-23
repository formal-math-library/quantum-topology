import Canon.Lemmas.Bimod.GradedCopairing
import Canon.Lemmas.Bimod.Splitting

/-!
# Parts of degree `1` of a tensor product of bimodules over a strongly graded algebra

Let `γ` be a grading of a linear monoidal category by a finite group `G` and `A` an algebra
with a central normalised copairing `b` whose parts satisfy `μ(b_j) = η / |G|` for every `j`
(`TensorCat.Grading.copairing_proj_mul`). For bimodules `M`, `N` the part of degree `1` of
`M ⊗_A N` is the tensor product of the parts of degree `1`, up to the part of degree `1` of
the copairing.
-/

universe w x v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

namespace Grading

variable {G : Type x} [Group G] [DecidableEq G] [Fintype G]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] (γ : Grading G C)

/-- The part of degree `g` of a tensor product is the sum of the tensor products of the parts
of degrees `a` and `a⁻¹ * g`. -/
theorem proj_tensor (g : G) (X Y : C) :
    γ.proj g (X ⊗ Y) = ∑ a, (γ.proj a X ⊗ₘ γ.proj (a⁻¹ * g) Y) := by
  calc γ.proj g (X ⊗ Y) = (∑ a, γ.proj a X) ▷ Y ≫ γ.proj g (X ⊗ Y) := by
        rw [γ.sum_proj, id_whiskerRight, Category.id_comp]
    _ = ∑ a, (γ.proj a X ⊗ₘ γ.proj (a⁻¹ * g) Y) := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun a _ => γ.whiskerRight_proj_comp_proj a g X Y

end Grading

end TensorCat

namespace BimodCatB

open TensorCat

section Copairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C}

/-- For the copairing `1 ⊗ 1`, the morphism `m ↦ ∑ m b' ⊗ b''` is `m ↦ m ⊗ 1`. -/
theorem coactRight_one_tensor_one (M : BimodCatB A) :
    coactRight ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) M = (ρ_ M.X).inv ≫ M.X ◁ η[A.X] := by
  have h : M.X ◁ η[A.X] ≫ M.actRight = (ρ_ M.X).hom := BimodCatB.actRight_one M
  calc coactRight ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) M
      = (ρ_ M.X).inv ≫ M.X ◁ (λ_ (𝟙_ C)).inv ≫ (α_ M.X (𝟙_ C) (𝟙_ C)).inv ≫
          (M.X ◁ η[A.X]) ▷ 𝟙_ C ≫ ((M.X ⊗ A.X) ◁ η[A.X] ≫ M.actRight ▷ A.X) := by
        simp only [coactRight, MonoidalCategory.tensorHom_def]
        monoidal
    _ = (ρ_ M.X).inv ≫ M.X ◁ (λ_ (𝟙_ C)).inv ≫ (α_ M.X (𝟙_ C) (𝟙_ C)).inv ≫
          (M.X ◁ η[A.X]) ▷ 𝟙_ C ≫ (M.actRight ▷ 𝟙_ C ≫ M.X ◁ η[A.X]) := by
        rw [whisker_exchange]
    _ = (ρ_ M.X).inv ≫ M.X ◁ (λ_ (𝟙_ C)).inv ≫ (α_ M.X (𝟙_ C) (𝟙_ C)).inv ≫
          (M.X ◁ η[A.X] ≫ M.actRight) ▷ 𝟙_ C ≫ M.X ◁ η[A.X] := by
        monoidal
    _ = (ρ_ M.X).inv ≫ M.X ◁ η[A.X] := by
        rw [h]
        monoidal

/-- For the copairing `1 ⊗ 1`, the morphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` is the identity. -/
theorem splitAux_one_tensor_one (M N : BimodCatB A) :
    splitAux ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) M N = 𝟙 (M.X ⊗ N.X) := by
  have h : η[A.X] ▷ N.X ≫ N.actLeft = (λ_ N.X).hom := BimodCatB.one_actLeft N
  calc splitAux ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) M N
      = (ρ_ M.X).inv ▷ N.X ≫ (α_ M.X (𝟙_ C) N.X).hom ≫ M.X ◁ (η[A.X] ▷ N.X ≫ N.actLeft) := by
        simp only [splitAux, coactRight_one_tensor_one]
        monoidal
    _ = 𝟙 (M.X ⊗ N.X) := by
        rw [h]
        monoidal

/-- The morphism `m ↦ ∑ m b' ⊗ b''` for the copairing `∑ b' ⊗ q(b'')`. -/
theorem coactRight_comp_whiskerLeft (b : 𝟙_ C ⟶ A.X ⊗ A.X) (q : A.X ⟶ A.X) (M : BimodCatB A) :
    coactRight (b ≫ A.X ◁ q) M = coactRight b M ≫ M.X ◁ q := by
  calc coactRight (b ≫ A.X ◁ q) M
      = (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫
          ((M.X ⊗ A.X) ◁ q ≫ M.actRight ▷ A.X) := by
        simp only [coactRight]
        monoidal
    _ = (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫
          (M.actRight ▷ A.X ≫ M.X ◁ q) := by
        rw [whisker_exchange]
    _ = coactRight b M ≫ M.X ◁ q := by
        simp only [coactRight, Category.assoc]

/-- The morphism `m ↦ ∑ m b' ⊗ b''` followed by the right action is `m ↦ m μ(b)`. -/
theorem coactRight_actRight' (b : 𝟙_ C ⟶ A.X ⊗ A.X) (M : BimodCatB A) :
    coactRight b M ≫ M.actRight = (ρ_ M.X).inv ≫ M.X ◁ (b ≫ μ[A.X]) ≫ M.actRight := by
  have h := BimodCatB.right_assoc M
  calc coactRight b M ≫ M.actRight
      = (ρ_ M.X).inv ≫ M.X ◁ b ≫ ((α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X ≫ M.actRight) := by
        simp only [coactRight, Category.assoc]
    _ = (ρ_ M.X).inv ≫ M.X ◁ (b ≫ μ[A.X]) ≫ M.actRight := by
        rw [← h, whiskerLeft_comp, Category.assoc]

end Copairing

section Graded

variable {G : Type x} [Group G] [DecidableEq G] [Fintype G]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] (γ : Grading G C) {A : Mon C} (b : 𝟙_ C ⟶ A.X ⊗ A.X)

omit [Fintype G] in
/-- For `m` of degree `a`, the part of `∑ m b' ⊗ b''` whose first factor has degree `g` is
`∑ m b' ⊗ b''` for the part of `b` whose first factor has degree `a⁻¹ * g`. -/
theorem proj_coactRight_proj (M : BimodCatB A) (a g : G) :
    γ.proj a M.X ≫ coactRight b M ≫ γ.proj g M.X ▷ A.X =
      γ.proj a M.X ≫ coactRight (b ≫ γ.proj (a⁻¹ * g) A.X ▷ A.X) M := by
  have h1 : M.actRight ▷ A.X ≫ γ.proj g M.X ▷ A.X =
      γ.proj g (M.X ⊗ A.X) ▷ A.X ≫ M.actRight ▷ A.X := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, γ.proj_naturality]
  have h2 : γ.proj a M.X ≫ (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv =
      (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫ (γ.proj a M.X ▷ A.X) ▷ A.X := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  have h3 : (γ.proj a M.X ▷ A.X) ▷ A.X ≫ γ.proj g (M.X ⊗ A.X) ▷ A.X =
      (γ.proj a M.X ▷ A.X) ▷ A.X ≫ (M.X ◁ γ.proj (a⁻¹ * g) A.X) ▷ A.X := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, γ.whiskerRight_proj_comp_proj,
      MonoidalCategory.tensorHom_def]
  calc γ.proj a M.X ≫ coactRight b M ≫ γ.proj g M.X ▷ A.X
      = (γ.proj a M.X ≫ (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv) ≫
          (M.actRight ▷ A.X ≫ γ.proj g M.X ▷ A.X) := by
        simp only [coactRight, Category.assoc]
    _ = (ρ_ M.X).inv ≫ M.X ◁ b ≫ (α_ M.X A.X A.X).inv ≫
          ((γ.proj a M.X ▷ A.X) ▷ A.X ≫ γ.proj g (M.X ⊗ A.X) ▷ A.X) ≫ M.actRight ▷ A.X := by
        rw [h1, h2]
        simp only [Category.assoc]
    _ = (ρ_ M.X).inv ≫ (M.X ◁ b ≫ γ.proj a M.X ▷ (A.X ⊗ A.X)) ≫
          M.X ◁ (γ.proj (a⁻¹ * g) A.X ▷ A.X) ≫ (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X := by
        rw [h3]
        monoidal
    _ = (ρ_ M.X).inv ≫ (γ.proj a M.X ▷ 𝟙_ C ≫ M.X ◁ b) ≫
          M.X ◁ (γ.proj (a⁻¹ * g) A.X ▷ A.X) ≫ (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X := by
        rw [whisker_exchange]
    _ = γ.proj a M.X ≫ coactRight (b ≫ γ.proj (a⁻¹ * g) A.X ▷ A.X) M := by
        simp only [coactRight]
        monoidal

omit [Fintype G] in
/-- For `m` of degree `a`, the part of `∑ m b' ⊗ b'' n` whose first factor has degree `g` is
`∑ m b' ⊗ b'' n` for the part of `b` whose first factor has degree `a⁻¹ * g`. -/
theorem proj_whiskerRight_splitAux_proj (M N : BimodCatB A) (a g : G) :
    γ.proj a M.X ▷ N.X ≫ splitAux b M N ≫ γ.proj g M.X ▷ N.X =
      γ.proj a M.X ▷ N.X ≫ splitAux (b ≫ γ.proj (a⁻¹ * g) A.X ▷ A.X) M N := by
  calc γ.proj a M.X ▷ N.X ≫ splitAux b M N ≫ γ.proj g M.X ▷ N.X
      = γ.proj a M.X ▷ N.X ≫ coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫
          (M.X ◁ N.actLeft ≫ γ.proj g M.X ▷ N.X) := by
        simp only [splitAux, Category.assoc]
    _ = γ.proj a M.X ▷ N.X ≫ coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫
          (γ.proj g M.X ▷ (A.X ⊗ N.X) ≫ M.X ◁ N.actLeft) := by
        rw [whisker_exchange]
    _ = (γ.proj a M.X ≫ coactRight b M ≫ γ.proj g M.X ▷ A.X) ▷ N.X ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        monoidal
    _ = γ.proj a M.X ▷ N.X ≫ splitAux (b ≫ γ.proj (a⁻¹ * g) A.X ▷ A.X) M N := by
        rw [proj_coactRight_proj]
        simp only [splitAux, comp_whiskerRight, Category.assoc]

omit [Fintype G] in
/-- For `n` of degree `j`, the part of `∑ m b' ⊗ b'' n` whose second factor has degree `g` is
`∑ m b' ⊗ b'' n` for the part of `b` whose second factor has degree `g * j⁻¹`. -/
theorem whiskerLeft_proj_splitAux_proj (M N : BimodCatB A) (j g : G) :
    M.X ◁ γ.proj j N.X ≫ splitAux b M N ≫ M.X ◁ γ.proj g N.X =
      M.X ◁ γ.proj j N.X ≫ splitAux (b ≫ A.X ◁ γ.proj (g * j⁻¹) A.X) M N := by
  have h1 : A.X ◁ γ.proj j N.X ≫ N.actLeft ≫ γ.proj g N.X =
      γ.proj (g * j⁻¹) A.X ▷ N.X ≫ A.X ◁ γ.proj j N.X ≫ N.actLeft := by
    rw [← γ.proj_naturality, ← Category.assoc, γ.whiskerLeft_proj_comp_proj,
      MonoidalCategory.tensorHom_def, Category.assoc]
  calc M.X ◁ γ.proj j N.X ≫ splitAux b M N ≫ M.X ◁ γ.proj g N.X
      = (M.X ◁ γ.proj j N.X ≫ coactRight b M ▷ N.X) ≫ (α_ M.X A.X N.X).hom ≫
          M.X ◁ (N.actLeft ≫ γ.proj g N.X) := by
        simp only [splitAux, whiskerLeft_comp, Category.assoc]
    _ = (coactRight b M ▷ N.X ≫ (M.X ⊗ A.X) ◁ γ.proj j N.X) ≫ (α_ M.X A.X N.X).hom ≫
          M.X ◁ (N.actLeft ≫ γ.proj g N.X) := by
        rw [whisker_exchange]
    _ = coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫
          M.X ◁ (A.X ◁ γ.proj j N.X ≫ N.actLeft ≫ γ.proj g N.X) := by
        monoidal
    _ = coactRight b M ▷ N.X ≫ (α_ M.X A.X N.X).hom ≫
          M.X ◁ (γ.proj (g * j⁻¹) A.X ▷ N.X ≫ A.X ◁ γ.proj j N.X ≫ N.actLeft) := by
        rw [h1]
    _ = (coactRight b M ≫ M.X ◁ γ.proj (g * j⁻¹) A.X) ▷ N.X ≫
          ((M.X ⊗ A.X) ◁ γ.proj j N.X) ≫ (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        monoidal
    _ = (coactRight (b ≫ A.X ◁ γ.proj (g * j⁻¹) A.X) M ▷ N.X ≫
          (M.X ⊗ A.X) ◁ γ.proj j N.X) ≫ (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        rw [coactRight_comp_whiskerLeft, Category.assoc]
    _ = (M.X ◁ γ.proj j N.X ≫ coactRight (b ≫ A.X ◁ γ.proj (g * j⁻¹) A.X) M ▷ N.X) ≫
          (α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft := by
        rw [whisker_exchange]
    _ = M.X ◁ γ.proj j N.X ≫ splitAux (b ≫ A.X ◁ γ.proj (g * j⁻¹) A.X) M N := by
        simp only [splitAux, Category.assoc]

end Graded

section Tensor

variable {k : Type w} [Field k] {G : Type x} [Group G] [DecidableEq G] [Fintype G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (γ : Grading G C) {A : Mon C} (b : 𝟙_ C ⟶ A.X ⊗ A.X)

omit [Field k] [Linear k C] [MonoidalLinear k C] [Preadditive C] [MonoidalPreadditive C] in
/-- The morphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` followed by the projection onto the tensor product
over `A` is `m ⊗ n ↦ m μ(b) ⊗_A n`. -/
theorem splitAux_π' (M N : BimodCatB A) :
    splitAux b M N ≫ π M N =
      ((ρ_ M.X).inv ≫ M.X ◁ (b ≫ μ[A.X]) ≫ M.actRight) ▷ N.X ≫ π M N := by
  have h := BimodCatB.right_assoc M
  calc splitAux b M N ≫ π M N
      = coactRight b M ▷ N.X ≫ ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft ≫ π M N) := by
        simp only [splitAux, Category.assoc]
    _ = ((ρ_ M.X).inv ≫ M.X ◁ b ≫ ((α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X ≫ M.actRight)) ▷
          N.X ≫ π M N := by
        rw [← condition]
        simp only [coactRight, comp_whiskerRight, Category.assoc]
    _ = ((ρ_ M.X).inv ≫ M.X ◁ (b ≫ μ[A.X]) ≫ M.actRight) ▷ N.X ≫ π M N := by
        rw [← h, whiskerLeft_comp, Category.assoc]

omit [Fintype G] [DecidableEq G] [Group G] in
/-- For a copairing with `μ(b) = c η`, the morphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` followed by the
projection onto the tensor product over `A` is `c` times the projection. -/
theorem splitAux_π_of_mul_eq_smul {c : k} (hb : b ≫ μ[A.X] = c • η[A.X]) (M N : BimodCatB A) :
    splitAux b M N ≫ π M N = c • π M N := by
  have h : M.X ◁ η[A.X] ≫ M.actRight = (ρ_ M.X).hom := BimodCatB.actRight_one M
  rw [splitAux_π', hb, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, h,
    Iso.inv_hom_id, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp]

omit [Fintype G] [DecidableEq G] [Group G] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `m ⊗ n ↦ ∑ m b' ⊗ b'' n` is linear in the copairing. -/
theorem splitAux_smul (c : k) (M N : BimodCatB A) :
    splitAux (c • b) M N = c • splitAux b M N := by
  simp only [splitAux, coactRight, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

omit [Fintype G] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- If the part `b₁` of the copairing is `c (1 ⊗ 1)`, then on elements of degree `1` the
part of `∑ m b' ⊗ b'' n` with both factors of degree `1` is `c (m ⊗ n)`. -/
theorem tensorHom_proj_one_splitAux {c : k}
    (hb₁ : b ≫ γ.proj 1 A.X ▷ A.X = c • ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])))
    (M N : BimodCatB A) :
    (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ splitAux b M N ≫ (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) =
      c • (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) := by
  have hQ : γ.proj 1 N.X ≫ γ.proj 1 N.X = γ.proj 1 N.X := by
    rw [γ.proj_comp_proj, if_pos rfl]
  calc (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ splitAux b M N ≫ (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X)
      = (M.X ◁ γ.proj 1 N.X ≫ γ.proj 1 M.X ▷ N.X) ≫ splitAux b M N ≫
          (γ.proj 1 M.X ▷ N.X ≫ M.X ◁ γ.proj 1 N.X) := by
        rw [← MonoidalCategory.tensorHom_def', ← MonoidalCategory.tensorHom_def]
    _ = M.X ◁ γ.proj 1 N.X ≫ (γ.proj 1 M.X ▷ N.X ≫ splitAux b M N ≫ γ.proj 1 M.X ▷ N.X) ≫
          M.X ◁ γ.proj 1 N.X := by
        simp only [Category.assoc]
    _ = M.X ◁ γ.proj 1 N.X ≫ (γ.proj 1 M.X ▷ N.X ≫ (c • 𝟙 (M.X ⊗ N.X))) ≫
          M.X ◁ γ.proj 1 N.X := by
        rw [proj_whiskerRight_splitAux_proj, inv_one, _root_.mul_one, hb₁, splitAux_smul,
          splitAux_one_tensor_one]
    _ = c • (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) := by
        rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
          whisker_exchange_assoc, ← whiskerLeft_comp, hQ, MonoidalCategory.tensorHom_def]

omit [Fintype G] in
/-- If `μ(b_{a⁻¹}) = c η` for the part of the copairing whose first factor has degree `a⁻¹`,
then for `m` of degree `a` and `n` of degree `a⁻¹` the part of `∑ m b' ⊗ b'' n` with both
factors of degree `1` represents `c (m ⊗_A n)`. -/
theorem tensorHom_proj_splitAux_π {c : k} (a : G)
    (hb : b ≫ γ.proj a⁻¹ A.X ▷ A.X ≫ μ[A.X] = c • η[A.X]) (M N : BimodCatB A) :
    (γ.proj a M.X ⊗ₘ γ.proj a⁻¹ N.X) ≫ splitAux b M N ≫
        (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N =
      c • ((γ.proj a M.X ⊗ₘ γ.proj a⁻¹ N.X) ≫ π M N) := by
  have hb' : (b ≫ γ.proj a⁻¹ A.X ▷ A.X) ≫ A.X ◁ γ.proj (1 * a⁻¹⁻¹) A.X =
      b ≫ γ.proj a⁻¹ A.X ▷ A.X := by
    rw [γ.comp_whiskerRight_proj, _root_.one_mul, Category.assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, ← whiskerLeft_comp, γ.proj_comp_proj,
      if_pos rfl]
  calc (γ.proj a M.X ⊗ₘ γ.proj a⁻¹ N.X) ≫ splitAux b M N ≫
        (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N
      = (M.X ◁ γ.proj a⁻¹ N.X ≫ γ.proj a M.X ▷ N.X) ≫ splitAux b M N ≫
          (γ.proj 1 M.X ▷ N.X ≫ M.X ◁ γ.proj 1 N.X) ≫ π M N := by
        rw [← MonoidalCategory.tensorHom_def', ← MonoidalCategory.tensorHom_def]
    _ = M.X ◁ γ.proj a⁻¹ N.X ≫ (γ.proj a M.X ▷ N.X ≫ splitAux b M N ≫ γ.proj 1 M.X ▷ N.X) ≫
          M.X ◁ γ.proj 1 N.X ≫ π M N := by
        simp only [Category.assoc]
    _ = (M.X ◁ γ.proj a⁻¹ N.X ≫ γ.proj a M.X ▷ N.X) ≫
          splitAux (b ≫ γ.proj a⁻¹ A.X ▷ A.X) M N ≫ M.X ◁ γ.proj 1 N.X ≫ π M N := by
        rw [proj_whiskerRight_splitAux_proj, _root_.mul_one]
        simp only [Category.assoc]
    _ = γ.proj a M.X ▷ N.X ≫ (M.X ◁ γ.proj a⁻¹ N.X ≫
          splitAux (b ≫ γ.proj a⁻¹ A.X ▷ A.X) M N ≫ M.X ◁ γ.proj 1 N.X) ≫ π M N := by
        rw [whisker_exchange]
        simp only [Category.assoc]
    _ = γ.proj a M.X ▷ N.X ≫ M.X ◁ γ.proj a⁻¹ N.X ≫
          splitAux (b ≫ γ.proj a⁻¹ A.X ▷ A.X) M N ≫ π M N := by
        rw [whiskerLeft_proj_splitAux_proj, hb']
        simp only [Category.assoc]
    _ = c • ((γ.proj a M.X ⊗ₘ γ.proj a⁻¹ N.X) ≫ π M N) := by
        rw [splitAux_π_of_mul_eq_smul _ (by rw [Category.assoc]; exact hb),
          MonoidalCategory.tensorHom_def]
        simp only [Linear.comp_smul, Category.assoc]

/-- If `μ(b_j) = c η` for every part of the copairing, then on the part of degree `1` of
`M.X ⊗ N.X` the part of `∑ m b' ⊗ b'' n` with both factors of degree `1` represents
`c (m ⊗_A n)`. -/
theorem proj_one_splitAux_π {c : k}
    (hb : ∀ j : G, b ≫ γ.proj j A.X ▷ A.X ≫ μ[A.X] = c • η[A.X]) (M N : BimodCatB A) :
    γ.proj 1 (M.X ⊗ N.X) ≫ splitAux b M N ≫ (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N =
      c • (γ.proj 1 (M.X ⊗ N.X) ≫ π M N) := by
  rw [γ.proj_tensor 1, Preadditive.sum_comp, Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.mul_one]
  exact tensorHom_proj_splitAux_π γ b a (hb a⁻¹) M N

section Splitting

variable (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
  (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)

omit [Fintype G] in
/-- The tensor product of the parts of degree `1` of two bimodules embeds into the part of
degree `1` of their tensor product over `A`: the section of the projection, restricted to
the parts of degree `1`, is `c` times a retraction. -/
theorem tensorHom_proj_one_π_splitting {c : k}
    (hb₁ : b ≫ γ.proj 1 A.X ▷ A.X = c • ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])))
    (M N : BimodCatB A) :
    (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X ≫
        splitting b hc M N ≫ (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) =
      c • (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) := by
  have h1 : (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ γ.proj 1 (M.X ⊗ N.X) =
      γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X := by
    rw [γ.tensorHom_proj_comp_proj, if_pos (_root_.mul_one 1)]
  have hn : π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X = γ.proj 1 (M.X ⊗ N.X) ≫ π M N :=
    (γ.proj_naturality 1 (π M N)).symm
  calc (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X ≫
        splitting b hc M N ≫ (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X)
      = ((γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ γ.proj 1 (M.X ⊗ N.X)) ≫
          (π M N ≫ splitting b hc M N) ≫ (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) := by
        rw [← Category.assoc (π M N), hn]
        simp only [Category.assoc]
    _ = (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ splitAux b M N ≫
          (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) := by
        rw [h1, π_splitting]
    _ = c • (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) := tensorHom_proj_one_splitAux γ b hb₁ M N

/-- The part of degree `1` of the tensor product over `A` of two bimodules is covered by the
tensor product of their parts of degree `1`. -/
theorem proj_one_splitting_π {c : k}
    (hb : ∀ j : G, b ≫ γ.proj j A.X ▷ A.X ≫ μ[A.X] = c • η[A.X]) (M N : BimodCatB A) :
    γ.proj 1 (M ⊗ N : BimodCatB A).X ≫ splitting b hc M N ≫
        (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X =
      c • γ.proj 1 (M ⊗ N : BimodCatB A).X := by
  have hPP : γ.proj 1 (M ⊗ N : BimodCatB A).X ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X =
      γ.proj 1 (M ⊗ N : BimodCatB A).X := by
    rw [γ.proj_comp_proj, if_pos rfl]
  have hn : π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X = γ.proj 1 (M.X ⊗ N.X) ≫ π M N :=
    (γ.proj_naturality 1 (π M N)).symm
  rw [← cancel_epi (π M N)]
  calc π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X ≫ splitting b hc M N ≫
        (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X
      = γ.proj 1 (M.X ⊗ N.X) ≫ (π M N ≫ splitting b hc M N) ≫
          (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X := by
        rw [← Category.assoc (π M N), hn]
        simp only [Category.assoc]
    _ = (γ.proj 1 (M.X ⊗ N.X) ≫ splitAux b M N ≫ (γ.proj 1 M.X ⊗ₘ γ.proj 1 N.X) ≫ π M N) ≫
          γ.proj 1 (M ⊗ N : BimodCatB A).X := by
        rw [π_splitting]
        simp only [Category.assoc]
    _ = (c • (γ.proj 1 (M.X ⊗ N.X) ≫ π M N)) ≫ γ.proj 1 (M ⊗ N : BimodCatB A).X := by
        rw [proj_one_splitAux_π γ b hb M N]
    _ = π M N ≫ (c • γ.proj 1 (M ⊗ N : BimodCatB A).X) := by
        rw [← hn, Linear.smul_comp, Category.assoc, hPP, Linear.comp_smul]

end Splitting

end Tensor

end BimodCatB
