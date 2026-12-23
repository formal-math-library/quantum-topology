/-
Dimensions of algebras over an algebra whose part of degree one is the unit object.
-/
import Canon.Lemmas.CategoryTheory.PostcompTraceSum
import Canon.Lemmas.GaloisPresentation.Comultiplication
import Canon.Lemmas.FurtherProofs.StrongFrobenius.EquivalenceWeight
import Canon.Lemmas.FurtherProofs.StrongFrobenius.EquivariantObject
import Canon.Lemmas.FurtherProofs.StrongFrobenius.GradedSupport
import Canon.Lemmas.TensorCat.GradingEpi

/-!
# Algebras over an algebra whose part of degree one is the unit object

Let `C` be a fusion category with a faithful grading by a finite group whose component of degree `1`
has integral weights.  Let `A` be a connected special Frobenius algebra of `C` whose part of degree
`1` is the unit object, and `f : A ⟶ B` a morphism to a separable algebra such that only the
multiples of the unit of `B` commute with `A`.  Then `FPdim(C)² FPdim(A) / FPdim(B)` is an algebraic
integer (`isIntegral_sq_mul_FPdim_div_FPdim`).

Indeed the parts of `A` are invertible objects, indexed by the subgroup `H` of the degrees of `A`,
and multiplication through `f` (`mulIso`) is an action of `H` on the regular `B`-module that fixes
only the multiples of the identity.
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Module TensorCat

open scoped MonObj

universe w v u

section Iso

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {A B : Mon C} (f : A ⟶ B)
  {Z : C} {i : Z ⟶ A.X} {r : A.X ⟶ Z} {w : 𝟙_ C ⟶ A.X ⊗ A.X} {t : k}

/-- The morphism `b ↦ t⁻¹ r(w') ⊗ f(w'') b`. -/
def invMul (r : A.X ⟶ Z) (w : 𝟙_ C ⟶ A.X ⊗ A.X) (t : k) : B.X ⟶ Z ⊗ B.X :=
  (λ_ B.X).inv ≫ (t⁻¹ • (w ≫ (r ⊗ₘ f.hom))) ▷ B.X ≫ (α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- `b ↦ c' ⊗ c'' b` after `x ⊗ b ↦ e(x) b` is determined by `x ↦ c' ⊗ c'' e(x)`. -/
theorem whiskerRight_mul_comp (e : Z ⟶ B.X) (c : 𝟙_ C ⟶ Z ⊗ B.X) :
    (e ▷ B.X ≫ μ[B.X]) ≫ (λ_ B.X).inv ≫ c ▷ B.X ≫ (α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X] =
      (e ≫ (λ_ B.X).inv ≫ c ▷ B.X ≫ (α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X]) ▷ B.X ≫
        (α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X] := by
  have h1 : μ[B.X] ≫ (λ_ B.X).inv ≫ c ▷ B.X = (λ_ (B.X ⊗ B.X)).inv ≫ c ▷ (B.X ⊗ B.X) ≫
      (Z ⊗ B.X) ◁ μ[B.X] := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% h1, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_assoc]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The morphism `x ↦ r(w') ⊗ f(w'') f(x)` is `x ↦ w' ⊗ w'' x` followed by `r ⊗ f`. -/
theorem comp_elemMul (r : A.X ⟶ Z) (w : 𝟙_ C ⟶ A.X ⊗ A.X) :
    f.hom ≫ (λ_ B.X).inv ≫ (w ≫ (r ⊗ₘ f.hom)) ▷ B.X ≫ (α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X] =
      elemMul w ≫ (r ⊗ₘ f.hom) := by
  have h1 : 𝟙_ C ◁ f.hom ≫ (w ≫ (r ⊗ₘ f.hom)) ▷ B.X = w ▷ A.X ≫ ((r ⊗ₘ f.hom) ⊗ₘ f.hom) := by
    rw [comp_whiskerRight, whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def']
  have h2 : (r ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ Z ◁ μ[B.X] = A.X ◁ μ[A.X] ≫ (r ⊗ₘ f.hom) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, IsMonHom.mul_hom]
  rw [leftUnitor_inv_naturality_assoc, reassoc_of% h1, associator_naturality_assoc, h2, elemMul]
  simp only [Category.assoc]

/-- The morphism `x ⊗ b ↦ f(x) b` followed by `b ↦ t⁻¹ r(w') ⊗ f(w'') b` is the identity, if
`w' ⊗ w'' x = t x ⊗ 1` on `Z`. -/
theorem mul_invMul (hir : i ≫ r = 𝟙 Z) (ht : t ≠ 0)
    (h : i ≫ elemMul w = t • (i ≫ (ρ_ A.X).inv ≫ A.X ◁ η[A.X])) :
    ((i ≫ f.hom) ▷ B.X ≫ μ[B.X]) ≫ invMul k f r w t = 𝟙 (Z ⊗ B.X) := by
  have h1 : (i ≫ f.hom) ≫ (λ_ B.X).inv ≫ (t⁻¹ • (w ≫ (r ⊗ₘ f.hom))) ▷ B.X ≫
      (α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X] = (ρ_ Z).inv ≫ Z ◁ η[B.X] := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      Category.assoc, comp_elemMul, ← Category.assoc, h, Linear.smul_comp, smul_smul,
      inv_mul_cancel₀ ht, one_smul, Category.assoc, Category.assoc,
      ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      IsMonHom.one_hom, MonoidalCategory.tensorHom_def, ← rightUnitor_inv_naturality_assoc,
      reassoc_of% hir]
  rw [invMul, whiskerRight_mul_comp, h1, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
  monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The morphism `b ↦ t⁻¹ r(w') ⊗ f(w'') b` followed by `x ⊗ b ↦ f(x) b` is the identity, if
`w' w'' = t`. -/
theorem invMul_mul (hri : w ≫ (r ≫ i) ▷ A.X = w) (ht : t ≠ 0) (h : w ≫ μ[A.X] = t • η[A.X]) :
    invMul k f r w t ≫ (i ≫ f.hom) ▷ B.X ≫ μ[B.X] = 𝟙 B.X := by
  have h1 : (w ≫ (r ⊗ₘ f.hom)) ≫ (i ≫ f.hom) ▷ B.X ≫ μ[B.X] = t • η[B.X] := by
    calc (w ≫ (r ⊗ₘ f.hom)) ≫ (i ≫ f.hom) ▷ B.X ≫ μ[B.X]
        = (w ≫ (r ≫ i) ▷ A.X) ≫ (f.hom ⊗ₘ f.hom) ≫ μ[B.X] := by
          simp only [Category.assoc, ← MonoidalCategory.tensorHom_id,
            MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
      _ = t • η[B.X] := by
          rw [hri, ← IsMonHom.mul_hom, ← Category.assoc, h, Linear.smul_comp, IsMonHom.one_hom]
  have h2 : (α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X] ≫ (i ≫ f.hom) ▷ B.X ≫ μ[B.X] =
      ((i ≫ f.hom) ▷ B.X ≫ μ[B.X]) ▷ B.X ≫ μ[B.X] := by
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← MonObj.mul_assoc]
    simp only [comp_whiskerRight, Category.assoc]
  simp only [invMul, Category.assoc]
  rw [h2, ← comp_whiskerRight_assoc, Linear.smul_comp, h1, smul_smul, inv_mul_cancel₀ ht, one_smul,
    MonObj.one_mul, Iso.inv_hom_id]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Multiplying by a product is multiplying twice. -/
theorem tensorHom_mul_whiskerRight_mul {Z' : C} (e : Z ⟶ B.X) (e' : Z' ⟶ B.X) :
    (α_ Z Z' B.X).inv ≫ ((e ⊗ₘ e') ≫ μ[B.X]) ▷ B.X ≫ μ[B.X] =
      Z ◁ (e' ▷ B.X ≫ μ[B.X]) ≫ e ▷ B.X ≫ μ[B.X] := by
  rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc,
    ← MonoidalCategory.tensorHom_id (e ⊗ₘ e'), associator_naturality_assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_def_assoc, whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]

variable {k f} in
/-- Multiplication from the left through `f` as an isomorphism `Z ⊙ B ≅ B` of right modules. -/
def mulIso (hir : i ≫ r = 𝟙 Z) (hri : w ≫ (r ≫ i) ▷ A.X = w) (ht : t ≠ 0)
    (h : i ≫ elemMul w = t • (i ≫ (ρ_ A.X).inv ≫ A.X ◁ η[A.X])) (hw : w ≫ μ[A.X] = t • η[A.X]) :
    Z ⊙ₗ RightMod.regular B.X ≅ RightMod.regular B.X :=
  RightMod.isoMk (M := Z ⊙ₗ RightMod.regular B.X)
    ⟨(i ≫ f.hom) ▷ B.X ≫ μ[B.X], invMul k f r w t, mul_invMul k f hir ht h,
      invMul_mul k f hri ht hw⟩
    (by
      change ((α_ Z B.X B.X).hom ≫ Z ◁ μ[B.X]) ≫ (i ≫ f.hom) ▷ B.X ≫ μ[B.X] =
        ((i ≫ f.hom) ▷ B.X ≫ μ[B.X]) ▷ B.X ≫ μ[B.X]
      rw [Category.assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc,
        ← MonObj.mul_assoc]
      simp only [comp_whiskerRight, Category.assoc])

end Iso

section Graded

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type} [Group G]
  [DecidableEq G] (γ : Grading G C) {A : Mon C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Right multiplication by `1 ⊗ 1` is `x ↦ x ⊗ 1`. -/
theorem mulElem_unit_unit :
    mulElem ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) = (ρ_ A.X).inv ≫ A.X ◁ η[A.X] := by
  rw [mulElem, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
  monoidal

/-- Let the part of degree `1` of `b` be `t • 1 ⊗ 1`.  Then `b_h' ⊗ b_h'' x = t x ⊗ 1` for `x` of
degree `h`. -/
theorem proj_comp_elemMul {b : 𝟙_ C ⟶ A.X ⊗ A.X} (hb : elemMul b = mulElem b) {t : k}
    (hb1 : b ≫ γ.proj 1 A.X ▷ A.X = t • ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X]))) (h : G) :
    γ.proj h A.X ≫ elemMul (b ≫ γ.proj h A.X ▷ A.X) =
      t • (γ.proj h A.X ≫ (ρ_ A.X).inv ≫ A.X ◁ η[A.X]) := by
  have h1 := γ.proj_comp_mulElem_eq_of_central hb h 1
  rw [mul_one] at h1
  have h2 : mulElem (t • ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X]))) =
      t • mulElem ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])) := by
    rw [mulElem, mulElem, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rw [← h1, hb1, h2, mulElem_unit_unit, Linear.comp_smul]

end Graded

section Weight

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type max u v} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] {G : Type} [Group G]
  [Finite G] (γ : Grading G C) {A B : Mon C}

/-- Let `C` be a fusion category with a faithful grading by a finite group whose component of
degree `1` has integral weights, `A` a connected algebra of `C` with a central copairing `b` such
that `μ(b) = η`, whose part of degree `1` is the unit object, and `f : A ⟶ B` a morphism to a
separable algebra such that only the multiples of the unit of `B` commute with `A`.  Then
`FPdim(C)² FPdim(A) / FPdim(B)` is an algebraic integer. -/
theorem isIntegral_sq_mul_FPdim_div_FPdim [DecidableEq G] (hγ : γ.IsFaithful)
    [IsFusion k (γ.component 1).FullSubcategory]
    (hC : HasIntegralWeights k (γ.component 1).FullSubcategory)
    (hA : finrank k (𝟙_ C ⟶ A.X) = 1) {b : 𝟙_ C ⟶ A.X ⊗ A.X} (hb : elemMul b = mulElem b)
    (hμ : b ≫ μ[A.X] = η[A.X]) {ε₀ : A.X ⟶ 𝟙_ C} (hε : η[A.X] ≫ ε₀ = 𝟙 (𝟙_ C))
    (h1 : γ.proj 1 A.X = ε₀ ≫ η[A.X]) (f : A ⟶ B) (hB : IsSeparableAlgebra B.X)
    (hB0 : ¬ IsZero B.X)
    (hf : ∀ z : 𝟙_ C ⟶ B.X, (λ_ A.X).inv ≫ (z ⊗ₘ f.hom) ≫ μ[B.X] =
      (ρ_ A.X).inv ≫ (f.hom ⊗ₘ z) ≫ μ[B.X] → ∃ c : k, z = c • η[B.X]) :
    _root_.IsIntegral ℤ (FPdimCat k C ^ 2 * FPdim A.X / FPdim B.X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  obtain ⟨H, hH, hH0, hHμ⟩ := exists_subgroup_copairing γ hA hb hμ
  have hb1 := γ.copairing_proj_one_of_mul_eq_smul hε h1 b (hHμ 1 H.one_mem)
  have hidem : ∀ h, γ.proj h A.X ≫ γ.proj h A.X = γ.proj h A.X := fun h => by
    rw [γ.proj_comp_proj, if_pos rfl]
  choose X i r hir hri using fun h : H =>
    IsIdempotentComplete.idempotents_split A.X (γ.proj h A.X) (hidem h)
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  have hsum : ∑ h, r h ≫ i h = 𝟙 A.X := by
    rw [← γ.sum_proj A.X]
    exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun g hg => not_not.1 fun hg0 =>
      hg ⟨⟨g, (hH g).2 hg0⟩, rfl⟩) hri
  have hdeg : ∀ h : H, γ.component (h : G) (X h) := fun h =>
    γ.of_splitting_proj (i h) (r h) (hir h) (hri h)
  -- the action of the group on the regular module
  have := RightMod.actionLinear k B.X
  have := RightMod.isFiniteAbelian_of_isSeparableAlgebra k hB
  have := RightMod.isSemisimple_of_isSeparableAlgebra k hB
  have hfin : Finite (SimpleClass (RightMod B.X)) := SimpleClass.finite_of_isFiniteAbelian k _
  let m := RightMod.regular B.X
  let a : ∀ h : H, X h ⊙ₗ m ≅ m := fun h =>
    mulIso (f := f) (hir h) (w := b ≫ γ.proj h A.X ▷ A.X) (t := (Nat.card H : k)⁻¹) (by
      rw [hri, Category.assoc, ← comp_whiskerRight, hidem]) (inv_ne_zero hH0) (by
      have h2 := congrArg (i h ≫ ·) (proj_comp_elemMul k γ hb hb1 (h : G))
      simp only [← hri, Linear.comp_smul, Category.assoc, reassoc_of% hir h] at h2
      simpa only [hri] using h2) (by
      rw [Category.assoc, hHμ h h.2])
  let μ' : ∀ g h : H, X g ⊗ X h ⟶ X (g * h) := fun g h => (i g ⊗ₘ i h) ≫ μ[A.X] ≫ r (g * h)
  have ha : ∀ g h, (αₗ (X g) (X h) m).inv ≫ μ' g h ⊵ₗ m ≫ (a (g * h)).hom =
      X g ⊴ₗ (a h).hom ≫ (a g).hom := fun g h => by
    have h2 : ((i g ⊗ₘ i h) ≫ μ[A.X]) ≫ γ.proj (g * h : H) A.X = (i g ⊗ₘ i h) ≫ μ[A.X] :=
      (Grading.comp_proj_of_mem γ (γ.tensor_mem (hdeg g) (hdeg h)) _ _).trans (if_pos rfl)
    have h3 : μ' g h ≫ i (g * h) ≫ f.hom = ((i g ≫ f.hom) ⊗ₘ (i h ≫ f.hom)) ≫ μ[B.X] := by
      change ((i g ⊗ₘ i h) ≫ μ[A.X] ≫ r (g * h)) ≫ i (g * h) ≫ f.hom = _
      rw [Category.assoc, Category.assoc, reassoc_of% hri (g * h), ← Category.assoc μ[A.X],
        ← Category.assoc, ← Category.assoc, h2, Category.assoc, IsMonHom.mul_hom,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    refine RightMod.hom_ext ?_
    change (α_ (X g) (X h) B.X).inv ≫ μ' g h ▷ B.X ≫ (i (g * h) ≫ f.hom) ▷ B.X ≫ μ[B.X] =
      X g ◁ ((i h ≫ f.hom) ▷ B.X ≫ μ[B.X]) ≫ (i g ≫ f.hom) ▷ B.X ≫ μ[B.X]
    rw [← comp_whiskerRight_assoc, h3, tensorHom_mul_whiskerRight_mul]
  have hm : ∀ s : m ⟶ m, (∀ h, conj a h s = s) → ∃ c : k, s = c • 𝟙 m := fun s hs => by
    have h2 : ∀ h : H, X h ◁ s.1 ≫ (i h ≫ f.hom) ▷ B.X ≫ μ[B.X] =
        ((i h ≫ f.hom) ▷ B.X ≫ μ[B.X]) ≫ s.1 := fun h => by
      have h3 : X h ⊴ₗ s ≫ (a h).hom = (a h).hom ≫ s := by
        rw [← Iso.inv_comp_eq]
        exact hs h
      exact congrArg Subtype.val h3
    have h3 : s.1 = (λ_ B.X).inv ≫ (η[B.X] ≫ s.1) ▷ B.X ≫ μ[B.X] := by
      have h4 : μ[B.X] ≫ s.1 = s.1 ▷ B.X ≫ μ[B.X] := s.2
      rw [comp_whiskerRight, Category.assoc, ← h4, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
    have h4 : ∀ h : H, i h ≫ f.hom ≫ s.1 =
        i h ≫ (ρ_ A.X).inv ≫ (f.hom ⊗ₘ (η[B.X] ≫ s.1)) ≫ μ[B.X] := fun h => by
      have h5 : (ρ_ (X h)).inv ≫ X h ◁ η[B.X] ≫ (i h ≫ f.hom) ▷ B.X ≫ μ[B.X] = i h ≫ f.hom := by
        rw [whisker_exchange_assoc, MonObj.mul_one, ← rightUnitor_inv_naturality_assoc,
          Iso.inv_hom_id, Category.comp_id]
      calc i h ≫ f.hom ≫ s.1
          = (ρ_ (X h)).inv ≫ X h ◁ η[B.X] ≫ ((i h ≫ f.hom) ▷ B.X ≫ μ[B.X]) ≫ s.1 := by
            simpa only [Category.assoc] using (congrArg (· ≫ s.1) h5).symm
        _ = i h ≫ (ρ_ A.X).inv ≫ (f.hom ⊗ₘ (η[B.X] ≫ s.1)) ≫ μ[B.X] := by
            rw [← h2, ← MonoidalCategory.whiskerLeft_comp_assoc,
              ← MonoidalCategory.tensorHom_def'_assoc, rightUnitor_inv_naturality_assoc,
              ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              Category.id_comp]
    have h5 : f.hom ≫ s.1 = (ρ_ A.X).inv ≫ (f.hom ⊗ₘ (η[B.X] ≫ s.1)) ≫ μ[B.X] := by
      rw [← Category.id_comp (f.hom ≫ s.1), ← Category.id_comp (ρ_ A.X).inv, ← hsum]
      simp only [Preadditive.sum_comp, Category.assoc, h4]
    obtain ⟨c, hc⟩ := hf (η[B.X] ≫ s.1) (by
      rw [← h5]
      conv_rhs => rw [h3]
      rw [leftUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def'_assoc])
    refine ⟨c, RightMod.hom_ext ?_⟩
    rw [h3, hc, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      MonObj.one_mul, Iso.inv_hom_id]
    rfl
  have hm0 : ¬ IsZero m := fun h0 => hB0 (by
    rw [IsZero.iff_id_eq_zero]
    exact congrArg Subtype.val ((IsZero.iff_id_eq_zero _).1 h0))
  obtain ⟨P, t, hP, ht, hPt⟩ := exists_isIntegral_sq_mul_moduleWeight k hm0 ha hm
  have hw : moduleWeight k C m m = FPdim B.X := moduleWeight_regular k B.X
  have hAH : FPdim A.X = Nat.card H := by
    have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
    have hf := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
    have h2 : ∀ h, FPdim (X h) = 1 := fun h =>
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).1 (isInvertible_of_action_iso k hm0 (a h))
    calc FPdim A.X = ∑ h, FPdim (X h) := by
          rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k A.X, Finset.sum_congr rfl fun h _ =>
            FrobeniusPerron.FPdim_eq_sum_finrank_mul k (X h), Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Linear.finrank_hom_eq_sum r i hsum hir, Nat.cast_sum, Finset.sum_mul]
      _ = Nat.card H := by
          rw [Finset.sum_congr rfl fun h _ => h2 h, Finset.sum_const, nsmul_one, Finset.card_univ,
            Nat.card_eq_fintype_card]
  have hPi := isIntegral_div_card_mul_moduleWeight k γ hγ hC P
  obtain ⟨n, hn⟩ := H.card_subgroup_dvd_card
  have hB' : FPdim B.X ≠ 0 := hw ▸ (moduleWeight_self_pos k hm0).ne'
  have hP' : moduleWeight k C P P ≠ 0 := (moduleWeight_self_pos k (Simple.not_isZero P)).ne'
  have hH' : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : FPdimCat k C ^ 2 * FPdim A.X / FPdim B.X =
      t ^ 2 * n * (FPdimCat k C ^ 2 / (Nat.card G * moduleWeight k C P P)) := by
    have hn' : (n : ℝ) ≠ 0 := by
      rintro h0
      exact Nat.card_pos.ne' (hn.trans (by rw [Nat.cast_eq_zero.1 h0, mul_zero]))
    rw [hw] at hPt
    rw [hAH, hn, Nat.cast_mul]
    field_simp
    linear_combination -(FPdimCat k C ^ 2) * hPt
  rw [h2]
  exact ((ht.pow 2).mul (isIntegral_natCast n)).mul hPi

end Weight

end FurtherProofs.StrongFrobenius
