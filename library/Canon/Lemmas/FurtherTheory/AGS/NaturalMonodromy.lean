import Canon.AGS.ModuliAlgebra
import Canon.Lemmas.FurtherTheory.AGS.CoendCoproduct
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Natural monodromies

The matrices of the monodromy of a loop are natural in the representation.  The natural families
are closed under products, inverses and powers of an automorphism of the identity, so the monodromy
of the loop around the cilium is natural too.  The q-traces of a natural family at isomorphic
objects agree, so the projections on a class of holonomies may be formed with any representatives
of the simple objects.

## Main definitions

* `FurtherTheory.AGS.IsNatural M`: the matrices of `M` are natural.

## Main results

* `FurtherTheory.AGS.isNatural_loopMonodromy`, `FurtherTheory.AGS.IsNatural.mul`,
  `FurtherTheory.AGS.IsNatural.inv`, `FurtherTheory.AGS.IsNatural.scale`.
* `FurtherTheory.AGS.isNatural_boundaryMonodromy`: the monodromy around the cilium is natural.
* `FurtherTheory.AGS.IsNatural.quantumTrace_congr`: q-traces at isomorphic objects agree.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

section Rectangular

variable [MonObj A]

/-- The product of a matrix with rows `U` and columns `V` with one with rows `V` and columns `W`,
with entries in an algebra. -/
def rectMul {U V W : C} [HasRightDual U] [HasRightDual V] (x : (Uᘁ : C) ⊗ V ⟶ A)
    (y : (Vᘁ : C) ⊗ W ⟶ A) : (Uᘁ : C) ⊗ W ⟶ A :=
  (Uᘁ : C) ◁ ((λ_ W).inv ≫ η_ V (Vᘁ : C) ▷ W) ⊗≫ x ▷ ((Vᘁ : C) ⊗ W) ≫ A ◁ y ≫ μ[A]

/-- The product of rectangular matrices is associative. -/
theorem rectMul_assoc {U V W X : C} [HasRightDual U] [HasRightDual V] [HasRightDual W]
    (x : (Uᘁ : C) ⊗ V ⟶ A) (y : (Vᘁ : C) ⊗ W ⟶ A) (z : (Wᘁ : C) ⊗ X ⟶ A) :
    rectMul (rectMul x y) z = rectMul x (rectMul y z) := by
  simp only [rectMul]
  calc
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ ((𝟙_ C) ◁ η_ W (Wᘁ : C) ≫ η_ V (Vᘁ : C) ▷ (W ⊗ (Wᘁ : C))) ▷ X ⊗≫
        x ▷ (((Vᘁ : C) ⊗ W) ⊗ ((Wᘁ : C) ⊗ X)) ⊗≫ (A ◁ y) ▷ ((Wᘁ : C) ⊗ X) ⊗≫
          (μ[A] ▷ ((Wᘁ : C) ⊗ X) ≫ A ◁ z) ≫ μ[A] := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ (𝟙_ C) ≫ (V ⊗ (Vᘁ : C)) ◁ η_ W (Wᘁ : C)) ▷ X ⊗≫
        x ▷ (((Vᘁ : C) ⊗ W) ⊗ ((Wᘁ : C) ⊗ X)) ⊗≫ (A ◁ y) ▷ ((Wᘁ : C) ⊗ X) ⊗≫
          (A ⊗ A) ◁ z ≫ μ[A] ▷ A ≫ μ[A] := by
      rw [← whisker_exchange, ← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ η_ V (Vᘁ : C) ▷ X ⊗≫
        (((Uᘁ : C) ⊗ V) ◁ ((Vᘁ : C) ◁ η_ W (Wᘁ : C) ▷ X) ≫
          x ▷ ((Vᘁ : C) ⊗ (W ⊗ (Wᘁ : C)) ⊗ X)) ⊗≫ (A ◁ y) ▷ ((Wᘁ : C) ⊗ X) ⊗≫
          (A ⊗ A) ◁ z ≫ μ[A] ▷ A ≫ μ[A] := by
      monoidal
    _ = _ := by
      rw [whisker_exchange, MonObj.mul_assoc]
      monoidal

/-- The scalar matrix of a map of objects, with entries in an algebra. -/
def scalarMatrix {V W : C} [HasRightDual W] (f : V ⟶ W) : (Wᘁ : C) ⊗ V ⟶ A :=
  (Wᘁ : C) ◁ f ≫ ε_ W (Wᘁ : C) ≫ η[A]

/-- Multiplying by a scalar matrix on the right applies the map to the columns. -/
theorem rectMul_scalarMatrix {U V W : C} [HasRightDual U] [HasRightDual V]
    (x : (Uᘁ : C) ⊗ V ⟶ A) (f : W ⟶ V) : rectMul x (scalarMatrix f) = (Uᘁ : C) ◁ f ≫ x := by
  simp only [rectMul, scalarMatrix]
  calc
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ η_ V (Vᘁ : C) ▷ W ⊗≫ (x ▷ ((Vᘁ : C) ⊗ W) ≫
        A ◁ ((Vᘁ : C) ◁ f ≫ ε_ V (Vᘁ : C))) ⊗≫ A ◁ η[A] ≫ μ[A] := by monoidal
    _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ W ≫ (V ⊗ (Vᘁ : C)) ◁ f) ⊗≫
        (Uᘁ : C) ◁ (V ◁ ε_ V (Vᘁ : C)) ⊗≫ x ⊗≫ A ◁ η[A] ≫ μ[A] := by
      rw [← whisker_exchange]; monoidal
    _ = (Uᘁ : C) ◁ f ⊗≫ (Uᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ V ⊗≫ V ◁ ε_ V (Vᘁ : C)) ⊗≫ x ⊗≫
        A ◁ η[A] ≫ μ[A] := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', MonObj.mul_one]
      monoidal

/-- Multiplying by a scalar matrix on the left applies the mate of the map to the rows. -/
theorem scalarMatrix_rectMul {U V W : C} [HasRightDual U] [HasRightDual V] (f : V ⟶ U)
    (x : (Vᘁ : C) ⊗ W ⟶ A) : rectMul (scalarMatrix f) x = fᘁ ▷ W ≫ x := by
  simp only [rectMul, scalarMatrix, ← rightAdjointMate_comp_evaluation_assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((Uᘁ : C) ◁ η_ V (Vᘁ : C) ≫ fᘁ ▷ (V ⊗ (Vᘁ : C))) ▷ W ⊗≫
        ε_ V (Vᘁ : C) ▷ ((Vᘁ : C) ⊗ W) ⊗≫ (η[A] ▷ ((Vᘁ : C) ⊗ W) ≫ A ◁ x) ≫ μ[A] := by monoidal
    _ = 𝟙 _ ⊗≫ fᘁ ▷ W ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ ε_ V (Vᘁ : C) ▷ (Vᘁ : C)) ▷ W ⊗≫
        x ⊗≫ η[A] ▷ A ≫ μ[A] := by
      rw [whisker_exchange, ← whisker_exchange (η[A] : 𝟙_ C ⟶ A) x]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'', MonObj.one_mul]
      monoidal

end Rectangular

variable [RightRigidCategory C]

/-- The matrix of a family at an object, as a morphism. -/
def matrixAt (M : Monodromy A) (V : C) : (Vᘁ : C) ⊗ V ⟶ A := M V

/-- The matrices of the family `M` are natural in the object: for every `f : V ⟶ W` the matrix of
`W` times `f` is `f` times the matrix of `V`. -/
def IsNatural (M : Monodromy A) : Prop :=
  ∀ ⦃V W : C⦄ (f : V ⟶ W), fᘁ ▷ V ≫ matrixAt M V = (Wᘁ : C) ◁ f ≫ matrixAt M W

section Monoid

variable [MonObj A]

/-- The product of monodromies is that of their matrices. -/
theorem matrixAt_mul (M N : Monodromy A) (V : C) :
    matrixAt (M * N) V = rectMul (matrixAt M V) (matrixAt N V) := by
  show (matrixComonoid V).comul ≫ (matrixAt M V ▷ _ ≫ A ◁ matrixAt N V ≫ μ[A]) = _
  rw [matrixComonoid_comul]
  simp only [rectMul]
  monoidal

/-- The unit matrix is the scalar matrix of the identity. -/
theorem matrixAt_one (V : C) : matrixAt (1 : Monodromy A) V = scalarMatrix (𝟙 V) := by
  rw [scalarMatrix, MonoidalCategory.whiskerLeft_id]
  exact (Category.id_comp _).symm

/-- Natural matrices are those that commute with the scalar matrices. -/
theorem isNatural_iff {M : Monodromy A} :
    IsNatural M ↔ ∀ ⦃V W : C⦄ (f : V ⟶ W),
      rectMul (scalarMatrix f) (matrixAt M V) = rectMul (matrixAt M W) (scalarMatrix f) := by
  simp only [IsNatural, scalarMatrix_rectMul, rectMul_scalarMatrix]

/-- The unit matrices are natural. -/
theorem isNatural_one : IsNatural (1 : Monodromy A) := fun V W f => by
  rw [matrixAt_one, matrixAt_one, ← rectMul_scalarMatrix, ← scalarMatrix_rectMul,
    rectMul_scalarMatrix, scalarMatrix_rectMul]
  simp [scalarMatrix]

/-- Products of natural matrices are natural. -/
theorem IsNatural.mul {M N : Monodromy A} (hM : IsNatural M) (hN : IsNatural N) :
    IsNatural (M * N) := isNatural_iff.2 fun V W f => by
  rw [matrixAt_mul, matrixAt_mul, ← rectMul_assoc, isNatural_iff.1 hM f, rectMul_assoc,
    isNatural_iff.1 hN f, rectMul_assoc]

/-- Inverses of natural matrices are natural. -/
theorem IsNatural.inv {M : (Monodromy A)ˣ} (hM : IsNatural M.1) : IsNatural (M⁻¹).1 :=
  isNatural_iff.2 fun V W f => by
    have h₁ : rectMul (matrixAt (M⁻¹).1 W) (matrixAt M.1 W) = scalarMatrix (𝟙 W) := by
      rw [← matrixAt_mul, M.inv_mul, matrixAt_one]
    have h₂ : rectMul (matrixAt M.1 V) (matrixAt (M⁻¹).1 V) = scalarMatrix (𝟙 V) := by
      rw [← matrixAt_mul, M.mul_inv, matrixAt_one]
    calc
      _ = rectMul (rectMul (matrixAt (M⁻¹).1 W) (matrixAt M.1 W))
          (rectMul (scalarMatrix f) (matrixAt (M⁻¹).1 V)) := by
        rw [h₁, scalarMatrix_rectMul (𝟙 W), rightAdjointMate_id, id_whiskerRight,
          Category.id_comp]
      _ = rectMul (rectMul (matrixAt (M⁻¹).1 W) (scalarMatrix f))
          (rectMul (matrixAt M.1 V) (matrixAt (M⁻¹).1 V)) := by
        rw [rectMul_assoc, ← rectMul_assoc (matrixAt M.1 W), ← isNatural_iff.1 hM f,
          rectMul_assoc, ← rectMul_assoc]
      _ = _ := by
        rw [h₂, rectMul_scalarMatrix, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Monoid

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Powers of an automorphism of the identity functor are natural. -/
theorem zpow_app_naturality (c : 𝟭 C ≅ 𝟭 C) (n : ℤ) {V W : C} (f : V ⟶ W) :
    ((show Aut V from c.app V) ^ n).hom ≫ f = f ≫ ((show Aut W from c.app W) ^ n).hom := by
  let S : Subgroup (Aut V × Aut W) :=
    { carrier := {g | g.1.hom ≫ f = f ≫ g.2.hom}
      one_mem' := (Category.id_comp f).trans (Category.comp_id f).symm
      mul_mem' := fun {g g'} h h' => by
        show (g'.1.hom ≫ g.1.hom) ≫ f = f ≫ g'.2.hom ≫ g.2.hom
        rw [Category.assoc, show g.1.hom ≫ f = f ≫ g.2.hom from h, ← Category.assoc,
          show g'.1.hom ≫ f = f ≫ g'.2.hom from h', Category.assoc]
      inv_mem' := fun {g} h => (Iso.inv_comp_eq g.1).2 ((Iso.eq_comp_inv g.2).2
        (show g.1.hom ≫ f = f ≫ g.2.hom from h).symm |>.trans (Category.assoc _ _ _)) }
  exact S.zpow_mem (show (c.app V, c.app W) ∈ S from (c.hom.naturality f).symm) n

/-- Multiplying natural matrices by a power of an automorphism of the identity functor leaves them
natural. -/
theorem IsNatural.scale {M : Monodromy A} (hM : IsNatural M) (c : 𝟭 C ≅ 𝟭 C) (n : ℤ) :
    IsNatural (Monodromy.scale c n M) := fun V W f => by
  show fᘁ ▷ V ≫ (Vᘁ : C) ◁ _ ≫ matrixAt M V = (Wᘁ : C) ◁ f ≫ (Wᘁ : C) ◁ _ ≫ matrixAt M W
  rw [← whisker_exchange_assoc, hM f, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, zpow_app_naturality]

section Loops

variable [BraidedCategory C] (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The monodromy of a loop is natural** in the representation. -/
theorem isNatural_loopMonodromy (κ : 𝟭 C ≅ 𝟭 C) {n : ℕ} (P : GluingPattern n) (i : Fin n) :
    IsNatural (loopMonodromy κ P F i) := by
  have h : IsNatural (generator P F i) := fun V W f => by
    show fᘁ ▷ V ≫ F.ι V ≫ factorIncl F.one n i = (Wᘁ : C) ◁ f ≫ F.ι W ≫ factorIncl F.one n i
    rw [← Category.assoc, F.dinatural V W f, Category.assoc]
  by_cases hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm
  · rw [loopMonodromy_eq_scale hκ]
    exact h.scale κ (-1)
  · exact (show loopMonodromy κ P F i = generator P F i from if_neg hκ) ▸ h

/-- **The monodromy of the loop around the cilium is natural**: it is made of the monodromies of
loops by products, inverses and powers of `κ`. -/
theorem isNatural_boundaryMonodromy {κ : 𝟭 C ≅ 𝟭 C} {g m : ℕ}
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M) :
    IsNatural M := by
  obtain ⟨-, B, A, hB, hA, rfl⟩ := hM
  have hb : ∀ i, IsNatural (B i).1 := fun i => by rw [hB]; exact isNatural_loopMonodromy F κ _ _
  have ha : ∀ i, IsNatural (A i).1 := fun i => by rw [hA]; exact isNatural_loopMonodromy F κ _ _
  have hlist : ∀ l : List (Monodromy (graphAlgebra F g m).X), (∀ N ∈ l, IsNatural N) →
      IsNatural l.prod := fun l => by
    induction l with
    | nil => exact fun _ => isNatural_one
    | cons N l ih =>
      intro h
      rw [List.prod_cons]
      exact (h N (List.mem_cons_self ..)).mul (ih fun N' hN' => h N' (List.mem_cons_of_mem _ hN'))
  refine IsNatural.scale (IsNatural.mul ?_ (hlist _ fun N hN => ?_)) κ _
  · rw [← Units.coeHom_apply, map_list_prod, List.map_map]
    refine hlist _ fun N hN => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN
    exact (((hb i).mul (ha i).inv).mul (hb i).inv).mul (ha i)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hN
    exact isNatural_loopMonodromy F κ _ _

end Loops

section Trace

variable [BraidedCategory C]

/-- **The q-trace of a natural family is the same at isomorphic objects.** -/
theorem IsNatural.quantumTrace_congr {M : Monodromy A} (hM : IsNatural M) (θ : 𝟭 C ≅ 𝟭 C)
    {V W : C} (e : V ≅ W) : quantumTrace θ M V = quantumTrace θ M W := by
  have hθ : θ.hom.app V ≫ e.hom = e.hom ≫ θ.hom.app W := (θ.hom.naturality e.hom).symm
  have h : (η_ V (Vᘁ : C) ≫ θ.hom.app V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom) ≫ (Vᘁ : C) ◁ e.hom =
      (η_ W (Wᘁ : C) ≫ θ.hom.app W ▷ (Wᘁ : C) ≫ (β_ W (Wᘁ : C)).hom) ≫ (e.hom)ᘁ ▷ W := by
    calc
      _ = (η_ V (Vᘁ : C) ≫ (θ.hom.app V ≫ e.hom) ▷ (Vᘁ : C)) ≫ (β_ W (Vᘁ : C)).hom := by
        simp
      _ = (η_ V (Vᘁ : C) ≫ e.hom ▷ (Vᘁ : C)) ≫ θ.hom.app W ▷ (Vᘁ : C) ≫
          (β_ W (Vᘁ : C)).hom := by
        rw [hθ]
        simp
      _ = _ := by
        rw [← coevaluation_comp_rightAdjointMate]
        simp only [Functor.id_obj, Category.assoc, whisker_exchange_assoc,
          braiding_naturality_right]
  have hi : (e.hom)ᘁ ≫ (e.inv)ᘁ = 𝟙 (Wᘁ : C) := by
    rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  calc
    _ = ((η_ V (Vᘁ : C) ≫ θ.hom.app V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom) ≫ (Vᘁ : C) ◁ e.hom) ≫
        (Vᘁ : C) ◁ e.inv ≫ matrixAt M V := by
      rw [Category.assoc _ ((Vᘁ : C) ◁ e.hom), ← MonoidalCategory.whiskerLeft_comp_assoc,
        e.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl
    _ = (η_ W (Wᘁ : C) ≫ θ.hom.app W ▷ (Wᘁ : C) ≫ (β_ W (Wᘁ : C)).hom) ≫
        ((e.hom)ᘁ ≫ (e.inv)ᘁ) ▷ W ≫ matrixAt M W := by
      rw [h, ← hM e.inv, comp_whiskerRight]
      simp only [Category.assoc]
    _ = _ := by
      rw [hi, id_whiskerRight, Category.id_comp]
      rfl

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

omit [BraidedCategory C] [Preadditive C] in
/-- The duals of isomorphic objects are isomorphic. -/
theorem nonempty_dual_iso {V W : C} (e : V ≅ W) : Nonempty ((Vᘁ : C) ≅ (Wᘁ : C)) :=
  ⟨{  hom := (e.inv)ᘁ
      inv := (e.hom)ᘁ
      hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id] }⟩

/-- **The projection on trivial holonomy of a natural family does not depend on the chosen simple
objects**: any objects `s a` in the simple classes `a` give it. -/
theorem IsNatural.flatnessProjection_eq {M : Monodromy A} (hM : IsNatural M) (κ : 𝟭 C ≅ 𝟭 C)
    (s : TensorCat.SimpleClass C → C) (hs : ∀ a, Nonempty (s a ≅ a.out)) :
    flatnessProjection k κ M = (TensorCat.premodularDim k (κ ≪≫ κ).symm)⁻¹ •
      ∑ᶠ a, TensorCat.ribbonScalarDim k (κ ≪≫ κ).symm (s a) • quantumCharacter κ M (s a) := by
  rw [flatnessProjection, traceProjection]
  congr 1
  refine finsum_congr fun a => ?_
  obtain ⟨e⟩ := hs a
  rw [quantumCharacter, (hM.scale κ 1).quantumTrace_congr _ e, TensorCat.ribbonScalarDim,
    TensorCat.ribbonScalarDim, TensorCat.ribbonDim_eq_of_iso _ e]

/-- **The projection at a class of a natural family does not depend on the chosen simple
objects.** -/
theorem IsNatural.characterProjection_eq {M : Monodromy A} (hM : IsNatural M) (θ : 𝟭 C ≅ 𝟭 C)
    (s : TensorCat.SimpleClass C → C) (hs : ∀ a, Nonempty (s a ≅ a.out))
    (a : TensorCat.SimpleClass C) :
    DefectTQFT.characterProjection k θ M a = (TensorCat.premodularDim k θ)⁻¹ •
      TensorCat.ribbonScalarDim k θ (s a) •
        ∑ᶠ b, TensorCat.endScalar k (TensorCat.sPairing θ (s a) ((s b)ᘁ : C)) •
          quantumTrace θ M (s b) := by
  obtain ⟨i⟩ := hs a
  rw [DefectTQFT.characterProjection, TensorCat.ribbonScalarDim, TensorCat.ribbonScalarDim,
    TensorCat.ribbonDim_eq_of_iso _ i]
  congr 2
  refine finsum_congr fun b => ?_
  obtain ⟨e⟩ := hs b
  obtain ⟨e'⟩ := nonempty_dual_iso e
  rw [hM.quantumTrace_congr _ e, TensorCat.sPairing_congr θ i e']

end Trace

end FurtherTheory.AGS
