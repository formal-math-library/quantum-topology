import Canon.Lemmas.FurtherTheory.AGS.GraphStarExists
import Canon.Lemmas.FurtherTheory.AGS.MarkedStar
import Canon.Lemmas.FurtherTheory.AGS.NaturalMonodromy

/-!
# The `*` of the graph algebra and the quantum characters

In a unitary modular category the `*` of the matrices with entries in the graph algebra, for which
the matrices of the loops are unitary, carries the q-trace of a matrix to that of its inverse.  The
loops of the graph and the loop around the cilium satisfy the relations of a loop, so the inverse of
their matrix at an object has the q-trace of the matrix at the dual object: `(c^a)^* = c^ā`.  Hence
the element that cuts out the moduli algebra is self-adjoint.

## Main definitions

* `FurtherTheory.AGS.matrixOf N V`: the matrix `V ⟶ V ⊗ A` of a monodromy.
* `FurtherTheory.AGS.unitaryMonodromy`: the monodromies whose matrices are unitary.

## Main results

* `FurtherTheory.AGS.exists_boundaryMap`: the loop around the cilium is a map of algebras from the
  coend.
* `FurtherTheory.AGS.star_quantumTrace`, `FurtherTheory.AGS.quantumTrace_inv`: the q-traces of the
  adjoint and of the inverse matrix.
* `FurtherTheory.AGS.star_quantumCharacter`: the quantum characters at dual classes are adjoint.
* `FurtherTheory.AGS.star_markedProjection_of_isGraphStar`: the element that cuts out the moduli
  algebra is self-adjoint.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat DaggerCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

section Matrix

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A : C}

/-- The matrix of a monodromy at an object, with its columns on the right. -/
def matrixOf (N : Monodromy A) (V : C) : V ⟶ V ⊗ A :=
  tensorLeftHomEquiv V V (Vᘁ : C) A (matrixAt N V)

variable [MonObj A]

/-- The matrices of a product of monodromies. -/
theorem matrixOf_mul (M N : Monodromy A) (V : C) :
    matrixOf (M * N) V = matrixMul (matrixOf N V) (matrixOf M V) := by
  have hreg : ∀ Z : C, Function.Injective fun x : Z ⟶ A => x ▷ A ≫ μ[A] := fun Z x y h => by
    have e : ∀ x : Z ⟶ A, (ρ_ Z).inv ≫ Z ◁ η[A] ≫ x ▷ A ≫ μ[A] = x := fun x => by
      rw [whisker_exchange_assoc, MonObj.mul_one]
      simp
    rw [← e x, ← e y]
    exact congrArg (fun m => (ρ_ Z).inv ≫ Z ◁ η[A] ≫ m) h
  have hmul : μ[A] ▷ A ≫ μ[A] = (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := MonObj.mul_assoc A
  have hop : ∀ N : Monodromy A, operator μ[A] (matrixOf N V) = matrixOperator μ[A] (N V) :=
    fun N => operator_loop (matrixAt N V)
  refine operator_injective hreg ?_
  show operator μ[A] (matrixOf (M * N) V) = operator μ[A] _
  rw [operator_matrixMul hmul, hop, hop, hop]
  exact matrixOperator_monodromy_mul μ[A] hmul M N V

/-- The matrices of the unit monodromy. -/
theorem matrixOf_one (V : C) : matrixOf (1 : Monodromy A) V = constMatrix A (𝟙 V) := by
  refine (tensorLeftHomEquiv V V (Vᘁ : C) A).symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
  show ε_ V (Vᘁ : C) ≫ η[A] = (Vᘁ : C) ◁ constMatrix A (𝟙 V) ≫ (α_ _ _ _).inv ≫ ε_ _ _ ▷ _ ≫
    (λ_ _).hom
  simp only [constMatrix, Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp [← unitors_inv_equal]

omit [MonObj A] in
/-- A map of the columns passes to the matrix. -/
theorem matrixOf_whiskerLeft (N : Monodromy A) {V : C} (f : V ⟶ V) :
    tensorLeftHomEquiv V V (Vᘁ : C) A ((Vᘁ : C) ◁ f ≫ matrixAt N V) = f ≫ matrixOf N V := by
  apply (tensorLeftHomEquiv V V (Vᘁ : C) A).symm.injective
  rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality, matrixOf, Equiv.symm_apply_apply]

/-- The monodromies whose matrices are unitary for `s`. -/
def unitaryMonodromy {s : ∀ X Y : C, (X ⟶ Y ⊗ A) → (Y ⟶ X ⊗ A)}
    (hone : ∀ V, s V V (constMatrix A (𝟙 V)) = constMatrix A (𝟙 V))
    (hinv : ∀ X Y x, s Y X (s X Y x) = x)
    (hmul : ∀ X Y Z x y, s X Z (matrixMul x y) = matrixMul (s Y Z y) (s X Y x)) :
    Subgroup (Monodromy A)ˣ where
  carrier := {u | ∀ V, s V V (matrixOf u.1 V) = matrixOf u⁻¹.1 V}
  one_mem' V := by
    show s V V (matrixOf 1 V) = matrixOf 1 V
    rw [matrixOf_one, hone]
  mul_mem' {u v} hu hv V := by
    show s V V (matrixOf (u.1 * v.1) V) = matrixOf (v⁻¹.1 * u⁻¹.1) V
    rw [matrixOf_mul, hmul, hu, hv, matrixOf_mul]
  inv_mem' {u} hu V := by
    show s V V (matrixOf u⁻¹.1 V) = matrixOf u.1 V
    rw [← hu, hinv]

end Matrix

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A]

/-- **The q-trace of the inverse matrix is the q-trace at the dual**, for the matrices of a map of
algebras from the coend. -/
theorem quantumTrace_inv {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (F : CoendAlgebra C) {ν : F.X ⟶ A}
    (h1 : F.one ≫ ν = η[A]) (hmul : F.mul ≫ ν = (ν ⊗ₘ ν) ≫ μ[A]) {u : (Monodromy A)ˣ}
    (hu : ∀ V, u.1 V = F.ι V ≫ ν) (V : C) :
    quantumTrace θ u⁻¹.1 V = quantumTrace θ u.1 (Vᘁ : C) := by
  choose ψ h₁ h₂ using fun V : C => exists_doubleDual V
  let N : Monodromy A := fun V => (β_ (Vᘁ : C) V).hom ≫ ψ V ▷ (Vᘁ : C) ≫ F.ι (Vᘁ : C) ≫ ν
  have hN : u.1 * N = 1 := funext fun V => by
    show (matrixComonoid V).comul ≫ matrixAt u.1 V ▷ _ ≫ A ◁ matrixAt N V ≫ μ[A] =
      ε_ V (Vᘁ : C) ≫ η[A]
    have hι : (λ_ (𝟙_ C)).inv ≫ @CoendAlgebra.ι C _ _ _ F (𝟙_ C) hasRightDualUnit = F.one := by
      rw [F.one_eq]
    have e := congrArg (· ≫ ν) (conv_right F V (ψ V) (h₂ V))
    simp only [Category.assoc, hmul, hι, h1, tensorHom_comp_tensorHom_assoc] at e
    rw [← e, MonoidalCategory.tensorHom_def, Category.assoc, ← hu]
    rfl
  have key : η_ V (Vᘁ : C) ≫ θ.hom.app V ▷ (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫
      (β_ (Vᘁ : C) V).hom ≫ ψ V ▷ (Vᘁ : C) = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫
        θ.hom.app (Vᘁ : C) ▷ ((Vᘁ : C)ᘁ : C) ≫ (β_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)).hom := by
    have hm : (θ.hom.app V)ᘁ = θ.hom.app (Vᘁ : C) := hθ.2 V
    have hη := coevaluation_comp_rightAdjointMate (θ.hom.app V)
    rw [hm] at hη
    rw [← h₁ V, ← reassoc_of% hη]
    simp only [Functor.id_obj, Category.assoc, whisker_exchange_assoc, braiding_naturality_right,
      braiding_naturality_right_assoc]
  rw [Units.inv_eq_of_mul_eq_one_right hN]
  refine Eq.trans ?_ (congrArg ((η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ θ.hom.app (Vᘁ : C) ▷
    ((Vᘁ : C)ᘁ : C) ≫ (β_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)).hom) ≫ ·) (hu (Vᘁ : C)).symm)
  simp only [← key, quantumTrace, Category.assoc, N]

end Dual

section Boundary

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ κ : 𝟭 C ≅ 𝟭 C}

/-- **The loop around the cilium satisfies the relations of a loop**: its matrices are those of a
map of algebras from the coend. -/
theorem exists_boundaryMap (h : IsModular k θ) (hκ : κ ≪≫ κ = θ.symm) (F : CoendAlgebra C)
    {g m : ℕ} {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M) :
    ∃ ν : F.X ⟶ (graphAlgebra F g m).X, F.one ≫ ν = η[(graphAlgebra F g m).X] ∧
      F.mul ≫ ν = (ν ⊗ₘ ν) ≫ μ[(graphAlgebra F g m).X] ∧
      ∀ V, Monodromy.scale κ 1 M V = F.ι V ≫ ν := by
  obtain ⟨act, hact⟩ := exists_markedAction h F g m
  obtain ⟨loop, hloop, -⟩ := exists_isJointlyFaithful_loop h F
  let W := fun K : Fin m → TensorCat.SimpleClass C => markedSpace F g fun j => (K j).out
  let a : ∀ K, (graphAlgebra F g m).X ⊗ W K ⟶ W K := fun K => act fun j => (K j).out
  obtain ⟨ν, hν⟩ := (hact.faithful F.X).2 fun K => loop (W K)
  replace hν : ∀ K, ν ▷ W K ≫ a K = loop (W K) := congrFun hν
  have hext : ∀ {Z : C} {x y : Z ⟶ (graphAlgebra F g m).X},
      (∀ K, x ▷ W K ≫ a K = y ▷ W K ≫ a K) → x = y :=
    fun h => (hact.faithful _).1 (funext h)
  refine ⟨ν, hext fun K => ?_, hext fun K => ?_, fun V => hext fun K => ?_⟩
  · rw [comp_whiskerRight_assoc, hν, hact.one_comp]
    exact (DefectTQFT.isActionFamily_monodromy _).one_comp fun V _ => hloop V _
  · rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, hν, hact.mul_comp,
      tensorHom_whiskerRight_comp, hν]
    exact (DefectTQFT.isActionFamily_monodromy _).mul_comp fun V _ => hloop V _
  · rw [comp_whiskerRight_assoc, hν, hloop, ← hact.boundary hκ hM]
    exact whiskerRight_comp_eq (a K) _

end Boundary

section Trace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype (TensorCat.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {A : C}

/-- On a simple object the adjoint of the evaluation is a multiple of the cup of the twist, and the
adjoint of the cup is the inverse multiple of the evaluation. -/
theorem exists_dagger_cup (h : IsPremodular ℂ θ) (a : TensorCat.SimpleClass C) :
    let cup := η_ a.out (a.outᘁ : C) ≫ θ.hom.app a.out ▷ (a.outᘁ : C) ≫ (β_ a.out (a.outᘁ : C)).hom
    ∃ c c' : ℂ, c * c' = 1 ∧ dagger (ε_ a.out (a.outᘁ : C)) = c • cup ∧
      dagger cup = c' • ε_ a.out (a.outᘁ : C) := by
  intro cup
  let ev := ε_ a.out (a.outᘁ : C)
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hd : cup ≫ ev = ribbonScalarDim ℂ θ a.out • 𝟙 (𝟙_ C) := by
    refine Eq.trans ?_ (endScalar_smul_id_eq (k := ℂ)
      (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C)) (ribbonDim θ a.out)).symm
    simp [cup, ev, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
  have hne : cup ≫ ev ≠ 0 :=
    hd ▸ smul_ne_zero (ribbonScalarDim_ne_zero ℂ θ a.out) (id_nonzero (𝟙_ C))
  let P : ExactPairing (a.outᘁ : C) a.out := exactPairing_swap a.out (a.outᘁ : C)
  let e := @tensorLeftHomEquiv C _ _ (𝟙_ C) (a.outᘁ : C) a.out a.out P
  have h1 : ∀ x : 𝟙_ C ⟶ (a.outᘁ : C) ⊗ a.out, ∃ c : ℂ, x = c • e (ρ_ a.out).hom := fun x => by
    obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a.out)
      ((ρ_ a.out).inv ≫ e.symm x)
    refine ⟨c, ?_⟩
    rw [← e.apply_symm_apply x, ← Iso.hom_inv_id_assoc (ρ_ a.out) (e.symm x), ← hc]
    refine (@tensorLeftHomEquiv_naturality C _ _ _ _ _ _ _ P (ρ_ a.out).hom (c • 𝟙 a.out)).trans ?_
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  obtain ⟨c₀, h₀⟩ := h1 cup
  obtain ⟨c₁, h₁⟩ := h1 (dagger ev)
  have hc₀ : c₀ ≠ 0 := fun h => hne (by rw [h₀, h, zero_smul, zero_comp])
  have hc : dagger ev = (c₁ / c₀) • cup := by
    rw [h₁, h₀, smul_smul, div_mul_cancel₀ _ hc₀]
  generalize c₁ / c₀ = c at hc
  have hc' : c ≠ 0 := fun h => hne (by
    rw [← dagger_dagger ev, hc, h, zero_smul, map_zero, comp_zero])
  have hcup : dagger cup = (starRingEnd ℂ c)⁻¹ • ev := by
    rw [← dagger_dagger ev, hc, dagger_smul, smul_smul, inv_mul_cancel₀ (by simpa using hc'),
      one_smul]
  refine ⟨c, (starRingEnd ℂ c)⁻¹, smul_left_injective ℂ hne ?_, hc, hcup⟩
  have hreal : dagger (cup ≫ ev) = cup ≫ ev := by
    rw [hd, dagger_smul, dagger_id, h.conj_ribbonScalarDim]
  rw [dagger_comp, hc, hcup, Linear.smul_comp, Linear.comp_smul, smul_smul] at hreal
  exact hreal.trans (one_smul ℂ _).symm

/-- **The `*` of a q-trace is the q-trace of the `*` of the matrix.** -/
theorem star_quantumTrace [MonObj A] (h : IsPremodular ℂ θ)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ A) → (Y ⟶ X ⊗ A)}
    (hmul : ∀ X Y Z x y, s X Z (matrixMul x y) = matrixMul (s Y Z y) (s X Y x))
    (hten : ∀ W X Y x,
      s (W ⊗ X) (W ⊗ Y) (W ◁ x ≫ (α_ W Y _).inv) = W ◁ s X Y x ≫ (α_ W X _).inv)
    (hc : ∀ X Y (f : X ⟶ Y), s X Y (constMatrix _ f) = constMatrix _ (dagger f))
    {N N' : Monodromy A} {a : TensorCat.SimpleClass C}
    (hN : s a.out a.out (matrixOf N a.out) = matrixOf N' a.out) :
    s _ _ (quantumTrace θ N a.out ≫ (λ_ _).inv) ≫ (λ_ _).hom = quantumTrace θ N' a.out := by
  obtain ⟨c, c', hcc, hev, hcup⟩ := exists_dagger_cup h a
  let cup := η_ a.out (a.outᘁ : C) ≫ θ.hom.app a.out ▷ (a.outᘁ : C) ≫ (β_ a.out (a.outᘁ : C)).hom
  let ev := ε_ a.out (a.outᘁ : C)
  have e : ∀ N : Monodromy A, quantumTrace θ N a.out ≫ (λ_ _).inv =
      cup ≫ ((a.outᘁ : C) ◁ matrixOf N a.out ≫ (α_ _ _ _).inv) ≫ ev ▷ A := fun N => by
    have hN : (a.outᘁ : C) ◁ matrixOf N a.out ≫ (α_ _ _ _).inv ≫ ev ▷ A ≫ (λ_ _).hom =
        matrixAt N a.out := (tensorLeftHomEquiv a.out a.out (a.outᘁ : C) A).symm_apply_apply _
    exact (Iso.comp_inv_eq _).2 ((congrArg (cup ≫ ·) hN.symm).trans (by simp only [Category.assoc]))
  rw [← Iso.eq_comp_inv, e, e, ← mul_constMatrix, ← constMatrix_mul, hmul, hmul, hten, hN, hc, hc,
    constMatrix_mul, mul_constMatrix]
  show (dagger ev ≫ _) ≫ dagger cup ▷ A = _
  rw [show dagger ev = c • cup from hev, show dagger cup = c' • ev from hcup]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul, hcc,
    mul_comm c' c, one_smul, Category.assoc]

end Trace

section Star

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ : 𝟭 C ≅ 𝟭 C}
  {F : CoendAlgebra C} {g m : ℕ}
  {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C] in
/-- The monodromies of the loops and that around the cilium are unitary for the `*` of the graph
algebra, with any power of `κ`. -/
theorem exists_unitaryMonodromy (h : IsModular ℂ (κ ≪≫ κ).symm) (hs : IsGraphStar κ F g m s) :
    ∃ U : Subgroup (Monodromy (graphAlgebra F g m).X)ˣ,
      (∀ u ∈ U, ∀ V, s V V (matrixOf u.1 V) = matrixOf u⁻¹.1 V) ∧
      (∀ n, Monodromy.scalarUnit κ n ∈ U) ∧
      ∀ (u : (Monodromy (graphAlgebra F g m).X)ˣ) i,
        u.1 = loopMonodromy κ (graphPattern g m) F i → u ∈ U := by
  obtain ⟨-, hinv, hmul, -, hc, hloop⟩ := hs
  refine ⟨unitaryMonodromy (fun V => by rw [hc, dagger_id]) hinv hmul, fun u hu => hu,
    fun n V => ?_, fun u i hu V => ?_⟩
  · have hκ : ∀ n : ℤ, matrixOf (Monodromy.scale κ n (1 : Monodromy (graphAlgebra F g m).X)) V =
        constMatrix _ ((show Aut V from κ.app V) ^ n).hom := fun n => by
      refine (matrixOf_whiskerLeft 1 _).trans ?_
      rw [matrixOf_one, constMatrix, constMatrix, Category.id_comp]
    let S : Subgroup (Aut V) :=
      { carrier := {e | dagger e.hom = e.inv}
        one_mem' := dagger_id V
        mul_mem' := fun {e e'} he he' => (dagger_comp e'.hom e.hom).trans (by rw [he, he']; rfl)
        inv_mem' := fun {e} he => dagger_inv_of_dagger_hom e he }
    have hS := S.zpow_mem (show (show Aut V from κ.app V) ∈ S from dagger_root h V) n
    show s V V (matrixOf (Monodromy.scale κ n 1) V) = matrixOf (Monodromy.scale κ (-n) 1) V
    rw [hκ, hκ, hc, zpow_neg]
    exact congrArg _ hS
  · obtain ⟨-, h₂⟩ := hloop i V
    have e : matrixMul (matrixOf u.1 V) (matrixOf u⁻¹.1 V) = constMatrix _ (𝟙 V) := by
      rw [← matrixOf_mul, u.inv_mul, matrixOf_one]
    refine matrix_inverse_unique (x := matrixOf u.1 V) ?_ e
    rw [hu]
    exact h₂

/-- **The `*` of the graph algebra carries the quantum characters to those at the dual classes**,
for the loop around the cilium and for every loop of the graph. -/
theorem star_quantumCharacter (h : IsModular ℂ (κ ≪≫ κ).symm) (hs : IsGraphStar κ F g m s)
    {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M ∨ ∃ i, M = loopMonodromy κ (graphPattern g m) F i)
    (a : TensorCat.SimpleClass C) :
    s _ _ (quantumCharacter κ M a.out ≫ (λ_ _).inv) ≫ (λ_ _).hom =
      quantumCharacter κ M (SimpleClass.dual ℂ a).out := by
  obtain ⟨U, hU, hκ, hloop⟩ := exists_unitaryMonodromy h hs
  choose v hv using fun i => isUnit_loopMonodromy κ (graphPattern g m) F i
  have hvU : ∀ i, v i ∈ U := fun i => hloop _ i (hv i)
  obtain ⟨u, hu, hN, ν, h₁, h₂, hν⟩ : ∃ u ∈ U, u.1 = Monodromy.scale κ 1 M ∧
      ∃ ν : F.X ⟶ (graphAlgebra F g m).X, F.one ≫ ν = η[(graphAlgebra F g m).X] ∧
      F.mul ≫ ν = (ν ⊗ₘ ν) ≫ μ[(graphAlgebra F g m).X] ∧
      ∀ V, Monodromy.scale κ 1 M V = F.ι V ≫ ν := by
    obtain hM | ⟨i, rfl⟩ := hM
    · have hν := exists_boundaryMap h (by rw [Iso.symm_symm_eq]) F hM
      obtain ⟨-, B, A, hB, hA, rfl⟩ := hM
      let Q := ((List.finRange m).map fun j => v (Fin.natAdd (2 * g) j)).prod
      have hQ : Q.1 = ((List.finRange m).map fun j =>
          loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)).prod := by
        refine (map_list_prod (Units.coeHom _) _).trans (congrArg List.prod ?_)
        rw [List.map_map]
        exact List.map_congr_left fun j _ => hv _
      refine ⟨((List.finRange g).map fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod * Q *
        Monodromy.scalarUnit κ (1 + ((4 * g + m : ℤ) - 1)),
        U.mul_mem (U.mul_mem (U.list_prod_mem fun x hx => ?_) (U.list_prod_mem fun x hx => ?_))
          (hκ _), ?_, hν⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        have hb := hloop _ _ (hB i)
        have ha := hloop _ _ (hA i)
        exact U.mul_mem (U.mul_mem (U.mul_mem hb (U.inv_mem ha)) (U.inv_mem hb)) ha
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact hvU _
      · rw [Monodromy.scale_scale, ← hQ]
        exact Monodromy.mul_scale_one κ _ _
    · have : @IsMonHom C _ _ F.X (graphAlgebra F g m).X (coendMonObj F) _
          (factorIncl F.one (2 * g + m) i) := isMonHom_factorIncl F (graphPattern g m) i
      refine ⟨v i * Monodromy.scalarUnit κ 1, U.mul_mem (hvU i) (hκ 1), ?_,
        factorIncl F.one (2 * g + m) i, this.one_hom, this.mul_hom, fun V => ?_⟩
      · rw [← hv]
        exact Monodromy.mul_scale_one κ _ _
      · rw [loopMonodromy_eq_scale h.1.2, Monodromy.scale_scale, add_neg_cancel,
          Monodromy.scale_zero]
        rfl
  have hnat : IsNatural u.1 := fun V W f => by
    have e : ∀ V, matrixAt u.1 V = F.ι V ≫ ν := fun V => by rw [hN]; exact hν V
    rw [e, e, ← Category.assoc, F.dinatural, Category.assoc]
  obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso ℂ a (a.outᘁ : C)
  obtain ⟨-, -, hmul, hten, hc, -⟩ := hs
  rw [quantumCharacter, quantumCharacter, ← hN, star_quantumTrace h.1 hmul hten hc (hU u hu _),
    quantumTrace_inv h.1.2 F h₁ h₂ (fun V => hN ▸ hν V), hnat.quantumTrace_congr _ j]

/-- **The `*` of the graph algebra fixes the element that cuts out the moduli algebra.** -/
theorem star_markedProjection_of_isGraphStar (h : IsModular ℂ (κ ≪≫ κ).symm)
    (hs : IsGraphStar κ F g m s) {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (K : Fin m → TensorCat.SimpleClass C) :
    s _ _ (markedProjection ℂ κ F g K M ≫ (λ_ _).inv) ≫ (λ_ _).hom =
      markedProjection ℂ κ F g K M :=
  star_markedProjection h F (isStarOperation_of_isGraphStar hs)
    (star_quantumCharacter h hs (.inl hM)) (fun _ => star_quantumCharacter h hs (.inr ⟨_, rfl⟩)) K

end Star

end FurtherTheory.AGS
