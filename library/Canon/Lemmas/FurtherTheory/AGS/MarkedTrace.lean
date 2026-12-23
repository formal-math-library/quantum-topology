import Canon.Lemmas.DefectTQFT.AGS.RibbonElementOperator
import Canon.Lemmas.DouglasReutter.Strictification.Pairings
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.RibbonDimSum

/-!
# The q-traces of the loops around the marked points are fixed

An automorphism of the graph algebra that carries the matrix of the loop around a marked point to a
conjugate fixes its q-traces.  These commute with the whole algebra, and so do their images; on the
jointly full actions on the objects `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m` such elements are multiples of the
identity, which are known by their traces, and conjugation keeps the trace.

## Main results

* `FurtherTheory.AGS.ribbonScalarDim_smul_eq`: a map that commutes with everything is known by its
  trace.
* `FurtherTheory.AGS.ribbonScalarDim_labelSpace_ne_zero`: the dimensions of the objects.
* `FurtherTheory.AGS.IsMarkedAction.quantumTrace_comp`: the q-traces are fixed.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj TensorCat
open _root_.AGS
open DefectTQFT (twistedCup strandTrace)

namespace FurtherTheory.AGS

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The trace of a map of two strands is that of its closing along the first one. -/
theorem ribbonTrace_strandTrace (hθ : IsRibbon θ) {V W : C} (h : V ⊗ W ⟶ V ⊗ W) :
    ribbonTrace θ (strandTrace θ V h) = ribbonTrace θ h := by
  have e : twistedCup θ V = @ExactPairing.coevaluation C _ _ (Vᘁ : C) V (twistedPairing θ V) :=
    (Pivotal.twistedSwap_coevaluation_eq_of_isRibbon hθ V (Vᘁ : C)).symm
  rw [hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace h, strandTrace, e, Pivotal.leftPartialTrace,
    dualEval_eq]

/-- The trace is the cup of the twist followed by the map and the evaluation. -/
theorem ribbonTrace_eq_twistedCup {X : C} (f : X ⟶ X) :
    ribbonTrace θ f = twistedCup θ X ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) := by
  rw [ribbonTrace_eq_braiding_comp_evaluation, twistedCup]
  simp only [Category.assoc, ← braiding_naturality_left_assoc, ← comp_whiskerRight_assoc]
  rw [show θ.hom.app X ≫ f = f ≫ θ.hom.app X from (θ.hom.naturality f).symm]

/-- The dimension of `X` times a map that commutes with all maps `Z ⊗ X ⟶ X` is its trace. -/
theorem ribbonDim_comp_eq {X : C} {ζ : X ⟶ X}
    (hζ : ∀ (Z : C) (f : Z ⊗ X ⟶ X), Z ◁ ζ ≫ f = f ≫ ζ) :
    (ρ_ X).inv ≫ X ◁ ribbonTrace θ ζ ≫ (ρ_ X).hom =
      (ρ_ X).inv ≫ X ◁ ribbonDim θ X ≫ (ρ_ X).hom ≫ ζ := by
  have h := congrArg (fun f => (ρ_ X).inv ≫ X ◁ twistedCup θ X ≫ (α_ X (Xᘁ : C) X).inv ≫ f)
    (hζ (X ⊗ (Xᘁ : C)) ((α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ X).hom))
  rw [ribbonDim, ribbonTrace_eq_twistedCup, ribbonTrace_eq_twistedCup]
  simpa using h

/-- The trace of the operator of a q-trace does not change under conjugation. -/
theorem ribbonTrace_quantumTrace_conj (hθ : IsRibbon θ) {A W : C} [MonObj A] {act : A ⊗ W ⟶ W}
    (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act)
    (hone : η[A] ▷ W ≫ act = (λ_ W).hom) (G : Monodromy A) (U : (Monodromy A)ˣ) (V : C) :
    ribbonTrace θ (invariantOperator act (quantumTrace θ (U.1 * G * U⁻¹.1) V)) =
      ribbonTrace θ (invariantOperator act (quantumTrace θ G V)) := by
  have h : ∀ N : Monodromy A, invariantOperator act (quantumTrace θ N V) =
      strandTrace θ V (matrixOperator act (N V)) := fun N =>
    DefectTQFT.invariantOperator_quantumTrace_strandTrace
      (φ := fun V => matrixOperator act (N V)) (fun _ => rfl) V
  rw [h, h, ribbonTrace_strandTrace hθ, ribbonTrace_strandTrace hθ,
    matrixOperator_monodromy_mul act hmul, matrixOperator_monodromy_mul act hmul,
    ribbonTrace_comm, Category.assoc, ← matrixOperator_monodromy_mul act hmul, Units.inv_mul,
    matrixOperator_monodromy_one act hone, Category.comp_id]

end Strand

section Central

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A X : C} [MonObj A]
  {act : A ⊗ X ⟶ X} (hmul : μ[A] ▷ X ≫ act = (α_ A A X).hom ≫ A ◁ act ≫ act) (c : 𝟙_ C ⟶ A)
  {Z : C} (y : Z ⟶ A)

include hmul

/-- An invariant element times another one acts after it. -/
theorem invariant_mul_comp : ((λ_ Z).inv ≫ (c ⊗ₘ y) ≫ μ[A]) ▷ X ≫ act =
    (y ▷ X ≫ act) ≫ invariantOperator act c := by
  simp only [invariantOperator, comp_whiskerRight, Category.assoc, hmul,
    MonoidalCategory.tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ (y ▷ X) ⊗≫ (c ▷ (A ⊗ X) ≫ A ◁ act) ≫ act := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- An element times an invariant one acts after it. -/
theorem mul_invariant_comp : ((ρ_ Z).inv ≫ (y ⊗ₘ c) ≫ μ[A]) ▷ X ≫ act =
    Z ◁ invariantOperator act c ≫ y ▷ X ≫ act := by
  simp only [invariantOperator, comp_whiskerRight, Category.assoc, hmul,
    MonoidalCategory.tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ Z ◁ (c ▷ X) ⊗≫ (y ▷ (A ⊗ X) ≫ A ◁ act) ≫ act := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Central

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A map that commutes with all maps `Z ⊗ X ⟶ X` is the identity times its trace over the
dimension. -/
theorem ribbonScalarDim_smul_eq [IsFusion k C] {X : C} {ζ : X ⟶ X}
    (hζ : ∀ (Z : C) (f : Z ⊗ X ⟶ X), Z ◁ ζ ≫ f = f ≫ ζ) :
    ribbonScalarDim k θ X • ζ = endScalar k (ribbonTrace θ ζ) • 𝟙 X := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  have h := ribbonDim_comp_eq (θ := θ) hζ
  rw [← endScalar_smul_id_eq hU (ribbonTrace θ ζ), ← endScalar_smul_id_eq hU (ribbonDim θ X)] at h
  simpa [MonoidalLinear.whiskerLeft_smul, ribbonScalarDim] using h.symm

section Dim

variable (k) [IsAlgClosed k] [IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C]

omit [MonoidalLinear k C] in
/-- The dimension of the coend is that of the category. -/
theorem ribbonScalarDim_coend (h : IsModular k θ) (F : CoendAlgebra C) :
    ribbonScalarDim k θ F.X = premodularDim k θ := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨e, -⟩ := exists_biproduct_iso_coend k F
  rw [← ribbonScalarDim_eq_of_iso k θ e, ribbonScalarDim_biproduct k hU, h.1.premodularDim_eq,
    premodularDimAux, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.1.2.1.ribbonScalarDim_tensor k hU, sq]
  exact congrArg (· * ribbonScalarDim k θ a.out)
    (congrArg (endScalar k) (ribbonDim_rightDual h.1.2 a.out))

omit [MonoidalLinear k C] in
/-- The objects `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m` have a dimension other than zero. -/
theorem ribbonScalarDim_labelSpace_ne_zero (h : IsModular k θ) (F : CoendAlgebra C) (g : ℕ) :
    ∀ {m : ℕ} (K : Fin m → TensorCat.SimpleClass C), ribbonScalarDim k θ (labelSpace F g K) ≠ 0
  | 0, _ => by
    classical
    have := IsFusion.simple_unit k C
    induction g with
    | zero => exact ribbonScalarDim_ne_zero k θ (𝟙_ C)
    | succ g ih =>
      refine (h.1.2.1.ribbonScalarDim_tensor k IsTensor.unit_end _ _).trans_ne (mul_ne_zero ih ?_)
      rw [ribbonScalarDim_coend k h]
      exact (h.isUnit_premodularDim k).ne_zero
  | m + 1, K =>
    (h.1.2.1.ribbonScalarDim_tensor k IsTensor.unit_end _ _).trans_ne (mul_ne_zero
      (ribbonScalarDim_labelSpace_ne_zero h F g _) (ribbonScalarDim_ne_zero k θ _))

end Dim

namespace IsMarkedAction

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {g m : ℕ}
  {act : ∀ X : Fin m → C, (graphAlgebra F g m).X ⊗ markedSpace F g X ⟶ markedSpace F g X}
  (ha : IsMarkedAction k θ F g m act) (φ : graphAlgebra F g m ≅ graphAlgebra F g m)

include ha

/-- When an invariant element acts by scalars, the operators of its image under an automorphism
commute with all maps. -/
theorem whiskerLeft_labelOperator_comp {c : 𝟙_ C ⟶ (graphAlgebra F g m).X}
    {t : (Fin m → TensorCat.SimpleClass C) → k} (hc : ∀ K, labelOperator k act K c = t K • 𝟙 _)
    (K : Fin m → TensorCat.SimpleClass C) (Z : C) (f : Z ⊗ labelSpace F g K ⟶ labelSpace F g K) :
    Z ◁ labelOperator k act K (c ≫ φ.hom.hom) ≫ f = f ≫ labelOperator k act K (c ≫ φ.hom.hom) := by
  classical
  obtain ⟨y, hy⟩ := (ha.faithful Z).2 (Function.update (fun _ => 0) K f)
  have hyK : y ▷ labelSpace F g K ≫ act (fun j => (K j).out) = f :=
    (congrFun hy K).trans (Function.update_self ..)
  let x := y ≫ φ.inv.hom
  have hx : x ≫ φ.hom.hom = y := by
    rw [Category.assoc, ← Mon.comp_hom', φ.inv_hom_id]
    exact Category.comp_id y
  have h₁ : (λ_ Z).inv ≫ (c ⊗ₘ x) ≫ μ[(graphAlgebra F g m).X] =
      (ρ_ Z).inv ≫ (x ⊗ₘ c) ≫ μ[(graphAlgebra F g m).X] := by
    refine (ha.faithful Z).1 (funext fun L => ?_)
    refine (invariant_mul_comp (ha.mul_comp _) c x).trans
      (Eq.trans ?_ (mul_invariant_comp (ha.mul_comp _) c x).symm)
    have h := hc L
    change invariantOperator _ c = _ at h
    rw [h, Linear.comp_smul, Category.comp_id, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Category.id_comp]
  have h₂ : (λ_ Z).inv ≫ ((c ≫ φ.hom.hom) ⊗ₘ y) ≫ μ[(graphAlgebra F g m).X] =
      (ρ_ Z).inv ≫ (y ⊗ₘ (c ≫ φ.hom.hom)) ≫ μ[(graphAlgebra F g m).X] := by
    simpa only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, hx] using
      congrArg (· ≫ φ.hom.hom) h₁
  rw [← hyK]
  refine (mul_invariant_comp (ha.mul_comp _) (c ≫ φ.hom.hom) y).symm.trans
    (Eq.trans ?_ (invariant_mul_comp (ha.mul_comp _) (c ≫ φ.hom.hom) y))
  rw [h₂]

variable [IsAlgClosed k] [IsFusion k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C]

/-- **The q-traces of the loop around a marked point are fixed** by the automorphisms that carry its
matrix to a conjugate. -/
theorem quantumTrace_comp (h : IsModular k θ) {j : Fin m}
    {U : (Monodromy (graphAlgebra F g m).X)ˣ}
    (hφ : ∀ V, generator (graphPattern g m) F (Fin.natAdd (2 * g) j) V ≫ φ.hom.hom =
      (U.1 * generator (graphPattern g m) F (Fin.natAdd (2 * g) j) * U⁻¹.1) V)
    (a : TensorCat.SimpleClass C) :
    quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out ≫ φ.hom.hom =
      quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out := by
  set G := generator (graphPattern g m) F (Fin.natAdd (2 * g) j)
  have e : quantumTrace θ G a.out ≫ φ.hom.hom = quantumTrace θ (U.1 * G * U⁻¹.1) a.out := by
    rw [DefectTQFT.quantumTrace_eq_twistedCup_comp, DefectTQFT.quantumTrace_eq_twistedCup_comp,
      ← hφ]
    exact Category.assoc _ _ _
  refine ha.bijective_labelOperator.1 (funext fun K => ?_)
  have hG : ∀ K, labelOperator k act K (quantumTrace θ G a.out) = _ := fun K => ha.marked j K a
  have h₁ := ribbonScalarDim_smul_eq (k := k) (θ := θ)
    (ha.whiskerLeft_labelOperator_comp φ hG K)
  have h₂ := ribbonScalarDim_smul_eq (k := k) (θ := θ) (X := labelSpace F g K)
    (ζ := labelOperator k act K (quantumTrace θ G a.out)) fun Z f => by
      rw [hG, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Category.comp_id]
  refine smul_right_injective _ (ribbonScalarDim_labelSpace_ne_zero k h F g K)
    (h₁.trans (Eq.trans ?_ h₂.symm))
  rw [e]
  congr 2
  exact ribbonTrace_quantumTrace_conj h.1.2 (ha.mul_comp _) (ha.one_comp _) G U a.out

end IsMarkedAction

end FurtherTheory.AGS
