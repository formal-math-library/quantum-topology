import Canon.Lemmas.AGS.CoendExistence
import Canon.Lemmas.AGS.RibbonRoot
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex

/-!
# Values in the part cut out at given labels

The part that `χ⁰` and the projections at the labels `K` cut out of the invariant elements knows
its labels: the quantum characters of the loop around the `j`-th marked point are the numbers
`s_{K j, a} / d(K j)` in it.

## Main results

* `FurtherTheory.AGS.isCornerMap_quantumCharacter`: the value of the quantum characters.
* `FurtherTheory.AGS.exists_cornerMap_cyclicThree`: on the sphere with two points a label and its
  dual are told apart.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj TensorCat
open _root_.AGS

namespace FurtherTheory.AGS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ κ κ' : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g m : ℕ}

/-- The quantum character `c^a` of the loop around a marked point of label `K j` is the number
`s_{K j, a} / d(K j)` in the part at the labels `K`. -/
theorem isCornerMap_quantumCharacter (h : IsModular k θ) (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
    {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸}
    (hπ : IsCornerMap k (markedProjection k κ F g K M) π) (hκ' : κ' ≪≫ κ' = θ.symm) (j : Fin m)
    (a : TensorCat.SimpleClass C) :
    π (quantumCharacter κ' (loopMonodromy κ' (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) =
      algebraMap k 𝔸 (sMatrix k θ (K j) a / ribbonScalarDim k θ (K j).out) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨-, hm, h1, -⟩ := hπ
  obtain ⟨act, ha⟩ := exists_markedAction (k := k) h F g m
  have hc : quantumCharacter κ' (loopMonodromy κ' (graphPattern g m) F (Fin.natAdd (2 * g) j))
      a.out = quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out := by
    have hr : IsRibbon (κ' ≪≫ κ').symm := by
      rw [hκ', Iso.symm_symm_eq]
      exact h.1.2
    rw [quantumCharacter, hκ', Iso.symm_symm_eq, loopMonodromy_eq_scale hr, Monodromy.scale_scale,
      add_neg_cancel, Monodromy.scale_zero]
  have e : invariantMul (markedProjection k κ F g K M)
      (quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) =
        (sMatrix k θ (K j) a / ribbonScalarDim k θ (K j).out) • markedProjection k κ F g K M := by
    refine ha.bijective_labelOperator.1 (funext fun L => ?_)
    show labelOperator k act L _ = labelOperator k act L _
    rw [ha.labelOperator_mul, map_smul, ha.labelOperator_markedProjection h hκ hM,
      show labelOperator k act L _ = _ from ha.marked j L a, Linear.smul_comp, Category.id_comp]
    split_ifs with hL
    · rw [hL]
    · rw [smul_zero, smul_zero]
  rw [hc, ← _root_.one_mul (π _), ← h1, ← hm, e, map_smul, h1, Algebra.algebraMap_eq_smul_one]

open groupCohomology in
/-- In the pointed category of `ℤ/3`, on the sphere with two points labelled by a class `x` and its
dual, the quantum character `c^x` of the first loop is not the number of the dual label. -/
theorem exists_cornerMap_cyclicThree :
    ∃ (F : CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex),
        (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex)) ≅ 𝟭 _)
      (M : Monodromy (graphAlgebra F 0 2).X) (x : VecG.ClassThreeComplex)
      (π : (𝟙_ _ ⟶ (graphAlgebra F 0 2).X) →ₗ[ℂ]
        Module.End ℂ (𝟙_ _ ⟶ labelSpace F 0 ![x, SimpleClass.dual ℂ x])),
      κ ≪≫ κ = (VecG.twist VecG.cyclicThreeComplex).symm ∧ IsBoundaryMonodromy κ F 0 2 M ∧
        IsCornerMap ℂ (markedProjection ℂ κ F 0 ![x, SimpleClass.dual ℂ x] M) π ∧
        π (quantumCharacter κ (loopMonodromy κ (graphPattern 0 2) F (Fin.natAdd (2 * 0) 0))
            x.out) ≠
          algebraMap ℂ _ (sMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) (SimpleClass.dual ℂ x) x /
            ribbonScalarDim ℂ (VecG.twist VecG.cyclicThreeComplex) (SimpleClass.dual ℂ x).out) := by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclicThreeComplex)
  let θ := VecG.twist VecG.cyclicThreeComplex
  have h : IsModular ℂ θ := VecG.isModular_cyclicThreeComplex
  have : IsFusion ℂ D := VecG.isFusion
  let _ := VecG.fintypeClassThreeComplex
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso ℂ θ.symm
  obtain ⟨M, hM⟩ := exists_isBoundaryMonodromy h.1.2 hκ F 0 2
  obtain ⟨act, ha⟩ := exists_markedAction (k := ℂ) h F 0 2
  let x := VecG.classThreeComplex (Multiplicative.ofAdd 1)
  have hne : sMatrix ℂ θ (SimpleClass.dual ℂ x) x / ribbonScalarDim ℂ θ (SimpleClass.dual ℂ x).out ≠
      sMatrix ℂ θ x x / ribbonScalarDim ℂ θ x.out := fun e => by
    have := h.1.1
    rw [ribbonScalarDim, h.1.2.ribbonDim_dual_out ℂ, ← ribbonScalarDim,
      div_left_inj' (ribbonScalarDim_ne_zero ℂ _ _), ← dualSMatrix_apply_eq_sMatrix,
      VecG.dualSMatrix_cyclicThreeComplex, VecG.sMatrix_cyclicThreeComplex,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
      VecG.cubeRootUnit_pow_eq_pow_iff] at e
    revert e
    decide
  obtain ⟨-, -, π, hπ⟩ := ha.isCornerAlgebra_markedProjection h hκ hM ![x, SimpleClass.dual ℂ x]
    (LinearEquiv.refl ℂ _)
  refine ⟨F, hadj, κ, M, x, π, hκ, hM, hπ, fun e => ?_⟩
  rw [isCornerMap_quantumCharacter h hκ hM hπ hκ 0 x] at e
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ x
  have hf : η_ x.out (SimpleClass.dual ℂ x).out ≫ (λ_ x.out).inv ▷ (SimpleClass.dual ℂ x).out ≠ 0 :=
    fun h' => id_nonzero x.out <| by
      have h'' := ExactPairing.evaluation_coevaluation x.out (SimpleClass.dual ℂ x).out
      rw [(cancel_mono ((λ_ x.out).inv ▷ (SimpleClass.dual ℂ x).out)).1 (h'.trans zero_comp.symm),
        MonoidalPreadditive.zero_whiskerRight, zero_comp] at h''
      rw [← cancel_epi (λ_ x.out).hom, ← cancel_mono (ρ_ x.out).inv, Category.comp_id, ← h'',
        comp_zero, zero_comp]
  refine hne (smul_left_injective ℂ hf ?_)
  exact (congrArg (fun T : Module.End ℂ _ => T _) e).symm

end FurtherTheory.AGS
