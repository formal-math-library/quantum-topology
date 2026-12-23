/-
The partial trace of an endomorphism of a tensor product of finite-dimensional representations
of a Hopf algebra with a pivotal element.
-/
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.Hopf.RepCoevaluation

/-!
# Partial traces of finite-dimensional representations

Let `A` be a Hopf algebra over a field `k` with a pivotal element `g`, and let `M`, `W` be
finite-dimensional representations of `A`.  An endomorphism `f` of the representation `M ⊗ W`
has a partial trace over `W`, an endomorphism of the representation `M`: the factor `W` is
closed into a loop with the coevaluation of `W`, the pivotal isomorphism of `g` and the
evaluation of the dual of `W`.

* `Hopf.FDRep.partialTrace hg f`: the partial trace, a morphism `M ⟶ M`.
* `Hopf.FDRep.partialTrace_val_apply`: in a basis `b` of `W` it sends `m` to
  `∑ i, (id ⊗ bᵢ* ∘ g) (f (m ⊗ bᵢ))`.
* `Hopf.FDRep.partialTrace_comp_eq`: it is natural in the factor that is kept.
* `Hopf.FDRep.rightTrace_partialTrace`: the right trace of the partial trace of `f` is the
  right trace of `f`.
-/

open scoped TensorProduct

/-- For every basis `b` of a finite-dimensional space the coevaluation sends `1` to
`∑ bᵢ ⊗ bᵢ*`. -/
theorem coevaluation_apply_one_eq_sum {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) :
    coevaluation k V 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
  apply LinearMap.tensorDualToEnd_injective (k := k) (V := V)
  rw [LinearMap.tensorDualToEnd_coevaluation]
  refine LinearMap.ext fun w => ?_
  rw [map_sum, LinearMap.sum_apply]
  simp only [LinearMap.tensorDualToEnd_tmul, LinearMap.id_apply, Module.Basis.coord_apply]
  exact (b.sum_repr w).symm

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- The partial trace over `W` of an endomorphism `f` of the representation `M ⊗ W`, for the
pivotal structure of the pivotal element `g`: the composite
`M ⟶ M ⊗ (W ⊗ W*) ⟶ (M ⊗ W) ⊗ W* ⟶ (M ⊗ W) ⊗ W* ⟶ M ⊗ (W ⊗ W*) ⟶ M ⊗ (W** ⊗ W*) ⟶ M` of
the coevaluation of `W`, the morphism `f`, the pivotal isomorphism of `W` and the evaluation
of `W*`. -/
noncomputable def partialTrace (hg : IsPivotalElem k g) {M W : FDRep k A}
    (f : M ⊗ W ⟶ M ⊗ W) : M ⟶ M :=
  (ρ_ M).inv ≫ M ◁ η_ W (Wᘁ : FDRep k A) ≫ (α_ M W (Wᘁ : FDRep k A)).inv ≫
    f ▷ (Wᘁ : FDRep k A) ≫ (α_ M W (Wᘁ : FDRep k A)).hom ≫
    M ◁ ((pivotalIso hg W).hom ▷ (Wᘁ : FDRep k A) ≫
      ε_ (Wᘁ : FDRep k A) ((Wᘁ : FDRep k A)ᘁ : FDRep k A)) ≫ (ρ_ M).hom

/-- Closing the factor `W` of a vector `t` of `M ⊗ W` against a functional `φ`, with the
pivotal isomorphism of `g`, contracts `t` with the functional `φ ∘ g`. -/
theorem rid_whiskerLeft_pivotal_evaluation_assoc (hg : IsPivotalElem k g) (M W : FDRep k A)
    (t : M.V ⊗[k] W.V) (φ : Module.Dual k W.V) :
    TensorProduct.rid k M.V
        (TensorProduct.map LinearMap.id
          ((ε_ (Wᘁ : FDRep k A) ((Wᘁ : FDRep k A)ᘁ : FDRep k A)).1 ∘ₗ
            TensorProduct.map (pivotalIso hg W).hom.1 LinearMap.id)
          (TensorProduct.assoc k M.V W.V (Module.Dual k W.V) (t ⊗ₜ[k] φ))) =
      TensorProduct.rid k M.V (LinearMap.lTensor M.V (φ ∘ₗ W.ρ g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m w => rfl
  | add t₁ t₂ h₁ h₂ =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, h₁, h₂, map_add, map_add]

/-- The partial trace in a basis `b` of `W`: it sends `m` to `∑ i, (id ⊗ bᵢ* ∘ g) (f (m ⊗ bᵢ))`,
where `bᵢ*` is the coordinate functional of `bᵢ` and `M ⊗ k` is identified with `M`. -/
theorem partialTrace_val_apply (hg : IsPivotalElem k g) {M W : FDRep k A} (f : M ⊗ W ⟶ M ⊗ W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W.V) (m : M.V) :
    (partialTrace hg f).1 m =
      ∑ i, TensorProduct.rid k M.V
        (LinearMap.lTensor M.V (b.coord i ∘ₗ W.ρ g) (f.1 (m ⊗ₜ[k] b i))) := by
  have h1 : (M ◁ η_ W (Wᘁ : FDRep k A)).1 ((ρ_ M).inv.1 m) =
      ∑ i, m ⊗ₜ[k] (b i ⊗ₜ[k] b.coord i) := by
    change m ⊗ₜ[k] (coevaluation k W.V 1) = _
    rw [coevaluation_apply_one_eq_sum b, TensorProduct.tmul_sum]
  change (ρ_ M).hom.1 ((M ◁ ((pivotalIso hg W).hom ▷ (Wᘁ : FDRep k A) ≫
      ε_ (Wᘁ : FDRep k A) ((Wᘁ : FDRep k A)ᘁ : FDRep k A))).1
    ((α_ M W (Wᘁ : FDRep k A)).hom.1 ((f ▷ (Wᘁ : FDRep k A)).1
      ((α_ M W (Wᘁ : FDRep k A)).inv.1
        ((M ◁ η_ W (Wᘁ : FDRep k A)).1 ((ρ_ M).inv.1 m)))))) = _
  rw [h1]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact rid_whiskerLeft_pivotal_evaluation_assoc hg M W (f.1 (m ⊗ₜ[k] b i)) (b.coord i)

/-- The partial trace is natural in the factor that is kept: if `h : M ⟶ N` intertwines the
endomorphisms `f` of `M ⊗ W` and `f'` of `N ⊗ W`, it intertwines their partial traces. -/
theorem partialTrace_comp_eq (hg : IsPivotalElem k g) {M N W : FDRep k A}
    (f : M ⊗ W ⟶ M ⊗ W) (f' : N ⊗ W ⟶ N ⊗ W) (h : M ⟶ N) (hf : f ≫ h ▷ W = h ▷ W ≫ f') :
    partialTrace hg f ≫ h = h ≫ partialTrace hg f' := by
  classical
  apply hom_ext
  refine LinearMap.ext fun m => ?_
  let b := Module.finBasis k W.V
  rw [comp_val, comp_val, LinearMap.comp_apply, LinearMap.comp_apply,
    partialTrace_val_apply hg f b, partialTrace_val_apply hg f' b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : f'.1 (h.1 m ⊗ₜ[k] b i) = TensorProduct.map h.1 LinearMap.id (f.1 (m ⊗ₜ[k] b i)) :=
    (LinearMap.congr_fun (congrArg Subtype.val hf) (m ⊗ₜ[k] b i)).symm
  rw [h2]
  generalize f.1 (m ⊗ₜ[k] b i) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m' w =>
    change h.1 (TensorProduct.rid k M.V (m' ⊗ₜ[k] _)) = TensorProduct.rid k N.V (h.1 m' ⊗ₜ[k] _)
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]
    rfl
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The trace of `A ∘ P`, where `P` is the partial trace over `W` of an endomorphism `T` of
`M ⊗ W` weighted by an endomorphism `B` of `W`, is the trace of `(A ⊗ B) ∘ T`. -/
theorem _root_.LinearMap.trace_comp_sum_rid_lTensor {k M W : Type*} [Field k] [AddCommGroup M]
    [Module k M] [AddCommGroup W] [Module k W] [FiniteDimensional k M] [FiniteDimensional k W]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W) (A : Module.End k M)
    (B : Module.End k W) (T : Module.End k (M ⊗[k] W)) (P : Module.End k M)
    (hP : ∀ m, P m = ∑ i, TensorProduct.rid k M
      (LinearMap.lTensor M (b.coord i ∘ₗ B) (T (m ⊗ₜ[k] b i)))) :
    LinearMap.trace k M (A ∘ₗ P) = LinearMap.trace k (M ⊗[k] W) (TensorProduct.map A B ∘ₗ T) := by
  classical
  let c := Module.finBasis k M
  have key : ∀ (t : M ⊗[k] W) (j : Fin (Module.finrank k M)) (i : ι),
      (c.tensorProduct b).repr (TensorProduct.map A B t) (j, i) =
        c.repr (A (TensorProduct.rid k M (LinearMap.lTensor M (b.coord i ∘ₗ B) t))) j := by
    intro t j i
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m' u' =>
      rw [TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, map_smul,
        Finsupp.smul_apply]
      rfl
    | add t₁ t₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]
  rw [LinearMap.trace_eq_matrix_trace k c, LinearMap.trace_eq_matrix_trace k (c.tensorProduct b),
    Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, hP, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    Module.Basis.tensorProduct_apply, key]

/-- The right trace of the partial trace over `W` of an endomorphism `f` of `M ⊗ W`, for the
pivotal structure of `g`, is the right trace of `f`. -/
theorem rightTrace_partialTrace (hg : IsPivotalElem k g) {M W : FDRep k A}
    (f : M ⊗ W ⟶ M ⊗ W) :
    @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory hg) M (partialTrace hg f) =
      @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory hg) (M ⊗ W) f := by
  classical
  rw [rightTrace_eq, rightTrace_eq]
  congr 1
  have h := LinearMap.trace_comp_sum_rid_lTensor (Module.finBasis k W.V) (M.ρ g) (W.ρ g) f.1
    (partialTrace hg f).1 (fun m => partialTrace_val_apply hg f _ m)
  rw [Hopf.quantumTraceB, Hopf.quantumTraceB, h]
  congr 2
  exact (tensorRep_of_isGroupLikeElem M.ρ W.ρ hg.isGroupLikeElem).symm

end FDRep

end Hopf
