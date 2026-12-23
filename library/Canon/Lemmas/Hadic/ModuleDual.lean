/-
The dual of a topologically free module of finite rank over a topological Hopf algebra.
-/
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.FormalSeriesMapLinear
import Canon.Lemmas.Hadic.ModuleCategory
import Canon.Lemmas.Hadic.RibbonLaws
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Contraction

/-!
# Duals of topologically free modules

Let `A` be a topological Hopf algebra over `k⟦X⟧`, `h = X`, with antipode `S`.  A topologically
free module `V[[h]]` of finite rank has the dual module `V*[[h]]`, on which `a` acts by the
transpose of the action of `S a`.  The pairing of `V*` with `V` and the element `∑ eᵢ ⊗ eⁱ` of
`V ⊗ V*` are homomorphisms of modules, because of the two halves of the antipode law, and make the
dual module a dual in the monoidal category of topologically free modules.

## Main definitions

* `Hadic.ModuleDual.dual`: the dual module.
* `Hadic.ModuleDual.exactPairing`: the duality of the module and its dual.
-/

open CategoryTheory PowerSeries
open scoped TensorProduct

universe u v

namespace Hadic.ModuleDual

section Series

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A linear map from a completion to formal series takes values with the same first coefficients at
elements that agree to this order. -/
theorem coeff_apply_toCompletion_add {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T] [Algebra k T]
    (φ : completion k S →ₗ[k⟦X⟧] FormalSeries T) (s : S) (y : completion k S) {m n : ℕ}
    (hm : m ≤ n) : coeff m (FormalSeries.toPowerSeries
        (φ (toCompletion k S s + (X ^ (n + 1) : k⟦X⟧) • y))) =
      coeff m (FormalSeries.toPowerSeries (φ (toCompletion k S s))) := by
  rw [map_add, map_smul, map_add, FormalSeries.toPowerSeries_X_pow_smul, map_add,
    coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- Two linear maps from a completion to series of endomorphisms agree after a series of linear maps
if they do so on the algebra that is completed. -/
theorem comp_ofSeries_eq_of_toCompletion {S : Type*} [Ring S] [Algebra k⟦X⟧ S]
    (φ φ' : completion k S →ₗ[k⟦X⟧] FormalSeries (Module.End k V)) (f : ℕ → (V →ₗ[k] W))
    (h : ∀ s : S, FormalHom.comp f (FormalHom.ofSeries
        (FormalSeries.toPowerSeries (φ (toCompletion k S s)))) =
      FormalHom.comp f (FormalHom.ofSeries
        (FormalSeries.toPowerSeries (φ' (toCompletion k S s))))) (z : completion k S) :
    FormalHom.comp f (FormalHom.ofSeries (FormalSeries.toPowerSeries (φ z))) =
      FormalHom.comp f (FormalHom.ofSeries (FormalSeries.toPowerSeries (φ' z))) := by
  funext n
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k S z (n + 1)
  have key := congrFun (h s) n
  simp only [FormalHom.comp_apply, FormalHom.ofSeries_apply] at key ⊢
  refine (Finset.sum_congr rfl fun p hp => ?_).trans (key.trans
    (Finset.sum_congr rfl fun p hp => ?_)) <;>
  rw [coeff_apply_toCompletion_add _ s y (by have := Finset.mem_antidiagonal.1 hp; omega)]

/-- Two linear maps from a completion to series of endomorphisms agree before a series of linear
maps if they do so on the algebra that is completed. -/
theorem ofSeries_comp_eq_of_toCompletion {S : Type*} [Ring S] [Algebra k⟦X⟧ S]
    (φ φ' : completion k S →ₗ[k⟦X⟧] FormalSeries (Module.End k W)) (f : ℕ → (V →ₗ[k] W))
    (h : ∀ s : S, FormalHom.comp (FormalHom.ofSeries
        (FormalSeries.toPowerSeries (φ (toCompletion k S s)))) f =
      FormalHom.comp (FormalHom.ofSeries
        (FormalSeries.toPowerSeries (φ' (toCompletion k S s)))) f) (z : completion k S) :
    FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries (φ z))) f =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries (φ' z))) f := by
  funext n
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k S z (n + 1)
  have key := congrFun (h s) n
  simp only [FormalHom.comp_apply, FormalHom.ofSeries_apply] at key ⊢
  refine (Finset.sum_congr rfl fun p hp => ?_).trans (key.trans
    (Finset.sum_congr rfl fun p hp => ?_)) <;>
  rw [coeff_apply_toCompletion_add _ s y (by have := Finset.mem_antidiagonal.1 hp; omega)]

end Series

section Dual

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The transpose of a series of endomorphisms, coefficient by coefficient. -/
noncomputable def transpose (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    FormalSeries (Module.End k V) →ₗ[k⟦X⟧] FormalSeries (Module.End k (Module.Dual k V)) :=
  FormalSeries.mapLinear (U := Module.End k V) (T := Module.End k (Module.Dual k V))
    Module.Dual.transpose

theorem coeff_transpose (a : FormalSeries (Module.End k V)) (n : ℕ) :
    coeff n (FormalSeries.toPowerSeries (transpose k V a)) =
      Module.Dual.transpose (coeff n (FormalSeries.toPowerSeries a)) :=
  FormalSeries.coeff_mapLinear (U := Module.End k V) (T := Module.End k (Module.Dual k V)) _ a n

theorem transpose_mul (a b : FormalSeries (Module.End k V)) :
    transpose k V (a * b) = transpose k V b * transpose k V a := by
  apply FormalSeries.toPowerSeries.injective
  ext1 n
  rw [coeff_transpose, map_mul FormalSeries.toPowerSeries, coeff_mul,
    map_mul FormalSeries.toPowerSeries, coeff_mul, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_transpose, coeff_transpose]
  rfl

theorem transpose_one : transpose k V 1 = 1 := by
  apply FormalSeries.toPowerSeries.injective
  ext1 n
  rw [coeff_transpose, map_one FormalSeries.toPowerSeries, coeff_one,
    map_one FormalSeries.toPowerSeries, coeff_one]
  split_ifs
  · rfl
  · exact map_zero _

/-- A pairing for which two series of endomorphisms are adjoint carries the one on the first factor
to the other one on the second factor. -/
theorem const_comp_map_rTensor {D : Type*} [AddCommGroup D] [Module k D] (p : D ⊗[k] V →ₗ[k] k)
    (a' : FormalSeries (Module.End k D)) (a : FormalSeries (Module.End k V))
    (h : ∀ n f x, p (coeff n (FormalSeries.toPowerSeries a') f ⊗ₜ x) =
      p (f ⊗ₜ coeff n (FormalSeries.toPowerSeries a) x)) :
    FormalHom.comp (FormalHom.const p) (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (FormalSeries.map (Module.End.rTensorAlgHom k D V) a'))) =
      FormalHom.comp (FormalHom.const p) (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (FormalSeries.map (Module.End.lTensorAlgHom k V D) a))) := by
  rw [FormalHom.const_comp, FormalHom.const_comp]
  funext n
  rw [FormalHom.ofSeries_apply, FormalHom.ofSeries_apply, toPowerSeries_map_rTensor,
    toPowerSeries_map_lTensor, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor]
  apply TensorProduct.ext'
  intro f x
  exact h n f x

variable [Module.Free k V] [Module.Finite k V]

/-- The element `∑ eᵢ ⊗ eⁱ` of a free module of finite rank tensored with its dual, as a linear map
from the scalars. -/
noncomputable def copairing (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] : k →ₗ[k] V ⊗[k] Module.Dual k V :=
  LinearMap.toSpanSingleton k _
    (∑ i, Module.Free.chooseBasis k V i ⊗ₜ[k] (Module.Free.chooseBasis k V).coord i)

/-- The element of a space tensored with its dual carries the transpose on the second factor to the
first factor. -/
theorem transpose_comp_copairing (a : FormalSeries (Module.End k V)) :
    FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries (FormalSeries.map
          (Module.End.lTensorAlgHom k (Module.Dual k V) V) (transpose k V a))))
        (FormalHom.const (copairing k V)) =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries (FormalSeries.map
          (Module.End.rTensorAlgHom k V (Module.Dual k V)) a)))
        (FormalHom.const (copairing k V)) := by
  rw [FormalHom.comp_const, FormalHom.comp_const]
  funext n
  rw [FormalHom.ofSeries_apply, FormalHom.ofSeries_apply, toPowerSeries_map_rTensor,
    toPowerSeries_map_lTensor, FormalHom.coeff_mapAlgHom_rTensor,
    FormalHom.coeff_mapAlgHom_lTensor, coeff_transpose]
  set P := coeff n (FormalSeries.toPowerSeries a)
  set b := Module.Free.chooseBasis k V
  apply LinearMap.ext_ring
  simp only [copairing, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, map_sum,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  have h1 : ∀ i, Module.Dual.transpose P (b.coord i) = ∑ j, b.coord i (P (b j)) • b.coord j :=
    fun i => ((b.sum_dual_apply_smul_coord (Module.Dual.transpose P (b.coord i))).symm :)
  have h2 : ∀ j, P (b j) = ∑ i, b.coord i (P (b j)) • b i := fun j => (b.sum_repr (P (b j))).symm
  calc ∑ i, b i ⊗ₜ[k] Module.Dual.transpose P (b.coord i)
      = ∑ i, ∑ j, b.coord i (P (b j)) • b i ⊗ₜ[k] b.coord j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h1, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun j _ => TensorProduct.tmul_smul _ _ _
    _ = ∑ j, P (b j) ⊗ₜ[k] b.coord j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [h2 j, TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul' _ _ _).symm

/-- The first zigzag identity of the pairing with the dual. -/
theorem contractLeft_copairing :
    ((contractLeft k V).rTensor (Module.Dual k V) ∘ₗ
        (TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).symm.toLinearMap) ∘ₗ
      (copairing k V).lTensor (Module.Dual k V) =
        (TensorProduct.lid k (Module.Dual k V)).symm.toLinearMap ∘ₗ
          (TensorProduct.rid k (Module.Dual k V)).toLinearMap := by
  apply TensorProduct.ext'
  intro f c
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, copairing,
    LinearMap.toSpanSingleton_apply, TensorProduct.tmul_smul, map_smul,
    TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, contractLeft_apply, TensorProduct.rid_tmul,
    TensorProduct.lid_symm_apply]
  congr 1
  conv_rhs => rw [← (Module.Free.chooseBasis k V).sum_dual_apply_smul_coord f,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The second zigzag identity of the pairing with the dual. -/
theorem copairing_contractLeft :
    ((contractLeft k V).lTensor V ∘ₗ
        (TensorProduct.assoc k V (Module.Dual k V) V).toLinearMap) ∘ₗ
      (copairing k V).rTensor V =
        (TensorProduct.rid k V).symm.toLinearMap ∘ₗ (TensorProduct.lid k V).toLinearMap := by
  apply TensorProduct.ext'
  intro c x
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, copairing,
    LinearMap.toSpanSingleton_apply, ← TensorProduct.smul_tmul', map_smul,
    TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, contractLeft_apply, TensorProduct.lid_tmul,
    TensorProduct.rid_symm_apply]
  congr 1
  conv_rhs => rw [← (Module.Free.chooseBasis k V).sum_repr x, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rfl

end Dual

open TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The dual of a topologically free module of finite rank over a topological Hopf algebra: an
element `a` acts by the transpose of the action of `S a`. -/
noncomputable def dual (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] : TopologicallyFreeModule k A where
  V := Module.Dual k M.V
  ρ := AlgHom.ofLinearMap (transpose k M.V ∘ₗ M.ρ.toLinearMap ∘ₗ S)
    (by simp [h.map_one, transpose_one])
    (fun x y => by simp [h.map_mul, transpose_mul])

theorem coeff_dual_ρ_apply (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] (a : A) (n : ℕ) (f : (dual h M).V) :
    coeff n (FormalSeries.toPowerSeries ((dual h M).ρ a)) f =
      (show (dual h M).V from (show Module.Dual k M.V from f) ∘ₗ
        coeff n (FormalSeries.toPowerSeries (M.ρ (S a)))) :=
  LinearMap.congr_fun (coeff_transpose (M.ρ (S a)) n) (show Module.Dual k M.V from f)

/-- The pairing of a dual module with the module, a linear map of the spaces of constant terms. -/
noncomputable def pairing (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] : (dual h M).V ⊗[k] M.V →ₗ[k] k :=
  contractLeft k M.V

theorem pairing_tmul (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] (f : Module.Dual k M.V) (x : M.V) :
    pairing h M ((show (dual h M).V from f) ⊗ₜ x) = f x :=
  contractLeft_apply f x

/-- On the pairing of a dual module with the module, `a ⊗̂ b` acts as `S(a) b` on the module. -/
theorem const_pairing_comp_tensorAction (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] (z : completedTensor k A A) :
    FormalHom.comp (FormalHom.const (pairing h M)) (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (tensorAction (dual h M) M z))) =
      FormalHom.comp (FormalHom.const (pairing h M)) (FormalHom.ofSeries
        (FormalSeries.toPowerSeries (FormalSeries.map (Module.End.lTensorAlgHom k M.V (dual h M).V)
          (M.ρ (mulMap k S LinearMap.id z))))) := by
  refine comp_ofSeries_eq_of_toCompletion (tensorAction (dual h M) M).toLinearMap
    ((FormalSeries.map (Module.End.lTensorAlgHom k M.V (dual h M).V)).toLinearMap ∘ₗ
      M.ρ.toLinearMap ∘ₗ mulMap k S LinearMap.id) (FormalHom.const (pairing h M)) (fun s => ?_) z
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    have e : toCompletion k (A ⊗[k⟦X⟧] A) (a ⊗ₜ b) = tmul k a b := rfl
    have e1 : ∀ (x : A), FormalHom.comp (FormalHom.const (pairing h M)) (FormalHom.ofSeries
        (FormalSeries.toPowerSeries (FormalSeries.map (Module.End.rTensorAlgHom k (dual h M).V M.V)
          ((dual h M).ρ x)))) = _ := fun x => const_comp_map_rTensor (pairing h M) ((dual h M).ρ x)
            (M.ρ (S x)) fun n f y => by
          rw [coeff_dual_ρ_apply]
          exact (contractLeft_apply _ _).trans (contractLeft_apply _ _).symm
    simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, e, tensorAction_tmul, mulMap_tmul,
      LinearMap.id_apply, map_mul, FormalHom.ofSeries_mul]
    rw [← FormalHom.comp_assoc, e1, FormalHom.comp_assoc]
  | add s s' hs hs' =>
    simp only [map_add, FormalHom.ofSeries_add, FormalHom.comp_add, hs, hs']

/-- The pairing of a dual module with the module is a homomorphism to the unit module. -/
theorem intertwines_pairing (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] (a : A) : Intertwines (FormalHom.const (pairing h M))
      ((tensorObj Δ (dual h M) M).ρ a) ((unit ε).ρ a) := by
  refine (const_pairing_comp_tensorAction h M (Δ a)).trans ?_
  rw [(h.mul_comul a).1, AlgHom.commutes, AlgHom.commutes]
  exact intertwines_algebraMap _ (ε a)

/-- The element `∑ eᵢ ⊗ eⁱ` of a module tensored with its dual, as a linear map of the spaces of
constant terms. -/
noncomputable def coform (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] : k →ₗ[k] M.V ⊗[k] (dual h M).V :=
  copairing k M.V

/-- On the element `∑ eᵢ ⊗ eⁱ`, `a ⊗̂ b` acts as `a S(b)` on the module. -/
theorem tensorAction_comp_const_coform (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] (z : completedTensor k A A) :
    FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction M (dual h M) z)))
        (FormalHom.const (coform h M)) =
      FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (FormalSeries.map (Module.End.rTensorAlgHom k M.V (dual h M).V)
          (M.ρ (mulMap k LinearMap.id S z))))) (FormalHom.const (coform h M)) := by
  refine ofSeries_comp_eq_of_toCompletion (tensorAction M (dual h M)).toLinearMap
    ((FormalSeries.map (Module.End.rTensorAlgHom k M.V (dual h M).V)).toLinearMap ∘ₗ
      M.ρ.toLinearMap ∘ₗ mulMap k LinearMap.id S) (FormalHom.const (coform h M)) (fun s => ?_) z
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    have e : toCompletion k (A ⊗[k⟦X⟧] A) (a ⊗ₜ b) = tmul k a b := rfl
    have e1 : ∀ x : A, FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (FormalSeries.map (Module.End.lTensorAlgHom k (dual h M).V M.V) ((dual h M).ρ x))))
          (FormalHom.const (coform h M)) =
        FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries
        (FormalSeries.map (Module.End.rTensorAlgHom k M.V (dual h M).V) (M.ρ (S x)))))
          (FormalHom.const (coform h M)) := fun x => transpose_comp_copairing (M.ρ (S x))
    simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, e, tensorAction_tmul, mulMap_tmul,
      LinearMap.id_apply, map_mul, FormalHom.ofSeries_mul]
    rw [FormalHom.comp_assoc, e1, FormalHom.comp_assoc]
  | add s s' hs hs' =>
    simp only [map_add, FormalHom.ofSeries_add, FormalHom.add_comp, hs, hs']

/-- The element `∑ eᵢ ⊗ eⁱ` is a homomorphism from the unit module. -/
theorem intertwines_coform (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] (a : A) : Intertwines (FormalHom.const (coform h M)) ((unit ε).ρ a)
      ((tensorObj Δ M (dual h M)).ρ a) := by
  refine Eq.trans ?_ (tensorAction_comp_const_coform h M (Δ a)).symm
  rw [(h.mul_comul a).2, AlgHom.commutes, AlgHom.commutes]
  exact intertwines_algebraMap _ (ε a)

/-- A module of finite rank and its dual are an exact pairing. -/
@[instance_reducible]
noncomputable def exactPairing (h : IsAntipode k Δ ε S) (M : TopologicallyFreeModule k A)
    [Module.Finite k M.V] :
    @ExactPairing _ _ (monoidalCategory h.isBialgebra) M (dual h M) :=
  letI := monoidalCategory h.isBialgebra
  { coevaluation' := ⟨FormalHom.const (coform h M), intertwines_coform h M⟩
    evaluation' := ⟨FormalHom.const (pairing h M), intertwines_pairing h M⟩
    coevaluation_evaluation' := by
      apply Subtype.ext
      change FormalHom.comp (FormalHom.comp (FormalHom.rTensor _ (FormalHom.const (pairing h M)))
        (FormalHom.const (TensorProduct.assoc k (dual h M).V M.V (dual h M).V).symm.toLinearMap))
        (FormalHom.lTensor _ (FormalHom.const (coform h M))) = FormalHom.comp
          (FormalHom.const (TensorProduct.lid k (dual h M).V).symm.toLinearMap)
          (FormalHom.const (TensorProduct.rid k (dual h M).V).toLinearMap)
      rw [FormalHom.rTensor_const, FormalHom.lTensor_const, FormalHom.const_comp_const,
        FormalHom.const_comp_const, FormalHom.const_comp_const]
      exact congrArg FormalHom.const contractLeft_copairing
    evaluation_coevaluation' := by
      apply Subtype.ext
      change FormalHom.comp (FormalHom.comp (FormalHom.lTensor _ (FormalHom.const (pairing h M)))
        (FormalHom.const (TensorProduct.assoc k M.V (dual h M).V M.V).toLinearMap))
        (FormalHom.rTensor _ (FormalHom.const (coform h M))) = FormalHom.comp
          (FormalHom.const (TensorProduct.rid k M.V).symm.toLinearMap)
          (FormalHom.const (TensorProduct.lid k M.V).toLinearMap)
      rw [FormalHom.rTensor_const, FormalHom.lTensor_const, FormalHom.const_comp_const,
        FormalHom.const_comp_const, FormalHom.const_comp_const]
      exact congrArg FormalHom.const copairing_contractLeft }

end Hadic.ModuleDual
