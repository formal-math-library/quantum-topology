/-
The crossed product of an algebra in the category of representations with the quantum group.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic
import Canon.FurtherTheory.HadicRepAlgebra
import Canon.Lemmas.FurtherTheory.HadicRep.QuantumAlgebra

/-!
# The crossed product with the quantum group

An algebra in the category of representations and the h-adic quantum group generate their crossed
product, in which the elements of the quantum group pass those of the algebra by their action. It
acts on the products of the algebra with the weight representations.

## Main definitions

* `FurtherTheory.HadicRepAlgebra.IsCovariant`: the exchange relation of the crossed product.
* `FurtherTheory.HadicRepAlgebra.crossedProduct`: the crossed product.

## Main results

* `FurtherTheory.HadicRepAlgebra.normalForm_bijective`: if the algebra has no torsion, the products
  of its elements with those of the quantum group are a normal form.
* `FurtherTheory.HadicRepAlgebra.IsCovariant.existsUnique_lift`: the universal property.
* `FurtherTheory.HadicRepAlgebra.commute_quantum_iff`: the elements of the algebra that commute with
  the quantum group are the invariant ones.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

/-- Maps of `U` that separate its elements also separate those of `M ⊗ U`, for `M` without
torsion over a principal ideal domain. -/
theorem eq_zero_of_lTensor {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {M U J : Type*} [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] [AddCommGroup U]
    [Module R U] {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)]
    [∀ j, Module.Flat R (N j)] (e : ∀ j, U →ₗ[R] N j) (he : ∀ u, (∀ j, e j u = 0) → u = 0)
    {z : M ⊗[R] U} (hz : ∀ j, (e j).lTensor M z = 0) : z = 0 := by
  obtain ⟨M₀, _, h⟩ := exists_finite_submodule_left_of_setFinite {z} (Set.finite_singleton z)
  obtain ⟨z₀, rfl⟩ := h (Set.mem_singleton z)
  have hz₀ (j) : (e j).lTensor M₀ z₀ = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap M₀.subtype M₀.injective_subtype ?_
    rw [map_zero, ← hz j, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  let b := Module.Free.chooseBasis R M₀
  have hu : equivFinsuppOfBasisLeft b z₀ = 0 := Finsupp.ext fun k => he _ fun j => by
    have h : e j ∘ₗ (TensorProduct.lid R U).toLinearMap ∘ₗ (b.coord k).rTensor U =
        (TensorProduct.lid R (N j)).toLinearMap ∘ₗ (b.coord k).rTensor (N j) ∘ₗ (e j).lTensor M₀ :=
      TensorProduct.ext' fun _ _ => by simp
    rw [equivFinsuppOfBasisLeft_apply]
    refine (LinearMap.congr_fun h z₀).trans ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz₀ j, map_zero, map_zero]
  rw [(LinearEquiv.map_eq_zero_iff _).1 hu, map_zero]

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

namespace HadicRepAlgebra

variable (X : HadicRepAlgebra Λ B α)

/-- The action of the quantum group on the algebra. -/
abbrev act : quantumAlgebra Λ B α →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ X :=
  IsHadicRep.act X.iSup_range

/-- The action of the quantum group on products. -/
theorem act_mul (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) (a b : X) :
    X.act (quantumEntry g i j) (a * b) =
      ∑ k, X.act (quantumEntry g i k) a * X.act (quantumEntry g k j) b := by
  have hX : IsHadicRep Λ B α X.op := X.iSup_range
  have h : X.act (quantumEntry g i j) ∘ₗ LinearMap.mul' ℂ⟦X⟧ X =
      LinearMap.mul' ℂ⟦X⟧ X ∘ₗ hX.tensorEntry hX g i j :=
    hX.hom_ext₂ hX fun W W' f f' hf hf' w w' =>
      (hX.act_apply _ (X.isEquivariant_mul W W' f f' hf hf') (w ⊗ₜ w')).trans
        (congrArg (LinearMap.mul' ℂ⟦X⟧ X)
          (LinearMap.congr_fun (hX.tensorEntry_map hX hf hf' g i j) (w ⊗ₜ w'))).symm
  refine (LinearMap.congr_fun h (a ⊗ₜ b)).trans ?_
  simp [IsHadicRep.tensorEntry]

/-- An invariant element, as a map from the trivial representation. -/
theorem isEquivariant_toSpanSingleton {a : X} (ha : ∀ g, X.op g a = 0) :
    IsEquivariant X.op (HadicWeightRep.trivial Λ B α) (LinearMap.toSpanSingleton ℂ⟦X⟧ X a) :=
  fun g => by
    have h0 : generatorOp (HadicWeightRep.trivial Λ B α) g (1 : ℂ⟦X⟧) = (0 : ℂ⟦X⟧) := by
      obtain x | i | i := g <;> rfl
    exact LinearMap.ext_ring ((congrArg (LinearMap.toSpanSingleton ℂ⟦X⟧ X a) h0).trans
      ((map_zero _).trans ((ha g).symm.trans (congrArg (X.op g) (one_smul ℂ⟦X⟧ a).symm))))

/-- The quantum group acts on an invariant element by the counit. -/
theorem act_of_invariant {a : X} (ha : ∀ g, X.op g a = 0) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) :
    X.act (quantumEntry g i j) a = (1 : Matrix (Fin 2) (Fin 2) ℂ⟦X⟧) i j • a := by
  have h := IsHadicRep.act_apply X.iSup_range (quantumEntry g i j)
    (X.isEquivariant_toSpanSingleton ha) (1 : ℂ⟦X⟧)
  refine (congrArg (X.act _) (one_smul ℂ⟦X⟧ a)).symm.trans (h.trans ?_)
  refine congrArg (· • a) ((congrArg (fun P : Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ ℂ⟦X⟧) =>
    P i j 1) (generatorMatrix_trivial g)).trans ?_)
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

section Covariant

variable {X} {D : Type*} [Semiring D] [Algebra ℂ⟦X⟧ D] {f : X →ₐ[ℂ⟦X⟧] D}
  {φ : quantumAlgebra Λ B α →ₐ[ℂ⟦X⟧] D}

variable (f φ) in
/-- The **covariance** of two maps of algebras, of `X` and of the quantum group: elements of the
quantum group pass those of `X` by their action, through the coproduct. -/
def IsCovariant : Prop :=
  ∀ g i j a, φ (quantumEntry g i j) * f a =
    ∑ k, f (X.act (quantumEntry g i k) a) * φ (quantumEntry g k j)

variable (f φ) in
/-- The products of the values of two maps of algebras. -/
def normalForm : X ⊗[ℂ⟦X⟧] quantumAlgebra Λ B α →ₗ[ℂ⟦X⟧] D :=
  LinearMap.mul' ℂ⟦X⟧ D ∘ₗ TensorProduct.map f.toLinearMap φ.toLinearMap

theorem IsCovariant.quantum_mul_mem (h : IsCovariant f φ) (u : quantumAlgebra Λ B α) {d : D}
    (hd : d ∈ LinearMap.range (normalForm f φ)) : φ u * d ∈ LinearMap.range (normalForm f φ) := by
  revert d
  induction u using quantumAlgebra_induction with
  | entry g i j =>
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, mul_add]; exact add_mem hy hz
    | tmul a v =>
      refine ⟨∑ k, X.act (quantumEntry g i k) a ⊗ₜ (quantumEntry g k j * v), ?_⟩
      simp only [normalForm, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, LinearMap.mul'_apply, map_mul, ← mul_assoc]
      rw [← Finset.sum_mul, h]
  | algebraMap r =>
    intro d hd
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hd
  | add u v hu hv =>
    intro d hd
    rw [map_add, add_mul]
    exact add_mem (hu hd) (hv hd)
  | mul u v hu hv =>
    intro d hd
    rw [map_mul, mul_assoc]
    exact hu (hv hd)

/-- **Normal form**: the products of values of covariant maps form an algebra. -/
theorem IsCovariant.range_normalForm (h : IsCovariant f φ) :
    LinearMap.range (normalForm f φ) = Subalgebra.toSubmodule (f.range ⊔ φ.range) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
    | tmul a u =>
      exact (f.range ⊔ φ.range).mul_mem (le_sup_left (a := f.range) (b := φ.range) ⟨a, rfl⟩)
        (le_sup_right (a := f.range) (b := φ.range) ⟨u, rfl⟩)
  · let S : Subalgebra ℂ⟦X⟧ D := (LinearMap.range (normalForm f φ)).toSubalgebra
      ⟨1 ⊗ₜ 1, by simp [normalForm]⟩ ?_
    · have hS : f.range ⊔ φ.range ≤ S := sup_le ?_ ?_
      · exact hS
      · rintro _ ⟨a, rfl⟩
        exact ⟨a ⊗ₜ 1, by simp [normalForm]⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨1 ⊗ₜ u, by simp [normalForm]⟩
    · rintro _ d ⟨z, rfl⟩ hd
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, add_mul]; exact add_mem hy hz
      | tmul a u =>
        obtain ⟨z, hz⟩ := h.quantum_mul_mem u hd
        have e : normalForm f φ (a ⊗ₜ u) * d = f a * normalForm f φ z := by
          rw [hz, ← mul_assoc]; rfl
        rw [e]
        clear hz e
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => rw [map_add, mul_add]; exact add_mem hy hz
        | tmul b v => exact ⟨(a * b) ⊗ₜ v, by simp [normalForm, mul_assoc]⟩

end Covariant

section Operators

/-- The elements of `X`, as operators on the products of `X` with the weight representations. -/
def mulOp : X →ₐ[ℂ⟦X⟧] ∀ W : HadicWeightRep Λ B α, Module.End ℂ⟦X⟧ (X ⊗[ℂ⟦X⟧] W.M) :=
  AlgHom.pi fun W => (Module.End.rTensorAlgHom ℂ⟦X⟧ X W.M).comp (Algebra.lmul ℂ⟦X⟧ X)

/-- The elements of the quantum group, as operators on the products of `X` with the weight
representations. -/
def quantumOp : quantumAlgebra Λ B α →ₐ[ℂ⟦X⟧]
    ∀ W : HadicWeightRep Λ B α, Module.End ℂ⟦X⟧ (X ⊗[ℂ⟦X⟧] W.M) :=
  AlgHom.pi fun W => (IsHadicRep.tensor X.iSup_range (isHadicRep_generatorOp W)).act

theorem mulOp_tmul (a b : X) (W : HadicWeightRep Λ B α) (w : W.M) :
    X.mulOp a W (b ⊗ₜ w) = (a * b) ⊗ₜ w :=
  rfl

theorem quantumOp_entry_tmul (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) (W : HadicWeightRep Λ B α) (b : X)
    (w : W.M) : X.quantumOp (quantumEntry g i j) W (b ⊗ₜ w) =
      ∑ k, X.act (quantumEntry g i k) b ⊗ₜ generatorMatrix W g k j w := by
  refine (LinearMap.congr_fun (IsHadicRep.tensor_act_quantumEntry X.iSup_range
    (isHadicRep_generatorOp W) g i j) (b ⊗ₜ w)).trans ?_
  simp only [IsHadicRep.tensorEntry, LinearMap.sum_apply, TensorProduct.map_tmul,
    isHadicRep_generatorOp_act]
  rfl

theorem isCovariant_operators : IsCovariant X.mulOp X.quantumOp := fun g i j a => by
  refine funext fun W => TensorProduct.ext' fun b w => ?_
  refine (X.quantumOp_entry_tmul g i j W (a * b) w).trans ?_
  simp only [X.act_mul, TensorProduct.sum_tmul]
  rw [Finset.sum_comm, Finset.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.mul_apply, Module.End.mul_apply, quantumOp_entry_tmul, map_sum]
  rfl

theorem quantumOp_one_tmul (u : quantumAlgebra Λ B α) (W : HadicWeightRep Λ B α) (w : W.M) :
    X.quantumOp u W (1 ⊗ₜ w) = 1 ⊗ₜ u.1 W w := by
  have h := (IsHadicRep.tensor X.iSup_range (isHadicRep_generatorOp W)).act_apply u
    (IsHadicRep.isEquivariant_map X.iSup_range (isHadicRep_generatorOp W)
      (X.isEquivariant_toSpanSingleton X.op_one) (f' := LinearMap.id) fun _ => rfl)
    ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w)
  have h' : u.1 ((HadicWeightRep.trivial Λ B α).tensorObj W) ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w) =
      (1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] u.1 W w := (quantumAlgebra_hom u (λ_ W).inv w).symm
  have e := one_smul ℂ⟦X⟧ (1 : X)
  refine (congrArg (fun a : X => X.quantumOp u W (a ⊗ₜ w)) e).symm.trans (h.trans ?_)
  exact (congrArg (TensorProduct.map (LinearMap.toSpanSingleton ℂ⟦X⟧ X 1) LinearMap.id) h').trans
    (congrArg (fun a : X => a ⊗ₜ[ℂ⟦X⟧] u.1 W w) e)

/-- **Normal form**: without torsion, the products `a u` of elements of `X` and of the quantum group
are independent. -/
theorem normalForm_injective [Module.IsTorsionFree ℂ⟦X⟧ X] :
    Function.Injective (normalForm X.mulOp X.quantumOp) := by
  let e (j : Σ W : HadicWeightRep Λ B α, W.M) : quantumAlgebra Λ B α →ₗ[ℂ⟦X⟧] j.1.M :=
    LinearMap.applyₗ j.2 ∘ₗ LinearMap.proj j.1 ∘ₗ (quantumAlgebra Λ B α).val.toLinearMap
  refine (injective_iff_map_eq_zero _).2 fun z hz => eq_zero_of_lTensor e (fun u hu =>
    Subtype.ext (funext fun W => LinearMap.ext fun w => hu ⟨W, w⟩)) fun j => ?_
  have h : (e j).lTensor X = LinearMap.applyₗ ((1 : X) ⊗ₜ[ℂ⟦X⟧] j.2) ∘ₗ LinearMap.proj j.1 ∘ₗ
      normalForm X.mulOp X.quantumOp := TensorProduct.ext' fun a u => by
    refine Eq.trans ?_ (congrArg (X.mulOp a j.1) (X.quantumOp_one_tmul u j.1 j.2)).symm
    rw [mulOp_tmul, mul_one]
    rfl
  exact (LinearMap.congr_fun h z).trans (congrArg (fun T : ∀ W : HadicWeightRep Λ B α,
    Module.End ℂ⟦X⟧ (X ⊗[ℂ⟦X⟧] W.M) => T j.1 (1 ⊗ₜ j.2)) hz)

/-- The **crossed product** of `X` with the quantum group: the algebra of operators on the products
of `X` with the weight representations that the elements of `X` and the quantum group generate. -/
def crossedProduct :
    Subalgebra ℂ⟦X⟧ (∀ W : HadicWeightRep Λ B α, Module.End ℂ⟦X⟧ (X ⊗[ℂ⟦X⟧] W.M)) :=
  X.mulOp.range ⊔ X.quantumOp.range

/-- The elements of `X` in the crossed product. -/
def toCrossedProduct : X →ₐ[ℂ⟦X⟧] X.crossedProduct :=
  X.mulOp.codRestrict _ fun a => le_sup_left (a := X.mulOp.range) ⟨a, rfl⟩

/-- The elements of the quantum group in the crossed product. -/
def quantumToCrossedProduct : quantumAlgebra Λ B α →ₐ[ℂ⟦X⟧] X.crossedProduct :=
  X.quantumOp.codRestrict _ fun u => le_sup_right (a := X.mulOp.range) ⟨u, rfl⟩

theorem isCovariant_crossedProduct :
    IsCovariant X.toCrossedProduct X.quantumToCrossedProduct := fun g i j a =>
  Subtype.ext ((X.isCovariant_operators g i j a).trans (by simp; rfl))

/-- **Normal form**: without torsion, every element of the crossed product is a sum of products
`a u` of elements of `X` and of the quantum group in exactly one way. -/
theorem normalForm_bijective [Module.IsTorsionFree ℂ⟦X⟧ X] :
    Function.Bijective (normalForm X.toCrossedProduct X.quantumToCrossedProduct) := by
  have h (z) : (normalForm X.toCrossedProduct X.quantumToCrossedProduct z).1 =
      normalForm X.mulOp X.quantumOp z :=
    LinearMap.congr_fun (f := X.crossedProduct.val.toLinearMap ∘ₗ normalForm _ _)
      (g := normalForm X.mulOp X.quantumOp) (TensorProduct.ext' fun _ _ => rfl) z
  refine ⟨fun z z' e => X.normalForm_injective ?_, fun d => ?_⟩
  · rw [← h, ← h, e]
  · have hd : d.1 ∈ LinearMap.range (normalForm X.mulOp X.quantumOp) := by
      rw [X.isCovariant_operators.range_normalForm]
      exact d.2
    obtain ⟨z, hz⟩ := hd
    exact ⟨z, Subtype.ext ((h z).trans hz)⟩

/-- An element of `X` commutes with the quantum group if and only if it is invariant. -/
theorem commute_quantum_iff (a : X) :
    (∀ u, Commute (X.quantumToCrossedProduct u) (X.toCrossedProduct a)) ↔ ∀ g, X.op g a = 0 := by
  refine ⟨fun h g => ?_, fun ha u => ?_⟩
  · let T := HadicWeightRep.trivial Λ B α
    have e (i j : Fin 2) : generatorMatrix T g i j (1 : ℂ⟦X⟧) = (if i = j then 1 else 0 : ℂ⟦X⟧) :=
      (congrArg (fun P : Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ ℂ⟦X⟧) => P i j 1)
        (generatorMatrix_trivial g)).trans (by rw [Matrix.one_apply]; split_ifs <;> rfl)
    have h₁ := congrArg (fun D : X.crossedProduct => D.1 T ((1 : X) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)))
      (h (quantumEntry g 0 1)).eq
    have h₂ := X.quantumOp_entry_tmul g 0 1 T (a * 1) (1 : ℂ⟦X⟧)
    have h₃ := (X.quantumOp_one_tmul (quantumEntry g 0 1) T (1 : ℂ⟦X⟧)).trans
      (congrArg ((1 : X) ⊗ₜ[ℂ⟦X⟧] ·) (e 0 1))
    have h₄ := h₂.symm.trans (h₁.trans (congrArg (X.mulOp a T) h₃))
    rw [Fin.sum_univ_two, mul_one, e 0 1, e 1 1, if_neg zero_ne_one, if_pos rfl] at h₄
    have h₅ : (0 : ℂ⟦X⟧) • X.act (quantumEntry g 0 0) a +
        (1 : ℂ⟦X⟧) • X.act (quantumEntry g 0 1) a = (0 : ℂ⟦X⟧) • (a * 1) :=
      congrArg (TensorProduct.rid ℂ⟦X⟧ X) h₄
    rw [zero_smul, zero_smul, zero_add, one_smul] at h₅
    exact (LinearMap.congr_fun (IsHadicRep.act_quantumEntry_zero_one X.iSup_range g) a).symm.trans
      h₅
  · induction u using quantumAlgebra_induction with
    | entry g i j =>
      refine (X.isCovariant_crossedProduct g i j a).trans ?_
      rw [Finset.sum_eq_single i]
      · rw [X.act_of_invariant ha, Matrix.one_apply_eq, one_smul]
      · intro k _ hk
        rw [X.act_of_invariant ha, Matrix.one_apply_ne hk.symm, zero_smul, map_zero, zero_mul]
      · exact fun hi => (hi (Finset.mem_univ i)).elim
    | algebraMap r => exact AlgHom.commutes X.quantumToCrossedProduct r ▸ Algebra.commutes r _
    | add u v hu hv => exact (map_add X.quantumToCrossedProduct u v).symm ▸ hu.add_left hv
    | mul u v hu hv => exact (map_mul X.quantumToCrossedProduct u v).symm ▸ hu.mul_left hv

end Operators

/-- **Universal property**: covariant maps of `X` and the quantum group extend uniquely to every
algebra of which the products `a u` are the normal form. -/
theorem IsCovariant.existsUnique_lift {X : HadicRepAlgebra Λ B α} {D D' : Type*} [Semiring D]
    [Algebra ℂ⟦X⟧ D] [Semiring D'] [Algebra ℂ⟦X⟧ D'] {i : X →ₐ[ℂ⟦X⟧] D}
    {q : quantumAlgebra Λ B α →ₐ[ℂ⟦X⟧] D} (hi : IsCovariant i q)
    (hb : Function.Bijective (normalForm i q)) {f : X →ₐ[ℂ⟦X⟧] D'}
    {φ : quantumAlgebra Λ B α →ₐ[ℂ⟦X⟧] D'} (h : IsCovariant f φ) :
    ∃! F : D →ₐ[ℂ⟦X⟧] D', F.comp i = f ∧ F.comp q = φ := by
  have hc : IsCovariant (i.prod f) (q.prod φ) := fun g k l a =>
    Prod.ext ((hi g k l a).trans (by simp)) ((h g k l a).trans (by simp))
  have hn (z) : normalForm (i.prod f) (q.prod φ) z = (normalForm i q z, normalForm f φ z) :=
    LinearMap.congr_fun (f := normalForm (i.prod f) (q.prod φ))
      (g := (normalForm i q).prod (normalForm f φ)) (TensorProduct.ext' fun _ _ => rfl) z
  let e := LinearEquiv.ofBijective _ hb
  have he {z d} (hz : normalForm i q z = d) : normalForm f φ (e.symm d) = normalForm f φ z :=
    congrArg _ (e.symm_apply_eq.2 hz.symm)
  refine ⟨AlgHom.ofLinearMap (normalForm f φ ∘ₗ e.symm.toLinearMap) ?_ fun x y => ?_,
    ⟨AlgHom.ext fun a => ?_, AlgHom.ext fun u => ?_⟩, ?_⟩
  · exact (he (z := 1 ⊗ₜ 1) (by simp [normalForm])).trans (by simp [normalForm])
  · obtain ⟨z, rfl⟩ := hb.surjective x
    obtain ⟨z', rfl⟩ := hb.surjective y
    have hm (z) : normalForm (i.prod f) (q.prod φ) z ∈ (i.prod f).range ⊔ (q.prod φ).range :=
      hc.range_normalForm.le ⟨z, rfl⟩
    obtain ⟨z₂, hz₂⟩ := hc.range_normalForm.ge (Subalgebra.mul_mem _ (hm z) (hm z'))
    rw [hn, hn, hn] at hz₂
    exact (he (congrArg Prod.fst hz₂)).trans ((congrArg Prod.snd hz₂).trans
      (congrArg₂ (· * ·) (he rfl) (he rfl)).symm)
  · exact (he (z := a ⊗ₜ 1) (by simp [normalForm])).trans (by simp [normalForm])
  · exact (he (z := 1 ⊗ₜ u) (by simp [normalForm])).trans (by simp [normalForm])
  · rintro F ⟨rfl, rfl⟩
    refine AlgHom.ext fun d => ?_
    obtain ⟨z, rfl⟩ := hb.surjective d
    have hF : F.toLinearMap ∘ₗ normalForm i q = normalForm (F.comp i) (F.comp q) :=
      TensorProduct.ext' fun a u => map_mul F (i a) (q u)
    exact (LinearMap.congr_fun hF z).trans (he rfl).symm

end HadicRepAlgebra

end FurtherTheory
