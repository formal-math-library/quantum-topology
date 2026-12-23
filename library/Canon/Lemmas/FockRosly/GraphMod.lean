/-
The graph algebra modulo `X`.
-/
import Canon.Lemmas.FockRosly.GraphEntries
import Canon.Lemmas.FockRosly.Reduction

/-!
# The graph algebra modulo `X`

* `gaMod`: the graph algebra modulo `X`, `modMap` the map to it.
* `modMap_mul_self`, `modMap_comm`: modulo `X` two entries of one edge multiply to an entry in
  the tensor product, and the graph algebra is commutative.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct Combinatorics

open Combinatorics.CiliatedGraph (crossingOp legCrossing EntrySpace EntryModule freeEntry
  freeProduct GraphRel RelationAlgebra)

namespace FockRoslyModel

variable {V H : Type} [Finite V] [Finite H] (Γ : CiliatedGraph V H) (S : Set H)
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

section Flat

/-- The map moves every vector by a multiple of `X`. -/
def IsFlat {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] (A : M →ₗ[ℂ⟦X⟧] M) : Prop :=
  ∀ y, ∃ w, A y = y + (X : ℂ⟦X⟧) • w

theorem IsFlat.map {M N : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup N]
    [Module ℂ⟦X⟧ N] {A : M →ₗ[ℂ⟦X⟧] M} {A' : N →ₗ[ℂ⟦X⟧] N} (h : IsFlat A) (h' : IsFlat A') :
    IsFlat (TensorProduct.map A A') := fun y => by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨w, hw⟩ := h a
    obtain ⟨w', hw'⟩ := h' b
    refine ⟨a ⊗ₜ w' + w ⊗ₜ b + (X : ℂ⟦X⟧) • (w ⊗ₜ w'), ?_⟩
    rw [TensorProduct.map_tmul, hw, hw']
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', smul_add]
    abel
  | add a b ha hb =>
    obtain ⟨w, hw⟩ := ha
    obtain ⟨w', hw'⟩ := hb
    exact ⟨w + w', by rw [map_add, hw, hw', smul_add]; abel⟩

theorem IsFlat.id {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] :
    IsFlat (LinearMap.id : M →ₗ[ℂ⟦X⟧] M) :=
  fun y => ⟨0, by simp⟩

theorem IsFlat.conj {M N : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup N]
    [Module ℂ⟦X⟧ N] {A : N →ₗ[ℂ⟦X⟧] N} (h : IsFlat A) (e : M ≃ₗ[ℂ⟦X⟧] N) :
    IsFlat (e.symm.toLinearMap ∘ₗ A ∘ₗ e.toLinearMap) := fun y => by
  obtain ⟨w, hw⟩ := h (e y)
  exact ⟨e.symm w, by simp [hw]⟩

theorem IsFlat.mul {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {A A' : Module.End ℂ⟦X⟧ M}
    (h : IsFlat A) (h' : IsFlat A') : IsFlat (A * A') := fun y => by
  obtain ⟨w, hw⟩ := h' y
  obtain ⟨w', hw'⟩ := h y
  refine ⟨w' + A w, ?_⟩
  rw [Module.End.mul_apply, hw, map_add, map_smul, hw', smul_add]
  abel

omit [Finite V] [Finite H] in
/-- The crossings of two entries are trivial modulo `X`. -/
theorem isFlat_legCrossing (hflat : FlatCrossings Λ B α) (W W' : HadicWeightRep Λ B α)
    (a b : Bool) : IsFlat (legCrossing W W' a b) := by
  cases a <;> cases b
  · exact (IsFlat.map IsFlat.id (hflat W' W)).conj _
  · exact (IsFlat.map (hflat (dual W') W) IsFlat.id).conj _
  · exact (IsFlat.map (hflat W' (dual W)) IsFlat.id).conj _
  · exact (IsFlat.map (hflat (dual W') (dual W)) IsFlat.id).conj _

/-- The reordering operators are trivial modulo `X`. -/
theorem isFlat_reorder (hflat : FlatCrossings Λ B α) (e f : H) (W W' : HadicWeightRep Λ B α) :
    IsFlat (Γ.reorder e f W W') := by
  unfold CiliatedGraph.reorder
  generalize Γ.crossingList e f = l
  induction l with
  | nil => exact IsFlat.id
  | cons p l ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact ih.mul (isFlat_legCrossing hflat W W' p.1 p.2)

end Flat

variable {Γ S}

/-- The graph algebra modulo `X`. -/
abbrev gaMod (Γ : CiliatedGraph V H) (S : Set H) : Type 1 :=
  RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S ⧸
    Hadic.powIdeal ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) 1

/-- The map to the graph algebra modulo `X`. -/
def modMap : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →+*
    gaMod (Λ := Λ) (B := B) (α := α) Γ S :=
  Ideal.Quotient.mk _

theorem modMap_eq_zero {s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S} :
    modMap s = 0 ↔ ∃ t, (X : ℂ⟦X⟧) • t = s := by
  rw [modMap, Ideal.Quotient.eq_zero_iff_mem, Hadic.mem_powIdeal, pow_one]

theorem modMap_smul_X (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :
    modMap ((X : ℂ⟦X⟧) • s) = 0 :=
  modMap_eq_zero.2 ⟨s, rfl⟩

theorem modMap_map_add_smul {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (F : M →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) (y w : M) :
    modMap (F (y + (X : ℂ⟦X⟧) • w)) = modMap (F y) := by
  rw [map_add, map_smul, map_add, modMap_smul_X, add_zero]

/-- Modulo `X` the value of a linear map ignores a flat operator. -/
theorem modMap_flat {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {A : M →ₗ[ℂ⟦X⟧] M}
    (hA : IsFlat A) (F : M →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) (y : M) :
    modMap (F (A y)) = modMap (F y) := by
  obtain ⟨w, hw⟩ := hA y
  rw [hw, modMap_map_add_smul]

omit [Finite V] [Finite H] [BraidedCategory (HadicWeightRep Λ B α)] in
/-- A form whose values are multiples of `X` is a multiple of `X`. -/
theorem exists_dual_eq_smul {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    [Module.Free ℂ⟦X⟧ M] (ψ : Module.Dual ℂ⟦X⟧ M) (h : ∀ a, constantCoeff (ψ a) = 0) :
    ∃ χ : Module.Dual ℂ⟦X⟧ M, ψ = (X : ℂ⟦X⟧) • χ := by
  choose c hc using fun i => X_dvd_iff.2 (h (Module.Free.chooseBasis ℂ⟦X⟧ M i))
  refine ⟨(Module.Free.chooseBasis ℂ⟦X⟧ M).constr ℂ⟦X⟧ c,
    (Module.Free.chooseBasis ℂ⟦X⟧ M).ext fun i => ?_⟩
  rw [LinearMap.smul_apply, Module.Basis.constr_basis, hc i, smul_eq_mul]

/-- Modulo `X` an entry depends on the form modulo `X` alone. -/
theorem modMap_entry_congr_left (e : S) (W : HadicWeightRep Λ B α)
    {φ φ' : Module.Dual ℂ⟦X⟧ W.M} (h : ∀ a, constantCoeff (φ a) = constantCoeff (φ' a))
    (v : W.M) :
    modMap (gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v)) = modMap (gaEntry Γ S e W (φ' ⊗ₜ[ℂ⟦X⟧] v)) := by
  obtain ⟨χ, hχ⟩ := exists_dual_eq_smul (φ - φ') fun a => by
    rw [LinearMap.sub_apply, map_sub, h, sub_self]
  have hφ : φ = φ' + (X : ℂ⟦X⟧) • χ := by rw [← hχ, add_sub_cancel]
  rw [hφ]
  exact modMap_map_add_smul
    (gaEntry Γ S e W ∘ₗ (TensorProduct.mk ℂ⟦X⟧ (dual W).M W.M).flip v) φ' χ

/-- Modulo `X` the product of two entries of one edge is an entry in the tensor product. -/
theorem modMap_mul_self (hflat : FlatCrossings Λ B α) (e : S) (W W' : HadicWeightRep Λ B α)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    modMap (gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v)) * modMap (gaEntry Γ S e W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) =
      modMap (gaEntry Γ S e (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
        (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) := by
  rw [← map_mul, ← gaMul_tmul, ← gaMul_self, modMap_flat (isFlat_reorder Γ hflat _ _ W W')]

/-- The graph algebra is commutative modulo `X`. -/
theorem modMap_comm (hflat : FlatCrossings Λ B α)
    (a b : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :
    modMap a * modMap b = modMap b * modMap a := by
  have halg : ∀ (r : ℂ⟦X⟧) (s : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S),
      modMap (algebraMap ℂ⟦X⟧ _ r) * modMap s = modMap s * modMap (algebraMap ℂ⟦X⟧ _ r) :=
    fun r s => by rw [← map_mul, ← map_mul, Algebra.commutes]
  induction a using graphAlgebra_induction with
  | hC r => exact halg r b
  | ha a a' iha iha' => rw [map_add, add_mul, mul_add, iha, iha']
  | hm a a' iha iha' => rw [map_mul, mul_assoc, iha', ← mul_assoc, iha, mul_assoc]
  | he e W φ v =>
    induction b using graphAlgebra_induction with
    | hC r => exact (halg r _).symm
    | ha b b' ihb ihb' => rw [map_add, add_mul, mul_add, ihb, ihb']
    | hm b b' ihb ihb' => rw [map_mul, ← mul_assoc, ihb, mul_assoc, ihb', mul_assoc]
    | he f W' ψ w =>
      by_cases hef : e = f
      · subst hef
        change modMap (gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v)) *
          modMap (gaEntry Γ S e W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) = _
        rw [modMap_mul_self hflat]
        refine Eq.trans ?_ (modMap_mul_self hflat e W' W ψ w φ v).symm
        have hβ : ∀ (a : W.M) (b : W'.M), ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M,
            (β_ W W').hom.hom (a ⊗ₜ[ℂ⟦X⟧] b) =
              (b ⊗ₜ[ℂ⟦X⟧] a + (X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M) :=
                  fun a b => hflat W W' (b ⊗ₜ[ℂ⟦X⟧] a)
        let Ψ := TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ)
        have h1 : modMap (gaEntry Γ S e (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
            (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) =
            modMap (gaEntry Γ S e (W ⊗ W')
              (LinearMap.dualMap (β_ W W').hom.hom Ψ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) := by
          refine modMap_entry_congr_left e (W ⊗ W') (fun c => ?_) _
          revert c
          intro (c : W.M ⊗[ℂ⟦X⟧] W'.M)
          induction c using TensorProduct.induction_on with
          | zero => erw [map_zero, map_zero, map_zero]
          | add c d hc hd => erw [map_add, map_add, map_add, map_add, hc, hd]
          | tmul a b =>
            obtain ⟨z, hz⟩ := hβ a b
            refine Eq.symm ((congrArg (fun u => constantCoeff (Ψ u)) hz).trans ?_)
            rw [map_add, map_smul, map_add, smul_eq_mul, map_mul, constantCoeff_X, zero_mul,
              add_zero]
            exact congrArg constantCoeff (mul_comm (ψ b) (φ a))
        obtain ⟨z, hz⟩ := hβ v w
        rw [h1]
        refine (congrArg modMap (gaEntry_natural Γ S e (β_ W W').hom Ψ (v ⊗ₜ[ℂ⟦X⟧] w))).trans ?_
        refine (congrArg (fun u => modMap (gaEntry Γ S e (W' ⊗ W) (Ψ ⊗ₜ[ℂ⟦X⟧] u))) hz).trans ?_
        exact modMap_map_add_smul
          (gaEntry Γ S e (W' ⊗ W) ∘ₗ TensorProduct.mk ℂ⟦X⟧ (dual (W' ⊗ W)).M (W' ⊗ W).M Ψ) _ z
      · change modMap (gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v)) *
          modMap (gaEntry Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) =
          modMap (gaEntry Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) * modMap (gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v))
        rw [← map_mul, ← map_mul, ← gaMul_tmul, ← gaMul_tmul,
          ← modMap_flat (isFlat_reorder Γ hflat e.1 f.1 W W'), gaMul_exchange Γ S hef,
          modMap_flat (isFlat_reorder Γ hflat f.1 e.1 W' W)]

end FockRoslyModel
