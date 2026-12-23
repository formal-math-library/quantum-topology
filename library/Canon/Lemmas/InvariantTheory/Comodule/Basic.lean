/-
Subcomodules, invariants and the Reynolds operator of a normalised integral.
-/
import Canon.CategoryTheory.Presentable.DGCategory.Completion
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Invariants of comodules

For a right comodule `M` over a bialgebra `H` an element is invariant when the coaction sends
it to `m ⊗ 1`.  A normalised integral `μ : H → k` gives the Reynolds operator
`m ↦ (id ⊗ μ) (coact m)`, a projection onto the invariants that commutes with every map of
comodules.  Over a field every element of a comodule lies in a finite-dimensional subcomodule.

## Main results

* `RightComodule.reynolds_mem_invariants`, `RightComodule.reynolds_of_mem`: the Reynolds
  operator is a projection onto the invariants.
* `RightComodule.IsEquivariant.reynolds_apply`: it commutes with equivariant maps.
* `RightComodule.exists_finite_stable`: local finiteness.

The invariants are `RightComodule.invariants` of
`Canon.CategoryTheory.Presentable.DGCategory.Completion`.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

section Coalgebra

variable {k C M N L : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N] [AddCommMonoid L] [Module k L]

/-- A linear map between comodules is equivariant when it commutes with the coactions. -/
def IsEquivariant (P : RightComodule k C M) (Q : RightComodule k C N) (f : M →ₗ[k] N) : Prop :=
  f.rTensor C ∘ₗ P.coact = Q.coact ∘ₗ f

/-- An equivariant map commutes with the coactions at each element. -/
theorem IsEquivariant.apply {P : RightComodule k C M} {Q : RightComodule k C N} {f : M →ₗ[k] N}
    (hf : P.IsEquivariant Q f) (m : M) : f.rTensor C (P.coact m) = Q.coact (f m) :=
  LinearMap.congr_fun hf m

/-- A composition of equivariant maps is equivariant. -/
theorem IsEquivariant.comp {P : RightComodule k C M} {Q : RightComodule k C N}
    {T : RightComodule k C L} {f : M →ₗ[k] N} {g : N →ₗ[k] L} (hg : Q.IsEquivariant T g)
    (hf : P.IsEquivariant Q f) : P.IsEquivariant T (g ∘ₗ f) := by
  refine LinearMap.ext fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_comp_apply, hf.apply, hg.apply]

/-- A submodule is stable when the coaction sends it into its tensor product with the
coalgebra. -/
def IsStable (P : RightComodule k C M) (W : Submodule k M) : Prop :=
  ∀ m ∈ W, P.coact m ∈ LinearMap.range (W.subtype.rTensor C)

/-- The identity `(id ⊗ ε) (coact m) = m` at each element. -/
theorem rid_lTensor_counit_coact (P : RightComodule k C M) (m : M) :
    TensorProduct.rid k M ((counit (R := k) (A := C)).lTensor M (P.coact m)) = m :=
  LinearMap.congr_fun P.coact_counit m

/-- Coassociativity at each element. -/
theorem assoc_rTensor_coact (P : RightComodule k C M) (m : M) :
    TensorProduct.assoc k M C C (P.coact.rTensor C (P.coact m)) =
      (comul (R := k) (A := C)).lTensor M (P.coact m) :=
  LinearMap.congr_fun P.coassoc m

/-- A sum of stable submodules is stable. -/
theorem IsStable.sup {P : RightComodule k C M} {V W : Submodule k M}
    (hV : P.IsStable V) (hW : P.IsStable W) : P.IsStable (V ⊔ W) := by
  have hle : ∀ {U : Submodule k M}, U ≤ V ⊔ W → LinearMap.range (U.subtype.rTensor C) ≤
      LinearMap.range ((V ⊔ W).subtype.rTensor C) := fun hU ↦ by
    rw [← Submodule.subtype_comp_inclusion _ _ hU, LinearMap.rTensor_comp]
    exact LinearMap.range_comp_le_range _ _
  intro x hx
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact add_mem (hle le_sup_left (hV v hv)) (hle le_sup_right (hW w hw))

omit [Coalgebra k C] in
/-- Contracting the last of three legs with a functional, before or after re-association. -/
theorem rid_lTensor_tensor (φ : C →ₗ[k] k) (z : (M ⊗[k] C) ⊗[k] C) :
    TensorProduct.rid k (M ⊗[k] C) (φ.lTensor (M ⊗[k] C) z) =
      ((TensorProduct.rid k C).toLinearMap ∘ₗ φ.lTensor C).lTensor M
        (TensorProduct.assoc k M C C z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x c =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Coalgebra k C] in
/-- Contracting the second leg with a functional commutes with a map on the first leg. -/
theorem rid_lTensor_rTensor (f : M →ₗ[k] N) (φ : C →ₗ[k] k) (x : M ⊗[k] C) :
    TensorProduct.rid k N (φ.lTensor N (f.rTensor C x)) =
      f (TensorProduct.rid k M (φ.lTensor M x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Coalgebra

section Bialgebra

variable {k H M N : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]

/-- Membership in the invariants. -/
@[simp]
theorem mem_invariants {P : RightComodule k H M} {m : M} :
    m ∈ P.invariants ↔ P.coact m = m ⊗ₜ 1 :=
  Iff.rfl

/-- An equivariant map takes invariants to invariants. -/
theorem IsEquivariant.map_mem_invariants {P : RightComodule k H M} {Q : RightComodule k H N}
    {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f) {m : M} (hm : m ∈ P.invariants) :
    f m ∈ Q.invariants := by
  rw [mem_invariants] at hm ⊢
  rw [← hf.apply, hm, LinearMap.rTensor_tmul]

/-- A normalised integral on a bialgebra: a functional with value one at one whose contraction
with the second leg of the comultiplication is the functional times one. -/
structure IsNormalizedIntegral (μ : H →ₗ[k] k) : Prop where
  /-- The value at one is one. -/
  map_one : μ 1 = 1
  /-- Invariance: `(id ⊗ μ) (Δ h) = μ h • 1`. -/
  contract : ∀ h : H, TensorProduct.rid k H (μ.lTensor H (comul h)) = μ h • (1 : H)

/-- The Reynolds operator of a functional: `m ↦ (id ⊗ μ) (coact m)`. -/
def reynolds (P : RightComodule k H M) (μ : H →ₗ[k] k) : M →ₗ[k] M :=
  TensorProduct.rid k M ∘ₗ μ.lTensor M ∘ₗ P.coact

/-- The Reynolds operator at an element. -/
theorem reynolds_apply (P : RightComodule k H M) (μ : H →ₗ[k] k) (m : M) :
    P.reynolds μ m = TensorProduct.rid k M (μ.lTensor M (P.coact m)) :=
  rfl

/-- The Reynolds operator lands in the invariants. -/
theorem reynolds_mem_invariants (P : RightComodule k H M) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (m : M) : P.reynolds μ m ∈ P.invariants := by
  rw [mem_invariants, reynolds_apply]
  have h₁ : P.coact (TensorProduct.rid k M (μ.lTensor M (P.coact m))) =
      TensorProduct.rid k (M ⊗[k] H) (μ.lTensor (M ⊗[k] H) (P.coact.rTensor H (P.coact m))) :=
    (rid_lTensor_rTensor P.coact μ (P.coact m)).symm
  rw [h₁, rid_lTensor_tensor, assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply]
  have h₃ : (((TensorProduct.rid k H).toLinearMap ∘ₗ μ.lTensor H) ∘ₗ
      (comul (R := k) (A := H))) = μ.smulRight (1 : H) :=
    LinearMap.ext fun h ↦ by simp [hμ.contract h]
  rw [h₃]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => simp [smul_tmul']
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- The Reynolds operator fixes invariants. -/
theorem reynolds_of_mem (P : RightComodule k H M) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {m : M} (hm : m ∈ P.invariants) : P.reynolds μ m = m := by
  rw [reynolds_apply, mem_invariants.mp hm]
  simp [hμ.map_one]

/-- The Reynolds operator commutes with equivariant maps. -/
theorem IsEquivariant.reynolds_apply {P : RightComodule k H M} {Q : RightComodule k H N}
    {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f) (μ : H →ₗ[k] k) (m : M) :
    f (P.reynolds μ m) = Q.reynolds μ (f m) := by
  rw [RightComodule.reynolds_apply, RightComodule.reynolds_apply, ← hf.apply,
    rid_lTensor_rTensor]

/-- An equivariant surjection is surjective on invariants. -/
theorem IsEquivariant.exists_invariant_preimage {P : RightComodule k H M}
    {Q : RightComodule k H N} {f : M →ₗ[k] N} (hf : P.IsEquivariant Q f)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hsurj : Function.Surjective f)
    {n : N} (hn : n ∈ Q.invariants) : ∃ m ∈ P.invariants, f m = n := by
  obtain ⟨m, rfl⟩ := hsurj n
  exact ⟨P.reynolds μ m, P.reynolds_mem_invariants hμ m,
    (hf.reynolds_apply μ m).trans (Q.reynolds_of_mem hμ hn)⟩

end Bialgebra

section Field

variable {k C M : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M]

/-- Every element of a comodule over a field lies in a finite-dimensional stable submodule. -/
theorem exists_finite_stable (P : RightComodule k C M) (m : M) :
    ∃ W : Submodule k M, m ∈ W ∧ Module.Finite k W ∧ P.IsStable W := by
  classical
  let b := Module.Basis.ofVectorSpace k C
  let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
  let c := e (P.coact m)
  have hc : P.coact m = c.sum fun i x ↦ x ⊗ₜ b i := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    exact (e.symm_apply_apply _).symm
  set W : Submodule k M := Submodule.span k (c.support.image c : Finset M) with hW
  have hmem : ∀ i, c i ∈ W := fun i ↦ by
    by_cases hi : i ∈ c.support
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem c hi))
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact W.zero_mem
  have hrange : ∀ (i) (z : C), c i ⊗ₜ[k] z ∈ LinearMap.range (W.subtype.rTensor C) :=
    fun i z ↦ ⟨⟨c i, hmem i⟩ ⊗ₜ z, LinearMap.rTensor_tmul ..⟩
  refine ⟨W, ?_, Module.Finite.span_of_finite k (Finset.finite_toSet _), fun v hv ↦ ?_⟩
  · have := P.rid_lTensor_counit_coact m
    rw [hc] at this
    rw [← this, map_finsuppSum, map_finsuppSum]
    exact W.sum_mem fun i _ ↦ by
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      exact W.smul_mem _ (hmem i)
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have key : P.coact (c i) =
          TensorProduct.rid k (M ⊗[k] C)
            ((b.coord i).lTensor (M ⊗[k] C) (P.coact.rTensor C (P.coact m))) := by
        rw [rid_lTensor_rTensor]
        congr 1
        rw [hc, map_finsuppSum, map_finsuppSum, Finsupp.sum,
          Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Finsupp.single_eq_of_ne' hj]
        · intro hi
          simp [Finsupp.notMem_support_iff.mp hi]
      rw [key, rid_lTensor_tensor, assoc_rTensor_coact, hc, map_finsuppSum, map_finsuppSum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      simp only [LinearMap.lTensor_tmul]
      exact hrange j _
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hx

end Field

end RightComodule
