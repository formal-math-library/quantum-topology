import Canon.Lemmas.FurtherNotions.FusionRing.Ring
import Canon.Lemmas.RingTheory.FusionUniversalGrading
import Canon.RingTheory.ZPlusRing.Grading
import Mathlib.Algebra.Algebra.Operations

/-!
# Adjoint labels and the adjoint subring

Natural numbers `N i j k` that satisfy the axioms of a system of fusion rules are the structure
constants of a ring with a basis, the fusion ring. The adjoint labels of the system are the labels
of the basis elements that belong to the adjoint subring of the fusion ring.

## Main results

* `Published.Links.AdjointLabel.isAdjointLabel_iff`: adjoint labels and the adjoint subring.
* `Published.Links.AdjointLabel.exists_basedRing`: every system of fusion rules has a fusion ring.
-/

open FusionClosure

namespace Published.Links.AdjointLabel

universe u

variable {ι : Type u} {N : ι → ι → ι → ℕ} {one : ι} {dual : ι → ι}

/-- If the identity of a based ring is a basis element, then it is self-dual. -/
theorem dual_eq_of_basis_eq_one {A : Type*} [Ring A] (R : BasedRing ι A) (h1 : R.basis one = 1) :
    R.dual one = one := by
  classical
  have h := R.tau_mul_dual one
  rw [h1, one_mul, ZPlusRing.tau, Module.Basis.constr_basis] at h
  have h' : R.basis.repr 1 (R.dual one) ≠ 0 := by
    by_contra h0
    rw [Set.indicator_of_notMem (by simpa [ZPlusRing.unitIndices] using h0)] at h
    exact zero_ne_one h
  rw [← h1, Module.Basis.repr_self] at h'
  by_contra h0
  exact h' (Finsupp.single_eq_of_ne h0)

/-- Let `N` be the structure constants of a based ring whose identity is a basis element. A label
satisfies `FusionClosure.IsAdjointLabel` if and only if its basis element belongs to the adjoint
subring `BasedRing.adjointSubring`. -/
theorem isAdjointLabel_iff {A : Type*} [Ring A] (R : BasedRing ι A) (h1 : R.basis one = 1)
    (hN : ∀ i j k, R.basis.repr (R.basis i * R.basis j) k = N i j k) {i : ι} :
    IsAdjointLabel N R.dual i ↔ R.basis i ∈ R.adjointSubring := by
  classical
  have hN' (i j k : ι) : R.basis.repr (R.basis i * R.basis j) k ≠ 0 ↔ N i j k ≠ 0 := by
    rw [hN, Nat.cast_ne_zero]
  set S : Set ι := {j | IsAdjointLabel N R.dual j} with hS
  have hle : R.adjointSubring = Subring.closure (R.basis '' S) := by
    refine congrArg (fun S : Set ι => Subring.closure (R.basis '' S)) (subset_antisymm ?_ ?_)
    · exact Set.sInter_subset_of_mem ⟨fun i k _ h => .base ((hN' _ _ _).1 h),
        fun i j k hi hj h => .mul hi hj ((hN' _ _ _).1 h)⟩
    · exact fun j hj T hT => hj.induction_le (fun i l h => hT.1 i l trivial ((hN' _ _ _).2 h))
        fun a b l ha hb h => hT.2 a b l ha hb ((hN' _ _ _).2 h)
  have hmul : Submodule.span ℤ (R.basis '' S) * Submodule.span ℤ (R.basis '' S) ≤
      Submodule.span ℤ (R.basis '' S) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact (Module.Basis.mem_span_image _).2 fun k hk =>
      .mul hi hj ((hN' _ _ _).1 (Finsupp.mem_support_iff.1 hk))
  refine ⟨fun h => hle ▸ Subring.subset_closure ⟨i, h, rfl⟩, fun h => ?_⟩
  have hspan : R.basis i ∈ Submodule.span ℤ (R.basis '' S) := by
    rw [hle] at h
    generalize R.basis i = x at h
    induction h using Subring.closure_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | one =>
      refine h1 ▸ Submodule.subset_span ⟨one, .base (i := one) ((hN' _ _ _).1 ?_), rfl⟩
      rw [dual_eq_of_basis_eq_one R h1, h1, one_mul, ← h1, Module.Basis.repr_self,
        Finsupp.single_eq_same]
      exact one_ne_zero
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
    | mul x y _ _ hx hy => exact hmul (Submodule.mul_mem_mul hx hy)
  refine (Module.Basis.mem_span_image _).1 hspan ?_
  simp

/-! ### The fusion ring -/

/-- The basis of the fusion ring with the structure constants `N`. -/
noncomputable def fusionBasis (N : ι → ι → ι → ℕ) : Module.Basis ι ℤ (FurtherNotions.FusionRing N) :=
  ⟨{ toFun := fun a => (a : ι →₀ ℤ)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun a => a
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- The product of two basis elements. -/
theorem fusionBasis_mul [Fintype ι] (i j : ι) :
    fusionBasis N i * fusionBasis N j = ∑ k, (N i j k : ℤ) • fusionBasis N k := by
  have := FurtherNotions.FusionRing.product_single_single N i j
  rw [finsum_eq_sum_of_fintype] at this
  simp only [natCast_zsmul]
  exact this

/-- The product with the structure constants of a system of fusion rules is associative. -/
theorem fusionBasis_mul_assoc [Fintype ι] [DecidableEq ι] (h : IsFusionSystem N one dual)
    (a b c : FurtherNotions.FusionRing N) : a * b * c = a * (b * c) := by
  let m := LinearMap.mul ℤ (FurtherNotions.FusionRing N)
  refine LinearMap.congr_fun (f := m.flip c ∘ₗ m.flip b) (g := m.flip (b * c))
    ((fusionBasis N).ext fun i => ?_) a
  refine LinearMap.congr_fun (f := m.flip c ∘ₗ m (fusionBasis N i))
    (g := m (fusionBasis N i) ∘ₗ m.flip c) ((fusionBasis N).ext fun j => ?_) b
  refine LinearMap.congr_fun (f := m (fusionBasis N i * fusionBasis N j))
    (g := m (fusionBasis N i) ∘ₗ m (fusionBasis N j)) ((fusionBasis N).ext fun k => ?_) c
  have hl : ∀ l, ∑ u, (N i j u : ℤ) * N u k l = ∑ u, (N j k u : ℤ) * N i u l := fun l => by
    exact_mod_cast h.assoc i j k l
  simp only [m, LinearMap.mul_apply', LinearMap.comp_apply, fusionBasis_mul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hl]

/-- The free abelian group on the labels of a system of fusion rules is a ring. -/
noncomputable abbrev fusionRing [Fintype ι] [DecidableEq ι] (h : IsFusionSystem N one dual) :
    Ring (FurtherNotions.FusionRing N) :=
  { (inferInstance : NonUnitalNonAssocRing (FurtherNotions.FusionRing N)) with
    one := fusionBasis N one
    one_mul := LinearMap.congr_fun (f := LinearMap.mul ℤ _ (fusionBasis N one)) (g := .id)
      ((fusionBasis N).ext fun i => by simp [fusionBasis_mul, h.one_left])
    mul_one := LinearMap.congr_fun (f := (LinearMap.mul ℤ _).flip (fusionBasis N one)) (g := .id)
      ((fusionBasis N).ext fun i => by simp [fusionBasis_mul, h.one_right])
    mul_assoc := fusionBasis_mul_assoc h }

/-- Every system of fusion rules consists of the structure constants and the involution of a based
ring whose identity is a basis element. -/
theorem exists_basedRing [Fintype ι] [DecidableEq ι] (h : IsFusionSystem N one dual) :
    ∃ (A : Type u) (_ : Ring A) (R : BasedRing ι A), R.basis one = 1 ∧ R.dual = dual ∧
      ∀ i j k, R.basis.repr (R.basis i * R.basis j) k = N i j k := by
  let := fusionRing h
  have hone : (fusionBasis N one : FurtherNotions.FusionRing N) = 1 := rfl
  have hrepr (i j k : ι) :
      (fusionBasis N).repr (fusionBasis N i * fusionBasis N j) k = N i j k := by
    simp only [fusionBasis_mul, map_sum, map_smul, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  let Z : ZPlusRing ι (FurtherNotions.FusionRing N) :=
    { basis := fusionBasis N
      isZPlusBasis := fun i j k => by rw [hrepr]; exact Int.natCast_nonneg _
      repr_one_nonneg := fun i => by
        rw [← hone, Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs <;> simp }
  have htau (i j : ι) : Z.tau (Z.basis i * Z.basis j) = N i j one := by
    have h1 (k : ι) : Z.tau (fusionBasis N k) = if one = k then 1 else 0 := by
      rw [ZPlusRing.tau, Module.Basis.constr_basis]
      simp [ZPlusRing.unitIndices, Set.indicator_apply, Z, ← hone, Finsupp.single_apply, eq_comm]
    change Z.tau (fusionBasis N i * fusionBasis N j) = _
    simp only [fusionBasis_mul, map_sum, map_smul, h1]
    simp
  have hdual (a b : FurtherNotions.FusionRing N) :
      Z.dualMap dual (a * b) = Z.dualMap dual b * Z.dualMap dual a := by
    let m := LinearMap.mul ℤ (FurtherNotions.FusionRing N)
    refine LinearMap.congr_fun₂ (f := m.compr₂ (Z.dualMap dual))
      (g := m.flip.compl₁₂ (Z.dualMap dual) (Z.dualMap dual))
      ((fusionBasis N).ext fun i => (fusionBasis N).ext fun j => ?_) a b
    have h1 (k : ι) : Z.dualMap dual (fusionBasis N k) = fusionBasis N (dual k) :=
      Module.Basis.constr_basis _ _ _ _
    have h2 (k : ι) : N i j k = N (dual j) (dual i) (dual k) := by
      rw [h.rotate, h.frobenius]
    simp only [m, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', h1, fusionBasis_mul, map_sum, map_smul, h2]
    exact Equiv.sum_comp (Function.Involutive.toPerm dual h.dual_dual)
      fun k => (N (dual j) (dual i) k : ℤ) • fusionBasis N k
  exact ⟨FurtherNotions.FusionRing N, inferInstance,
    { toZPlusRing := Z
      dual := dual
      dual_involutive := h.dual_dual
      dualMap_mul := hdual
      tau_mul_dual := fun i => by rw [htau, h.dual_one, if_pos rfl, Nat.cast_one]
      tau_mul_of_ne := fun i j hij => by
        rw [htau, h.dual_one, if_neg fun h' => hij (by rw [h', h.dual_dual]), Nat.cast_zero] },
    hone, rfl, hrepr⟩

end Published.Links.AdjointLabel
