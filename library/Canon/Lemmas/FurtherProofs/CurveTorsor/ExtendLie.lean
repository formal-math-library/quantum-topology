/-
The Lie algebra of a group after an extension of the field.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.Twist
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Lie algebra after an extension of scalars

The Lie algebra of `G = Spec H` over a field `Ω` containing `k` is `Ω ⊗ Lie G`.

## Main definitions

* `CurveTorsor.extend`: a point derivation over `k` as one over `Ω`.
* `CurveTorsor.extendEquiv`: the isomorphism.

## Main results

* `CurveTorsor.twistLie_extend`: automorphisms of `Ω` fix the elements of `Lie G`.
* `CurveTorsor.isKilling`: a non-degenerate Killing form stays non-degenerate.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module

namespace CurveTorsor

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] (Ω : Type*) [Field Ω]
  [Algebra k Ω]

/-- A point derivation over `k` as one over `Ω`. -/
def extend (ξ : PointDerivation k H) : PointDerivation Ω (Ω ⊗[k] H) :=
  .mk (LinearMap.liftBaseChange Ω (Algebra.linearMap k Ω ∘ₗ PointDerivation.toForm k H ξ))
    fun a b ↦ by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add]; ring
      | tmul c x =>
        induction b using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, map_add]; ring
        | tmul d y =>
          simp [counit_tmul, Algebra.smul_def, PointDerivation.toForm_mul]
          ring

@[simp]
theorem toForm_extend (ξ : PointDerivation k H) (a : H) :
    PointDerivation.toForm Ω _ (extend Ω ξ) (1 ⊗ₜ a) =
      algebraMap k Ω (PointDerivation.toForm k H ξ a) := by
  simp [extend]

theorem extend_add (ξ η : PointDerivation k H) :
    extend Ω (ξ + η) = extend Ω ξ + extend Ω η :=
  lie_ext fun a ↦ by simp

theorem extend_smul (c : k) (ξ : PointDerivation k H) :
    extend Ω (c • ξ) = algebraMap k Ω c • extend Ω ξ :=
  lie_ext fun a ↦ by simp [Algebra.smul_def]

/-- Extension of scalars preserves the bracket. -/
theorem extend_lie (ξ η : PointDerivation k H) :
    extend Ω ⁅ξ, η⁆ = ⁅extend Ω ξ, extend Ω η⁆ := by
  refine lie_ext fun a ↦ ?_
  have key (ξ η : PointDerivation k H) :
      (toConv (PointDerivation.toForm Ω _ (extend Ω ξ)) *
        toConv (PointDerivation.toForm Ω _ (extend Ω η))).ofConv (1 ⊗ₜ a) =
      algebraMap k Ω ((toConv (PointDerivation.toForm k H ξ) *
        toConv (PointDerivation.toForm k H η)).ofConv a) := by
    rw [← restrict_apply, restrict_mul, LinearMap.convMul_apply, LinearMap.convMul_apply]
    induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  rw [toForm_extend, PointDerivation.toForm_lie, PointDerivation.toForm_lie, map_sub]
  exact congrArg₂ _ (key ξ η).symm (key η ξ).symm

/-- Automorphisms of `Ω` fix the elements of the Lie algebra over `k`. -/
@[simp]
theorem twistLie_extend (σ : Ω ≃ₐ[k] Ω) (ξ : PointDerivation k H) :
    twistLie σ (extend Ω ξ) = extend Ω ξ :=
  lie_ext fun a ↦ by simp

/-- The part of a point derivation over `Ω` along a linear form on `Ω`. -/
def part (l : Ω →ₗ[k] k) (ξ : PointDerivation Ω (Ω ⊗[k] H)) : PointDerivation k H :=
  .mk (l ∘ₗ (restrict (toConv (PointDerivation.toForm Ω _ ξ))).ofConv) fun a b ↦ by
    have h : (1 : Ω) ⊗ₜ[k] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by simp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, restrict_apply,
      restrict_apply, restrict_apply, ofConv_toConv, h, PointDerivation.toForm_mul]
    simp only [counit_tmul, CommSemiring.counit_apply]
    rw [Algebra.smul_def, mul_one, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul, mul_comm _
      (Coalgebra.counit b • (1 : Ω)), smul_mul_assoc, one_mul, map_smul, smul_eq_mul, mul_comm
      (Coalgebra.counit b)]

@[simp]
theorem toForm_part (l : Ω →ₗ[k] k) (ξ : PointDerivation Ω (Ω ⊗[k] H)) (a : H) :
    PointDerivation.toForm k H (part Ω l ξ) a = l (PointDerivation.toForm Ω _ ξ (1 ⊗ₜ a)) :=
  rfl

/-- Linearly independent point derivations stay so after an extension of scalars. -/
theorem linearIndependent_extend {ι : Type*} {b : ι → PointDerivation k H}
    (hb : LinearIndependent k b) : LinearIndependent Ω fun i ↦ extend Ω (b i) := by
  rw [linearIndependent_iff'] at hb ⊢
  intro s c hc i hi
  let B := Basis.ofVectorSpace k Ω
  refine B.repr.map_eq_zero_iff.1 (Finsupp.ext fun j ↦ hb s (fun i ↦ B.coord j (c i)) ?_ i hi)
  refine PointDerivation.ext fun a ↦ ?_
  have h := congrArg (fun ξ ↦ B.coord j (PointDerivation.toForm Ω _ ξ (1 ⊗ₜ a))) hc
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, toForm_extend,
    smul_eq_mul, map_zero, LinearMap.zero_apply] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (c i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- The point derivations over `Ω` are spanned by those over `k`. -/
theorem span_range_extend [Algebra.FiniteType k H] :
    Submodule.span Ω (Set.range (extend (k := k) (H := H) Ω)) = ⊤ := by
  refine eq_top_iff.2 fun ξ _ ↦ ?_
  let B := Basis.ofVectorSpace k Ω
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k H›.out
  classical
  let J := s.biUnion fun a ↦ (B.repr (PointDerivation.toForm Ω _ ξ (1 ⊗ₜ a))).support
  have h0 : ∀ j ∉ J, part Ω (B.coord j) ξ = 0 := fun j hj ↦ by
    refine PointDerivation.ext fun a ↦ ?_
    have ha : a ∈ Algebra.adjoin k (s : Set H) := hs ▸ Algebra.mem_top
    rw [map_zero, LinearMap.zero_apply]
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [toForm_part, Basis.coord_apply]
      exact Finsupp.notMem_support_iff.1 fun h ↦ hj (Finset.mem_biUnion.2 ⟨x, hx, h⟩)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [PointDerivation.toForm_mul, hx, hy, mul_zero, zero_mul, add_zero]
  have h1 : ξ = ∑ j ∈ J, B j • extend Ω (part Ω (B.coord j) ξ) := lie_ext fun a ↦ by
    have hsub : (B.repr (PointDerivation.toForm Ω _ ξ (1 ⊗ₜ a))).support ⊆ J := fun j hj ↦ by
      by_contra h
      have h2 := congrArg (fun η ↦ PointDerivation.toForm k H η a) (h0 j h)
      simp only [toForm_part, Basis.coord_apply, map_zero, LinearMap.zero_apply] at h2
      exact Finsupp.mem_support_iff.1 hj h2
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, toForm_extend,
      toForm_part, smul_eq_mul]
    conv_lhs => rw [← B.linearCombination_repr (PointDerivation.toForm Ω _ ξ (1 ⊗ₜ a)),
      Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ hsub _ fun j _ ↦ zero_smul k (B j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_comm, Basis.coord_apply]
  rw [h1]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A basis of the Lie algebra over `k`, as one over `Ω`. -/
def extendBasis [Algebra.FiniteType k H] {ι : Type*} (b : Basis ι k (PointDerivation k H)) :
    Basis ι Ω (PointDerivation Ω (Ω ⊗[k] H)) :=
  .mk (linearIndependent_extend Ω b.linearIndependent) (by
    rw [← span_range_extend]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ξ, rfl⟩
    have h : ξ ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero =>
      rw [← zero_smul k (0 : PointDerivation k H), extend_smul, map_zero, zero_smul]
      exact zero_mem _
    | add x y _ _ hx hy => rw [extend_add]; exact add_mem hx hy
    | smul c x _ hx => rw [extend_smul]; exact Submodule.smul_mem _ _ hx)

@[simp]
theorem extendBasis_apply [Algebra.FiniteType k H] {ι : Type*}
    (b : Basis ι k (PointDerivation k H)) (i : ι) : extendBasis Ω b i = extend Ω (b i) := by
  simp [extendBasis]

/-- A linear map out of an extension of scalars preserves brackets if it does so on the given
Lie algebra. -/
theorem map_lie_of_forall {L L' : Type*} [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra Ω L']
    (e : Ω ⊗[k] L →ₗ[Ω] L') (h : ∀ x y : L, e (1 ⊗ₜ ⁅x, y⁆) = ⁅e (1 ⊗ₜ x), e (1 ⊗ₜ y)⁆)
    (x y : Ω ⊗[k] L) : e ⁅x, y⁆ = ⁅e x, e y⁆ := by
  have hs (c : Ω) (x : L) : c ⊗ₜ[k] x = c • (1 ⊗ₜ[k] x) := by simp [smul_tmul']
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_lie, map_zero, zero_lie]
  | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
  | tmul c x =>
    induction y using TensorProduct.induction_on with
    | zero => rw [lie_zero, map_zero, lie_zero]
    | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
    | tmul d y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, hs (c * d), hs c, hs d, map_smul, map_smul,
        map_smul, h, smul_lie, lie_smul, mul_smul]

/-- A non-degenerate Killing form stays non-degenerate after an extension of scalars. -/
theorem isKilling_tensorProduct (L : Type*) [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    [LieAlgebra.IsKilling k L] : LieAlgebra.IsKilling Ω (Ω ⊗[k] L) := by
  let b := finBasis k L
  have h1 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1
    (LieAlgebra.IsKilling.killingForm_nondegenerate k L)
  have h2 : LinearMap.BilinForm.toMatrix (Algebra.TensorProduct.basis Ω b)
      (killingForm Ω (Ω ⊗[k] L)) =
      (LinearMap.BilinForm.toMatrix b (killingForm k L)).map (algebraMap k Ω) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply,
      Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply, killingForm,
      LieModule.traceForm_baseChange, LinearMap.BilinForm.baseChange_tmul, mul_one,
      Algebra.algebraMap_eq_smul_one]
  have h3 : (killingForm Ω (Ω ⊗[k] L)).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Algebra.TensorProduct.basis Ω b), h2,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 h1
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx ↦ h3.1 x fun y ↦ ?_⟩
  rw [LieModule.traceForm_comm]
  exact (LieIdeal.mem_killingCompl Ω _ ⊤).1 hx y trivial

section Lie

variable [Algebra.FiniteType k H]

/-- The isomorphism of `Ω ⊗ Lie G` with the Lie algebra over `Ω`, as a linear map. -/
def extendLinearEquiv : Ω ⊗[k] PointDerivation k H ≃ₗ[Ω] PointDerivation Ω (Ω ⊗[k] H) :=
  (Algebra.TensorProduct.basis Ω (finBasis k (PointDerivation k H))).equiv
    (extendBasis Ω (finBasis k (PointDerivation k H))) (Equiv.refl _)

/-- Its values. -/
theorem extendLinearEquiv_tmul (ξ : PointDerivation k H) :
    extendLinearEquiv Ω (1 ⊗ₜ ξ) = extend Ω ξ := by
  have h : ξ ∈ Submodule.span k (Set.range (finBasis k (PointDerivation k H))) :=
    (finBasis k (PointDerivation k H)).span_eq ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [extendLinearEquiv, ← Algebra.TensorProduct.basis_apply, Basis.equiv_apply,
      extendBasis_apply, Equiv.refl_apply]
  | zero =>
    rw [tmul_zero, map_zero, ← zero_smul k (0 : PointDerivation k H), extend_smul, map_zero,
      zero_smul]
  | add x y _ _ hx hy => rw [tmul_add, map_add, hx, hy, extend_add]
  | smul r x _ hx => rw [extend_smul, ← hx, ← map_smul, tmul_smul, algebraMap_smul]

/-- **The Lie algebra over `Ω` is an extension of scalars.** -/
def extendEquiv : Ω ⊗[k] PointDerivation k H ≃ₗ⁅Ω⁆ PointDerivation Ω (Ω ⊗[k] H) :=
  { extendLinearEquiv Ω with
    map_lie' := fun {x y} ↦ map_lie_of_forall Ω (extendLinearEquiv Ω).toLinearMap
      (fun ξ η ↦ by
        simp only [LinearEquiv.coe_coe, extendLinearEquiv_tmul, extend_lie]) x y }

/-- The Lie algebra of a group stays semisimple after an extension of scalars. -/
theorem isKilling [LieAlgebra.IsKilling k (PointDerivation k H)] :
    LieAlgebra.IsKilling Ω (PointDerivation Ω (Ω ⊗[k] H)) :=
  have := isKilling_tensorProduct (k := k) Ω (PointDerivation k H)
  LieAlgebra.isKilling_of_equiv (extendEquiv (k := k) (H := H) Ω)

end Lie

end CurveTorsor
