/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AdaptedDecomposition
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.DirectSum
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# The Lie algebra of the block diagonal matrices

The group of the block diagonal matrices with `k` blocks in a simply connected compact group of
matrices is simply connected and compact, and its Lie algebra is the direct sum of `k` copies of
that of the group.

## Main results

* `QuantisationTheory.SurfaceCorrespondence.mem_lieAlgebra_blockGroup_iff`: the Lie algebra.
* `FurtherProofs.PushForward.exists_blockDecomposition`: **its decomposition.**
-/

noncomputable section

open Matrix Module LieAlgebra LieAlgebra.IsKilling NormedSpace QuantumGroup
open KTheory KTheory.ConjugationTwisting QuantisationTheory.SurfaceCorrespondence
open scoped DirectSum Matrix.Norms.L2Operator

namespace QuantisationTheory.SurfaceCorrespondence

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Lie algebra of the group of block diagonal matrices** with blocks in a group. -/
theorem mem_lieAlgebra_blockGroup_iff {X : Matrix (n × ι) (n × ι) ℂ} :
    X ∈ Gauge.lieAlgebra (matrixSubmonoid (blockGroup G ι)) ↔
      ∃ x : ι → Matrix n n ℂ, (∀ k, x k ∈ Gauge.lieAlgebra (matrixSubmonoid G)) ∧
        blockDiagonal x = X := by
  let +nondep : NormedAlgebra ℚ (Matrix (n × ι) (n × ι) ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  constructor
  · intro h
    have ha (t : ℝ) : ∃ a : ι → G, blockDiagonal (fun k => toMatrix G (a k)) = exp (t • X) := by
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Submonoid.mem_map.1 (h t)
      exact ⟨a, ha⟩
    choose a ha using ha
    have hX : blockDiagonal (blockDiag X) = X := by
      ext ⟨i, k⟩ ⟨j, l⟩
      rcases eq_or_ne k l with rfl | hkl
      · exact blockDiagonal_apply_eq _ _ _ _
      · have h1 := (LinearMap.toContinuousLinearMap
          (entryLinearMap ℝ ℂ (i, k) (j, l))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (hasDerivAt_exp_smul_const X (0 : ℝ))
        have h2 : (fun t : ℝ => exp (t • X) (i, k) (j, l)) = fun _ => 0 := funext fun t => by
          rw [← ha, blockDiagonal_apply_ne _ _ _ hkl]
        have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => congrFun h2 t))
        rw [blockDiagonal_apply_ne _ _ _ hkl, ← h3]
        simp
    refine ⟨blockDiag X, fun k t => Submonoid.mem_map.2 ⟨_, (a t k).2, ?_⟩, hX⟩
    have h4 := ha t
    rw [← hX, ← blockDiagonal_smul, Matrix.exp_blockDiagonal] at h4
    exact (congrFun (blockDiagonal_injective h4) k).trans (by rw [Pi.coe_exp, Pi.smul_apply])
  · rintro ⟨x, hx, rfl⟩ t
    choose a ha hat using fun k => Submonoid.mem_map.1 (hx k t)
    refine Submonoid.mem_map.2 ⟨blockHom G ι fun k => ⟨a k, ha k⟩, ⟨_, rfl⟩, ?_⟩
    rw [← blockDiagonal_smul, Matrix.exp_blockDiagonal]
    exact congrArg blockDiagonal (funext fun k => (hat k).trans (by rw [Pi.coe_exp, Pi.smul_apply]))

/-- One block in the Lie algebra of the group. -/
theorem blockDiagonal_single_mem {X : Matrix n n ℂ} (hX : X ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    (k : ι) : blockDiagonal (Pi.single k X) ∈
      Gauge.lieAlgebra (matrixSubmonoid (blockGroup G ι)) := by
  refine mem_lieAlgebra_blockGroup_iff.2 ⟨_, fun j => ?_, rfl⟩
  rcases eq_or_ne j k with rfl | hj
  · rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj]
    intro t
    rw [smul_zero, exp_zero]
    exact one_mem _

section

variable {L : Type*} [AddCommGroup L] [Module ℂ L] (φ : L →ₗ[ℂ] Matrix n n ℂ)

variable (ι) in
/-- A tuple of matrices given by a linear map as a block diagonal matrix. -/
def blockMap : (⨁ _ : ι, L) →ₗ[ℂ] Matrix (n × ι) (n × ι) ℂ where
  toFun x := blockDiagonal fun k => φ (x k)
  map_add' x y := by
    rw [← blockDiagonal_add]
    exact congrArg blockDiagonal (funext fun k => map_add φ _ _)
  map_smul' c x := by
    rw [RingHom.id_apply, ← blockDiagonal_smul]
    exact congrArg blockDiagonal (funext fun k => map_smul φ _ _)

omit [Fintype n] [DecidableEq n] [Fintype ι] in
/-- The blocks of the matrix. -/
theorem blockMap_apply (x : ⨁ _ : ι, L) : blockMap ι φ x = blockDiagonal fun k => φ (x k) :=
  rfl

omit [Fintype n] [DecidableEq n] [Fintype ι] in
/-- The matrix of one block. -/
theorem blockMap_of (k : ι) (x : L) :
    blockMap ι φ (DirectSum.of (fun _ => L) k x) = blockDiagonal (Pi.single k (φ x)) := by
  rw [blockMap_apply]
  congr 1
  funext j
  rcases eq_or_ne j k with rfl | hj
  · rw [DirectSum.of_eq_same, Pi.single_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ hj, Pi.single_eq_of_ne hj, map_zero]

end

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- **The block diagonal matrices** with blocks in a simply connected compact group. -/
theorem isSimplyConnectedCompactForm_blockGroup [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    IsSimplyConnectedCompactForm (matrixSubmonoid (blockGroup G ι)) (blockMap ι φ) where
  isUnit := by
    rintro _ ⟨g, -, rfl⟩
    exact (Unitary.toUnits g).isUnit
  isCompact := by
    have := compactSpace_blockGroup (G := G) (ι := ι)
    convert isCompact_range (continuous_toMatrix (G := blockGroup G ι)) using 1
    exact Set.ext fun A => ⟨exists_toMatrix_eq, fun ⟨g, hg⟩ => Submonoid.mem_map.2 ⟨_, g.2, hg⟩⟩
  simplyConnectedSpace := by
    have := hG.simplyConnectedSpace
    exact simplyConnectedSpace_blockGroup
  map_lie x y := by
    simp only [blockMap_apply, ← blockDiagonal_mul, ← blockDiagonal_sub, DirectSum.bracket_apply,
      hG.map_lie]
    rfl
  injective x y h := by
    rw [blockMap_apply, blockMap_apply] at h
    exact DFinsupp.ext fun k => hG.injective (congrFun (blockDiagonal_injective h) k)
  range_eq := by
    refine le_antisymm ?_ (Submodule.span_le.2 fun X hX => ?_)
    · rintro _ ⟨x, rfl⟩
      induction x using DirectSum.induction_on with
      | zero => exact (map_zero (blockMap ι φ)).symm ▸ zero_mem _
      | add x y hx hy => exact (map_add (blockMap ι φ) x y).symm ▸ add_mem hx hy
      | of k x =>
        have hx : φ x ∈ Submodule.span ℂ (Gauge.lieAlgebra (matrixSubmonoid G)) :=
          hG.range_eq ▸ LinearMap.mem_range_self φ x
        let f : Matrix n n ℂ →ₗ[ℂ] _ :=
          blockMap ι LinearMap.id ∘ₗ DirectSum.lof ℂ ι (fun _ => Matrix n n ℂ) k
        have hf (X : Matrix n n ℂ) : f X = blockDiagonal (Pi.single k X) := blockMap_of _ k X
        have h1 := Submodule.mem_map_of_mem (f := f) hx
        rw [Submodule.map_span, hf, ← blockMap_of] at h1
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨X, hX, rfl⟩
        exact hf X ▸ blockDiagonal_single_mem hX k
    · obtain ⟨x, hx, rfl⟩ := mem_lieAlgebra_blockGroup_iff.1 hX
      have hx' (k : ι) : ∃ y, φ y = x k :=
        LinearMap.mem_range.1 (hG.range_eq ▸ Submodule.subset_span (hx k))
      choose y hy using hx'
      exact ⟨DFinsupp.equivFunOnFintype.symm y, congrArg blockDiagonal (funext hy)⟩

end QuantisationTheory.SurfaceCorrespondence

namespace FurtherProofs.PushForward

/-- **The Lie algebra of the block diagonal matrices** with `k` blocks in a simply connected
compact group: it is the product of `k` copies of the Lie algebra, the simple coroots are the block
diagonal matrices with one block a simple coroot, and each copy has the Cartan datum `C`. -/
theorem exists_blockDecomposition {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ}
    {C : CartanDatum (Fin N)} {e : (Σ _ : Unit, Fin N) ≃ ↥b.support}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (h : IsAdaptedDecomposition G φ H b (fun _ => C) e) (k : ℕ) :
    ∃ (L' : Type) (_ : LieRing L') (_ : LieAlgebra ℂ L') (_ : LieAlgebra.IsKilling ℂ L')
      (_ : FiniteDimensional ℂ L') (φ' : L' →ₗ[ℂ] Matrix (n × Fin k) (n × Fin k) ℂ)
      (H' : LieSubalgebra ℂ L') (_ : H'.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H' L') (b' : (rootSystem H').Base)
      (e' : (Σ _ : Fin k, Fin N) ≃ ↥b'.support),
      IsSimplyConnectedCompactForm (matrixSubmonoid (blockGroup G (Fin k))) φ' ∧
      IsAdaptedDecomposition (blockGroup G (Fin k)) φ' H' b' (fun _ => C) e' ∧
      finrank ℂ L' = k * finrank ℂ L ∧
      ∀ j i, φ' ((rootSystem H').coroot (e' ⟨j, i⟩ : H'.root) : H') =
        blockDiagonal (Pi.single j (φ ((rootSystem H).coroot (e ⟨(), i⟩ : H.root) : H))) := by
  have : HasTrivialRadical ℂ (⨁ _ : Fin k, L) := hasTrivialRadical_directSum (Fin k)
  obtain ⟨B, hA, hB⟩ := exists_basis_cartanMatrix_coroot b
  obtain ⟨H', B', hA', hA'', hB'⟩ : ∃ (H' : LieSubalgebra ℂ (⨁ _ : Fin k, L))
      (B' : LieAlgebra.Basis (Σ _ : Fin k, b.support) H'),
      (∀ j i i', B'.A ⟨j, i⟩ ⟨j, i'⟩ = b.cartanMatrix i i') ∧
      (∀ j j' i i', j ≠ j' → B'.A ⟨j, i⟩ ⟨j', i'⟩ = 0) ∧
      ∀ x, B'.h x = DirectSum.of (fun _ => L) x.1 (B.h x.2) :=
    ⟨_, B.directSum, fun _ i i' => (if_pos rfl).trans (congrFun₂ hA i i'),
      fun _ _ _ _ hj => if_neg hj, fun _ => rfl⟩
  have := B'.isCartanSubalgebra
  let σ : (Σ _ : Fin k, Fin N) ≃ Σ _ : Fin k, b.support :=
    Equiv.sigmaCongrRight fun _ => (Equiv.uniqueSigma fun _ : Unit => Fin N).symm.trans e
  have hcoroot (j : Fin k) (i : Fin N) : (((rootSystem H').coroot
      (B'.baseSupportEquiv (σ ⟨j, i⟩) : H'.root) : H') : ⨁ _ : Fin k, L) =
        DirectSum.of (fun _ => L) j ((rootSystem H).coroot (e ⟨(), i⟩ : H.root) : H) :=
    (congrArg Subtype.val (B'.coroot_eq_h' (σ ⟨j, i⟩))).trans
      ((hB' (σ ⟨j, i⟩)).trans (congrArg (DirectSum.of (fun _ => L) j) (hB (e ⟨(), i⟩))))
  refine ⟨⨁ _ : Fin k, L, inferInstance, inferInstance, inferInstance, inferInstance,
    blockMap (Fin k) φ, H', inferInstance, inferInstance, B'.base,
    σ.trans B'.baseSupportEquiv, isSimplyConnectedCompactForm_blockGroup hG, ?_, ?_, fun j i => ?_⟩
  · exact {
      isFiniteType := fun _ => h.isFiniteType ()
      isIndecomposable := fun _ => h.isIndecomposable ()
      pairing_eq := fun j i i' =>
        (B'.pairing_baseSupportEquiv (σ ⟨j, i'⟩) (σ ⟨j, i⟩)).trans ((congrArg Int.cast
          (hA' j _ _)).trans ((b.algebraMap_cartanMatrixIn_apply ℤ _ _).trans
            (h.pairing_eq () i i')))
      pairing_eq_zero := fun j j' i i' hne =>
        (B'.pairing_baseSupportEquiv (σ ⟨j', i'⟩) (σ ⟨j, i⟩)).trans
          ((congrArg Int.cast (hA'' j' j _ _ hne.symm)).trans Int.cast_zero)
      coroot_mem := fun ⟨j, i⟩ => by
        have h1 := blockDiagonal_single_mem (h.coroot_mem ⟨(), i⟩) j
        rw [Pi.single_smul, blockDiagonal_smul, ← blockMap_of, ← hcoroot] at h1
        exact h1 }
  · rw [finrank_directSum]
    simp
  · exact (congrArg (blockMap (Fin k) φ) (hcoroot j i)).trans (blockMap_of _ _ _)

end FurtherProofs.PushForward
