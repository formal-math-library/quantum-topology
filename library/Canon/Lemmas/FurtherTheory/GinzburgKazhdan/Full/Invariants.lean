/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Cartan.Polarisation
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Cartan.Roots
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Transpose
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Main

/-!
# Equivariant families with given eigenvalues

Let `M` be a simple representation of a semisimple group and `ψ` a linear form on `M` that spans the
line of lowest weight, of weight `m` under the Lie algebra `𝔱` of the torus.  The equivariant
polynomial maps `Φ` from the Lie algebra to the endomorphisms of `M` have `ψ` as an eigenvector at
the points `e + z` with `z` in `𝔱`.  Every polynomial in `z` that is invariant under the stabiliser
of `m` in the Weyl group is such an eigenvalue.

## Main results

* `FurtherTheory.KostantSection.IsPrincipalFrame.exists_equivariant_of_invariant`: the family for a
  given polynomial, as a sum of multilinear maps on the diagonal.
-/

noncomputable section

open CategoryTheory HopfAlgebra LieAlgebra LieAlgebra.IsKilling Module RootPairing WithConv

universe u

namespace FurtherTheory.KostantSection.IsPrincipalFrame

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] [Finite ι] {R : RootDatum ι X Y} [R.IsReduced]
  {F : RootDecomposition φ R} {b : R.Base} {y : PointDerivation k (AddMonoidAlgebra k X)}
  {e : PointDerivation k H} (hF : IsPrincipalFrame F b y e)
  {M : FDComod k H} [Simple M] {ψ : Dual k M} (hψ0 : ψ ≠ 0)
  (hψ : ∀ u ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1), ∀ v,
    ψ (M.lieAction u v) = 0) {m : Dual k (PointDerivation k (AddMonoidAlgebra k X))}
  (hm : ∀ z v, ψ (M.lieAction (PointDerivation.map φ z) v) = m z * ψ v)

include hF hψ0 hψ hm

/-- **Eigenvalues.**  A polynomial `q` on the Lie algebra of the torus that is invariant under the
members of the Weyl group that fix the lowest weight is the eigenvalue of the lowest form `ψ` at the
points `e + z`, for a sum of equivariant families of endomorphisms. -/
theorem exists_equivariant_of_invariant {q : PointDerivation k (AddMonoidAlgebra k X) → k}
    (hq : q ∈ polynomialFunctions k (PointDerivation k (AddMonoidAlgebra k X)))
    (hqw : ∀ w ∈ torusWeylGroup φ, (∀ z, m (w z) = m z) → ∀ z, q (w z) = q z) :
    ∃ (N : ℕ)
      (A : ∀ n : Fin N, MultilinearMap k (fun _ : Fin n ↦ PointDerivation k H) (M →ₗ[k] M)),
      (∀ n, IsEquivariantFamily (A n)) ∧ ∀ z v,
        ∑ n, ψ (A n (fun _ ↦ e + PointDerivation.map φ z) v) = q z * ψ v := by
  have := isCartanSubalgebra_torusSubalgebra F
  have := isIrreducible_of_simple M
  have := isIrreducible_dual (K := k) (L := PointDerivation k H) (M := M)
  obtain ⟨N, f, hf⟩ := exists_sum_multilinearMap_eq hq
  let T : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k] torusSubalgebra φ :=
    .ofBijective (torusElement φ) ⟨fun z z' h ↦ map_injective_of_surjective F.surjective
      (congrArg Subtype.val h), exists_torusElement_eq⟩
  have hT (z) : T.symm (torusElement φ z) = z := T.symm_apply_apply z
  have h1 (h : torusSubalgebra φ) :
      ⁅(h : PointDerivation k H), ψ⁆ = (-m ∘ₗ T.symm.toLinearMap) h • ψ := by
    obtain ⟨z, rfl⟩ := exists_torusElement_eq h
    refine LinearMap.ext fun v ↦ ?_
    refine (congrArg Neg.neg (hm z v)).trans ?_
    simp [hT]
  have h2 (α : (torusSubalgebra φ).root) (hα : (liftBase F b).IsPos α) (x : PointDerivation k H)
      (hx : x ∈ rootSpace (torusSubalgebra φ) (α.1 : _ → k)) : ⁅x, ψ⁆ = 0 :=
    LinearMap.ext fun v ↦ neg_eq_zero.2 (hψ x (hF.mem_lowerPart_of_mem_rootSpace hα hx) v)
  have h3 (n : Fin N) := GinzburgKazhdan.Generation.exists_equivariant_of_invariant hψ0 h2 h1
    ((f n).compLinearMap fun _ ↦ T.symm.toLinearMap) fun i _ hi0 h ↦ by
      obtain ⟨i, rfl⟩ := (rootEquiv F).surjective i
      obtain ⟨z, rfl⟩ := exists_torusElement_eq h
      obtain ⟨σ, hσ, hσi⟩ := F.exists_rootReflection_mem i
      rw [coroot_rootEquiv, LinearMap.neg_apply, neg_eq_zero, LinearMap.comp_apply,
        LinearEquiv.coe_coe, hT] at hi0
      have h4 : (rootSystem (torusSubalgebra φ)).coreflection (rootEquiv F i) (torusElement φ z) =
          torusElement φ (σ z) := by
        rw [hσi, map_sub, map_smul, ← coroot_rootEquiv F, ← root_rootEquiv F]
        exact RootPairing.coreflection_apply _ _ _
      rw [MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply]
      simp only [h4, LinearEquiv.coe_coe, hT]
      refine multilinearMap_comp_eq_of_sum (s := σ.toLinearMap) (fun z ↦ ?_) n z
      rw [← hf, ← hf]
      exact hqw σ hσ (fun z ↦ by rw [hσi, map_sub, map_smul, hi0, smul_zero, sub_zero]) z
  choose Φ hΦ hΦ' using h3
  obtain ⟨c, hc, hce⟩ := hF.exists_rootSpace_eq_sum
  have he : e ∈ GinzburgKazhdan.Generation.gradedPart (K := k)
      ((GinzburgKazhdan.Generation.principalElement (liftBase F b) : torusSubalgebra φ) :
        PointDerivation k H) {n | 0 < n} := by
    rw [hF.gradedPart_principalElement, hce]
    exact sum_mem fun i hi ↦ hF.mem_lowerPart_of_mem_rootSpace
      ((liftBase F b).isPos_of_mem_support hi) (hc i hi).1
  refine ⟨N, fun n ↦ untranspose.compMultilinearMap (Φ n), fun n ↦
    isEquivariantFamily_untranspose (hΦ n), fun z v ↦ ?_⟩
  rw [hf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, apply_untranspose, add_comm]
  refine (LinearMap.congr_fun (hΦ' n (torusElement φ z) e he) v).trans ?_
  simp [hT]

end FurtherTheory.KostantSection.IsPrincipalFrame
