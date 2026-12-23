/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.SimpleCartanDatum
import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.Lemmas.FurtherProofs.AffineModules.Exists
import Canon.Lemmas.RootSystem.Normalization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis

/-!
# Simple Lie algebras, Cartan data and affine algebras

## Main results

* `FurtherNotions.FusionRing.exists_affineDatum`: every simple complex Lie algebra has a normalised
  Cartan datum and affine data with its Cartan matrix and comarks.
* `FurtherNotions.FusionRing.exists_lieAlgebra`: every indecomposable Cartan datum of finite type is
  that of a simple complex Lie algebra.
-/

open LieAlgebra Module FurtherNotions QuantumGroup FurtherNotions.QuantumGroup.CartanDatum

namespace FurtherNotions.FusionRing

/-- Irreducibility of root pairings over a field passes to isomorphic ones. -/
theorem isIrreducible_of_equiv {K ι ι' M N M' N' : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {P : RootPairing ι K M N} {Q : RootPairing ι' K M' N'} (e : P.Equiv Q) [P.IsIrreducible] :
    Q.IsIrreducible := by
  let F := RootPairing.Equiv.weightEquiv P Q e
  have := RootPairing.IsIrreducible.nontrivial P
  have : Nontrivial M' := F.symm.toEquiv.nontrivial
  refine RootPairing.IsIrreducible.mk' Q fun q hq h0 => ?_
  have hF : ∀ i x, F (P.reflection i x) = Q.reflection (e.toHom.indexEquiv i) (F x) := fun i x => by
    have h1 : F (P.root i) = Q.root (e.toHom.indexEquiv i) :=
      RootPairing.Hom.root_weightMap_apply _ _ i e.toHom
    have h2 : Q.toLinearMap (F x) (Q.coroot (e.toHom.indexEquiv i)) =
        P.toLinearMap x (P.coroot i) :=
      (LinearMap.congr_fun (LinearMap.congr_fun e.toHom.weight_coweight_transpose
        (Q.coroot (e.toHom.indexEquiv i))) x).trans
          (by simp [RootPairing.Hom.coroot_coweightMap_apply])
    rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul, h1]
    exact congrArg (fun c => F x - c • Q.root _) h2.symm
  have h1 := RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection (P := P)
    (q.comap (F : M →ₗ[K] M')) (fun i x hx => ?_) fun h => h0 ?_
  · rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_eq_top_iff] at h1
    exact h1
  · change F (P.reflection i x) ∈ q
    rw [hF]
    exact hq _ hx
  · rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_eq_bot_iff] at h
    exact h

/-- Chevalley generators with the matrix of a Cartan datum have an affine algebra with the comarks
of the datum. -/
theorem exists_affineDatum_of_basis {g ι I : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] [Fintype ι] {H : LieSubalgebra ℂ g}
    (B : LieAlgebra.Basis ι H) [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (e : I ≃ ι)
    (h : ∀ i j, B.A (e i) (e j) = C.cartan j i) :
    ∃ A : AffineDatum I g, (∀ i j, A.gen.A i j = C.cartan j i) ∧ A.comark = C.comark := by
  have := B.isCartanSubalgebra
  obtain ⟨A, -, -, -, -, hA, hm, -⟩ := AffineDatum.exists_of_base H B.base C hC hI
    (e.trans B.baseSupportEquiv) fun i j => by
      have h1 := congrFun (congrFun B.cartanMatrix_base_eq (B.baseSupportEquiv (e j)))
        (B.baseSupportEquiv (e i))
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, h] at h1
      rw [← h1]
      exact (B.base.algebraMap_cartanMatrixIn_apply ℤ _ _).symm
  exact ⟨A, hA, hm⟩

/-- **Every simple complex Lie algebra** has a normalised Cartan datum and affine data with the same
Cartan matrix and comarks. -/
theorem exists_affineDatum (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] : ∃ (r : ℕ) (C : CartanDatum (Fin r)) (A : AffineDatum (Fin r) g),
      C.IsSimple ∧ (∀ i j, A.gen.A i j = C.cartan j i) ∧ A.comark = C.comark := by
  obtain ⟨r, H, B, C, hB, hC, hI, -⟩ := IsSimple.exists_basis_cartanDatum ℂ g
  obtain ⟨A, hA, hm⟩ := exists_affineDatum_of_basis B hC hI (Equiv.refl _) hB
  obtain ⟨C', m, hCC, hC'⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  refine ⟨r, C', A, hC', fun i j => by rw [hA, hCC.cartan_eq], hm.trans (funext fun i => ?_)⟩
  simp only [CartanDatum.comark, hCC.corootPairing_eq, hCC.highestRoot_eq]

/-- **Every indecomposable Cartan datum of finite type** is that of a simple complex Lie algebra,
which Geck's construction gives, and of affine data. -/
theorem exists_lieAlgebra {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    ∃ (g : Type) (_ : LieRing g) (_ : LieAlgebra ℂ g) (_ : FiniteDimensional ℂ g)
      (_ : IsSimple ℂ g) (A : AffineDatum I g), (∀ i j, A.gen.A i j = C.cartan j i) ∧
        A.comark = C.comark := by
  classical
  have : Fintype C.roots := hC.finite_roots.fintype
  have : (hC.rootPairing ℂ).IsIrreducible := hC.isIrreducible_rootPairing_iff.2 hI
  let b := hC.baseOf _ (dotProductEquiv_simpleRoot_single ℂ)
  have : (IsKilling.rootSystem (RootPairing.GeckConstruction.cartanSubalgebra' b)).IsIrreducible :=
    isIrreducible_of_equiv (RootPairing.GeckConstruction.equivRootSystem b)
  have : IsSimple ℂ (RootPairing.GeckConstruction.lieAlgebra b) :=
    IsKilling.isSimple_iff_isIrreducible.1 this
  obtain ⟨A, hA⟩ := exists_affineDatum_of_basis (RootPairing.GeckConstruction.basis b) hC hI
    (hC.supportEquiv _ (dotProductEquiv_simpleRoot_single ℂ))
    (hC.cartanMatrix_baseOf _ (dotProductEquiv_simpleRoot_single ℂ))
  exact ⟨_, _, _, inferInstance, this, A, hA⟩

end FurtherNotions.FusionRing
