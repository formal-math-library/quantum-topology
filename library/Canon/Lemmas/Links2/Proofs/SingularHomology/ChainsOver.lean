import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist

/-!
# Singular chains with coefficients: the groups of the proofs and the official ones

The proofs use two groups of singular chains: `Canon.singularChains X n`, the integral chains of
Mathlib's complex, and `Canon.TwistedChains X R n`, the combinations of singular simplices with
coefficients in a ring `R`.  Both are the official chains `TopCat.singularChainComplexOver R` in
degree `n`.

## Main definitions

* `Published2.Links.SingularHomology.overEquiv`: the isomorphism for `Canon.TwistedChains X R n`.
* `Published2.Links.SingularHomology.intEquiv`: the isomorphism for `Canon.singularChains X n`.

## Main results

* `overEquiv_boundary`, `intEquiv_boundary`: they respect the boundaries (with coefficients, that
  of the trivial twist).
* `overEquiv_scalarChain`: the chain with coefficients of an integral chain.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n : ℕ}

/-- The official singular chains with coefficients in `R`. -/
abbrev OverChains (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (n : ℕ) : Type :=
  ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n

/-- The official chain of a singular simplex. -/
def overSimplex (R : Type) [CommRing R] (σ : Canon.SingularSimplex X n) : OverChains X R n :=
  (Finsupp.single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) 1 :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R)

/-- Combinations of singular simplices with coefficients in `R` are the official chains. -/
def overEquiv (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (n : ℕ) :
    Canon.TwistedChains X R n ≃ₗ[R] OverChains X R n :=
  (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm :
    (Canon.SingularSimplex X n →₀ R) ≃ₗ[R] ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R))

/-- A simplex goes to its chain. -/
theorem overEquiv_single (σ : Canon.SingularSimplex X n) :
    overEquiv X R n (Finsupp.single σ 1) = overSimplex R σ :=
  Finsupp.domLCongr_single _ _ _

/-- The boundary of the official chain of a simplex. -/
theorem d_overSimplex (σ : Canon.SingularSimplex X (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom (overSimplex R σ) =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • overSimplex R (σ.face i) := by
  let S := TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor R
  have h : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n =
      AlgebraicTopology.AlternatingFaceMapComplex.objD S n :=
    ChainComplex.of_d (fun n => S _⦋n⦌) (AlgebraicTopology.AlternatingFaceMapComplex.objD S) n
  have key : ∀ x : S _⦋n + 1⦌, (AlgebraicTopology.AlternatingFaceMapComplex.objD S n).hom x =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • (SimplicialObject.δ S i).hom x := fun x => by
    rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul R]
    push_cast
    rfl
  refine (congrArg (fun f => f.hom (overSimplex R σ)) h).trans ((key _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact (Finsupp.lmapDomain_apply _ _ _ _).trans Finsupp.mapDomain_single

/-- The map of official chains that a continuous map induces, on a simplex. -/
theorem map_overSimplex {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (σ : Canon.SingularSimplex X n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom (overSimplex R σ) =
      overSimplex R (f.comp σ) :=
  (Finsupp.lmapDomain_apply _ _ _ _).trans Finsupp.mapDomain_single

/-- The isomorphism carries the boundary of the proofs, that of the trivial twist, to the official
boundary. -/
theorem overEquiv_boundary (c : Canon.TwistedChains X R (n + 1)) :
    overEquiv X R n ((Canon.EdgeTwist.trivial X R).boundary n c) =
      (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom
        (overEquiv X R (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, overEquiv_single,
      d_overSimplex]
    simp only [Canon.EdgeTwist.boundary, Finsupp.linearCombination_single, one_smul, map_sum,
      map_smul, overEquiv_single, Canon.trivial_height, Units.val_one, mul_one]

/-- The integral chains of Mathlib's complex are the official chains. -/
def intEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    Canon.singularChains X n ≃+ OverChains X ℤ n :=
  (AlgebraicTopology.otherChainEquiv X n).symm

/-- A simplex goes to its chain. -/
theorem intEquiv_toChain (σ : Canon.SingularSimplex X n) :
    intEquiv X n σ.toChain = overSimplex ℤ σ :=
  AlgebraicTopology.chainOfOther_toChain σ

/-- The isomorphism respects the boundaries. -/
theorem intEquiv_boundary (c : Canon.singularChains X (n + 1)) :
    intEquiv X n (Canon.singularBoundary X n c) =
      (((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d (n + 1) n).hom
        (intEquiv X (n + 1) c) := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (intEquiv X n).toAddMonoidHom.comp (Canon.singularBoundary X n))
    (g := (((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d
      (n + 1) n).hom.toAddMonoidHom.comp (intEquiv X (n + 1)).toAddMonoidHom) fun σ => ?_) c
  simp only [AddMonoidHom.comp_apply, Canon.singularBoundary_toChain, map_sum, map_zsmul]
  refine (Finset.sum_congr rfl fun i _ => congrArg _ (intEquiv_toChain (σ.face i))).trans
    (Eq.trans ?_ (congrArg _ (intEquiv_toChain σ)).symm)
  exact (Finset.sum_congr rfl fun i _ => (int_smul_eq_zsmul _ _ _).symm).trans (d_overSimplex σ).symm

/-- The isomorphism respects the maps of chains that a continuous map induces. -/
theorem intEquiv_pushChain {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (c : Canon.singularChains X n) :
    intEquiv Y n (Canon.pushChain f n c) =
      (((TopCat.singularChainComplexOver ℤ).map (TopCat.ofHom f)).f n).hom (intEquiv X n c) := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (intEquiv Y n).toAddMonoidHom.comp (Canon.pushChain f n))
    (g := (((TopCat.singularChainComplexOver ℤ).map
      (TopCat.ofHom f)).f n).hom.toAddMonoidHom.comp (intEquiv X n).toAddMonoidHom) fun σ => ?_) c
  simp [intEquiv_toChain, Canon.pushChain_toChain, map_overSimplex]

/-- The chain with integral coefficients that the proofs attach to an integral chain is the same
official chain. -/
theorem overEquiv_scalarChain (c : Canon.singularChains X n) :
    overEquiv X ℤ n (Canon.scalarChain ℤ n c) = intEquiv X n c := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (overEquiv X ℤ n).toLinearMap.toAddMonoidHom.comp (Canon.scalarChain ℤ n))
    (g := (intEquiv X n).toAddMonoidHom) fun σ => ?_) c
  simp [intEquiv_toChain, overEquiv_single]

end Published2.Links.SingularHomology

end
