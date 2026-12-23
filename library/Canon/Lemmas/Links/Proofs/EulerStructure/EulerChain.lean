import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# Euler chains in two versions

An Euler chain in a finite CW complex `X` is a singular 1-chain whose boundary is the alternating
sum of one point in each open cell. The library has this notion twice: as `Canon.EulerChain`, with
chains whose coefficient module is `ℤ`, and as `Topology.CWComplex.EulerChain`, with chains whose
coefficient module is `ℤ` lifted to the universe of the space. The isomorphism of the two groups
of chains that sends each singular simplex to itself identifies the two notions.

## Main results

* `Published.Links.EulerStructure.eulerChainEquiv`: the bijection between the two kinds of Euler
  chain, which keeps the point of every cell and sends the chain to the same chain.
* `Published.Links.EulerStructure.isQuotient_eulerChainEquiv_iff`: the bijection keeps the
  quotient of two Euler chains in the first homology group.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Opposite Simplicial Topology

namespace Published.Links.EulerStructure

/-- The complexes of integral singular chains of a space with coefficient module `ℤ` and with the
lift of `ℤ` to its own universe are isomorphic. -/
def chainIso (X : Type) [TopologicalSpace X] :
    Canon.singularChainComplex X ≅ ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso intCoeffIso.symm).app (TopCat.of X)

/-- The isomorphism `chainIso` on the groups of `n`-chains. -/
def chainEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    Canon.singularChains X n ≃ₗ[ℤ] (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X n :=
  ((HomologicalComplex.eval _ _ n).mapIso (chainIso X)).toLinearEquiv

/-- The isomorphism `chainIso` on the first homology groups. -/
def homologyEquiv (X : Type) [TopologicalSpace X] :
    Canon.singularHomology 1 X ≃ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) :=
  ((HomologicalComplex.homologyFunctor _ _ 1).mapIso (chainIso X)).toLinearEquiv

variable {X : Type} [TopologicalSpace X]

/-- The isomorphism of chain groups sends a singular simplex to that simplex. -/
theorem chainEquiv_toChain {n : ℕ} (σ : Canon.SingularSimplex X n) :
    chainEquiv X n σ.toChain = simplexChain σ := by
  have h : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) ≫ (chainIso X).hom.f n =
      intCoeffIso.inv ≫ (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{0} ℤ))
        ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ) := by
    dsimp only [chainIso, singularChainComplexFunctor, Iso.app_hom, Functor.mapIso_hom]
    simp only [SSet.ιChainComplex]
    exact Limits.ι_colimMap _ _
  exact congrArg (fun f => f.hom (1 : ℤ)) h

/-- The isomorphism of chain groups commutes with the boundary maps. -/
theorem chainEquiv_boundary (n : ℕ) (c : Canon.singularChains X (n + 1)) :
    chainEquiv X n (Canon.singularBoundary X n c) =
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom
          (chainEquiv X (n + 1) c) :=
  (congrArg (fun f => f.hom c) ((chainIso X).hom.comm (n + 1) n)).symm

variable [CWComplex (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set X)]

/-- The isomorphism of chain groups on an alternating sum of singular simplices, one for each
cell. -/
theorem chainEquiv_finsum {n : ℕ} (σ : (Σ n, Canon.Cell X n) → Canon.SingularSimplex X n) :
    chainEquiv X n (∑ᶠ a, Canon.cellSign a • (σ a).toChain) =
      CWComplex.signedCellSum fun a => simplexChain (σ a) := by
  rw [CWComplex.signedCellSum_eq_finsum]
  refine ((chainEquiv X n).toAddMonoidHom.map_finsum (Set.toFinite _)).trans
    (finsum_congr fun a => ?_)
  exact (map_zsmul (chainEquiv X n) _ _).trans (congrArg _ (chainEquiv_toChain (σ a)))

/-- **The two kinds of Euler chain are the same.** The Euler chains `Canon.EulerChain` of a finite
CW complex are in bijection with the Euler chains `Topology.CWComplex.EulerChain`: the point of
every cell stays, and the singular chain is sent to the same combination of simplices. -/
def eulerChainEquiv : Canon.EulerChain X ≃ CWComplex.EulerChain X where
  toFun ξ :=
    { chain := chainEquiv X 1 ξ.chain
      point := ξ.point
      point_mem := ξ.point_mem
      d_chain := by
        rw [← chainEquiv_boundary, ξ.boundary_eq]
        exact chainEquiv_finsum fun a => ContinuousMap.const _ (ξ.point a) }
  invFun ξ :=
    { chain := (chainEquiv X 1).symm ξ.chain
      point := ξ.point
      point_mem := ξ.point_mem
      boundary_eq := by
        apply (chainEquiv X 0).injective
        rw [chainEquiv_boundary, LinearEquiv.apply_symm_apply]
        exact ξ.d_chain.trans (chainEquiv_finsum fun a => ContinuousMap.const _ (ξ.point a)).symm }
  left_inv ξ := by simp
  right_inv ξ := by simp

/-- The bijection between the two kinds of Euler chain keeps the point of every cell. -/
theorem eulerChainEquiv_point (ξ : Canon.EulerChain X) : (eulerChainEquiv ξ).point = ξ.point :=
  rfl

/-- The bijection between the two kinds of Euler chain keeps the singular chain. -/
theorem eulerChainEquiv_chain (ξ : Canon.EulerChain X) :
    (eulerChainEquiv ξ).chain = chainEquiv X 1 ξ.chain :=
  rfl

/-- The class `Canon.EulerChain.quotient` is a quotient of the corresponding Euler chains
`Topology.CWComplex.EulerChain`. -/
theorem isQuotient_eulerChainEquiv (ξ η : Canon.EulerChain X) :
    (eulerChainEquiv ξ).IsQuotient (eulerChainEquiv η)
      (homologyEquiv X (Canon.EulerChain.quotient ξ η)) := by
  let z := Canon.toComplexCycle ⟨_, Canon.EulerChain.differenceChain_mem ξ η⟩
  refine ⟨fun a => Canon.Hurewicz.pathSimplex
    (Canon.cellSegment (ξ.point_mem a) (η.point_mem a)), fun a => ?_, fun a => ?_, fun a => ?_,
    (HomologicalComplex.cyclesMap (chainIso X).hom 1).hom z, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact Canon.cellSegment_mem (ξ.point_mem a) (η.point_mem a) _
  · exact (congrArg (Canon.cellSegment (ξ.point_mem a) (η.point_mem a)) (Subtype.ext
      (by simp [stdSimplex.vertex]))).trans (Path.source _)
  · exact (congrArg (Canon.cellSegment (ξ.point_mem a) (η.point_mem a)) (Subtype.ext
      (by simp [stdSimplex.vertex]))).trans (Path.target _)
  · refine (congrArg (fun f => f.hom z)
      (HomologicalComplex.cyclesMap_i (chainIso X).hom 1)).trans ?_
    refine (congrArg (chainEquiv X 1) (Canon.iCycles_toComplexCycle _)).trans ?_
    exact (map_add (chainEquiv X 1) _ _).trans (congrArg₂ (· + ·) (map_sub _ _ _)
      (chainEquiv_finsum fun a =>
        Canon.Hurewicz.pathSimplex (Canon.cellSegment (ξ.point_mem a) (η.point_mem a))))
  · exact (congrArg (fun f => f.hom z)
      (HomologicalComplex.homologyπ_naturality (chainIso X).hom 1)).symm

/-- **The quotients of Euler chains are the same.** The bijection between the two kinds of Euler
chain keeps the class in the first homology group by which two Euler chains differ: it is
`Canon.EulerChain.quotient` for one kind, and `Topology.CWComplex.EulerChain.IsQuotient`
characterises it for the other. -/
theorem isQuotient_eulerChainEquiv_iff (ξ η : Canon.EulerChain X)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    (eulerChainEquiv ξ).IsQuotient (eulerChainEquiv η) h ↔
      homologyEquiv X (Canon.EulerChain.quotient ξ η) = h :=
  ⟨fun hq => (isQuotient_eulerChainEquiv ξ η).unique hq,
    fun hq => hq ▸ isQuotient_eulerChainEquiv ξ η⟩

end Published.Links.EulerStructure
