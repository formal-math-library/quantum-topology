/-
Euler chains and combinatorial Euler structures: the two versions of the library agree.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Lemmas.EulerStructure.Quotient

/-!
# Combinatorial Euler structures: two versions

For a finite CW complex `X` the Euler chains of `Canon.EulerChain` are those of
`Topology.CWComplex.EulerChain`, up to the isomorphism of the two complexes of integral singular
chains.  The quotient of two Euler chains in the first homology is the same, so the two sets of
Euler structures agree, with the action of the first homology.

## Main definitions

* `Published3.Links.EulerStructure.chainEquiv`, `Published3.Links.EulerStructure.homologyEquiv`:
  the isomorphisms of the singular chains and of the first homology.
* `Published3.Links.EulerStructure.eulerChainEquiv`: the bijection of the Euler chains.
* `Published3.Links.EulerStructure.eulerStructureEquiv`: the bijection of the Euler structures.

## Main results

* `Published3.Links.EulerStructure.isQuotient_iff`: the quotients of Euler chains agree.
* `Published3.Links.EulerStructure.eulerStructureEquiv_vadd`: the actions agree.
-/

open CategoryTheory AlgebraicTopology Set

noncomputable section

namespace Published3.Links.EulerStructure

variable {X : Type} [TopologicalSpace X]

variable (X) in
/-- The integral singular chains of the two versions are isomorphic. -/
def chainEquiv (n : ℕ) : Canon.singularChains X n ≃ₗ[ℤ] (singularChainComplexB ℤ X).X n :=
  ((HomologicalComplex.eval (ModuleCat ℤ) _ n).mapIso (otherComplexIso ℤ X)).toLinearEquiv

/-- The isomorphism sends a singular simplex to itself. -/
theorem chainEquiv_chain {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    chainEquiv X n (Canon.Hurewicz.chain σ) = simplexChain σ :=
  otherComplexIso_simplexChain ℤ σ

/-- The isomorphism respects the boundary. -/
theorem d_chainEquiv (n : ℕ) (c : Canon.singularChains X (n + 1)) :
    ((singularChainComplexB ℤ X).d (n + 1) n).hom (chainEquiv X (n + 1) c) =
      chainEquiv X n (Canon.singularBoundary X n c) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((otherComplexIso ℤ X).hom.comm (n + 1) n)) c

variable (X) in
/-- The first homology groups of the two versions are isomorphic. -/
def homologyEquiv : Canon.singularHomology 1 X ≃ₗ[ℤ]
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) : Type) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) _ 1).mapIso
    (otherComplexIso ℤ X)).toLinearEquiv

/-- The isomorphism sends the class of a cycle to the class of that cycle. -/
theorem homologyEquiv_cycleClass_iff (c : Canon.singularCycles X 0)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    homologyEquiv X (Canon.cycleClass X 0 c) = h ↔
      ∃ z : (singularChainComplexB ℤ X).cycles 1,
        ((singularChainComplexB ℤ X).iCycles 1).hom z =
          chainEquiv X 1 (c : Canon.singularChains X 1) ∧
        ((singularChainComplexB ℤ X).homologyπ 1).hom z = h := by
  let z₀ : (singularChainComplexB ℤ X).cycles 1 :=
    (HomologicalComplex.cyclesMap (otherComplexIso ℤ X).hom 1).hom (Canon.toComplexCycle c)
  have h₁ : ((singularChainComplexB ℤ X).iCycles 1).hom z₀ =
      chainEquiv X 1 (c : Canon.singularChains X 1) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i (otherComplexIso ℤ X).hom 1)) _).trans
      (congrArg (chainEquiv X 1) (Canon.iCycles_toComplexCycle c))
  have h₂ : ((singularChainComplexB ℤ X).homologyπ 1).hom z₀ =
      homologyEquiv X (Canon.cycleClass X 0 c) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality (otherComplexIso ℤ X).hom 1)) _).symm
  refine ⟨fun hh => ⟨z₀, h₁, h₂.trans hh⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  rw [← h₂, Torsion.iCycles_injective _ 1 (h₁.trans hz.symm)]

variable [Topology.CWComplex (univ : Set X)] [Topology.RelCWComplex.Finite (univ : Set X)]

/-- The isomorphism respects the alternating sums over the cells. -/
theorem chainEquiv_sum {n : ℕ} (f : (Σ n, Canon.Cell X n) → Canon.singularChains X n) :
    chainEquiv X n (∑ᶠ a, Canon.cellSign a • f a) =
      Topology.CWComplex.signedCellSum fun a => chainEquiv X n (f a) := by
  have := Fintype.ofFinite (Σ n, Canon.Cell X n)
  rw [Topology.CWComplex.signedCellSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    map_sum]
  exact Finset.sum_congr rfl fun a _ => map_zsmul _ _ _

variable (X) in
/-- **The Euler chains of the two versions** are the same: a singular chain, and a point in every
open cell. -/
def eulerChainEquiv : Canon.EulerChain X ≃ Topology.CWComplex.EulerChain X where
  toFun ξ :=
    { chain := chainEquiv X 1 ξ.chain
      point := ξ.point
      point_mem := ξ.point_mem
      d_chain := by
        rw [d_chainEquiv, ξ.boundary_eq, chainEquiv_sum]
        exact congrArg _ (funext fun a => chainEquiv_chain _) }
  invFun ξ :=
    { chain := (chainEquiv X 1).symm ξ.chain
      point := ξ.point
      point_mem := ξ.point_mem
      boundary_eq := by
        refine (chainEquiv X 0).injective ?_
        rw [← d_chainEquiv, LinearEquiv.apply_symm_apply, chainEquiv_sum, ξ.d_chain]
        exact congrArg _ (funext fun a => (chainEquiv_chain _).symm) }
  left_inv ξ := by simp
  right_inv ξ := by simp

/-- The path that runs along a singular 1-simplex from its vertex `0` to its vertex `1`. -/
def simplexPath {p q : X} (γ : C(stdSimplex ℝ (Fin 2), X)) (h₀ : γ (stdSimplex.vertex 0) = p)
    (h₁ : γ (stdSimplex.vertex 1) = q) : Path p q where
  toContinuousMap := γ.comp ⟨stdSimplexHomeomorphUnitInterval.symm,
    stdSimplexHomeomorphUnitInterval.symm.continuous⟩
  source' := by
    rw [← h₀]
    exact congrArg γ (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl)
  target' := by
    rw [← h₁]
    exact congrArg γ (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl)

omit [Topology.CWComplex (univ : Set X)] [Topology.RelCWComplex.Finite (univ : Set X)] in
theorem pathSimplex_simplexPath {p q : X} (γ : C(stdSimplex ℝ (Fin 2), X))
    (h₀ : γ (stdSimplex.vertex 0) = p) (h₁ : γ (stdSimplex.vertex 1) = q) :
    Canon.Hurewicz.pathSimplex (simplexPath γ h₀ h₁) = γ :=
  ContinuousMap.ext fun _ =>
    congrArg γ (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (Subtype.ext rfl))

/-- The quotient of two Euler chains is the class of the cycle formed by their difference and any
paths in the cells between their points. -/
theorem homologyEquiv_quotient_iff (ξ η : Canon.EulerChain X)
    (γ : ∀ a, Path (ξ.point a) (η.point a))
    (hγ : ∀ a t, γ a t ∈ Topology.RelCWComplex.openCell a.1 a.2)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    homologyEquiv X (ξ.quotient η) = h ↔
      ∃ z : (singularChainComplexB ℤ X).cycles 1,
        ((singularChainComplexB ℤ X).iCycles 1).hom z =
          chainEquiv X 1 ξ.chain - chainEquiv X 1 η.chain + Topology.CWComplex.signedCellSum
            (fun a => simplexChain (Canon.Hurewicz.pathSimplex (γ a))) ∧
        ((singularChainComplexB ℤ X).homologyπ 1).hom z = h := by
  have := Fintype.ofFinite (Σ n, Canon.Cell X n)
  let c : Canon.singularChains X 1 := ξ.chain - η.chain + ∑ᶠ a : Σ n, Canon.Cell X n,
    Canon.cellSign a • Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex (γ a))
  have hc : c ∈ Canon.singularCycles X 0 := by
    show Canon.singularBoundary X 0 _ = 0
    simp only [c, finsum_eq_sum_of_fintype, map_add, map_sub, map_sum, map_zsmul,
      Canon.EulerChain.singularBoundary_pathSimplex, zsmul_sub, Finset.sum_sub_distrib,
      ξ.boundary_eq, η.boundary_eq]
    abel
  have hq : ξ.quotient η = Canon.cycleClass X 0 ⟨c, hc⟩ :=
    Canon.EulerChain.homologyClassHom_injective
      ((Canon.EulerChain.quotient_eq_of_paths ξ η γ hγ).trans
        (Canon.EulerChain.homologyClassHom_cycleClass ⟨c, hc⟩).symm)
  have hc' : chainEquiv X 1 c = chainEquiv X 1 ξ.chain - chainEquiv X 1 η.chain +
      Topology.CWComplex.signedCellSum
        (fun a => simplexChain (Canon.Hurewicz.pathSimplex (γ a))) := by
    rw [map_add, map_sub, chainEquiv_sum]
    exact congrArg _ (congrArg _ (funext fun a => chainEquiv_chain _))
  rw [hq, homologyEquiv_cycleClass_iff, hc']

/-- **The quotients of Euler chains agree**: a class is the quotient of two Euler chains in one
version exactly when it corresponds to their quotient in the other. -/
theorem isQuotient_iff (ξ η : Canon.EulerChain X)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    (eulerChainEquiv X ξ).IsQuotient (eulerChainEquiv X η) h ↔
      homologyEquiv X (ξ.quotient η) = h := by
  constructor
  · rintro ⟨γ, hγ, h₀, h₁, hz⟩
    replace h₀ : ∀ a, γ a (stdSimplex.vertex 0) = ξ.point a := h₀
    replace h₁ : ∀ a, γ a (stdSimplex.vertex 1) = η.point a := h₁
    refine (homologyEquiv_quotient_iff ξ η (fun a => simplexPath (γ a) (h₀ a) (h₁ a))
      (fun a _ => hγ a ⟨_, rfl⟩) h).2 ?_
    rw [funext fun a => congrArg simplexChain (pathSimplex_simplexPath (γ a) (h₀ a) (h₁ a))]
    exact hz
  · intro hq
    refine ⟨fun a => Canon.Hurewicz.pathSimplex
      (Canon.cellSegment (ξ.point_mem a) (η.point_mem a)), ?_, fun a => ?_, fun a => ?_,
      (homologyEquiv_quotient_iff ξ η _ (fun a => Canon.cellSegment_mem _ _) h).1 hq⟩
    · rintro a _ ⟨t, rfl⟩
      exact Canon.cellSegment_mem (ξ.point_mem a) (η.point_mem a) _
    · simp [Canon.Hurewicz.pathSimplex, stdSimplex.vertex]; rfl
    · simp [Canon.Hurewicz.pathSimplex, stdSimplex.vertex]; rfl

variable (X) in
/-- **The Euler structures of the two versions** are the same: the Euler structure of an Euler
chain corresponds to that of the corresponding Euler chain. -/
def eulerStructureEquiv : Canon.EulerStructure X ≃ Topology.CWComplex.EulerStructure X :=
  Quot.congr (eulerChainEquiv X) fun ξ η =>
    ((isQuotient_iff ξ η 0).trans (LinearEquiv.map_eq_zero_iff _)).symm

/-- The Euler structures of corresponding Euler chains correspond. -/
theorem eulerStructureEquiv_mk (ξ : Canon.EulerChain X) :
    eulerStructureEquiv X (Canon.EulerStructure.mk ξ) =
      Topology.CWComplex.EulerStructure.mk (eulerChainEquiv X ξ) :=
  rfl

/-- **The actions of the first homology agree.** -/
theorem eulerStructureEquiv_vadd (h : Canon.singularHomology 1 X) (e : Canon.EulerStructure X) :
    eulerStructureEquiv X (h +ᵥ e) = homologyEquiv X h +ᵥ eulerStructureEquiv X e := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep e
  obtain ⟨ξ, hξ⟩ := Quotient.exists_rep (h +ᵥ Canon.EulerStructure.mk η)
  have hq : ξ.quotient η = h := by
    rw [← Canon.EulerStructure.quotient_vadd h (Canon.EulerStructure.mk η), ← hξ]
    rfl
  refine (congrArg (eulerStructureEquiv X) hξ.symm).trans (Eq.symm ?_)
  exact (Topology.CWComplex.EulerStructure.vadd_mk_eq_mk_iff _ _ _).2
    ((isQuotient_iff ξ η _).2 (congrArg _ hq))

end Published3.Links.EulerStructure
