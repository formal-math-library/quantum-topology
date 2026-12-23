/-
Combinatorial Euler structures on a finite CW space: the version of the proofs and the official one.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Lemmas.EulerStructure.Quotient

/-!
# Euler structures of the two parts of the library

`Canon.EulerChain X` and `Canon.EulerStructure X` are the Euler chains and Euler structures that
the proofs on torsion use, for a finite CW space in the lowest universe.  They are the official
`Topology.CWComplex.EulerChain X` and `Topology.CWComplex.EulerStructure X`; the singular chains,
the quotient of two Euler chains and the action of the first homology correspond.

## Main definitions

* `Published2.Links.EulerStructure.chainEquiv`, `homologyEquiv`: singular chains and homology.
* `Published2.Links.EulerStructure.eulerChainEquiv`: Euler chains.
* `Published2.Links.EulerStructure.eulerStructureEquiv`: Euler structures.

## Main results

* `Published2.Links.EulerStructure.isQuotient_iff`: the quotients of Euler chains agree.
* `Published2.Links.EulerStructure.eulerStructureEquiv_translate`: translation by a class is the
  official action of the first homology.
-/

open CategoryTheory AlgebraicTopology Topology Simplicial

noncomputable section

namespace Published2.Links.EulerStructure

section Chains

variable (X : Type) [TopologicalSpace X]

/-- The integral singular chain complexes of the two parts of the library are isomorphic. -/
def complexIso : Canon.singularChainComplex X ≅ singularChainComplexB ℤ X :=
  otherComplexIso ℤ X

/-- The groups of integral singular chains of the two parts of the library are isomorphic. -/
def chainEquiv (n : ℕ) : Canon.singularChains X n ≃+ (singularChainComplexB ℤ X).X n :=
  (((HomologicalComplex.eval _ _ n).mapIso (complexIso X)).toLinearEquiv).toAddEquiv

/-- The integral singular homology groups of the two parts of the library are isomorphic. -/
def homologyEquiv (n : ℕ) : Canon.singularHomology n X ≃+
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) :=
  (((HomologicalComplex.homologyFunctor _ _ n).mapIso (complexIso X)).toLinearEquiv).toAddEquiv

variable {X}

/-- The chain of a singular simplex goes to the official chain of that simplex. -/
theorem chainEquiv_chain {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    chainEquiv X n (Canon.Hurewicz.chain σ) = simplexChain σ :=
  otherComplexIso_simplexChain ℤ σ

/-- Boundaries correspond. -/
theorem chainEquiv_boundary (n : ℕ) (c : Canon.singularChains X (n + 1)) :
    chainEquiv X n (Canon.singularBoundary X n c) =
      ((singularChainComplexB ℤ X).d (n + 1) n).hom (chainEquiv X (n + 1) c) :=
  congrArg (fun f => f.hom c) ((complexIso X).hom.comm (n + 1) n).symm

/-- The class of a cycle goes to the class of the corresponding cycle. -/
theorem homologyEquiv_cycleClass {n : ℕ} (z : Canon.singularCycles X n)
    (z' : (singularChainComplexB ℤ X).cycles (n + 1))
    (h : ((singularChainComplexB ℤ X).iCycles (n + 1)).hom z' = chainEquiv X (n + 1) z.1) :
    homologyEquiv X (n + 1) (Canon.cycleClass X n z) =
      ((singularChainComplexB ℤ X).homologyπ (n + 1)).hom z' := by
  have h1 : (HomologicalComplex.cyclesMap (complexIso X).hom (n + 1)).hom
      (Canon.toComplexCycle z) = z' := by
    refine Torsion.iCycles_injective (singularChainComplexB ℤ X) (n + 1) ?_
    refine Eq.trans ?_ h.symm
    refine (congrArg (fun f => f.hom (Canon.toComplexCycle z))
      (HomologicalComplex.cyclesMap_i (complexIso X).hom (n + 1))).trans ?_
    exact congrArg (chainEquiv X (n + 1)) (Canon.iCycles_toComplexCycle z)
  rw [← h1]
  exact congrArg (fun f => f.hom (Canon.toComplexCycle z))
    (HomologicalComplex.homologyπ_naturality (complexIso X).hom (n + 1))

end Chains

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)]

/-- The alternating sum over the cells corresponds to the official one. -/
theorem chainEquiv_finsum (n : ℕ) (f : (Σ n, Canon.Cell X n) → Canon.singularChains X n) :
    chainEquiv X n (∑ᶠ a, Canon.cellSign a • f a) =
      CWComplex.signedCellSum fun a => chainEquiv X n (f a) := by
  have := RelCWComplex.finite_cells_of_finite (C := (Set.univ : Set X))
  rw [CWComplex.signedCellSum_eq_finsum]
  refine ((chainEquiv X n).toAddMonoidHom.map_finsum (Set.toFinite _)).trans ?_
  exact finsum_congr fun a => map_zsmul (chainEquiv X n) _ _

variable (X) in
/-- The Euler chains of the two parts of the library correspond, with the same point in each cell. -/
def eulerChainEquiv : Canon.EulerChain X ≃ CWComplex.EulerChain X where
  toFun ξ :=
    { chain := chainEquiv X 1 ξ.chain
      point := ξ.point
      point_mem := ξ.point_mem
      d_chain := by
        rw [← chainEquiv_boundary, ξ.boundary_eq, chainEquiv_finsum]
        exact congrArg _ (funext fun a => chainEquiv_chain _) }
  invFun η :=
    { chain := (chainEquiv X 1).symm η.chain
      point := η.point
      point_mem := η.point_mem
      boundary_eq := by
        refine (chainEquiv X 0).injective ?_
        rw [chainEquiv_boundary, AddEquiv.apply_symm_apply, η.d_chain, chainEquiv_finsum]
        exact congrArg _ (funext fun a => (chainEquiv_chain _).symm) }
  left_inv ξ := by
    obtain ⟨c, p, hp, hc⟩ := ξ
    dsimp only
    congr 1
    exact (chainEquiv X 1).symm_apply_apply c
  right_inv η := by
    obtain ⟨c, p, hp, hc⟩ := η
    dsimp only
    congr 1
    exact (chainEquiv X 1).apply_symm_apply c

/-- The quotient of two Euler chains is the official one: the class `h` is the official quotient of
the corresponding Euler chains exactly when it corresponds to `Canon.EulerChain.quotient`. -/
theorem isQuotient_iff (ξ η : Canon.EulerChain X) (h : Canon.singularHomology 1 X) :
    (eulerChainEquiv X ξ).IsQuotient (eulerChainEquiv X η) (homologyEquiv X 1 h) ↔
      Canon.EulerChain.quotient ξ η = h := by
  have key : (eulerChainEquiv X ξ).IsQuotient (eulerChainEquiv X η)
      (homologyEquiv X 1 (Canon.EulerChain.quotient ξ η)) := by
    let γ : ∀ a, C(stdSimplex ℝ (Fin 2), X) := fun a =>
      Canon.Hurewicz.pathSimplex (Canon.cellSegment (ξ.point_mem a) (η.point_mem a))
    have h0 : ∀ a, γ a (stdSimplex.vertex 0) = ξ.point a := fun a => by
      simp [γ, Canon.Hurewicz.pathSimplex, stdSimplex.vertex]
    have h1 : ∀ a, γ a (stdSimplex.vertex 1) = η.point a := fun a => by
      simp [γ, Canon.Hurewicz.pathSimplex, stdSimplex.vertex]
    obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _
      ((eulerChainEquiv X ξ).d_sub_add_signedCellSum (eulerChainEquiv X η) γ h0 h1)
    refine ⟨γ, ?_, h0, h1, z, hz, ?_⟩
    · rintro a _ ⟨t, rfl⟩
      exact Canon.cellSegment_mem (ξ.point_mem a) (η.point_mem a) _
    · refine (homologyEquiv_cycleClass _ z (hz.trans ?_)).symm
      show _ = chainEquiv X 1 (ξ.chain - η.chain + _)
      rw [map_add, map_sub, chainEquiv_finsum]
      exact congrArg _ (congrArg _ (funext fun a => (chainEquiv_chain _).symm))
  refine ⟨fun hq => (homologyEquiv X 1).injective (key.unique hq), ?_⟩
  rintro rfl
  exact key

variable (X) in
/-- The Euler structures of the two parts of the library correspond. -/
def eulerStructureEquiv : Canon.EulerStructure X ≃ CWComplex.EulerStructure X :=
  Quot.congr (eulerChainEquiv X) fun ξ η =>
    (isQuotient_iff ξ η 0).symm.trans (by rw [map_zero])

/-- The Euler structure of an Euler chain goes to the official one of the corresponding chain. -/
theorem eulerStructureEquiv_mk (ξ : Canon.EulerChain X) :
    eulerStructureEquiv X (Canon.EulerStructure.mk ξ) =
      CWComplex.EulerStructure.mk (eulerChainEquiv X ξ) :=
  rfl

/-- The quotient of two Euler structures is the only class whose official action sends the second
to the first. -/
theorem vadd_eulerStructureEquiv_iff (h : Canon.singularHomology 1 X)
    (e e' : Canon.EulerStructure X) :
    homologyEquiv X 1 h +ᵥ eulerStructureEquiv X e = eulerStructureEquiv X e' ↔
      Canon.EulerStructure.quotient e' e = h := by
  obtain ⟨ξ, rfl⟩ := Quotient.exists_rep e
  obtain ⟨ξ', rfl⟩ := Quotient.exists_rep e'
  exact (CWComplex.EulerStructure.vadd_mk_eq_mk_iff _ _ _).trans (isQuotient_iff ξ' ξ h)

/-- **The translation of Euler structures by first homology classes is the official action of the
first homology group on Euler structures**, for every finite CW space and every class. -/
theorem eulerStructureEquiv_translate (h : Canon.singularHomology 1 X)
    (e : Canon.EulerStructure X) :
    eulerStructureEquiv X (Canon.EulerStructure.translate h e) =
      homologyEquiv X 1 h +ᵥ eulerStructureEquiv X e :=
  ((vadd_eulerStructureEquiv_iff h e _).2 (Canon.EulerStructure.quotient_translate h e)).symm

end Published2.Links.EulerStructure
