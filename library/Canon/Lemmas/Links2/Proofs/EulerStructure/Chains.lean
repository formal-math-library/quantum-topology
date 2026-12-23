import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Published2.EulerStructure.Chain

/-!
# The calculus of Euler chains

The equivalence of Euler chains, the sum of an Euler chain and a cycle, the Euler structure of an
Euler chain and the quotient of two Euler structures, as the proofs on torsion have them, are the
published ones.

## Main results

* `setoid_eq_comap`: two Euler chains define the same Euler structure in both senses.
* `eulerChainEquiv_addCycle`: adding a cycle to an Euler chain.
* `eulerStructureEquiv_mk_eq_ofChain`: the Euler structure of an Euler chain.
* `homologyEquiv_quotient`: the quotient of two Euler structures.
-/

open AlgebraicTopology Topology

noncomputable section

namespace Published2.Links.EulerStructure

section Cycles

variable (X : Type) [TopologicalSpace X] (n : ℕ)

/-- The image of a cycle under the isomorphism of the complexes, as a chain. -/
private theorem iCycles_cyclesMap (z : Canon.singularCycles X n) :
    ((singularChainComplexB ℤ X).iCycles (n + 1)).hom
      ((HomologicalComplex.cyclesMap (complexIso X).hom (n + 1)).hom (Canon.toComplexCycle z)) =
        chainEquiv X (n + 1) z.1 :=
  (congrArg (fun f => f.hom (Canon.toComplexCycle z))
    (HomologicalComplex.cyclesMap_i (complexIso X).hom (n + 1))).trans
      (congrArg (chainEquiv X (n + 1)) (Canon.iCycles_toComplexCycle z))

/-- The groups of integral singular cycles of the two parts of the library are isomorphic. -/
def cycleEquiv : Canon.singularCycles X n ≃+ (singularChainComplexB ℤ X).cycles (n + 1) :=
  have hi := Torsion.iCycles_injective (singularChainComplexB ℤ X) (n + 1)
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun z => (HomologicalComplex.cyclesMap (complexIso X).hom (n + 1)).hom
      (Canon.toComplexCycle z)) fun z z' => hi (by
        rw [map_add, iCycles_cyclesMap, iCycles_cyclesMap, iCycles_cyclesMap, ← map_add]
        rfl))
    ⟨fun z z' h => Subtype.ext ((chainEquiv X (n + 1)).injective (by
        rw [← iCycles_cyclesMap, ← iCycles_cyclesMap]
        exact congrArg _ h)), fun w => by
      let x := (chainEquiv X (n + 1)).symm (((singularChainComplexB ℤ X).iCycles (n + 1)).hom w)
      have hx : x ∈ Canon.singularCycles X n := (chainEquiv X n).injective (by
        rw [chainEquiv_boundary, AddEquiv.apply_symm_apply, map_zero]
        exact congrArg (fun f => f.hom w) ((singularChainComplexB ℤ X).iCycles_d (n + 1) n))
      exact ⟨⟨x, hx⟩, hi ((iCycles_cyclesMap X n _).trans (AddEquiv.apply_symm_apply _ _))⟩⟩

/-- A cycle goes to the cycle with the corresponding chain. -/
theorem iCycles_cycleEquiv (z : Canon.singularCycles X n) :
    ((singularChainComplexB ℤ X).iCycles (n + 1)).hom (cycleEquiv X n z) =
      chainEquiv X (n + 1) z.1 :=
  iCycles_cyclesMap X n z

end Cycles

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]
  [CWComplex.Finite (Set.univ : Set X)]

variable (X) in
/-- **The equivalence of Euler chains**: two Euler chains define the same Euler structure in the
proofs exactly when they do officially. -/
theorem setoid_eq_comap : Canon.EulerChain.setoid X =
    (Published2.EulerStructure.chainSetoid X).comap (eulerChainEquiv X) :=
  Setoid.ext fun ξ η => (isQuotient_iff ξ η 0).symm.trans (by rw [map_zero]; rfl)

/-- **Adding a cycle to an Euler chain** is the official operation. -/
theorem eulerChainEquiv_addCycle (ξ : Canon.EulerChain X) (z : Canon.singularCycles X 0) :
    eulerChainEquiv X (ξ.addCycle z) =
      Published2.EulerStructure.addCycle (eulerChainEquiv X ξ) (cycleEquiv X 0 z) := by
  have h : chainEquiv X 1 (ξ.chain + z) = chainEquiv X 1 ξ.chain +
      ((singularChainComplexB ℤ X).iCycles 1).hom (cycleEquiv X 0 z) := by
    rw [map_add, iCycles_cycleEquiv]
  unfold Published2.EulerStructure.addCycle CWComplex.EulerChain.addCycle
  show CWComplex.EulerChain.mk _ _ _ _ = CWComplex.EulerChain.mk _ _ _ _
  congr 1

/-- **The Euler structure of an Euler chain** is the official one. -/
theorem eulerStructureEquiv_mk_eq_ofChain (ξ : Canon.EulerChain X) :
    eulerStructureEquiv X (Canon.EulerStructure.mk ξ) =
      Published2.EulerStructure.ofChain (eulerChainEquiv X ξ) :=
  rfl

/-- **The quotient of two Euler structures** is the official one. -/
theorem homologyEquiv_quotient (e e' : Canon.EulerStructure X) :
    homologyEquiv X 1 (Canon.EulerStructure.quotient e e') =
      Published2.EulerStructure.quotient (eulerStructureEquiv X e) (eulerStructureEquiv X e') :=
  have h := CWComplex.EulerStructure.existsUnique_vadd_eq (eulerStructureEquiv X e')
    (eulerStructureEquiv X e)
  h.unique ((vadd_eulerStructureEquiv_iff _ e' e).2 rfl) h.choose_spec.1

end Published2.Links.EulerStructure
