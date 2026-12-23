/-
The maps of relative cohomology in degree one: the version of the proofs and the official one.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Published2.RelativeCohomology.Maps
import Canon.Published3.Topology.RelativeCohomologyMap

/-!
# Maps of relative cohomology in degree one

The isomorphism `AlgebraicTopology.relativeCohomology.equivOther` of the official relative
cohomology in degree one with the version `Canon.RelativeCohomologyOne` of the proofs respects
classes of cocycles, induced maps and connecting homomorphisms.

## Main results

* `Published2.Links.RelativeCohomology.equivOther_cocycleClass`: the classes of cocycles.
* `Published2.Links.RelativeCohomology.equivOther_map`: the maps induced by maps of pairs.
* `Published2.Links.RelativeCohomology.equivOther_connecting`: the connecting homomorphisms.
-/

open AlgebraicTopology CategoryTheory Simplicial

noncomputable section

namespace Published2.Links.RelativeCohomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type} [AddCommGroup A]
  {S : Set X} {T : Set Y}

/-- The class of a relative cocycle is the official one. -/
theorem equivOther_cocycleClass (φ : relativeCocycles ℤ X A S 1) :
    relativeCohomology.equivOther S (Published2.RelativeCohomology.cocycleClass ℤ X A S 1 φ) =
      Canon.RelativeCohomologyOne.mk (relativeCocyclesEquivOther A S φ) :=
  rfl

/-- The homomorphism induced by a map of pairs is the official one. -/
theorem equivOther_map (f : C(X, Y)) (hf : Set.MapsTo f S T) (c : relativeCohomology ℤ Y A T 1) :
    relativeCohomology.equivOther S (Published3.RelativeCohomology.pullback ℤ A 1 f hf c) =
      Canon.RelativeCohomologyOne.map f hf (relativeCohomology.equivOther T c) :=
  relativeCohomology.equivOther_map f hf c

/-- The class in `H⁰(S; A)` of a locally constant function on `S`. -/
def functionClass (g : LocallyConstant S A) : singularCohomologyB ℤ ↥S A 0 :=
  Submodule.Quotient.mk ⟨functionCochain A g, mem_singularCocycles_zero_iff.2 fun x y ⟨γ⟩ => by
    have h := (g.isLocallyConstant.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 0 1
    rw [functionCochain_vertexAt, functionCochain_vertexAt]
    simpa using h⟩

/-- Outside the subset the extension by zero of the cochain of a function is zero, and on the subset
it is the function. -/
theorem cochainEquivOther_extend (g : LocallyConstant S A) :
    cochainEquivOther X A 0 (singularCochainExtend ℤ A 0 ((ContinuousMap.id X).restrict S)
      (functionCochain A g)) = Canon.RelativeCohomologyOne.extendCochain g := by
  funext σ
  rw [cochainEquivOther_apply]
  by_cases h : σ (stdSimplex.vertex 0) ∈ S
  · have hσ : SingularSimplex.ofMap σ = (TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id X).restrict S))).app (.op ⦋0⦌)
        (SingularSimplex.vertexAt ⟨σ (stdSimplex.vertex 0), h⟩) :=
      SingularSimplex.ext_toMap fun s => by
        rw [toMap_toSSet_map, SingularSimplex.toMap_ofMap, SingularSimplex.vertexAt,
          SingularSimplex.toMap_ofMap, Subsingleton.elim s (stdSimplex.vertex 0)]
        rfl
    rw [hσ, singularCochainExtend_apply_map 0 _ Subtype.val_injective, functionCochain_vertexAt]
    simp only [Canon.RelativeCohomologyOne.extendCochain, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      dif_pos h]
  · rw [singularCochainExtend_apply_of_not_exists]
    · simp only [Canon.RelativeCohomologyOne.extendCochain, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        dif_neg h]
    · rintro ⟨τ, hτ⟩
      refine h ?_
      rw [← SingularSimplex.toMap_ofMap σ, ← hτ, toMap_toSSet_map]
      exact (SingularSimplex.toMap τ _).2

/-- **The connecting homomorphism is the official one**: on locally constant functions on the
subset, which the version of the proofs takes in place of all classes in `H⁰(S; A)`. -/
theorem equivOther_connecting (g : LocallyConstant S A) :
    relativeCohomology.equivOther S
        (Published2.RelativeCohomology.connecting ℤ X A S 0 (functionClass g)) =
      Canon.RelativeCohomologyOne.connecting g := by
  refine congrArg Canon.RelativeCohomologyOne.mk (Subtype.ext ?_)
  refine (cochainEquivOther_singularCoboundary 0 _).trans ?_
  exact congrArg _ (cochainEquivOther_extend g)

end Published2.Links.RelativeCohomology
