import Canon.LanglandsStatement.HalfTwist
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge

/-!
# Isomorphisms of half-twisted D-modules

Half-twisted D-modules are closed under isomorphisms of D-modules on the gerbe of square roots.

## Main results

* `LanglandsStatement.mem_halfTwisted_of_invertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- The edges of `-1` are loops. -/
theorem δ_zero_eq_of_mem_negLoops
    {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌}
    (he : e ∈ negLoops L) :
    (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 e =
      (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e := by
  obtain ⟨P, a, R, h1, h2⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ ((gerbeNeg L).hom.app P) ∧
      b = (animatedAlgebras k).σ 0 a := Prod.ext_iff.1 h1
  obtain rfl : S = (DGAlgebra k).σ 0 R := h2
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · exact ComposableArrows.ext₀ rfl
  · exact (δ_comp_σ_self_apply (i := (0 : Fin 1)) a).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm
  · exact (δ_comp_σ_self_apply (i := (0 : Fin 1)) R).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) R).symm

variable [Algebra ℚ k]

/-- Half-twisted D-modules are closed under invertible edges. -/
theorem mem_halfTwisted_of_invertibleEdge
    {F G : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌} (g : Edge F G)
    (hg : IsInvertibleEdge g) (hF : F ∈ (halfTwisted L).obj (op ⦋0⦌)) :
    G ∈ (halfTwisted L).obj (op ⦋0⦌) :=
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  (vertex_mem_fullSubcomplex_iff _).2 fun e he =>
    ((vertex_mem_fullSubcomplex_iff _).1 hF e he).of_isInvertibleEdge g
      ((isInvertibleEdge_iff_edge g).1 hg) (δ_zero_eq_of_mem_negLoops he)

end LanglandsStatement

end
