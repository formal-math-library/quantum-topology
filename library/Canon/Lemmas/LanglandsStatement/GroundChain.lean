import Canon.LanglandsStatement.RootedGlobalChain
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsStatement.GlobalCutFixtures
import Canon.Lemmas.LanglandsStatement.ReducedGround

/-!
# Chains of bundles with roots over the ground field

A line over a field is its own square, so over a field every chain of bundles on the curve has roots
of a line on the stack of bundles.  The trivial bundle gives a chain over every operation.

## Main results

* `LanglandsStatement.exists_rootedGlobalChain_of_isField`
* `LanglandsStatement.exists_groundChain`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands

open scoped TensorProduct

namespace LanglandsStatement

/-- A line over a field is a square. -/
theorem exists_square_of_isField {R : Type u} [CommRing R] (hR : IsField R) (M : ModuleCat.{u} R)
    (hM : Module.Invertible R M) :
    ∃ q : R →ₗ[R] R →ₗ[R] M, Function.Surjective (TensorProduct.lift q) := by
  let := hR.toField
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 (inferInstance : Module.Free R M)
  exact ⟨(LinearMap.mul R R).compr₂ e.symm.toLinearMap, fun y => ⟨1 ⊗ₜ e y, by simp⟩⟩

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

variable (L) in
/-- Over a field every chain of bundles on the curve has roots. -/
theorem exists_rootedGlobalChain_of_isField (A : GlobalChain.{u, w} X G) (hA : IsField A.algebra) :
    ∃ B : RootedGlobalChain.{u, w} L, B.chain = A := by
  choose q hq using fun c : GlobalCut A.operation => exists_square_of_isField hA
    (L.module (A.cutBundle c.1 c.2)) (L.invertible (A.cutBundle c.1 c.2))
  exact ⟨⟨A, fun _ => ModuleCat.of A.algebra A.algebra,
    fun _ => inferInstanceAs (Module.Invertible A.algebra A.algebra), q, hq⟩, rfl⟩

/-- Over an algebra other than zero the roots of a chain are not zero. -/
theorem RootedGlobalChain.nontrivial_root (A : RootedGlobalChain.{u, w} L)
    [Nontrivial A.chain.algebra] (c : GlobalCut A.chain.operation) : Nontrivial (A.root c) := by
  let R := (bunStack X G).p.obj (A.chain.cutBundle c.1 c.2)
  have : Nontrivial R := inferInstanceAs (Nontrivial A.chain.algebra)
  have := A.invertible c
  exact not_subsingleton_iff_nontrivial.1 fun _ => zero_ne_one (α := R)
    (eq_of_smul_eq_smul (α := A.root c) fun _ => Subsingleton.elim _ _)

/-- **The trivial bundle gives a chain with roots over every operation**, at the given points of the
curve over the ground field. -/
theorem exists_groundChain {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (L : StackLine (bunStack X (hopfGroup k H))) (ρ : ModuleOperation.{w})
    (x : Fin ρ.tgt.size → (testScheme (reducedGround k) ⟶ X)) :
    ∃ A : RootedGlobalChain.{u, w} L,
      A.chain.operation = ρ ∧ A.chain.algebra = reducedGround k := by
  have := LanglandsTheory.DiscSections.flat_hopfGroup k H
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup k H
  obtain ⟨t, r, h₁, h₂, -⟩ :=
    GlobalCutFixtures.exists_constant x (SchemeTorsor.trivial (hopfGroup k H) _)
  obtain ⟨A, hA⟩ := exists_rootedGlobalChain_of_isField L ⟨ρ, reducedGround k, x, t, r, h₁, h₂⟩
    ((reducedGroundEquiv k).symm.toMulEquiv.isField (Field.toIsField k))
  exact ⟨A, congrArg (·.operation) hA, congrArg (·.algebra) hA⟩

end LanglandsStatement

end
