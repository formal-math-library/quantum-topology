/-
The interior cohomology and the cup product form of a closed surface.
-/
import Canon.Bordism.Lagrangian
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.LinearAlgebra.Lagrangian
import Canon.Published2.Bordism.InteriorCupForm
import Canon.Published2.ClosedBordism

/-!
# Closed surfaces as surfaces with boundary

All classes of a closed surface vanish on the boundary, which is empty, and the cup product form on
them is the intersection form of the surface.

## Main statements

* `Published2.interiorCohomology_eq_top`: the interior cohomology of a surface without boundary.
* `Published2.interiorCupForm_toBordism`: the cup product form of a closed surface.
* `Published2.isLagrangianB_submoduleOf_iff`: its Lagrangian subspaces.
-/

open AlgebraicTopology BordismB
open scoped Manifold

namespace Published2

/-- Every class of a bordism between empty manifolds vanishes on the boundary. -/
theorem interiorCohomology_eq_top {m : ℕ} {M N : ClosedOrientedManifold m} [IsEmpty M.carrier]
    [IsEmpty N.carrier] (S : BordismB M N) (n : ℕ) : Bordism.interiorCohomology S n = ⊤ := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := M.carrier ⊕ N.carrier) ℝ ℝ n
  exact LinearMap.ker_eq_top.2 (LinearMap.ext fun x => Subsingleton.elim _ _)

/-- The cup product form of a closed surface, seen as a surface with empty boundary, is its cup
product pairing. -/
theorem interiorCupForm_toBordism (X : ClosedOrientedManifold 2)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X.carrier ℝ 1)}
    (hβ : X.IsCupPairing (p := 1) (q := 1) ℝ β)
    (a b : Bordism.interiorCohomology (ClosedBordism.toBordism X) 1) :
    Bordism.interiorCupForm (ClosedBordism.toBordism X) a b = β a.1 b.1 := by
  obtain ⟨z, hz, h⟩ := hβ
  obtain ⟨φ, rfl⟩ := Bordism.interiorClass_surjective _ 1 a
  obtain ⟨ψ, rfl⟩ := Bordism.interiorClass_surjective _ 1 b
  refine ((Bordism.existsUnique_cupForm (ClosedBordism.toBordism X)).exists.choose_spec _
    hz.overHalfSpace φ ψ).trans ?_
  have h1 := h ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩
  refine Eq.trans ?_ h1.symm
  refine congrArg (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1)) ?_
  exact Finsupp.mapDomain_id

/-- The Lagrangian subspaces of a closed surface are those of the surface with empty boundary. -/
theorem isLagrangianB_submoduleOf_iff (X : ClosedOrientedManifold 2)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X.carrier ℝ 1)}
    (hβ : X.IsCupPairing (p := 1) (q := 1) ℝ β)
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedBordism.toBordism X).carrier ℝ 1)) :
    (Bordism.interiorCupForm (ClosedBordism.toBordism X)).IsLagrangianB
        (L.submoduleOf (Bordism.interiorCohomology (ClosedBordism.toBordism X) 1)) ↔
      β.IsLagrangianB (show Submodule ℝ (singularCohomologyB ℝ X.carrier ℝ 1) from L) := by
  have h0 (a : singularCohomologyB ℝ (ClosedBordism.toBordism X).carrier ℝ 1) :
      a ∈ Bordism.interiorCohomology (ClosedBordism.toBordism X) 1 := by
    rw [interiorCohomology_eq_top]
    trivial
  have h1 := interiorCupForm_toBordism X hβ
  constructor
  · refine fun h => ⟨fun a ha b hb => ?_, fun L' hL hL' a ha => ?_⟩
    · exact (h1 ⟨a, h0 a⟩ ⟨b, h0 b⟩).symm.trans (h.1 _ ha _ hb)
    · let L'' : Submodule ℝ (singularCohomologyB ℝ (ClosedBordism.toBordism X).carrier ℝ 1) := L'
      exact h.2 (L''.submoduleOf _) (fun b hb => hL hb)
        (fun b hb b' hb' => (h1 b b').trans (hL' _ hb _ hb')) (x := ⟨a, h0 a⟩) ha
  · refine fun h => ⟨fun a ha b hb => (h1 a b).trans (h.1 _ ha _ hb), fun L' hL hL' a ha => ?_⟩
    refine h.2 (L'.map (Bordism.interiorCohomology (ClosedBordism.toBordism X) 1).subtype)
      (fun b hb => ⟨⟨b, h0 b⟩, hL hb, rfl⟩) ?_ ⟨a, ha, rfl⟩
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    exact (h1 b b').symm.trans (hL' b hb b' hb')

end Published2
