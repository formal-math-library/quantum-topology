/-
The Lagrangian subspace of a marked surface in the first homology.
-/
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.FurtherNotions.MarkedExtendedSurface

/-!
# Marked surfaces with a Lagrangian subspace of the first homology

The library's surfaces with coloured marked points carry a Lagrangian subspace of the first real
cohomology.  Poincaré duality turns these subspaces into the Lagrangian subspaces of the first real
homology for the intersection form.

## Main results

* `FurtherNotions.MarkedExtendedSurface.exists_poincareDuality_lagrangian_iff`
-/

open AlgebraicTopology BordismB CategoryTheory Manifold

noncomputable section

namespace FurtherNotions

/-- **The Lagrangian subspace of a marked surface in the first homology.**  Let `Y` be a surface `S`
with coloured marked points.  Poincaré duality `P c = c ∩ [S]` is the isomorphism of `H¹(S; ℝ)` with
`H₁(S; ℝ)` for which `a` has on `P c` the value of `a ∪ c` on a fundamental cycle `z`, and the
intersection form `ω` of `H₁(S; ℝ)` has on `P a` and `P c` the same value.  The subspaces `V` of
`H₁(S; ℝ)` that are their own orthogonal for `ω` are exactly the images `P(L)` of the Lagrangian
subspaces `L` with which the surface `S` and the marked points of `Y` form a marked surface. -/
theorem MarkedExtendedSurface.exists_poincareDuality_lagrangian_iff (Y : MarkedExtendedSurface) :
    ∃ (P : singularCohomologyB ℝ Y.surface.carrier ℝ 1 ≃ₗ[ℝ]
        ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
          (TopCat.of Y.surface.carrier))
      (ω : LinearMap.BilinForm ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of Y.surface.carrier))),
      (∀ (z : singularChain Y.surface.carrier (1 + 1))
          (φ ψ : singularCocyclesB ℝ Y.surface.carrier ℝ 1),
        IsFundamentalCycle Y.surface.orientation z →
          singularCohomologyB.kronecker ℝ _ ℝ 1 (Submodule.Quotient.mk φ)
              (P (Submodule.Quotient.mk ψ)) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z) ∧
      (∀ a c, ω (P a) (P c) = singularCohomologyB.kronecker ℝ _ ℝ 1 a (P c)) ∧
      ∀ V : Submodule ℝ _, (∀ x, x ∈ V ↔ ∀ y ∈ V, ω x y = 0) ↔
        ∃ (L : _) (h : Y.surface.IsLagrangianB L),
          (⟨⟨Y.surface, L, h⟩, Y.points, Y.ray, Y.colour⟩ : MarkedExtendedSurface).lagrangian.map
            P.toLinearMap = V := by
  obtain ⟨P, ⟨β, hβ, h⟩, -⟩ := Checks.existsUnique_isDuality Y.surface
  have hω : (Checks.homologyForm P β).IsAlt := fun x => hβ.isAlt _
  refine ⟨P, Checks.homologyForm P β,
    fun z φ ψ hz => (h _ _).trans (hβ.apply_mk_mk (k := 1) hz φ ψ),
    fun a c => (Checks.homologyForm_apply a c).trans (h a c).symm, fun V => ?_⟩
  refine (LinearMap.BilinForm.IsAlt.isLagrangian_iff hω).symm.trans ⟨?_, ?_⟩
  · intro hV
    refine ⟨V.comap P.toLinearMap, (Checks.isLagrangianB_iff_map (D := P) hβ _).2 ?_,
      Submodule.map_comap_eq_of_surjective P.surjective V⟩
    rwa [Submodule.map_comap_eq_of_surjective P.surjective V]
  · rintro ⟨L, hL, rfl⟩
    exact (Checks.isLagrangianB_iff_map hβ _).1 hL

end FurtherNotions
