/-
Colimit cocones of equivalent diagrams with one apex.
-/
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows

/-!
# Colimit cocones of equivalent diagrams

A colimit cocone moves along an invertible transformation of its diagram without changing the
apex.

## Main results

* `InfinityCat.IsColimitCocone.exists_of_areNaturallyEquivalent_of_apex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {K C : SSet.{u}}

open invertibleArrows

/-- A colimit cocone moves along a natural equivalence of diagrams to a colimit cocone with the
same apex. -/
theorem IsColimitCocone.exists_of_areNaturallyEquivalent_of_apex [Quasicategory C]
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) {p' : K ⟶ C}
    (hp : AreNaturallyEquivalent (ι₀ ≫ h) p') :
    ∃ h' : K ⊗ Δ[1] ⟶ C, ι₀ ≫ h' = p' ∧ IsColimitCocone h' x := by
  obtain ⟨H, hH₀, rfl, hH⟩ := hp
  obtain ⟨hx, -⟩ := id hh
  let c : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C := fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const x
  let z : (invertibleArrows C : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv (ofCylinder c fun k =>
      isInvertibleEdge_of_edge_eq (f := Edge.id x) (by
        rw [lift_fst_assoc, const_comp, SSet.const_app_vertex]
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op x) (Subsingleton.elim _ _))
        (isInvertibleEdge_id _))
  have hz₀ : (ev C 0).app _ z = x := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv ((ofCylinder_ev_zero _ _).trans (ι₀_fst_assoc _ _))).trans
      (SSet.yonedaEquiv_const x)
  have hz₁ : (ev C 1).app _ z = x := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv ((ofCylinder_ev_one _ _).trans (ι₁_fst_assoc _ _))).trans
      (SSet.yonedaEquiv_const x)
  obtain ⟨l, hl₀, hl₁, hl⟩ := exists_cylinder_lift_ends (trivialFibrations_ev (C := C) 0) h
    (ofCylinder H hH) z ((ofCylinder_ev_zero H hH).trans hH₀)
    ((const_comp z (ev C 0)).trans ((congrArg SSet.const hz₀).trans hx.symm))
  refine ⟨l ≫ ev C 1, by rw [← Category.assoc, hl₀, ofCylinder_ev_one], ?_⟩
  have hlz : IsColimitCocone l z :=
    (isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 0) hl₁).1
      (by rwa [hl, hz₀])
  have h₁ := (isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_ev 1) hl₁).2 hlz
  rwa [hz₁] at h₁

end InfinityCat
