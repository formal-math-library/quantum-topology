/-
Cohomology classes on the space of fixed maps to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.FamilyClasses
import Canon.Lemmas.GromovWitten.ToricMaps.FixedSpace

/-!
# Classes on the space of fixed maps

A cohomology class on the space of the stable maps to a toric threefold that the torus fixes is the
same as a class on the moduli of the curves at the vertices of every numbered graph, if new numbers
do not change these classes.

## Main results

* `GromovWitten.ToricMaps.FixedSpace.existsUnique_pullback_glue`
-/

open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.ToricMaps

open ToricTriangulation.MapGraph (IsRenumbering)

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

/-- **A class on the space of fixed maps** is the same as a family of classes on the moduli of the
curves at the vertices of the numbered graphs that new numbers do not change. -/
theorem FixedSpace.existsUnique_pullback_glue
    {c : ∀ Γ : NumberedGraph X g n β, ComplexCohomology Γ.Space}
    (hc : ∀ (Γ Γ' : NumberedGraph X g n β) ρ (hρ : IsRenumbering ρ Γ.graph Γ'.graph),
      ComplexCohomology.pullback (hρ.homeomorph : C(Γ.Space, Γ'.Space)) (c Γ') = c Γ) :
    ∃! x : ComplexCohomology (FixedSpace X g n β), ∀ Γ : NumberedGraph X g n β,
      ComplexCohomology.pullback Γ.glue x = c Γ := by
  refine CurveGraph.existsUnique_pullback (G := fun Γ : NumberedGraph X g n β => Γ.automorphisms)
    (fun Γ => .refl (Fin Γ.a)) (fun Γ => Γ.graph.two_lt_numPoints) (fun Γ => Γ.isOpenMap_glue)
    exists_glue_eq (fun Γ ρ => ⟨ρ.1.vertex, fun v => (ρ.2.genus v).symm, ρ.2.label,
      ρ.2.homeomorph_apply⟩) (S := NumberedGraph.homeomorphs)
    (fun _ _ _ _ => NumberedGraph.glue_eq_glue_iff_homeomorphs) (fun Γ e => ?_) ?_
  · constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨ρ, fun _ => rfl⟩
    · rintro ⟨ρ, h⟩
      exact ⟨ρ, Homeomorph.ext fun x => (h x).symm⟩
  · rintro Γ Γ' _ ⟨⟨ρ, hρ⟩, rfl⟩
    exact hc Γ Γ' ρ hρ

end GromovWitten.ToricMaps
