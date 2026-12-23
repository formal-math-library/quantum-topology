/-
Cohomology classes on the space of fixed maps.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.FamilyClasses
import Canon.Lemmas.GromovWitten.FixedMaps.FixedOrbifold

/-!
# Classes on the space of fixed maps

A cohomology class on the space of fixed maps is the same as a class on the moduli of the curves at
the vertices of every numbered graph, if new numbers do not change these classes.

## Main results

* `GromovWitten.FixedMaps.existsUnique_pullback_glue`
-/

open AlgebraicTopology Function Set GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

attribute [local instance] StableMappingClass.Moduli.t2Space

variable {g d h n : ℕ}

namespace NumberedGraph

/-- The homeomorphisms that **new numbers** give of the spaces of the curves at the vertices. -/
inductive IsRenumberingMap : ∀ {Γ Γ' : NumberedGraph g h n d}, (Γ.Space ≃ₜ Γ'.Space) → Prop
  | mk {a b e : ℕ} {Γ Γ' : FixedGraph g d h a b e} {m m' : Fin n → Fin a ⊕ Fin b}
    (hm : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (hm' : ∀ v, IsPoint Γ' m' v → ∃ s, slotVertex Γ' m' (.inl s) = v) {ρ : Renumbering a b e}
    (hρ : IsRenumbering ρ Γ m Γ' m') :
    IsRenumberingMap (Γ := ⟨Γ, m, hm⟩) (Γ' := ⟨Γ', m', hm'⟩) hρ.homeomorph

/-- Two families of curves are glued to the same map exactly when new numbers carry one to the
other. -/
theorem glue_eq_glue_iff {Γ Γ' : NumberedGraph g h n d} {x : Γ.Space} {x' : Γ'.Space} :
    Γ.glue x = Γ'.glue x' ↔ ∃ F : Γ.Space ≃ₜ Γ'.Space, IsRenumberingMap F ∧ F x = x' := by
  constructor
  · intro h
    obtain ⟨Γ, m, hm⟩ := Γ
    obtain ⟨Γ', m', hm'⟩ := Γ'
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_glueMap_eq (hpt := hm) (hpt' := hm') (Subtype.ext_iff.1 h)
    obtain ⟨ρ, hρ, hx⟩ := (glueMap_eq_iff hm hm').1 (Subtype.ext_iff.1 h)
    exact ⟨hρ.homeomorph, .mk hm hm' hρ, hx⟩
  · rintro ⟨F, hF, rfl⟩
    cases hF with
    | mk hm hm' hρ => exact Subtype.ext ((glueMap_eq_iff hm hm').2 ⟨_, hρ, rfl⟩)

end NumberedGraph

/-- **A class on the space of fixed maps** is the same as a family of classes on the moduli of the
curves at the vertices of the numbered graphs that new numbers do not change. -/
theorem existsUnique_pullback_glue {c : ∀ Γ : NumberedGraph g h n d, ComplexCohomology Γ.Space}
    (hc : ∀ {a b e : ℕ} {Γ Γ' : FixedGraph g d h a b e} {m m' : Fin n → Fin a ⊕ Fin b} hm hm'
      {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ m Γ' m'), ComplexCohomology.pullback
        (hρ.homeomorph : C(_, _)) (c ⟨Γ', m', hm'⟩) = c ⟨Γ, m, hm⟩) :
    ∃! x : ComplexCohomology (FixedSpace g h n d), ∀ Γ : NumberedGraph g h n d,
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ x = c Γ := by
  refine CurveGraph.existsUnique_pullback (fun _ => finSumFinEquiv.symm) NumberedGraph.two_lt
    NumberedGraph.isOpenMap_glue exists_glue_eq (G := fun Γ => Γ.automorphisms)
    (fun Γ ρ => ρ.2.isRelabelling)
    (S := fun Γ Γ' => {F | NumberedGraph.IsRenumberingMap F})
    (fun _ _ _ _ => NumberedGraph.glue_eq_glue_iff) (fun Γ F => ⟨fun hF => ?_, ?_⟩)
    fun Γ Γ' F hF => ?_
  · obtain ⟨Γ, m, hm⟩ := Γ
    cases hF with
    | mk hm hm' hρ => exact ⟨⟨_, hρ⟩, fun x => rfl⟩
  · rintro ⟨ρ, hρ⟩
    obtain rfl : F = ρ.2.homeomorph := Homeomorph.ext hρ
    exact .mk Γ.exists_slot Γ.exists_slot ρ.2
  · cases hF with
    | mk hm hm' hρ => exact hc hm hm' hρ

end GromovWitten.FixedMaps
