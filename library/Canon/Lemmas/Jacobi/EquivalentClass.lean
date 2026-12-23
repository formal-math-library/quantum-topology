import Canon.Jacobi.DiagramEquivalence
import Canon.Lemmas.Jacobi.Turn

/-!
# Classes of equivalent presentations of a Jacobi diagram

The relation `Jacobi.TangleDiagram.EquivalentAt` is an equivalence relation. So two presentations
have the same class in the quotient by it exactly when they are equivalent, and what equivalent
presentations share, such as the number of legs at each site, is a function of the class.

## Main results

* `Jacobi.TangleDiagram.EquivalentAt.equivalence`: equivalence is an equivalence relation.
* `Jacobi.TangleDiagram.EquivalentAt.quot_mk_eq_iff`: two presentations have the same class exactly
  when they are equivalent.
* `Jacobi.TangleDiagram.EquivalentAt.numLegs_eq`: equivalent presentations have as many legs at
  each site.
-/

namespace Jacobi

namespace TangleDiagram

namespace EquivalentAt

variable {S : Type} {κ : S → SiteKind} {D E F : TangleDiagram S}

/-- Every presentation is equivalent to itself. -/
protected theorem refl (κ : S → SiteKind) (D : TangleDiagram S) : EquivalentAt κ D D :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => 0,
    fun x => (congrArg D.graph.pair (turnMap_refl_zero x)).trans
      (turnMap_refl_zero (D.graph.pair x)).symm,
    fun _ => SiteKind.SameLegs.of_eq _ (List.map_id _).symm⟩

/-- Equivalence is symmetric: the inverse bijections with the opposite turns. -/
protected theorem symm (h : EquivalentAt κ D E) : EquivalentAt κ E D := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  have hpair' : ∀ x, E.graph.pair (turnMap f g r x) = turnMap f g r (D.graph.pair x) := hpair
  refine ⟨f.symm, g.symm, fun w => -r (f.symm w), fun y => ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, turnMap f g r x = y := ⟨_, turnMap_turnMap_symm f g r y⟩
    have key : D.graph.pair (turnMap f.symm g.symm (fun w => -r (f.symm w)) (turnMap f g r x))
        = turnMap f.symm g.symm (fun w => -r (f.symm w)) (E.graph.pair (turnMap f g r x)) := by
      rw [hpair', turnMap_symm_turnMap, turnMap_symm_turnMap]
    exact key
  · have key := ((hlegs s).map g.symm).symm
    simpa using key

/-- Equivalence is transitive: the composed bijections with the sum of the turns. -/
protected theorem trans (h : EquivalentAt κ D E) (h' : EquivalentAt κ E F) : EquivalentAt κ D F := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  obtain ⟨f', g', r', hpair', hlegs'⟩ := h'
  have h₁ : ∀ x, E.graph.pair (turnMap f g r x) = turnMap f g r (D.graph.pair x) := hpair
  have h₂ : ∀ x, F.graph.pair (turnMap f' g' r' x) = turnMap f' g' r' (E.graph.pair x) := hpair'
  refine ⟨f.trans f', g.trans g', fun v => r v + r' (f v), fun x => ?_, fun s => ?_⟩
  · have key : F.graph.pair (turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) x)
        = turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) (D.graph.pair x) := by
      rw [← turnMap_turnMap, ← turnMap_turnMap, h₂, h₁]
    exact key
  · have key := (hlegs' s).trans ((hlegs s).map g')
    simpa using key

/-- Equivalence of presentations is an equivalence relation. -/
theorem equivalence (κ : S → SiteKind) : Equivalence (EquivalentAt κ) :=
  ⟨EquivalentAt.refl κ, EquivalentAt.symm, EquivalentAt.trans⟩

/-- Two presentations have the same class exactly when they are equivalent. -/
theorem quot_mk_eq_iff :
    Quot.mk (EquivalentAt κ) D = Quot.mk (EquivalentAt κ) E ↔ EquivalentAt κ D E :=
  ⟨fun h => (equivalence κ).eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- EquivalentAt presentations have as many legs at each site. -/
theorem numLegs_eq (h : EquivalentAt κ D E) (s : S) : E.numLegs s = D.numLegs s := by
  obtain ⟨-, g, -, -, hlegs⟩ := h
  have key := (SiteKind.SameLegs.perm (hlegs s)).length_eq
  rwa [List.length_map] at key

end EquivalentAt

end TangleDiagram

end Jacobi
