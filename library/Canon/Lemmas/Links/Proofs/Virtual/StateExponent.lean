import Canon.Lemmas.SharedLemmas.Bridges.CodeRealisation
import Canon.Virtual.ArrowPolynomial

/-!
# The exponent of a state of a virtual link diagram in two versions

In the bracket of a virtual link diagram a state contributes a power of `A`.
`Virtual.LinkDiagram.stateExponent` reads the exponent off a diagram: it is the number of
`A`-smoothings less that of `B`-smoothings. `Virtual.Arrow.codeExponent` reads it off the signed
Gauss code of the classical crossings, where a state says at each crossing whether the smoothing
respects the directions: it is the sum of the signs of the crossings, each times `1` or `-1`.

The two exponents agree for states that smooth every crossing in the same way, and every signed
Gauss code is that of a diagram.

## Main definitions

* `Published.Links.StateExponent.SameSmoothings`: a state of a diagram and a state of its signed
  Gauss code smooth every classical crossing in the same way.

## Main results

* `Published.Links.StateExponent.existsUnique_sameSmoothings`,
  `Published.Links.StateExponent.existsUnique_state`: this matches the states of a diagram with
  those of its code, one to one.
* `Published.Links.StateExponent.codeExponent_eq`: the two exponents agree.
* `Published.Links.StateExponent.exists_diagram`: the exponents of the states of any signed Gauss
  code are those of the states of a diagram.
-/

open Reidemeister Virtual Virtual.Arrow

namespace Published.Links.StateExponent

variable {X : OrientedDiagram} {s : X.State} {t : X.ClassicalCrossing → ℤˣ}

variable (X s t) in
/-- The state `s` of the diagram `X` and the state `t` of the signed Gauss code of its classical
crossings smooth every crossing in the same way: `t` is `1` exactly where the smoothing of `s`
respects the directions, so that each of its arcs leads from an incoming to an outgoing end. -/
def SameSmoothings : Prop :=
  ∀ (c : X.ClassicalCrossing) (d : X.code.Dart), d.1 = c.1 →
    (t c = 1 ↔ X.orientation.out (X.smooth s d) = !X.orientation.out d)

/-- The state of the code that belongs to a state of the diagram. -/
theorem sameSmoothings_iff :
    SameSmoothings X s t ↔ t = passageState X.toLinkDiagram (diagramCode X) s := by
  have key : ∀ (c : X.ClassicalCrossing) (d : X.code.Dart), d.1 = c.1 →
      (passageState X.toLinkDiagram (diagramCode X) s c = 1 ↔
        X.orientation.out (X.smooth s d) = !X.orientation.out d) := fun c d hd => by
    have h : X.orientation.out (X.smooth s d) = _ := congrArg Prod.snd
      (smooth_eq_codeSplice X.toLinkDiagram X.orientation
        (GaussCode.classicalCode_embeds _ _) s c d hd).1
    rw [h]
    change _ ↔ (if passageState X.toLinkDiagram (diagramCode X) s c = 1 then _ else _) = _
    split_ifs with h1 <;> simp [h1]
  refine ⟨fun h => funext fun c => ?_, ?_⟩
  · have h1 := (h c (c.1, 0) rfl).trans (key c (c.1, 0) rfl).symm
    rcases Int.units_eq_one_or (t c) with h2 | h2
    · rw [h2, h1.1 h2]
    · rcases Int.units_eq_one_or (passageState X.toLinkDiagram (diagramCode X) s c) with h3 | h3
      · rw [h1.2 h3, h3]
      · rw [h2, h3]
  · rintro rfl
    exact key

/-- Each state of a diagram smooths the crossings as exactly one state of the code does. -/
theorem existsUnique_sameSmoothings (s : X.State) : ∃! t, SameSmoothings X s t := by
  simp_rw [sameSmoothings_iff, existsUnique_eq]

/-- Each state of the code smooths the crossings as exactly one state of the diagram does. -/
theorem existsUnique_state (t : X.ClassicalCrossing → ℤˣ) : ∃! s, SameSmoothings X s t := by
  simp_rw [sameSmoothings_iff, eq_comm (a := t)]
  exact (passageStateEquiv X.toLinkDiagram (diagramCode X)).bijective.existsUnique t

/-- **The exponents of a state.** If a state of a diagram and a state of its signed Gauss code
smooth every crossing in the same way, then the exponent `Virtual.LinkDiagram.stateExponent` of the
first is the exponent `Virtual.Arrow.codeExponent` of the second. -/
theorem codeExponent_eq (h : SameSmoothings X s t) :
    codeExponent (diagramCode X) t = X.stateExponent s := by
  rw [sameSmoothings_iff.1 h, codeExponent_passageState]
  rfl

/-- Every signed Gauss code `G` on finitely many crossings is the code of a diagram, and then the
exponents `Virtual.Arrow.codeExponent` of the states of `G` are the exponents
`Virtual.LinkDiagram.stateExponent` of the states of this diagram. -/
theorem exists_diagram {C : Type*} [Fintype C] (G : GaussCode C) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), diagramCode X = G.map e ∧
      ∀ (s : X.State) (t : C → ℤˣ), SameSmoothings X s (t ∘ e.symm) →
        codeExponent G t = X.stateExponent s := by
  obtain ⟨X, e, he⟩ := SharedLemmas.CodeRealisation.exists_diagramCode_eq_map G
  refine ⟨X, e, he, fun s t h => ?_⟩
  rw [← codeExponent_eq h, he]
  refine Fintype.sum_equiv e _ _ fun c => ?_
  simp [codeSign, GaussCode.map]

end Published.Links.StateExponent
