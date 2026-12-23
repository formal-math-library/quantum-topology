import Canon.Lemmas.SharedLemmas.Bridges.CodeRealisation
import Canon.Other.Proofs.Lemmas.Knot.GaussCodeIso
import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift

/-!
# Oriented codes as virtual link diagrams

A code `Canon.LinkDiagram` that is not planar is a diagram of a virtual link: its edges say in which
order the classical crossings are met along the components, and the virtual crossings, which the
plane forces, are not recorded. Officially a virtual link diagram `Virtual.OrientedDiagram` is a
plane picture with both kinds of crossings. Every code is that of the classical crossings of a
virtual link diagram, and the signs and the writhe are those of the diagram.

## Main results

* `exists_virtualDiagram`, `exists_virtualCode`, `IsVirtualCodeOf.isIso_iff`: up to renumbering, the
  codes are those of the virtual link diagrams.
* `sign_eq_sign`, `IsVirtualCodeOf.writhe_eq`: the signs of the crossings and the writhes agree.
-/

namespace Published2.Links.Diagram

open Reidemeister Virtual

/-- A signed Gauss code is another one with its crossings renamed by `e` when `e` keeps the signs
and the order of the passages, and there are as many components without crossings. -/
theorem eq_map_iff {C C' : Type*} {G : GaussCode C} {G' : GaussCode C'} {e : C ≃ C'} :
    G' = G.map e ↔ G.loops = G'.loops ∧ (∀ c, G'.sgn (e c) = G.sgn c) ∧
      ∀ p, G'.nxt (Prod.map e id p) = Prod.map e id (G.nxt p) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun c => by simp, fun p => by simp [Prod.map]⟩
  · rintro ⟨hl, hs, hn⟩
    refine GaussCode.ext (Equiv.ext fun p => ?_) (funext fun c => ?_) hl.symm
    · have h := hn (e.symm p.1, p.2)
      rw [Prod.map_apply, Equiv.apply_symm_apply] at h
      exact h
    · rw [GaussCode.map_sgn, ← hs, Equiv.apply_symm_apply]

/-- Renaming the crossings back. -/
theorem eq_map_symm {C C' : Type*} {G : GaussCode C} {G' : GaussCode C'} {e : C ≃ C'}
    (h : G' = G.map e) : G = G'.map e.symm := by
  have h' : (G.map e).map e.symm = G.map (e.trans e.symm) := rfl
  rw [h, h', Equiv.self_trans_symm]
  rfl

variable {D D' : Canon.LinkDiagram} {X : OrientedDiagram}

/-- The signed Gauss code of an oriented code: the order in which the crossings are passed along
the components, above (`true`) or below (`false`), the signs, and the number of components without
crossings. -/
def signedCode (D : Canon.LinkDiagram) : GaussCode (Fin D.numCrossings) where
  nxt := D.gaussDiagram.next
  sgn := D.isPositive
  loops := D.numFreeCircles

/-- Oriented codes are isomorphic exactly when their signed Gauss codes differ by a renaming of the
crossings. -/
theorem isIso_iff_exists_map : D.IsIso D' ↔ ∃ e, signedCode D' = (signedCode D).map e :=
  Canon.LinkDiagram.isIso_iff_gaussDiagram.trans
    ⟨fun ⟨hl, e, h⟩ => ⟨e, eq_map_iff.2 ⟨hl, h⟩⟩, fun ⟨e, h⟩ => ⟨(eq_map_iff.1 h).1, e,
      (eq_map_iff.1 h).2⟩⟩

/-- The oriented code `D` is that of the virtual link diagram `X`: walking along the components of
`X` and disregarding its virtual crossings one meets the crossings of `D` in the order of `D`, with
the same strands above and the same signs. -/
def IsVirtualCodeOf (D : Canon.LinkDiagram) (X : OrientedDiagram) : Prop :=
  ∃ e : Fin D.numCrossings ≃ X.ClassicalCrossing, Arrow.diagramCode X = (signedCode D).map e

/-- Every oriented code, planar or not, is that of a virtual link diagram. -/
theorem exists_virtualDiagram (D : Canon.LinkDiagram) : ∃ X, IsVirtualCodeOf D X :=
  SharedLemmas.CodeRealisation.exists_diagramCode_eq_map (signedCode D)

/-- Every virtual link diagram has an oriented code. -/
theorem exists_virtualCode (X : OrientedDiagram) : ∃ D, IsVirtualCodeOf D X := by
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin X.ClassicalCrossing
  let G := (Arrow.diagramCode X).map f
  let H : Canon.GaussDiagram := ⟨m, G.loops, G.nxt, G.sgn⟩
  have h : signedCode H.toLinkDiagram = G :=
    GaussCode.ext (Equiv.ext H.gaussDiagram_toLinkDiagram_next) rfl rfl
  refine ⟨H.toLinkDiagram, f.symm, Eq.trans ?_ (congrArg (GaussCode.map · f.symm) h.symm)⟩
  exact eq_map_symm rfl

/-- The codes of a virtual link diagram are isomorphic, and every code isomorphic to one of them is
one. -/
theorem IsVirtualCodeOf.isIso_iff (h : IsVirtualCodeOf D X) :
    D.IsIso D' ↔ IsVirtualCodeOf D' X := by
  obtain ⟨e, he⟩ := h
  rw [isIso_iff_exists_map]
  refine ⟨fun ⟨f, hf⟩ => ⟨f.symm.trans e, ?_⟩, fun ⟨f, hf⟩ => ⟨e.trans f.symm, ?_⟩⟩
  · rw [he, eq_map_symm hf]
    rfl
  · rw [eq_map_symm hf, he]
    rfl

/-- **Signs agree**: the sign of a crossing of a code is the local writhe of the classical crossing
of the virtual link diagram that corresponds to it. -/
theorem sign_eq_sign {e : Fin D.numCrossings ≃ X.ClassicalCrossing}
    (he : Arrow.diagramCode X = (signedCode D).map e) (c : Fin D.numCrossings) :
    X.code.sign X.orientation (e c) = D.sign c := by
  show (if (Arrow.diagramCode X).sgn (e c) = true then (1 : ℤ) else -1) = _
  rw [(eq_map_iff.1 he).2.1]
  rfl

/-- **Writhes agree**: the writhe of an oriented code is that of its virtual link diagram. -/
theorem IsVirtualCodeOf.writhe_eq (h : IsVirtualCodeOf D X) : D.writhe = X.writhe := by
  obtain ⟨e, he⟩ := h
  exact Fintype.sum_equiv e _ _ fun c => (sign_eq_sign he c).symm

end Published2.Links.Diagram
