import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Other.Proofs.Knot.Diagram.Orient

/-!
# Orientations of codes by incoming slots

An orientation of a code `Canon.UnorientedDiagram` is a choice of the slots at which the strands
come in, and `Canon.UnorientedDiagram.orient` is the oriented code that belongs to it. For a planar
code these choices are the orientations of the official code `Diagram.PD.ofUnoriented`, apart from
the directions of the components without crossings, which `Canon.LinkDiagram` does not record. The
oriented code is the official oriented code, written with the slot `0` at the incoming end of the
lower strand.

## Main results

* `Published3.Links.OrientedSlots.orientationEquiv`: the official orientations are the choices of
  incoming slots together with the directions of the free circles.
* `Published3.Links.OrientedSlots.orient_eq_toLinkDiagram`: the oriented codes agree.
-/

namespace Published3.Links.OrientedSlots

open Diagram.PD

variable {D : Canon.UnorientedDiagram}

/-- The official orientations of a planar code are the choices of incoming slots, one of any two
opposite slots and one of the two ends of every edge, together with a direction for every component
without crossings. -/
def orientationEquiv (h : D.IsPlanar) : (ofUnoriented D h).Orientation ≃
    {incoming : Fin D.numCrossings × Fin 4 → Bool // (∀ x, incoming (D.opposite x) = !incoming x) ∧
      ∀ x, incoming (D.edge x) = !incoming x} × (Fin D.numFreeCircles → Bool) where
  toFun o := (⟨fun x => !o.out x, fun x => congrArg (!·) (o.out_opp x),
    fun x => congrArg (!·) (o.out_edge x)⟩, o.loopDir)
  invFun i := ⟨fun x => !i.1.1 x, fun x => congrArg (!·) (i.1.2.2 x),
    fun x => congrArg (!·) (i.1.2.1 x), i.2⟩
  left_inv o := by
    cases o
    simp
  right_inv i := by
    obtain ⟨⟨s, _⟩, l⟩ := i
    simp

/-- The strands come in where they do not leave. -/
theorem orientationEquiv_apply (h : D.IsPlanar) (o : (ofUnoriented D h).Orientation)
    (x : Fin D.numCrossings × Fin 4) : (orientationEquiv h o).1.1 x = !o.out x := rfl

/-- Oriented codes on the same crossings with the same edges and signs are equal. -/
theorem linkDiagram_eq {n k : ℕ} {e e' : Equiv.Perm (Fin n × Fin 4)} {h₁ h₁' h₂ h₂'}
    {p p' : Fin n → Bool} {h₃ h₃'} (he : e = e') (hp : p = p') :
    Canon.LinkDiagram.mk ⟨n, k, e, h₁, h₂⟩ p h₃ = ⟨⟨n, k, e', h₁', h₂'⟩, p', h₃'⟩ := by
  subst he hp
  rfl

/-- **The oriented codes agree**: the code oriented by the incoming slots of an official orientation
is the official oriented code, with the slot `0` of every crossing at the incoming end of the lower
strand. -/
theorem orient_eq_toLinkDiagram (h : D.IsPlanar) (o : (ofUnoriented D h).Orientation) :
    D.orient (orientationEquiv h o).1.1 (orientationEquiv h o).1.2.1 (orientationEquiv h o).1.2.2 =
      (ofUnoriented D h).toLinkDiagram o := by
  have hslot : D.rotateSlots (D.orientTurn (orientationEquiv h o).1.1) =
      (ofUnoriented D h).slotDart o := by
    refine Equiv.ext fun x => Prod.ext rfl ?_
    have key : ∀ (a : Bool) (s : Fin 4), s + (if (!a) = true then 0 else 2) =
        (bif a then (2 : ZMod 4) else 0) + ZMod.finEquiv 4 s := by decide
    exact key (o.out (x.1, 0)) x.2
  refine linkDiagram_eq ?_ (funext fun c => ?_)
  · rw [hslot]
    exact Equiv.ext fun _ => rfl
  · have h₃ : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have key : ∀ (a b b' : Bool), b' = (!b) →
        (!bif a then b else b') = ((a == b) != true) := by decide
    refine Eq.trans ?_ (key (o.out (c, 0)) (o.out (c, 1)) (o.out (c, 3)) h₃)
    show (!o.out (c, 3 + if (!o.out (c, 0)) = true then 0 else 2)) = _
    cases o.out (c, 0) <;> rfl

end Published3.Links.OrientedSlots
