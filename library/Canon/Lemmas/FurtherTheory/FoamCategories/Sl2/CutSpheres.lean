/-
Cutting the neck of a sphere.
-/
import Canon.BarNatan.DottedCobordism

/-!
# Cutting the neck of a sphere

A sphere over the empty curve is a neck closed by two disks. With the neck cut, two spheres are
left, and the dots of the disks are found on them.

* `FurtherTheory.CutSpheres.neck_comp_disks`, `FurtherTheory.CutSpheres.neck_comp_dottedDisks`: the
  sphere, without dots and with one dot.
* `FurtherTheory.CutSpheres.caps_comp_disks`, `FurtherTheory.CutSpheres.caps_comp_dottedDisks`: the
  two spheres that are left.
-/

open BarNatan

namespace FurtherTheory.CutSpheres

/-- The empty curve. -/
abbrev curve : Smoothing 0 := ⟨![], by decide, by decide, by decide, Fin 0⟩

/-- Two disks that close the ends of a neck, the first with `d` dots. -/
def disks (d : ℕ) : DottedCobordism (curve.addLoops 2) curve where
  rel := ⊥
  decRel x y := inferInstanceAs (Decidable (x = y))
  rel_pair i := i.elim0
  rel_pair' i := i.elim0
  genus _ := 0
  genus_congr _ _ _ := rfl
  dots := Sum.elim (fun i => i.elim0) (Sum.elim (Sum.elim (fun l : Fin 0 => l.elim0) ![d, 0])
    fun l : Fin 0 => l.elim0)
  dots_congr _ _ h := congrArg _ h
  closed := 0

/-- A neck closed by two disks is a sphere. -/
theorem neck_comp_disks : (DottedCobordism.neck curve).comp (disks 0) =
    (DottedCobordism.id _).addClosed 0 0 := by
  decide

/-- With a dot on one of the disks it is a sphere with one dot. -/
theorem neck_comp_dottedDisks : (DottedCobordism.neck curve).comp (disks 1) =
    (DottedCobordism.id _).addClosed 0 1 := by
  decide

/-- With the neck cut and a dot on one side of the cut, a sphere is left beside a dotted one. -/
theorem caps_comp_disks :
    (DottedCobordism.caps curve ![1, 0]).comp (disks 0) =
        ((DottedCobordism.id _).addClosed 0 1).addClosed 0 0 ∧
      (DottedCobordism.caps curve ![0, 1]).comp (disks 0) =
        ((DottedCobordism.id _).addClosed 0 1).addClosed 0 0 := by
  decide

/-- With a dot on the first disk and one on a side of the cut, a sphere is left beside one with two
dots, or two spheres with one dot each. -/
theorem caps_comp_dottedDisks :
    (DottedCobordism.caps curve ![1, 0]).comp (disks 1) =
        ((DottedCobordism.id _).addClosed 0 2).addClosed 0 0 ∧
      (DottedCobordism.caps curve ![0, 1]).comp (disks 1) =
        ((DottedCobordism.id _).addClosed 0 1).addClosed 0 1 := by
  decide

end FurtherTheory.CutSpheres
