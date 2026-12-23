/-
The reflection group of a right-angled hexagon of the hyperbolic plane.
-/
import Canon.Lemmas.QuantumRep.RightAngledHexagon
import Canon.Published2.Hyperbolic.RightAngledAction
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The reflection group of a right-angled hexagon

The proofs on surface groups in `SU(n)` use the reflections in the sides of one right-angled hexagon
of the hyperbolic plane.  They are the right-angled Coxeter group of the cycle with six vertices and
its action by the lines of the six sides.

## Main results

* `Published2.Links.Hexagon.coxeterMatrix_cycleGraph`: the Coxeter matrices agree.
* `Published2.Links.Hexagon.exists_rightAngledAction_eq`: the actions agree.
-/

open QuantumRep.SUn Published2.Hyperbolic
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace Published2.Links.Hexagon

/-- The adjacent vertices of the cycle are the neighbours. -/
theorem adj_iff : ∀ i j : Fin 6, (SimpleGraph.cycleGraph 6).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  decide

/-- The Coxeter matrix of the hexagon is that of the cycle with six vertices. -/
theorem coxeterMatrix_cycleGraph :
    RightAngledCoxeter.coxeterMatrix (SimpleGraph.cycleGraph 6) = Hexagon.matrix := by
  ext i j
  simp only [RightAngledCoxeter.coxeterMatrix, Hexagon.matrix, Matrix.of_apply]
  congr 1
  simp only [adj_iff]

/-- The line of the side `i` of the hexagon. -/
def line (i : Fin 6) : OrientedLine where
  a := (Hexagon.coeff i).2.2
  b := (Hexagon.coeff i).1
  c := -(Hexagon.coeff i).2.1
  eq_one := by linarith [Hexagon.coeff_normalized i]

/-- Neighbouring sides of the hexagon are perpendicular. -/
theorem isPerpendicular_line {i j : Fin 6} (h : (SimpleGraph.cycleGraph 6).Adj i j) :
    (line i).IsPerpendicular (line j) := by
  have h := Hexagon.kappa_adjacent ((adj_iff i j).1 h)
  simp only [Hexagon.kappa] at h
  simp only [OrientedLine.IsPerpendicular, line]
  linarith

/-- The reflections in the lines are those of the hexagon. -/
theorem reflection_line (i : Fin 6) (z : ℍ) : (line i).reflection z = Hexagon.refl i • z := by
  refine congrArg (fun g : GL (Fin 2) ℝ => g • z) (Units.ext ?_)
  change !![_, -(line i).c; _, _] = !![_, _; _, _]
  simp [line]

/-- **The actions agree.**  The Coxeter group of the hexagon acts on the hyperbolic plane as the
right-angled reflection group of the six lines. -/
theorem exists_rightAngledAction_eq :
    ∃ cs : CoxeterSystem (RightAngledCoxeter.coxeterMatrix (SimpleGraph.cycleGraph 6))
        Hexagon.matrix.Group,
      (∀ i, cs.simple i = Hexagon.system.simple i) ∧
        ∀ w z, rightAngledAction cs line (fun _ _ => isPerpendicular_line) w z =
          Hexagon.action w z := by
  have key : ∀ {M : CoxeterMatrix (Fin 6)}, M = Hexagon.matrix →
      ∃ cs : CoxeterSystem M Hexagon.matrix.Group, ∀ i, cs.simple i = Hexagon.system.simple i := by
    rintro _ rfl
    exact ⟨_, fun _ => rfl⟩
  obtain ⟨cs, hcs⟩ := key coxeterMatrix_cycleGraph
  let f := rightAngledAction cs line fun _ _ => isPerpendicular_line
  let p : (ℍ ≃ᵢ ℍ) →* Equiv.Perm ℍ :=
    { toFun := IsometryEquiv.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h : p.comp f = Hexagon.action := cs.ext_simple fun i => by
    ext1 z
    have h1 : f (cs.simple i) = (line i).reflection := cs.lift_apply_simple _ i
    have h2 : Hexagon.action (Hexagon.system.simple i) = Hexagon.reflPerm i :=
      Hexagon.system.lift_apply_simple _ i
    rw [hcs, h2, ← hcs, MonoidHom.comp_apply, h1]
    exact reflection_line i z
  exact ⟨cs, hcs, fun w z => DFunLike.congr_fun (DFunLike.congr_fun h w) z⟩

end Published2.Links.Hexagon
