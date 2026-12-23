/-
The directions at the eight points of the doubled codes of a mutation.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubleTurn

/-!
# Directions at the points of doubled codes

The doubled codes of a knot code and of the code with its disc turned over have the same
directions at the eight points, and the turn, followed by the reversal where the mutation
reverses the strands inside, keeps them.

## Main statements

* `Diagram.PD.DiscMutation.dir_doubled_symm`: the same directions.
* `Diagram.PD.DiscMutation.dir_turnPoint_doubled`: the turn keeps them.
-/

namespace Diagram

namespace PD

namespace DiscMutation

open LinkPoly LinkPoly.Mutation

variable {D D' : PD} (M : DiscMutation D D') (h1 : D.numComponentsB = 1)
  (h1' : D'.numComponentsB = 1) (o : D.Orientation) (o' : D'.Orientation) {flip : Bool}
  (hflip : ∀ d, o'.out (M.dart d) = (o.out d != (M.inside d.1 && flip)))

include hflip in
/-- The code with the turned disc has the directions of the code at the marks. -/
theorem dir_circled_symm (k : ZMod 4) :
    (M.symm.circled h1' o').dir k = (M.circled h1 o).dir k := by
  have e := M.circleOut_circleTurn_outside hflip (x := (.inr k, 2)) rfl
  have e1 := M.symm.out_circled h1' o' (.inr k, 2)
  have e2 := M.out_circled h1 o (.inr k, 2)
  change M.symm.circleOut o' (.inr k, 2) = M.circleOut o (.inr k, 2) at e
  have f1 : (M.symm.circled h1' o').ori.out ((M.symm.circled h1' o').mark k, 2) =
      !(M.symm.circled h1' o').dir k := (M.symm.circled h1' o').ori.out_opp (_, 0)
  have f2 : (M.circled h1 o).ori.out ((M.circled h1 o).mark k, 2) = !(M.circled h1 o).dir k :=
    (M.circled h1 o).ori.out_opp (_, 0)
  exact Bool.not_inj (f1.symm.trans (e1.trans (e.trans (e2.symm.trans f2))))

include hflip in
/-- The doubled code of the turned code has the directions of that of the code. -/
theorem dir_doubled_symm :
    (M.symm.circled h1' o').doubled.dir = (M.circled h1 o).doubled.dir := funext fun q => by
  rw [MarkedCode.dir_doubled, MarkedCode.dir_doubled, M.dir_circled_symm h1 h1' o o' hflip]

include h1' o' hflip in
/-- The turn keeps the directions at the eight points. -/
theorem dir_turnPoint_doubled (t : Fin 3) (hperm : ∀ k, M.perm k = CutDisc.pairing t k)
    (p : ZMod 8) :
    ((M.circled h1 o).doubled.dir (turnPoint t p) != flip) = (M.circled h1 o).doubled.dir p := by
  rw [MarkedCode.dir_doubled, MarkedCode.dir_doubled, (double_turnPoint t p).1, ← hperm]
  generalize doubleGroup p = g
  have hx : M.circleRegion (.inr (M.perm g), 0) ≠ some false := by simp [circleRegion]
  have e := M.circleOut_circleTurn_inside hflip hx
  rw [show M.circleRegion (.inr (M.perm g), 0) = some true from rfl, if_neg (by simp)] at e
  have e1 := M.out_circled h1 o (.inr (M.perm g), 0)
  have e2 := M.symm.out_circled h1' o' (.inr g, 0)
  have e3 : M.circleTurn M.permEquiv M.reverses (.inr (M.perm g), 0) =
      ((.inr g, 0) : CircleCrossing D' × ZMod 4) := by
    show (Sum.inr (M.perm (M.perm g)), if M.reverses then -(0 : ZMod 4) else 0) = _
    rw [M.perm_perm, neg_zero, ite_self]
  rw [e3] at e
  rw [← M.dir_circled_symm h1 h1' o o' hflip g]
  exact ((congrArg (· != flip) e1).trans e.symm).trans e2.symm

end DiscMutation

end PD

end Diagram
