/-
The product of two closed curves at a common point is their product in the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Goldman.Loops.FreeClass

/-!
# Products of closed curves in the fundamental group

Goldman's bracket is a sum of the free homotopy classes of the products `α_p β_p` of the curves `α`
and `β` at their common points `p`, which are products in the fundamental group at `p`.

## Main results

* `Goldman.representsLoop_productLoop_iff`
-/

open FundamentalGroup
open scoped Manifold ContDiff Real unitInterval

namespace Goldman

/-- The class of a loop represents the map of the circle that runs through the loop. -/
theorem representsLoop_circleMapOfLoop {S : Type*} [TopologicalSpace S] {p : S} (L : Path p p) :
    RepresentsLoop (fromPath (.mk L)) (circleMapOfLoop L) := by
  have h : circleMapOfLoop L 1 = p := by simpa using circleMapOfLoop_exp L 0
  have e : L = (circleLoop (circleMapOfLoop L)).cast h.symm h.symm :=
    Path.ext (funext fun t => (circleMapOfLoop_exp L t).symm)
  generalize circleMapOfLoop L = γ at h e
  subst h e
  exact ⟨Path.refl _, fundamentalGroupMulEquivOfPath_refl _⟩

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **The product of two curves at a common point is their product in the fundamental group** of
the surface at this point: the free homotopy class of the product loop is the conjugacy class of
the product of the two loops. -/
theorem representsLoop_productLoop_iff (α β : C^∞⟮𝓡 1, Circle; J, S⟯) {s t : Circle}
    (h : α s = β t) (g : FundamentalGroup S (α s)) :
    RepresentsLoop g (productLoop α β s t h) ↔
      IsConj (fromPath (.mk (loopFrom α s)) * fromPath (.mk ((loopFrom β t).cast h h))) g := by
  set a := fromPath (.mk (loopFrom α s))
  set b := fromPath (.mk ((loopFrom β t).cast h h))
  have e : IsConj (a * b) (b * a) := isConj_iff.2 ⟨b, by group⟩
  have hab : RepresentsLoop (b * a) (productLoop α β s t h) := representsLoop_circleMapOfLoop _
  exact hab.iff_isConj.trans ⟨e.trans, e.symm.trans⟩

end Goldman
