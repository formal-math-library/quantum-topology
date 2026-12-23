/-
Two twisted classes on each torsion part of all windings.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.BaseLines
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ClassBounds
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.HatTips
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RiseFace
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Step

/-!
# The induction over the wound circles

With no circle wound the windings present a rational homology sphere, so each part has two
classes.  Each further wound circle keeps them: the levels and degrees of torsion parts are
bounded, the hat complexes at the high tips are exact and the risen face is the complex with one
circle less.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.hasTwistedLines`: two classes for every number of
  wound circles.
-/

open scoped Manifold
open HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ}

/-- **Two twisted classes on each torsion part** of the windings of any first circles. -/
theorem hasTwistedLines (F : WindFrame X d k) (hd : 0 < d) :
    ∀ {s : ℕ} (hs : s ≤ k), F.HasTwistedLines hd hs
  | 0, _ => F.hasTwistedLines_zero hd
  | _ + 1, hs => F.hasTwistedLines_succ_of_faces hd hs (F.exists_class_bounds hd hs)
      (F.exists_hatTips hd hs) (F.exists_riseFace hd hs
        (F.hasTwistedLines hd (Nat.le_of_succ_le hs)))

end FloerTheory.TorsionNonvanishing.WindFrame

end
