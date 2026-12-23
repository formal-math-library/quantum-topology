import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.HatTips
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RiseFace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Step

/-!
# The induction over the wound circles

With no circle wound the windings present a rational homology sphere, so each part has two
classes.  Each further wound circle keeps them: the levels and degrees of torsion parts are
bounded, the hat complexes at the high tips are exact and the risen face is the complex with one
circle less.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.hasTwistedLines`: two classes
  for every number of wound circles. -/

open scoped Manifold

open HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ}

/-- **Two twisted classes on each torsion part** of the windings of any first circles. -/
theorem hasTwistedLines (F : WindFrame X d k) (hd : 0 < d) :
    ∀ {s : ℕ} (hs : s ≤ k), F.HasTwistedLines hd hs
  | 0, _ => F.hasTwistedLines_zero hd
  | _ + 1, hs => F.hasTwistedLines_succ_of_faces hd hs (F.exists_class_bounds hd hs)
      (F.exists_hatTips hd hs) (F.exists_riseFace hd hs
        (hasTwistedLines F hd (Nat.le_of_succ_le hs)))

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
