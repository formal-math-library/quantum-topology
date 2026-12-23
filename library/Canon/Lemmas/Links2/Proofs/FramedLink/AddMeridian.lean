import Canon.Lemmas.GukovManolescu.TorusPlumbing.MeridianSplit
import Canon.Published2.FramedLink.AddMeridian

/-!
# A link with a meridian added

## Main results

* `Published2.Links.FramedLink.withMeridianLink_eq`: `Knot.Tube.withMeridianLink` is the official
  link with a meridian added.
-/

open scoped Manifold

namespace Published2.Links.FramedLink

/-- The link followed by the meridian of a component is the official link with a meridian added. -/
theorem withMeridianLink_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {n : ℕ} {L : Knot.Link (𝓡 3) Y n}
    (T : Knot.Tube L) (j : Fin n) :
    T.withMeridianLink j = Published2.FramedLink.addMeridian T j :=
  Knot.Link.ext fun i t => by
    induction i using Fin.lastCases with
    | last =>
      exact (T.withMeridianLink_last j t).trans
        (congrFun (Fin.snoc_last (α := fun _ => ℝ → Y) (T.meridian j 0) fun i => L i).symm t)
    | cast i =>
      exact (T.withMeridianLink_castSucc j i t).trans
        (congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → Y) _ (fun i => L i) i).symm t)

end Published2.Links.FramedLink
