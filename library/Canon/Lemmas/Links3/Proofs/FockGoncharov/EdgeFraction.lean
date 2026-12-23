import Canon.Lemmas.FockGoncharov.Transition.TriangleTree

/-!
# The edge function of four flags

`FockGoncharov.frameEdgeFraction` computes the edge ratio of two triangles from frames of their
corners.  It is the official edge function of the flags, whatever frames are taken.

## Main results

* `Published3.Links.EdgeFraction.frameEdgeFraction_eq`: the agreement.
-/

open Matrix

namespace Published3.Links.EdgeFraction

variable {K : Type*} [Field K] {m : ℕ}

/-- **Edge function**: for frames of four flags and `a + b = m` with `a` and `b` positive, the edge
fraction of the frames is the edge function of the flags. -/
theorem frameEdgeFraction_eq {F : Fin 4 → FockGoncharov.Flag K m} {g : Fin 4 → GL (Fin m) K}
    (hg : ∀ i, (g i : FockGoncharov.Flag K m) = F i) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = m) :
    FockGoncharov.frameEdgeFraction (g 0 : Matrix (Fin m) (Fin m) K) (g 1) (g 2) (g 3) a b =
      FockGoncharov.edgeCoordinate F a :=
  (FockGoncharov.frameEdgeFraction_eq_edgeCoordinate g ha hb h).trans
    (congrArg (FockGoncharov.edgeCoordinate · a) (funext hg))

end Published3.Links.EdgeFraction
