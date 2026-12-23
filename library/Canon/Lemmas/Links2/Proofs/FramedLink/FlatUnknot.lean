/-
The band of the flat unknot.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.RoundCircles
import Canon.Lemmas.Skein.FlatUnknot
import Canon.Lemmas.Skein.FramedCurve

/-!
# The band of the flat unknot

The flat unknot `Skein.flatUnknotBand` is a vertical annulus over a round circle in space.  It is
the band of an official zero-framed unknot.

## Main result

* `Published2.Links.FramedUnlink.exists_bandOfWidth_eq_flatUnknotBand`.
-/

open Published2.FramedUnlink
open scoped Manifold

namespace Published2.Links.FramedUnlink

/-- **The flat unknot** is the band of half-width `1` of a zero-framed unknot: of the circle of
radius `3 / 2` in the plane of the first two coordinates, with the vertical framing. -/
theorem exists_bandOfWidth_eq_flatUnknotBand :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, IsZeroFramedUnlink K ∧
      K.bandOfWidth 1 = Skein.flatUnknotBand := by
  have hR : ∀ i : Fin 1, (0 : ℝ) < (fun _ => 3 / 2) i := fun _ => by norm_num
  have h : ∀ (i j : Fin 1) (x y : ℝ), (x - (fun _ => 0 : Fin 1 → ℝ) i) ^ 2 + y ^ 2 =
      (fun _ => 3 / 2 : Fin 1 → ℝ) i ^ 2 → (x - (fun _ => 0 : Fin 1 → ℝ) j) ^ 2 + y ^ 2 =
      (fun _ => 3 / 2 : Fin 1 → ℝ) j ^ 2 → i = j := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  let K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
    (Skein.spaceLinkEquiv (Canon.Skein.Closure.roundCircles 0 _ _ hR h)).2
  refine ⟨K, isZeroFramedUnlink_roundCircles, funext fun i => funext fun p => ?_⟩
  have hK : K.toFun i (2 * Real.pi * p.1) = _ := toFun_roundCircles i _
  have hv : K.framing i (2 * Real.pi * p.1) = EuclideanSpace.single 2 1 :=
    (Skein.isVertical_iff_isBlackboard _).1 Canon.Skein.Closure.isVertical_roundCircles i _
  rw [Knot.FramedLink.bandOfWidth, hK, hv]
  ext j
  fin_cases j <;> simp [Skein.flatUnknotBand]

end Published2.Links.FramedUnlink
