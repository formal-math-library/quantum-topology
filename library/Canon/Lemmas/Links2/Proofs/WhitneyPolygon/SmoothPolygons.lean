/-
Holomorphic rectangles of families, as official holomorphic polygons.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSetting
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.HolomorphicRectangle
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons

/-!
# Holomorphic rectangles

The proofs of transversality speak of the rectangles (`FloerAnalysis.IsSmoothRectangle`) of a
family of almost complex structures, and of the space of the families over the triangle
(`FloerAnalysis.TriangleFamilySpace`). These are the official holomorphic polygons with four sides,
and the official families.

## Main results

* `Published2.Links.WhitneyPolygon.isSmoothRectangle_iff`: rectangles.
* `Published2.Links.WhitneyPolygon.triangleFamilySpace_eq`: the families over the triangle.
-/

open FloerAnalysis HeegaardFloer Metric Published2 Published2.WhitneyPolygon Set
open scoped ContDiff Manifold

namespace Published2.Links.WhitneyPolygon

/-- **Rectangles.** A map is a holomorphic rectangle of height `h` in the proofs exactly when `h >
0`, the members of the family for this height are almost complex structures over the open disk, and
the map is an official holomorphic polygon for them, in the polygon of this height. -/
theorem isSmoothRectangle_iff {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (Ta Tb Tc Td : Set X)
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (x y z v : X) (h : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    IsSmoothRectangle Ta Tb Tc Td J x y z v h u ↔ ∃ hh : 0 < h,
      (∀ ζ ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) p),
        J (h, ζ) p (J (h, ζ) p w) = -w) ∧
      IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) (fun ζ => J (h, ζ)) (heightPolygon hh)
        ![Ta, Tb, Tc, Td] ![x, y, z] v u := by
  have hu (z : closedBall (0 : ℂ) 1) : diskExtension u z = u z := dif_pos z.2
  constructor
  · rintro ⟨hh, hb, hR⟩
    exact ⟨hh, hR.sq, (isHolomorphicPolygon_iff hh hR.sq hu).2
      ⟨(boundaryIn_rectangleBoundary_iff _ _ _ u).1 hb, hR⟩⟩
  · rintro ⟨hh, hJ, hP⟩
    obtain ⟨hw, hR⟩ := (isHolomorphicPolygon_iff hh hJ hu).1 hP
    exact ⟨hh, (boundaryIn_rectangleBoundary_iff _ _ _ u).2 hw, hR⟩

/-- **Families over the triangle.** The space of families in the proofs consists of the official
families over the triangle with the same paths at the vertices and the same size of the corners. -/
theorem triangleFamilySpace_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b c : Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (T : ℝ) :
    TriangleFamilySpace a b c B V g Jab Jbc Jac T =
      {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsTriangleFamily a b c B V g Jab Jbc Jac T J} :=
  rfl

end Published2.Links.WhitneyPolygon
