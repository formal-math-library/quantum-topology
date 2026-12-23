/-
The picture of a changed crossing in a chart of the sphere.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Canon.Lemmas.Lasagna.Twist.Winding.PlanePicture

/-!
# Crossing changes in a chart

In a chart `q` of `ℂ × ℝ` a link has the vertical line over the point `1` and, in the horizontal
plane, a graph `re w = -4 + c * heightBump (im w)` over the imaginary axis.  For `c = 0` the graph
passes the vertical line on the left, for `c = 25 / 4` on the right, so two links which are equal
outside the chart and have these two pictures in it differ by a crossing change.  The framings in
the chart are the constant horizontal one along the vertical line and the vertical one along the
graph.

## Main definitions

* `Lasagna.Winding.graphPoint`: the points of the graph.
* `Lasagna.SphereLink.HasCrossingPicture K q c`: the picture.
* `Lasagna.SphereLink.IsCrossingChange q K K'`: the crossing change.
-/

open scoped Manifold ContDiff
open Set Lasagna.LevelSheet

noncomputable section

namespace Lasagna

/-- The point of height `0` of the graph `re w = -4 + c * heightBump (im w)` over `y`. -/
def Winding.graphPoint (c y : ℝ) : Slice :=
  (((-4 + c * Winding.heightBump y : ℝ) : ℂ) + (y : ℂ) * Complex.I, 0)

/-- In the chart `q` the link is the vertical line over `1`, directed upwards and framed by the
imaginary direction, and the graph, directed along the imaginary axis and framed vertically. -/
structure SphereLink.HasCrossingPicture (K : SphereLink)
    (q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : ℝ) : Prop where
  /-- The directions of the link in the chart. -/
  mem_tangents : ∀ v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    v.proj ∈ range q → (v ∈ K.tangents ↔ ∃ l : ℝ, 0 < l ∧
      ((∃ r : ℝ, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
          (⟨((1 : ℂ), r), ((0 : ℂ), l)⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) ∨
        ∃ y : ℝ, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
          (⟨Winding.graphPoint c y, l • deriv (Winding.graphPoint c) y⟩ :
            TangentBundle 𝓘(ℝ, Slice) Slice)))
  /-- The framing of the link in the chart. -/
  mem_framing : ∀ v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    v.proj ∈ range q → (v ∈ K.framing ↔
      (∃ r : ℝ, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
          (⟨((1 : ℂ), r), (Complex.I, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) ∨
        ∃ y : ℝ, v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
          (⟨Winding.graphPoint c y, ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice))

/-- The links `K` and `K'` differ by a crossing change in the chart `q`: they have the pictures
`c = 0` and `c = 25 / 4` in it and the same tangent and framing vectors outside it. -/
structure SphereLink.IsCrossingChange
    (q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K K' : SphereLink) : Prop where
  /-- The chart is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q
  /-- The chart is injective. -/
  injective : Function.Injective q
  /-- The chart is an immersion. -/
  mfderiv_injective : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)
  /-- The picture of the first link. -/
  picture : HasCrossingPicture K q 0
  /-- The picture of the second link. -/
  picture' : HasCrossingPicture K' q (25 / 4)
  /-- Outside the chart the links agree. -/
  mem_iff : ∀ v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    v.proj ∉ range q → (v ∈ K.tangents ↔ v ∈ K'.tangents) ∧ (v ∈ K.framing ↔ v ∈ K'.framing)

theorem SphereLink.HasCrossingPicture.mem_carrier {K : SphereLink}
    {q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {c : ℝ}
    (h : SphereLink.HasCrossingPicture K q c) (hq : Function.Injective q) (p : Slice) :
    q p ∈ K.carrier ↔ p.1 = 1 ∨ ∃ y, p = Winding.graphPoint c y := by
  constructor
  · rintro ⟨v, hv, hvp⟩
    obtain ⟨l, -, ⟨r, rfl⟩ | ⟨y, rfl⟩⟩ := (h.mem_tangents v ⟨p, hvp.symm⟩).1 hv
    · exact Or.inl (congrArg Prod.fst (hq hvp)).symm
    · exact Or.inr ⟨y, (hq hvp).symm⟩
  · rintro (h1 | ⟨y, rfl⟩)
    · obtain ⟨a, r⟩ := p
      obtain rfl : a = 1 := h1
      exact ⟨_, (h.mem_tangents _ ⟨((1 : ℂ), r), rfl⟩).2
        ⟨1, one_pos, Or.inl ⟨r, rfl⟩⟩, rfl⟩
    · exact ⟨_, (h.mem_tangents _ ⟨Winding.graphPoint c y, rfl⟩).2
        ⟨1, one_pos, Or.inr ⟨y, rfl⟩⟩, rfl⟩

end Lasagna

end
