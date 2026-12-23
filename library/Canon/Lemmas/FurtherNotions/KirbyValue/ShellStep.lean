/-
Pictures at two cuts that differ at one foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.RadialZone
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellFrames

/-!
# Two spheres round one foot

The front boundary of a relative handlebody is cut along two systems of spheres that differ at one
foot of a 1-handle.  Near both spheres round this foot the framed link is radial, and between them
it lies in a cone.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsRadialLeg`: the frames of radial legs.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsRadialZone`: between two spheres the cores are
  radial segments.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep`: the two cuts.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.legPlaces`: the places of the cores on a sphere.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_isRadialZone`: a straight family of
  bands is radial near the spheres of the cut.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The frames of radial legs round the foot `φ e` at the places `B`, with radii in `J`. -/
def IsRadialLeg (φ : AttachingMap) (e top : Bool) (B : Set (ℝ × Bool)) (J : Set ℝ)
    (p τ ν : Space) : Prop :=
  ∃ x ∈ B, ∃ r ∈ J, p = φ e (mirror e (r • boxDirection top (1 / 2, x.1))) ∧
    τ = (outward x.2 * outward top) • boxDirection top (1 / 2, x.1) ∧
    ν = EuclideanSpace.single 1 (-1)

namespace OneHandlebody

variable {s t : ℕ} (V : OneHandlebody s t) {n : ℕ} (g : Fin n → ℝ × ℝ → V.region.Front)

/-- On the spheres with radii in `J` round the foot `φ e` the cores have the position of legs, and
they contain with a point the radial segment through it. -/
def IsRadialZone (φ : AttachingMap) (e : Bool) (J : Set ℝ) : Prop :=
  ∀ v τ ν, ‖v‖ ∈ J → V.region.IsFrame (φ e) g v τ ν →
    (v 1 = 0 ∧ |v 0| < |v 2| ∧ (∃ a : ℝ, a ≠ 0 ∧ τ = a • v) ∧
      ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - EuclideanSpace.single 1 b) ∧
    ∀ r > (0 : ℝ), ‖r • v‖ ∈ J → ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      V.region.IsFrame (φ e) g (r • v) (x • τ) (y • ν + k • τ)

/-- The cuts `ρ` and `ρ'` differ only at the foot `φ e`, where the second sphere is larger.  Between
the two spheres the bands `g` lie in a cone, upwards for `top = true` and downwards for
`top = false`, and they are radial up to the radius `a` and from the radius `b` on. -/
structure IsShellStep (ρ ρ' : AttachingMap → Bool → ℝ) (φ : AttachingMap) (e top : Bool)
    (a b : ℝ) : Prop where
  mem : φ ∈ V.region.feet
  pos : 0 < ρ φ e
  lt_fst : ρ φ e < a
  lt : a < b
  snd_lt : b < ρ' φ e
  lt_two : ρ' φ e < 2
  eq : ∀ ψ ∈ V.region.feet, ∀ d, (ψ, d) ≠ (φ, e) → ρ' ψ d = ρ ψ d
  isRadialZone_fst : V.IsRadialZone g φ e (Icc (ρ φ e) a)
  isRadialZone_snd : V.IsRadialZone g φ e (Icc b (ρ' φ e))
  lt_cone : ∀ v τ ν, ‖v‖ ∈ Icc (ρ φ e) (ρ' φ e) → V.region.IsFrame (φ e) g v τ ν →
    ‖v‖ < 2 * (outward top * v 2)

/-- The places `y` at which the cores cross the sphere of radius `r` round the foot `φ e` in the
plane of the picture, with the directions: upwards for `(y, true)` and downwards for
`(y, false)`. -/
def legPlaces (φ : AttachingMap) (e top : Bool) (r : ℝ) : Set (ℝ × Bool) :=
  {x | ∃ k > (0 : ℝ), ∃ ν, V.region.IsFrame (φ e) g (mirror e (r • boxDirection top (1 / 2, x.1)))
    (mirror e ((k * (outward x.2 * outward top)) • boxDirection top (1 / 2, x.1))) ν}

variable {V g} {ρ ρ' : AttachingMap → Bool → ℝ} {φ : AttachingMap} {e top : Bool} {a b r₀ : ℝ}

/-- Cores that are radial for a set of radii are radial for every smaller set of radii. -/
theorem IsRadialZone.mono {J J' : Set ℝ} (h : V.IsRadialZone g φ e J) (hJ : J' ⊆ J) :
    V.IsRadialZone g φ e J' := fun v τ ν hv hf =>
  ⟨(h v τ ν (hJ hv) hf).1, fun r hr hrv => (h v τ ν (hJ hv) hf).2 r hr (hJ hrv)⟩

/-- A straight family of bands is radial near the spheres of the cut. -/
theorem IsStraight.exists_isRadialZone (hg : V.IsStraight ρ g) : ∃ δ > 0, ∀ φ ∈ V.region.feet,
    ∀ e, V.IsRadialZone g φ e (Ioo (ρ φ e - δ) (ρ φ e + δ)) := by
  obtain ⟨δ, hδ, h⟩ := hg.exists_zone
  have key : ∀ {x y : ℝ}, x ∈ Ioo (y - δ) (y + δ) ↔ |x - y| < δ := fun {x y} => by
    rw [abs_lt, mem_Ioo]
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  exact ⟨δ, hδ, fun φ hφ e v τ ν hv hf => ⟨((h φ hφ e).2 v τ ν (key.1 hv) hf).1,
    fun r hr hrv => ((h φ hφ e).2 v τ ν (key.1 hv) hf).2 r hr (key.1 hrv)⟩⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
