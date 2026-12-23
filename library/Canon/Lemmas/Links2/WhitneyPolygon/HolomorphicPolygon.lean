/-
Holomorphic polygons in terms of the extension of the map of the disk to the plane.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Published2.WhitneyPolygon.Holomorphic

/-!
# Holomorphic polygons and extensions

A map of the closed disk has several extensions to the plane.  Whether it is a holomorphic polygon
may be read in any of them.

## Main result

* `Published2.isHolomorphicPolygon_iff_extension`: the condition for one given extension.
-/

open Metric HeegaardFloer

open scoped Manifold ContDiff Topology

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {m : ℕ}
  {J : ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} {P : PolygonVertices m}
  {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- Whether the map `u` is a holomorphic polygon may be read in any extension `f` of `u` to the
plane. -/
theorem isHolomorphicPolygon_iff_extension {f : ℂ → X} (hf : ∀ z : closedBall (0 : ℂ) 1, f z =
    u z) :
    IsHolomorphicPolygon I J P T x y u ↔ IsWhitneyPolygon P T x y u ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (v : TangentSpace I p), J z p (J z p v) = -v) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f
        (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I f z Complex.I = J z (f z) (mfderiv 𝓘(ℝ, ℂ) I f z (1 : ℂ)) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨f, hf, h⟩⟩
  rintro ⟨g, hg, hs, h⟩
  have hfg : ∀ z ∈ closedBall (0 : ℂ) 1, f z = g z := fun z hz =>
    (hf ⟨z, hz⟩).trans (hg ⟨z, hz⟩).symm
  refine ⟨hs.congr fun z hz => hfg z hz.1, fun z hz => ?_⟩
  have hloc : f =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hfg w (ball_subset_closedBall hw)
  have := h z hz
  rw [← hfg z (ball_subset_closedBall hz)] at this
  rw [hloc.mfderiv_eq]
  exact this

/-- The condition for the extension by the value at the centre. -/
theorem isHolomorphicPolygon_iff_diskExtension :
    IsHolomorphicPolygon I J P T x y u ↔ IsWhitneyPolygon P T x y u ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (v : TangentSpace I p), J z p (J z p v) = -v) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u)
        (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z (1 : ℂ)) :=
  isHolomorphicPolygon_iff_extension fun z => dif_pos z.2

end Published2
