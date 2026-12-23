import Canon.Lemmas.FloerAnalysis.TRI.RectangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Rectangle
import Canon.Published2.WhitneyPolygon.Holomorphic

/-!
# Holomorphic rectangles are holomorphic polygons with four sides

The proofs about holomorphic rectangles take the closed unit disc with the vertices `-i`, `-1`, a
further point of the left half of the circle, which depends on the height `h` of the rectangle, and
`i`.  A holomorphic rectangle is an official holomorphic polygon in the polygon with these vertices.

## Main results

* `heightPolygon`: the polygon of the rectangles of height `h`.
* `isHolomorphicPolygon_iff`: the two notions agree.
-/

open Metric Set FloerAnalysis HeegaardFloer Published2
open scoped Manifold ContDiff

namespace Published2.Links.WhitneyPolygon

/-- The polygon of the rectangles of height `h`: its vertices are `i`, `-i`, `-1` and the point of
the left half of the circle that the map of the strip to the disc assigns to `h i`. -/
noncomputable def heightPolygon {h : ℝ} (hh : 0 < h) : PolygonVertices 3 :=
  rectanglePolygon (tanh_heights hh).1 (tanh_heights hh).2.1 (tanh_heights hh).2.2

/-- The vertices of the official polygon are the corners of the rectangle. -/
theorem range_heightPolygon {h : ℝ} (hh : 0 < h) :
    (range fun j => Complex.exp ((heightPolygon hh).angle j * Complex.I)) = rectangleCorners h := by
  have hp (t : ℝ) : (heightPoint t : ℂ) =
      Complex.exp ((-Real.pi - Real.arcsin (Real.tanh (Real.pi * t)) : ℝ) * Complex.I) := by
    rw [← im_heightPoint]
    exact eq_exp_of_re_nonpos (norm_stripMap_of_re_eq_zero (by simp))
      (re_stripMap_neg_of_re_eq_zero (by simp)).le
  have h0 := hp 0
  rw [mul_zero, Real.tanh_zero] at h0
  have h1 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I :=
    Complex.ext (by simp [-Complex.ofReal_div]) (by simp [-Complex.ofReal_div])
  have h2 : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, h1, Complex.inv_I]
  have h3 : Complex.exp ((-(3 * Real.pi / 2) : ℝ) * Complex.I) = Complex.I :=
    (Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩).trans h1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inl h2
    · exact Or.inr (Or.inl h0.symm)
    · exact Or.inr (Or.inr (Or.inl (hp h).symm))
    · exact Or.inr (Or.inr (Or.inr h3))
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨1, h2⟩, ⟨2, h0.symm⟩, ⟨3, (hp h).symm⟩, ⟨0, h1⟩]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {Ta Tb Tc Td : Set X} {x y z v : X}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Let `J` be a family of almost complex structures on a manifold, indexed by the open unit disc,
and let the function `f` of the plane extend the continuous map `u` of the closed disc.  The map `u`
is an official holomorphic polygon in the polygon of height `h > 0` exactly when it is an official
Whitney polygon and `f` is a holomorphic rectangle of height `h` in the sense of the proofs. -/
theorem isHolomorphicPolygon_iff {h : ℝ} (hh : 0 < h)
    (hJ : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p), J ζ p (J ζ p w) = -w)
    {u : C(closedBall (0 : ℂ) 1, X)} {f : ℂ → X} (hf : ∀ ζ : closedBall (0 : ℂ) 1, f ζ = u ζ) :
    IsHolomorphicPolygon 𝓘(ℝ, E) J (heightPolygon hh) ![Ta, Tb, Tc, Td] ![x, y, z] v u ↔
      IsWhitneyPolygon (heightPolygon hh) ![Ta, Tb, Tc, Td] ![x, y, z] v u ∧
        IsHolomorphicRectangle Ta Tb Tc Td h J f := by
  have hb {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have hn (t : ℝ) : ‖(heightPoint t : ℂ)‖ = 1 := norm_stripMap_of_re_eq_zero (by simp)
  have hr (t : ℝ) : (heightPoint t : ℂ).re ≤ 0 := (re_stripMap_neg_of_re_eq_zero (by simp)).le
  have ht' {s t : ℝ} (hst : s ≤ t) : Real.tanh (Real.pi * s) ≤ Real.tanh (Real.pi * t) :=
    strictMono_tanh.monotone (mul_le_mul_of_nonneg_left hst Real.pi_pos.le)
  constructor
  · rintro ⟨hw, -, g, hg, hs, he⟩
    have hfg : EqOn f g (closedBall 0 1) := fun ζ hζ => (hf ⟨ζ, hζ⟩).trans (hg ⟨ζ, hζ⟩).symm
    have hB := (boundaryIn_rectangleBoundary_iff _ _ _ u).2 hw
    rw [range_heightPolygon] at hs
    refine ⟨hw, hh.le, hJ, hs.congr fun ζ hζ => hfg hζ.1, fun ζ hζ => ?_, fun ζ hζ hr => ?_,
      fun t ht => ?_, fun t h0 h1 => ?_, fun t ht => ?_⟩
    · have hev : f =ᶠ[nhds ζ] g := Filter.eventuallyEq_of_mem
        (isOpen_ball.mem_nhds hζ) (hfg.mono ball_subset_closedBall)
      rw [hev.mfderiv_eq, hev.eq_of_nhds]
      exact he ζ hζ
    · exact hf ⟨ζ, hb hζ⟩ ▸ (hB ⟨ζ, hb hζ⟩ hζ).2.2.2.2.1 hr
    · exact hf (heightPoint t) ▸ (hB _ (hn t)).2.2.2.2.2.1 (hr t)
        ((im_heightPoint t).trans_le (by simpa using ht' ht))
    · exact hf (heightPoint t) ▸ (hB _ (hn t)).2.2.2.2.2.2.1 (hr t)
        (le_of_le_of_eq (by simpa using ht' h0) (im_heightPoint t).symm)
        ((im_heightPoint t).trans_le (ht' h1))
    · exact hf (heightPoint t) ▸ (hB _ (hn t)).2.2.2.2.2.2.2 (hr t)
        ((ht' ht).trans_eq (im_heightPoint t).symm)
  · rintro ⟨hw, hR⟩
    refine ⟨hw, hJ, f, hf, ?_, hR.holomorphic⟩
    rw [range_heightPolygon]
    exact hR.smooth

end Published2.Links.WhitneyPolygon
