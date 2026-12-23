import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.HolomorphicRectangle
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.RectangleHeights
import Canon.Lemmas.Links2.WhitneyPolygon.Represents

/-!
# Moduli spaces of holomorphic rectangles

The proofs about holomorphic rectangles collect the rectangles of all heights in a homotopy class in
one space of pairs of a height and a map of the closed disc.  This is the official moduli space of
holomorphic polygons with four sides: the rectangle of height `h` has the vertices `i`, `-i`, `-1`
and a fourth one that moves with `h`, and every polygon whose first three vertices are these has one
height.

## Main results

* `heightPolygon_inj`, `exists_heightPolygon_iff`: the positions of the vertices that belong to a
  height.
* `polygonModuli_eq`: the moduli spaces agree.
-/

open Metric Set FloerAnalysis HeegaardFloer Published2 Published2.WhitneyPolygon
open scoped ContDiff Manifold

namespace Published2.Links.WhitneyPolygon

/-- The height of a rectangle is determined by its vertices. -/
theorem heightPolygon_inj {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    heightPolygon hh = heightPolygon hk ↔ h = k := by
  refine ⟨fun e => ?_, fun e => by subst e; rfl⟩
  have e' : -Real.pi - Real.arcsin (Real.tanh (Real.pi * h)) =
      -Real.pi - Real.arcsin (Real.tanh (Real.pi * k)) :=
    congrArg (fun Q : PolygonVertices 3 => Q.angle 3) e
  rw [sub_right_inj, Real.arcsin_inj (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le
    (Real.neg_one_lt_tanh _).le (Real.tanh_lt_one _).le] at e'
  exact mul_left_cancel₀ Real.pi_ne_zero (strictMono_tanh.injective e')

/-- The first three vertices of a polygon are those of a rectangle exactly when all its vertices are
those of a rectangle of some height. -/
theorem exists_heightPolygon_iff {h₀ : ℝ} (hh₀ : 0 < h₀) (Q : PolygonVertices 3) :
    (∀ i : Fin 5, (i : ℕ) < 3 → Q.angle i = (heightPolygon hh₀).angle i) ↔
      ∃ (h : ℝ) (hh : 0 < h), Q = heightPolygon hh := by
  constructor
  · intro e
    have h0 : Q.angle 0 = Real.pi / 2 := e 0 (by decide)
    have h1 : Q.angle 1 = -(Real.pi / 2) := e 1 (by decide)
    have h2 : Q.angle 2 = -Real.pi - Real.arcsin 0 := e 2 (by decide)
    have h4 : Q.angle 4 = -(3 * Real.pi / 2) := by
      rw [show (4 : Fin 5) = Fin.last 4 from rfl, Q.angle_last, h0]
      ring
    have h3 := Q.strictAnti_angle (show (2 : Fin 5) < 3 by decide)
    have h3' := Q.strictAnti_angle (show (3 : Fin 5) < 4 by decide)
    rw [h2, Real.arcsin_zero] at h3
    rw [h4] at h3'
    have hs : Real.sin (-Real.pi - Q.angle 3) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]), ?_⟩
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl (by linarith)
    refine ⟨Real.artanh (Real.sin (-Real.pi - Q.angle 3)) / Real.pi,
      div_pos (Real.artanh_pos hs) Real.pi_pos, ?_⟩
    have h3 : Q.angle 3 = -Real.pi - Real.arcsin (Real.tanh (Real.pi *
        (Real.artanh (Real.sin (-Real.pi - Q.angle 3)) / Real.pi))) := by
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_artanh ⟨by linarith [hs.1], hs.2⟩,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith), sub_sub_cancel]
    cases Q
    refine (PolygonVertices.mk.injEq _ _ _ _ _ _).mpr (funext fun i => ?_)
    fin_cases i
    exacts [h0, h1, h2, h3, h4]
  · rintro ⟨h, hh, rfl⟩ i hi
    fin_cases i
    exacts [rfl, rfl, rfl, absurd hi (by decide), absurd hi (by decide)]

/-- Classes of polygons with different vertices, carried to the same third vertices. -/
theorem pull_eq_pull_iff {X : Type*} [TopologicalSpace X] {m : ℕ} {T : Fin (m + 1) → Set X}
    {x : Fin m → X} {y : X} (P P' Q : PolygonVertices m) (ψ : PolygonClass Q T x y)
    (φ : PolygonClass P' T x y) :
    pull P Q T x y ψ = pull P P' T x y φ ↔ pull P' Q T x y ψ = φ := by
  constructor
  · intro e
    rw [← PolygonSplice.pull_trans P' P Q, e, pull_pull]
  · rintro rfl
    rw [PolygonSplice.pull_trans]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X}

/-- **Moduli spaces of rectangles.**  Let the official family `K` of almost complex structures take
at the vertices of the rectangle of height `h > 0` the values `J (h, ζ)`.  The official moduli space
consists of the pairs of the vertices of some height `h` and a map `u` such that `(h, u)` lies in
the space of the proofs.  The official class is that of the proofs, carried from the vertices at the
heights `-1/2` and `1/2` to the vertices of the rectangle of any height `h₀ > 0`. -/
theorem polygonModuli_eq {J : ℝ × ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p}
    (hJ : ∀ h > 0, ∀ ζ ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p),
      J (h, ζ) p (J (h, ζ) p w) = -w)
    {K : PolygonVertices 3 → ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p}
    (hK : ∀ (h : ℝ) (hh : 0 < h) (ζ : ℂ), K (heightPolygon hh) ζ = J (h, ζ))
    {h₀ : ℝ} (hh₀ : 0 < h₀) (R : RectangleClass Ta Tb Tc Td x y z v) :
    polygonModuli 𝓘(ℝ, E) K
        (pull (heightPolygon hh₀) _ _ _ _ (rectangleClassEquiv Ta Tb Tc Td x y z v R)) =
      {q | ∃ (h : ℝ) (hh : 0 < h), q.1 = heightPolygon hh ∧ (h, q.2) ∈ rectangleModuli J R} := by
  ext ⟨Q, u⟩
  have hc {h : ℝ} (hh : 0 < h) (hu : BoundaryIn
      (rectangleBoundary 0 (Real.tanh (Real.pi * h)) Ta Tb Tc Td x y z v) u)
      (hw : IsWhitneyPolygon (heightPolygon hh) ![Ta, Tb, Tc, Td] ![x, y, z] v u) :
      pull (heightPolygon hh₀) (heightPolygon hh) _ _ _ (Quot.mk _ ⟨u, hw⟩) =
        pull (heightPolygon hh₀) _ _ _ _ (rectangleClassEquiv Ta Tb Tc Td x y z v R) ↔
      rectangleClassAt (tanh_heights hh) u hu = R := by
    refine (pull_eq_pull_iff _ _ _ _ _).trans ?_
    rw [← (rectangleClassEquiv Ta Tb Tc Td x y z v).injective.eq_iff]
    exact Eq.congr_left (PolygonSplice.rectangleClassEquiv_classAt (tanh_heights hh) hu).symm
  have hK' {h : ℝ} (hh : 0 < h) : K (heightPolygon hh) = fun ζ => J (h, ζ) := funext (hK h hh)
  have hf (ζ : closedBall (0 : ℂ) 1) : diskExtension u ζ = u ζ := Pinch.diskExtension_coe u ζ
  have hb {h : ℝ} (hh : 0 < h) :
      BoundaryIn (rectangleBoundary 0 (Real.tanh (Real.pi * h)) Ta Tb Tc Td x y z v) u ↔
        IsWhitneyPolygon (heightPolygon hh) ![Ta, Tb, Tc, Td] ![x, y, z] v u :=
    boundaryIn_rectangleBoundary_iff _ _ _ u
  constructor
  · rintro ⟨hQ, hu, hr⟩
    obtain ⟨h, hh, rfl⟩ := (exists_heightPolygon_iff hh₀ Q).1 hQ
    obtain ⟨hw, e⟩ := isPolygonRepresentative_iff.1 hr
    have hu' := (hb hh).2 hw
    rw [hK' hh] at hu
    exact ⟨h, hh, rfl, hh, hu', ((isHolomorphicPolygon_iff hh (hJ h hh) hf).1 hu).2,
      (hc hh hu' hw).1 e⟩
  · rintro ⟨h, hh, rfl, _, hu, hr, hR⟩
    have hw := (hb hh).1 hu
    refine ⟨(exists_heightPolygon_iff hh₀ _).2 ⟨h, hh, rfl⟩, ?_,
      isPolygonRepresentative_iff.2 ⟨hw, (hc hh hu hw).2 hR⟩⟩
    rw [hK' hh]
    exact (isHolomorphicPolygon_iff hh (hJ h hh) hf).2 ⟨hw, hr⟩

end Published2.Links.WhitneyPolygon
