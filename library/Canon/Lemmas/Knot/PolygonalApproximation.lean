/-
Every smooth knot is ambient isotopic to a polygonal knot.
-/
import Canon.Knot.Polygonal
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.ArcGlue
import Canon.Lemmas.Knot.ArcSubdivision
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StereoIsotopy

/-!
# Smooth knots are ambient isotopic to polygonal knots

A smooth closed curve without double points is cut into short arcs; each arc is the graph of a
small function over its chord, and a shear, cut off near the arc, pushes it onto the chord.  The
composite of these shears is an ambient isotopy with bounded support from the curve to the
inscribed polygon; it moves only points near the curve, so a given closed set disjoint from the
curve can be kept fixed.  Carried to the 3-sphere, every smooth knot is therefore ambient
isotopic to the image of a polygonal knot of Euclidean 3-space.

* `Knot.exists_family_image_range_eq_polygonPath_of_isClosed`: the isotopy, for a closed curve
  in a finite dimensional inner product space and a closed set disjoint from it.
* `Knot.exists_family_image_range_eq_polygonPath`: the isotopy, for a closed curve in a finite
  dimensional inner product space.
* `Knot.Link.exists_isPolygonal_ambientIsotopic_toSphere`: the statement for a smooth knot of
  3-space, carried to the sphere.
* `Knot.Link.exists_isPolygonal_ambientIsotopic`: the statement for a smooth knot of the
  3-sphere.
-/

open scoped Manifold
open Metric

namespace Knot

/-- Let `γ` be a continuously differentiable curve of period `L > 0` in a finite dimensional
inner product space, with nowhere vanishing velocity and without double points modulo `L`, and
let `F` be a closed set disjoint from the image of `γ`.  Then there are points `v 0, …, v n` and
a jointly continuous family `Ψ t`, `0 ≤ t ≤ 1`, of homeomorphisms of the space, with `Ψ 0` the
identity and none moving a point of large norm or a point of `F`, such that the closed polygonal
path through the `v i` passes through no point twice and `Ψ 1` maps the image of `γ` onto it. -/
theorem exists_family_image_range_eq_polygonPath_of_isClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {γ : ℝ → E} {L : ℝ} (hL : 0 < L)
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ L) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * L) {F : Set E} (hF : IsClosed F)
    (hFγ : Disjoint F (Set.range γ)) :
    ∃ (n : ℕ) (v : Fin (n + 1) → E) (Ψ : unitInterval → E ≃ₜ E),
      Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      Continuous (fun q : unitInterval × E => Ψ q.1 q.2) ∧ Ψ 0 = Homeomorph.refl E ∧
      (∃ R : ℝ, ∀ (t : unitInterval) (x : E), R ≤ ‖x‖ → Ψ t x = x) ∧
      (∀ (t : unitInterval), ∀ x ∈ F, Ψ t x = x) ∧
      Ψ 1 '' Set.range γ = polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  -- a distance that separates `F` from the curve
  obtain ⟨δ, hδ, hFδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ F, ∀ s, δ ≤ ‖x - γ s‖ := by
    obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist
      (hper.compact_of_continuous hL.ne' hγ.continuous) hF hFγ.symm
    refine ⟨r, by exact_mod_cast hr, fun x hx s => ?_⟩
    have h1 := h (γ s) ⟨s, rfl⟩ x hx
    rw [edist_comm, edist_dist, dist_eq_norm] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg NNReal.zero_le_coe).1
      (by rwa [ENNReal.ofReal_coe_nnreal])).le
  obtain ⟨n, w, ε, ρ, e, ℓ, Φ, hw, hn, hρ, hρε, hεδ, hloc, hΦ⟩ :=
    exists_arc_subdivision hL hγ hper hd hinj hδ
  obtain ⟨v, Ψ, hv, hc, h0, hR, hfix, himg⟩ := exists_family_of_arc_subdivision hL hper hinj
    (hper.exists_forall_norm_le hL hγ.continuous) hw hn hρ hρε hloc e ℓ Φ hΦ
  exact ⟨n, v, Ψ, hv, hc, h0, hR,
    fun t x hx => hfix t x fun s => by linarith [hFδ x hx s], himg⟩

/-- Let `γ` be a continuously differentiable curve of period `L > 0` in a finite dimensional
inner product space, with nowhere vanishing velocity and without double points modulo `L`.  Then
there are points `v 0, …, v n` and a jointly continuous family `Ψ t`, `0 ≤ t ≤ 1`, of
homeomorphisms of the space, with `Ψ 0` the identity and none moving a point of large norm, such
that the closed polygonal path through the `v i` passes through no point twice and `Ψ 1` maps
the image of `γ` onto it. -/
theorem exists_family_image_range_eq_polygonPath {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {γ : ℝ → E} {L : ℝ} (hL : 0 < L)
    (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ L) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * L) :
    ∃ (n : ℕ) (v : Fin (n + 1) → E) (Ψ : unitInterval → E ≃ₜ E),
      Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      Continuous (fun q : unitInterval × E => Ψ q.1 q.2) ∧ Ψ 0 = Homeomorph.refl E ∧
      (∃ R : ℝ, ∀ (t : unitInterval) (x : E), R ≤ ‖x‖ → Ψ t x = x) ∧
      Ψ 1 '' Set.range γ = polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  obtain ⟨n, v, Ψ, hv, hc, h0, hR, -, himg⟩ :=
    exists_family_image_range_eq_polygonPath_of_isClosed hL hγ hper hd hinj isClosed_empty
      (Set.empty_disjoint _)
  exact ⟨n, v, Ψ, hv, hc, h0, hR, himg⟩

/-- The image in the 3-sphere of a smooth knot of Euclidean 3-space is ambient isotopic to the
image of a polygonal knot: the polygon inscribed in the knot with sufficiently many vertices. -/
theorem Link.exists_isPolygonal_ambientIsotopic_toSphere
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonal P ∧
      AmbientIsotopic K.toSphere.carrier (stereoInv '' P) := by
  obtain ⟨n, v, Ψ, hinj, hc, h0, ⟨R, hR⟩, himg⟩ :=
    exists_family_image_range_eq_polygonPath (γ := K 0) Real.two_pi_pos
      ((K.contDiff 0).of_le (by simp)) (K.periodic 0) (K.deriv_ne_zero 0)
      (fun s t h => (K.injective h).2)
  refine ⟨_, ⟨n, v, hinj, rfl⟩, ?_⟩
  have hcar : K.carrier = Set.range (K 0) := by
    ext x
    rw [Link.mem_carrier]
    exact ⟨fun ⟨i, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim i 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  rw [Link.carrier_toSphere, hcar, ← himg]
  exact ambientIsotopic_stereoInv_image_of_family Ψ hc h0 R hR _

/-- A smooth knot of the 3-sphere is ambient isotopic to the image of a polygonal knot of
Euclidean 3-space under the inverse stereographic projection. -/
theorem Link.exists_isPolygonal_ambientIsotopic
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonal P ∧
      AmbientIsotopic K.carrier (stereoInv '' P) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  obtain ⟨P, hP, h⟩ := k.exists_isPolygonal_ambientIsotopic_toSphere
  exact ⟨P, hP, hk.ambientIsotopic_carrier_sphere.trans h⟩

end Knot
