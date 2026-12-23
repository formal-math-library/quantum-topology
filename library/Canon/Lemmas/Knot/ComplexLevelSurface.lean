/-
An oriented surface bounded by the zero set of a complex function on Euclidean three-space.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.ComplexNormal
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.RayLevelCharts
import Canon.Lemmas.Knot.SpanTypeLink

/-!
# The surface of a complex function that vanishes on a link

Let `Φ` be a smooth complex function on `ℝ³` that vanishes exactly on a link `L`, with
differential onto `ℂ` along the link.  For a complex number `u` of modulus one the set where `Φ`
takes its values on the closed ray `ℝ_{≥0} u` is, for a regular direction `u`, a smooth surface
with boundary curve the link, and the gradient of `im (conj u * Φ)` is normal to it.  This file
assembles these facts: if the level sets are bounded and the link lies in one connected piece of
each of them, the link bounds a compact connected oriented surface in the sense of
`Knot.IsSeifertMatrix.IsOrientedSurface`.

## Main results

* `Knot.exists_isOrientedSurface_in_rayLevel`: the surface, open and closed in the level set.
* `Knot.exists_isOrientedSurface_of_complex`: the surface.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

namespace Knot

variable {n : ℕ}

/-- A real-linear map from `ℝ³` to `ℂ` whose values at two vectors are not proportional over the
reals is onto. -/
theorem surjective_of_im_conj_mul_ne_zero
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) {a b : EuclideanSpace ℝ (Fin 3)}
    (h : (conj (A a) * A b).im ≠ 0) : Function.Surjective A := by
  intro z
  set D : ℝ := (conj (A a) * A b).im with hD
  refine ⟨(-(conj (A b) * z).im / D) • a + ((conj (A a) * z).im / D) • b, ?_⟩
  rw [map_add, map_smul, map_smul]
  have hD' : D = (A a).re * (A b).im - (A a).im * (A b).re := by
    rw [hD]
    simp [Complex.mul_im]
    ring
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h, hD']
    ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.conj_re, Complex.conj_im]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h, hD']
    ring

/-- A vector `v` of `ℝ³` is zero if all determinants `det (a, b, v)` vanish. -/
theorem eq_zero_of_forall_det_eq_zero {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ a b : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![a.ofLp, b.ofLp, v.ofLp]).det = 0) : v = 0 := by
  have h0 := h (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  have h1 := h (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1)
  have h2 := h (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  simp [Matrix.det_fin_three] at h0 h1 h2
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- **From a complex function to an oriented surface in a level set.**  Let `L` be a link of `ℝ³` and `Φ` a
smooth complex function on `ℝ³` whose zero set is the link, with positive real part far away,
whose differential at the points of the link induces on the normal planes the orientation for
which a positive normal frame followed by the velocity of the link is a positive frame of `ℝ³`.
Suppose that for every direction `u` of negative real part the link lies in a connected subset
of the union of the link with the set where `Φ` takes its values on the ray `ℝ_{>0} u`.  Then
the link bounds a compact connected oriented surface: for a regular direction `u`, the component
of the link in that union, with the normalised gradient of `im (conj u * Φ)` as positive unit
normal.  It is open and closed in the union, and the function increases along the normal. -/
theorem exists_isOrientedSurface_in_rayLevel (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ x, Φ x = 0 ↔ x ∈ L.carrier)
    (hfar : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → 0 < (Φ x).re)
    (hor : ∀ i t, ∃ κ : ℝ, 0 < κ ∧ ∀ a b : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![a.ofLp, b.ofLp, (deriv (L i) t).ofLp]).det =
        κ * (conj (fderiv ℝ Φ (L i t) a) * fderiv ℝ Φ (L i t) b).im)
    (hconn : ∀ u : ℂ, ‖u‖ = 1 → u.re < 0 →
      ∃ S, IsConnected S ∧ L.carrier ⊆ S ∧ S ⊆ L.carrier ∪ rayLevel Φ u) :
    ∃ F ν u, IsSeifertMatrix.IsOrientedSurface L F ν ∧ ‖u‖ = 1 ∧ u.re < 0 ∧
      F ⊆ L.carrier ∪ rayLevel Φ u ∧ IsClosed ((L.carrier ∪ rayLevel Φ u) \ F) ∧
      ∀ p ∈ F, 0 < fderiv ℝ (fun x => (conj u * Φ x).im) p (ν p) := by
  -- the differential is onto along the link
  have hsub : ∀ p ∈ L.carrier, Function.Surjective (fderiv ℝ Φ p) := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hp
    obtain ⟨κ, hκ, hdet⟩ := hor i t
    by_contra hns
    refine L.deriv_ne_zero i t (eq_zero_of_forall_det_eq_zero fun a b => ?_)
    rw [hdet a b]
    by_contra hne
    exact hns (surjective_of_im_conj_mul_ne_zero _ (right_ne_zero_of_mul hne))
  -- a regular direction and its level set
  obtain ⟨u, hu, hu', hreg⟩ := exists_regular_direction hΦ
  obtain ⟨hGc, hint, hedge, hregC⟩ :=
    isCompact_union_rayLevel_and_charts hΦ hzero hfar hsub hu hu' hreg
  obtain ⟨S, hS, hLS, hSG⟩ := hconn u hu hu'
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  have hx₀G : x₀ ∈ L.carrier ∪ rayLevel Φ u := hSG hx₀
  have hSF : S ⊆ connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀ :=
    hS.isPreconnected.subset_connectedComponentIn hx₀ hSG
  have hFG : connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀ ⊆ L.carrier ∪ rayLevel Φ u :=
    connectedComponentIn_subset _ x₀
  have hFclosed : IsClosed (connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀) := by
    rw [connectedComponentIn_eq_image hx₀G]
    exact hGc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hFc : IsCompact (connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀) :=
    hGc.of_isClosed_subset hFclosed hFG
  -- the normal field
  have hGu : ∀ x ∈ connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀,
      ∃ r : ℝ, 0 ≤ r ∧ Φ x = r • u := by
    intro x hx
    rcases hFG hx with h | ⟨r, hr, hxr⟩
    · exact ⟨0, le_rfl, by rw [(hzero x).2 h, zero_smul]⟩
    · exact ⟨r, hr.le, hxr⟩
  have hregF : ∀ p ∈ connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀,
      fderiv ℝ (fun x => (conj u * Φ x).im) p ≠ 0 := by
    intro p hp
    rcases hFG hp with h | h
    · exact hregC p h
    · exact hreg p h
  obtain ⟨ν, hν, hν1, hνpos, hνo⟩ := exists_contDiff_normal_of_complex hΦ hu hFc hGu hregF
  have hspan : IsOrientedSpan L (connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀) ν :=
    { isCompact := hFc
      isConnected := isConnected_connectedComponentIn_iff.mpr hx₀G
      isSurfaceAt := fun p hp => (hint p ⟨hFG hp.1, hp.2⟩).connectedComponentIn hp.1
      isSurfaceWithEdgeAt := fun p hp => (hedge p hp).connectedComponentIn (hSF (hLS hp))
      continuousOn := hν.continuous.continuousOn
      norm_eq_one := hν1
      inner_eq_zero := fun γ w hγ hw => (hνo γ w hγ hw).1 }
  obtain ⟨g, hg⟩ := hspan.exists_isOfType_link
  have hopen : ∀ p ∈ connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀,
      ∃ U, IsOpen U ∧ p ∈ U ∧ connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀ ∩ U =
        (L.carrier ∪ rayLevel Φ u) ∩ U := by
    intro p hp
    by_cases hpL : p ∈ L.carrier
    · obtain ⟨φ, -, hpφ, hF, -⟩ := hedge p hpL
      exact exists_isOpen_connectedComponentIn_inter_eq convex_halfPlane hpφ hp hF
    · obtain ⟨φ, -, hpφ, hF⟩ := hint p ⟨hFG hp, hpL⟩
      exact exists_isOpen_connectedComponentIn_inter_eq convex_plane hpφ hp hF
  have hclosed : IsClosed ((L.carrier ∪ rayLevel Φ u) \
      connectedComponentIn (L.carrier ∪ rayLevel Φ u) x₀) := by
    refine isClosed_of_closure_subset fun p hp => ⟨?_, fun hpF => ?_⟩
    · exact hGc.isClosed.closure_subset (closure_mono sdiff_subset hp)
    · obtain ⟨U, hU, hpU, hUe⟩ := hopen p hpF
      obtain ⟨q, hqU, hqG, hqF⟩ := mem_closure_iff.1 hp U hU hpU
      exact hqF (hUe.ge ⟨hqG, hqU⟩).1
  refine ⟨_, ν, u, ⟨⟨g, hg⟩, hspan.isSurfaceAt, hspan.isSurfaceWithEdgeAt, hν, hν1,
    fun γ w hγ hw => ⟨(hνo γ w hγ hw).1, fun i t hi => ?_⟩⟩, hu, hu', hFG, hclosed, hνpos⟩
  obtain ⟨κ, hκ, hdet⟩ := hor i t
  have h0 : Φ (γ 0) = 0 := (hzero _).2 (hi ▸ L.apply_mem_carrier i t)
  have h1 := (hνo γ w hγ hw).2 h0
  rw [hdet, ← hi]
  exact mul_nonneg hκ.le h1

/-- **From a complex function to an oriented surface.**  Let `L` be a link of `ℝ³` and `Φ` a
smooth complex function on `ℝ³` whose zero set is the link, with positive real part far away,
whose differential at the points of the link induces on the normal planes the orientation for
which a positive normal frame followed by the velocity of the link is a positive frame of `ℝ³`.
Suppose that for every direction `u` of negative real part the link lies in a connected subset
of the union of the link with the set where `Φ` takes its values on the ray `ℝ_{>0} u`.  Then
the link bounds a compact connected oriented surface: for a regular direction `u`, the component
of the link in that union, with the normalised gradient of `im (conj u * Φ)` as positive unit
normal. -/
theorem exists_isOrientedSurface_of_complex (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ x, Φ x = 0 ↔ x ∈ L.carrier)
    (hfar : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → 0 < (Φ x).re)
    (hor : ∀ i t, ∃ κ : ℝ, 0 < κ ∧ ∀ a b : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![a.ofLp, b.ofLp, (deriv (L i) t).ofLp]).det =
        κ * (conj (fderiv ℝ Φ (L i t) a) * fderiv ℝ Φ (L i t) b).im)
    (hconn : ∀ u : ℂ, ‖u‖ = 1 → u.re < 0 →
      ∃ S, IsConnected S ∧ L.carrier ⊆ S ∧ S ⊆ L.carrier ∪ rayLevel Φ u) :
    ∃ F ν, IsSeifertMatrix.IsOrientedSurface L F ν := by
  obtain ⟨F, ν, -, hF, -⟩ := exists_isOrientedSurface_in_rayLevel L hΦ hzero hfar hor hconn
  exact ⟨F, ν, hF⟩

end Knot
