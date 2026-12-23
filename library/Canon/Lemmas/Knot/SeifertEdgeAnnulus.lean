/-
The two push-offs of a boundary curve of a surface of Euclidean 3-space are homotopic off the
surface.
-/
import Canon.Lemmas.Knot.SeifertPushOffHoms
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Manifold.ClosedCurveVelocity

/-!
# Turning round the edge of a surface

Let `F` be a compact connected oriented surface in `ℝ³` whose oriented boundary is the link `L`,
with positive unit normal field `ν` (`Knot.IsSeifertMatrix.IsOrientedSurface L F ν`).  Pushing a
component `L i` of the boundary by a small `ε > 0` along `ν` and against `ν` gives two closed
curves off the surface.  This file proves that they are homotopic in the complement of the
surface: the push-off along `ν` is turned into the push-off against `ν` through the curves
`L i + ε (cos θ ν + sin θ e)`, `0 ≤ θ ≤ π`, where `e` is the unit vector normal to `ν` and to the
component that points out of the surface.

* `Knot.exists_pos_forall_add_notMem_of_edge_chart`,
  `Knot.exists_pos_forall_add_notMem_of_edge_cone`: a point of the boundary curve of a surface,
  moved by a short vector in a cone around a direction that does not point into the surface, is
  no longer in the surface.  This is the companion at the edge of
  `Knot.exists_pos_forall_add_notMem_of_cone`, with the second coordinate of an edge chart in
  place of the first.
* `Knot.edgeConormal ν c t`: the unit vector `c'(t) × ν(c t) / |c'(t) × ν(c t)|`.
* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_pos_forall_add_smul_notMem`: the half circles
  `L i t + ε (cos θ ν + sin θ e)`, `0 ≤ θ ≤ π`, of small radius do not meet the surface.
* `Knot.exists_pos_forall_homotopic_pushOff_component`: the two push-offs of a boundary component
  are homotopic closed curves of `Knot.cutOpen F L.carrier`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- Near a point `p₀` of the boundary curve `C` at which a chart `φ` flattens the surface `F` into
the half-plane `y₀ = 0`, `y₁ ≥ 0` and `C` into its edge, let `e₀` be a vector that pairs with every
vector `x` as `a (Dφ x)₀ + b (Dφ x)₁` with `b ≤ 0` (so `e₀` does not point into the surface).
Then a point `q` of `C` near `p₀`, moved by a short vector `u` in the cone `⟨e, u⟩ ≥ κ |u|` around
a vector `e` close to `e₀`, is no longer in `F`: by the mean value theorem, applied to the first
two coordinates of the chart along the segment from `q` to `q + u`. -/
theorem exists_pos_forall_add_notMem_of_edge_chart {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ φ.source)
    (hF : ∀ q ∈ φ.source ∩ F, φ q 0 = 0 ∧ 0 ≤ φ q 1)
    (hC : ∀ q ∈ φ.source ∩ C, φ q 0 = 0 ∧ φ q 1 = 0)
    {e₀ : EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hb : b ≤ 0)
    (he₀ : ∀ x, inner ℝ e₀ x = a * fderiv ℝ φ p₀ x 0 + b * fderiv ℝ φ p₀ x 1)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ q ∈ C, dist q p₀ < r → ∀ e : EuclideanSpace ℝ (Fin 3), dist e e₀ ≤ κ / 2 →
      ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → ‖u‖ < r → κ * ‖u‖ ≤ inner ℝ e u → q + u ∉ F := by
  have hsm : ContDiffOn ℝ ∞ φ φ.source := (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn
  have hcf : ContinuousAt (fderiv ℝ φ) p₀ :=
    (hsm.continuousOn_fderiv_of_isOpen φ.open_source (by simp)).continuousAt
      (φ.open_source.mem_nhds hp₀)
  set η : ℝ := κ / (4 * (|a| + |b| + 1)) with hη
  have hab : 0 < |a| + |b| + 1 := by positivity
  have hη0 : 0 < η := by positivity
  have hηc : η * (|a| + |b|) ≤ κ / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨r₁, hr₁, hd⟩ := Metric.continuousAt_iff.1 hcf η hη0
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.1 φ.open_source p₀ hp₀
  refine ⟨min r₁ r₂ / 2, by positivity, ?_⟩
  intro q hq hqd e hee u hu hur hcone hmem
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (q + s • u) p₀ < min r₁ r₂ := by
    intro s hs
    calc dist (q + s • u) p₀ ≤ dist (q + s • u) q + dist q p₀ := dist_triangle _ _ _
      _ = ‖s • u‖ + dist q p₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ ‖u‖ + dist q p₀ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        have := mul_le_of_le_one_left (norm_nonneg u) hs.2
        linarith
      _ < min r₁ r₂ := by linarith
  have hsrc : ∀ s ∈ Set.Icc (0 : ℝ) 1, q + s • u ∈ φ.source := fun s hs =>
    hball (Metric.mem_ball.2 (lt_of_lt_of_le (hseg s hs) (min_le_right _ _)))
  have hder : ∀ (i : Fin 3), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (q + s • u) i) (fderiv ℝ φ (q + s • u) u i) s := by
    intro i s hs
    have hline : HasDerivAt (fun s : ℝ => q + s • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add q
    have hcomp := (differentiableAt_chart hφ (hsrc s hs)).hasFDerivAt.comp_hasDerivAt s hline
    exact (EuclideanSpace.proj (i : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hcomp
  have hq0 : q + (0 : ℝ) • u = q := by simp
  have hq1 : q + (1 : ℝ) • u = q + u := by simp
  have hqs : q ∈ φ.source := by simpa using hsrc 0 ⟨le_rfl, zero_le_one⟩
  have hqus : q + u ∈ φ.source := by simpa using hsrc 1 ⟨zero_le_one, le_rfl⟩
  have hCq := hC q ⟨hqs, hq⟩
  have hFq := hF (q + u) ⟨hqus, hmem⟩
  -- the differential of the chart moves little along the segment
  have hmove : ∀ (i : Fin 3), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |fderiv ℝ φ (q + s • u) u i - fderiv ℝ φ p₀ u i| ≤ η * ‖u‖ := by
    intro i s hs
    have hd' := hd (lt_of_lt_of_le (hseg s hs) (min_le_left _ _))
    rw [dist_eq_norm] at hd'
    have e1 : fderiv ℝ φ (q + s • u) u i - fderiv ℝ φ p₀ u i =
        ((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀) u) i := by
      simp
    have h3 := PiLp.norm_apply_le ((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀) u) i
    rw [Real.norm_eq_abs] at h3
    rw [e1]
    refine h3.trans (((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀).le_opNorm u).trans ?_)
    exact mul_le_mul_of_nonneg_right hd'.le (norm_nonneg u)
  -- the first coordinate: Rolle
  have hends : (fun s : ℝ => φ (q + s • u) 0) 0 = (fun s : ℝ => φ (q + s • u) 0) 1 := by
    show φ (q + (0 : ℝ) • u) 0 = φ (q + (1 : ℝ) • u) 0
    rw [hq0, hq1, hCq.1, hFq.1]
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_hasDerivAt_eq_zero (zero_lt_one' ℝ)
    (fun s hs => (hder 0 s hs).continuousAt.continuousWithinAt) hends
    (fun s hs => hder 0 s ⟨hs.1.le, hs.2.le⟩)
  have h0 := hmove 0 s₀ ⟨hs₀.1.le, hs₀.2.le⟩
  rw [hs₀', zero_sub, abs_neg] at h0
  -- the second coordinate: the mean value theorem
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => φ (q + s • u) 1)
    (fun s : ℝ => fderiv ℝ φ (q + s • u) u 1) (zero_lt_one' ℝ)
    (fun s hs => (hder 1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder 1 s ⟨hs.1.le, hs.2.le⟩)
  have h1 := hmove 1 s₁ ⟨hs₁.1.le, hs₁.2.le⟩
  have hs₁'' : fderiv ℝ φ (q + s₁ • u) u 1 = φ (q + u) 1 := by
    rw [hs₁']
    show (φ (q + (1 : ℝ) • u) 1 - φ (q + (0 : ℝ) • u) 1) / (1 - 0) = _
    rw [hq0, hq1, hCq.2]
    simp
  have hf1 : -(η * ‖u‖) ≤ fderiv ℝ φ p₀ u 1 := by
    have := (abs_le.1 h1).2
    rw [hs₁''] at this
    linarith [hFq.2]
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  -- the pairing with `e₀` is at least half of that with `e`
  have h2 : κ / 2 * ‖u‖ ≤ inner ℝ e₀ u := by
    have e2 : inner ℝ e₀ u = inner ℝ e u - inner ℝ (e - e₀) u := by
      rw [inner_sub_left]
      ring
    have hb' : inner ℝ (e - e₀) u ≤ κ / 2 * ‖u‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [dist_eq_norm] at hee
      exact mul_le_mul_of_nonneg_right hee (norm_nonneg u)
    rw [e2]
    linarith
  rw [he₀ u] at h2
  have h3 : a * fderiv ℝ φ p₀ u 0 ≤ |a| * (η * ‖u‖) := by
    calc a * fderiv ℝ φ p₀ u 0 ≤ |a * fderiv ℝ φ p₀ u 0| := le_abs_self _
      _ = |a| * |fderiv ℝ φ p₀ u 0| := abs_mul _ _
      _ ≤ |a| * (η * ‖u‖) := mul_le_mul_of_nonneg_left h0 (abs_nonneg a)
  have h4 : b * fderiv ℝ φ p₀ u 1 ≤ |b| * (η * ‖u‖) := by
    rw [abs_of_nonpos hb]
    nlinarith
  have h5 : (|a| + |b|) * (η * ‖u‖) ≤ κ / 4 * ‖u‖ := by
    calc (|a| + |b|) * (η * ‖u‖) = η * (|a| + |b|) * ‖u‖ := by ring
      _ ≤ κ / 4 * ‖u‖ := mul_le_mul_of_nonneg_right hηc (norm_nonneg u)
  nlinarith

/-- The functional of a vector that does not point into a surface, at a point of its edge.  Let
the chart `φ` carry the part of `F` in its domain onto the part of the half-plane `y₀ = 0`,
`y₁ ≥ 0` in its range, and let `p` be a point of the edge `y₀ = y₁ = 0`.  A vector `e₀` whose
pairing with the velocity of every curve of `F` that starts at `p` is nonpositive pairs with every
vector `x` as `a (Dφ x)₀ + b (Dφ x)₁`, with `b ≤ 0`. -/
theorem exists_inner_eq_add_of_edge_chart {F : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hF : φ '' (φ.source ∩ F) =
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hpy : φ p 0 = 0 ∧ φ p 1 = 0)
    {e₀ : EuclideanSpace ℝ (Fin 3)}
    (hout : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = p → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ e₀ w ≤ 0) :
    ∃ a b : ℝ, b ≤ 0 ∧
      ∀ x, inner ℝ e₀ x = a * fderiv ℝ φ p x 0 + b * fderiv ℝ φ p x 1 := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → 0 ≤ v 1 →
      inner ℝ e₀ (fderiv ℝ φ.symm (φ p) v) ≤ 0 := by
    intro v hv0 hv1
    have hv : ∀ s : ℝ, 0 ≤ s → φ p + s • v ∈
        {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s hs => by
      refine ⟨?_, ?_⟩
      · show (φ p + s • v) 0 = 0
        simp [hpy.1, hv0]
      · show 0 ≤ (φ p + s • v) 1
        simpa [hpy.2] using mul_nonneg hs hv1
    obtain ⟨γ, δ, hδ, hγF, hγ0, hγ⟩ := exists_curve_of_chart hφ hF hp hv
    have h := hout γ _ hγF hγ0 hγ
    rw [inner_smul_right] at h
    by_contra hpos
    nlinarith [mul_pos hδ (not_le.1 hpos)]
  have h1 := key (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (by simp) (by simp)
  have h2 := key (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp) (by simp)
  have h2' := key (-EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp) (by simp)
  rw [map_neg, inner_neg_right] at h2'
  have h2'' : inner ℝ e₀ (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 0 :=
    le_antisymm h2 (by linarith)
  refine ⟨inner ℝ e₀ (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))),
    inner ℝ e₀ (fderiv ℝ φ.symm (φ p) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))), h1,
    fun x => ?_⟩
  conv_lhs => rw [← fderiv_chart_symm_comp hφ hp x, eq_sum_single_three (fderiv ℝ φ p x)]
  simp only [map_add, map_smul, inner_add_right, inner_smul_right, h2'']
  ring

/-- **Pushing the edge of a surface off the surface, in a cone of outward directions.**  Let `F`
be a smooth surface in `ℝ³` with boundary curve `C`, let `c` be a continuous periodic curve in `C`
and `e` a continuous periodic field of vectors along `c` whose pairing with the velocity of every
curve of `F` that starts at `c t` is nonpositive: `e t` does not point into the surface.  For
every `κ > 0` there is `δ > 0` such that a point `c t` moved by a vector `u ≠ 0` shorter than `δ`
with `⟨e t, u⟩ ≥ κ |u|` is no longer in `F`. -/
theorem exists_pos_forall_add_notMem_of_edge_cone {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {c e : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (he : Continuous e)
    (hcC : ∀ t, c t ∈ C) {T : ℝ} (hT : 0 < T) (hcp : Function.Periodic c T)
    (hep : Function.Periodic e T)
    (hout : ∀ (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = c t → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (e t) w ≤ 0)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ t, ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → ‖u‖ < δ →
      κ * ‖u‖ ≤ inner ℝ (e t) u → c t + u ∉ F := by
  have hloc : ∀ t₀ : ℝ, ∃ r > 0, ∀ t, dist t t₀ < r → ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
      ‖u‖ < r → κ * ‖u‖ ≤ inner ℝ (e t) u → c t + u ∉ F := by
    intro t₀
    obtain ⟨φ, hφ, hps, himg, himgC⟩ := hedge (c t₀) (hcC t₀)
    have hF' : ∀ q ∈ φ.source ∩ F, φ q 0 = 0 ∧ 0 ≤ φ q 1 := fun q hq =>
      chart_mem_of_mem himg hq.1 hq.2
    have hC' : ∀ q ∈ φ.source ∩ C, φ q 0 = 0 ∧ φ q 1 = 0 := fun q hq =>
      chart_mem_of_mem himgC hq.1 hq.2
    obtain ⟨a, b, hb, hab⟩ := exists_inner_eq_add_of_edge_chart hφ himg hps
      (hC' _ ⟨hps, hcC t₀⟩) (hout t₀)
    obtain ⟨r, hr, h⟩ := exists_pos_forall_add_notMem_of_edge_chart hφ hps hF' hC' hb hab hκ
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.continuousAt_iff.1 hc.continuousAt r hr
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.continuousAt_iff.1 he.continuousAt (κ / 2) (by positivity)
    refine ⟨min r (min r₁ r₂), by positivity, fun t ht u hu hur hcone => ?_⟩
    exact h (c t) (hcC t) (h₁ (lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))))
      (e t) (h₂ (lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _)))).le u hu
      (lt_of_lt_of_le hur (min_le_left _ _)) hcone
  have hall := (isCompact_Icc (a := (0 : ℝ)) (b := T)).eventually_forall_of_forall_eventually
    (x₀ := (0 : EuclideanSpace ℝ (Fin 3)))
    (P := fun u t => u ≠ 0 → κ * ‖u‖ ≤ inner ℝ (e t) u → c t + u ∉ F) (fun t₀ _ => by
      obtain ⟨r, hr, h⟩ := hloc t₀
      refine Metric.eventually_nhds_iff.2 ⟨r, hr, ?_⟩
      rintro ⟨u, t⟩ hz hu hcone
      rw [Prod.dist_eq] at hz
      obtain ⟨hz1, hz2⟩ := max_lt_iff.1 hz
      rw [dist_zero_right] at hz1
      exact h t hz2 u hu hz1 hcone)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨δ, hδ, fun t u hu hur hcone => ?_⟩
  have hper : Function.Periodic (fun t => (c t, e t)) T := fun t => by
    simp only [hcp t, hep t]
  obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ hT t
  have h1 : c t = c t' := congrArg Prod.fst heq
  have h2 : e t = e t' := congrArg Prod.snd heq
  rw [h1]
  rw [h2] at hcone
  exact h (by rwa [dist_zero_right]) t' ⟨ht'.1, ht'.2.le⟩ hu hcone

/-- The pairing of a vector `w` with the cross product `ℓ × a` is minus the determinant of the
vectors `w`, `a`, `ℓ`. -/
theorem inner_cross_eq_neg_det (ℓ a w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross ℓ a) w = -(Matrix.of ![w.ofLp, a.ofLp, ℓ.ofLp]).det := by
  rw [inner_eq_three, Matrix.det_fin_three]
  simp [cross]
  ring

/-- The unit conormal along a curve `c` of `ℝ³` with respect to a field `ν` of vectors: the cross
product of the velocity of `c` with `ν`, divided by its length.  When `c` runs in the boundary of
an oriented surface with positive unit normal `ν`, in the direction induced by the orientation,
this is the unit vector tangent to the surface and normal to `c` that points out of the
surface. -/
def edgeConormal (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖cross (deriv c t) (ν (c t))‖⁻¹ • cross (deriv c t) (ν (c t))

/-- The conormal along a periodic curve is periodic. -/
theorem periodic_edgeConormal (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ} (hc : Function.Periodic c T) :
    Function.Periodic (edgeConormal ν c) T := by
  intro t
  have h1 : (fun s : ℝ => c (s + T)) = c := funext fun s => hc s
  have h2 := deriv_comp_add_const c T t
  rw [h1] at h2
  simp only [edgeConormal, ← h2, hc t]

/-- The conormal along a continuously differentiable curve is continuous, if the field `ν` is
continuous and the cross product of the velocity with `ν` vanishes nowhere. -/
theorem continuous_edgeConormal {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : Continuous ν) {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (hne : ∀ t, cross (deriv c t) (ν (c t)) ≠ 0) : Continuous (edgeConormal ν c) := by
  have h1 : ContDiff ℝ 0 (deriv c) := contDiff_zero.2 (hc.continuous_deriv le_rfl)
  have h2 : ContDiff ℝ 0 fun t => ν (c t) := contDiff_zero.2 (hν.comp hc.continuous)
  have h3 : Continuous fun t => cross (deriv c t) (ν (c t)) := (contDiff_cross h1 h2).continuous
  exact (h3.norm.inv₀ fun t => (norm_pos_iff.2 (hne t)).ne').smul h3

/-- The conormal has length one where the cross product of the velocity with `ν` does not
vanish. -/
theorem norm_edgeConormal {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hne : cross (deriv c t) (ν (c t)) ≠ 0) :
    ‖edgeConormal ν c t‖ = 1 := by
  rw [edgeConormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hne).ne']

/-- The conormal is orthogonal to the field `ν`. -/
theorem inner_edgeConormal_self (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : inner ℝ (edgeConormal ν c t) (ν (c t)) = 0 := by
  rw [edgeConormal, inner_smul_left, inner_cross_right, mul_zero]

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsSeifertMatrix.IsOrientedSurface

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The boundary link of an oriented surface lies in the surface. -/
theorem apply_mem (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n) (t : ℝ) :
    L i t ∈ F :=
  IsSurfaceWithEdgeAt.mem (h.2.2.1 _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩)) (Set.mem_iUnion.2 ⟨i, t, rfl⟩)

/-- The positive normal of an oriented surface is orthogonal to the boundary link. -/
theorem inner_deriv_eq_zero (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n) (t : ℝ) :
    inner ℝ (ν (L i t)) (deriv (L i) t) = 0 := by
  have hd : HasDerivAt (fun s : ℝ => L i (t + s)) (deriv (L i) t) 0 := by
    have h1 : HasDerivAt (L i) (deriv (L i) (t + 0)) (t + 0) :=
      ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 := h1.comp_const_add t 0
    simpa using h2
  have := (h.2.2.2.2.2 (fun s => L i (t + s)) _ (fun s _ => h.apply_mem i _)
    hd.hasDerivWithinAt).1
  simpa using this

/-- Along the boundary link of an oriented surface, the cross product of the velocity with the
positive normal does not vanish. -/
theorem cross_deriv_ne_zero (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n) (t : ℝ) :
    cross (deriv (L i) t) (ν (L i t)) ≠ 0 := by
  intro h0
  have h1 := inner_cross_cross (deriv (L i) t) (ν (L i t))
  rw [h0, inner_zero_left, real_inner_comm (ν (L i t)) (deriv (L i) t), h.inner_deriv_eq_zero i t,
    real_inner_self_eq_norm_sq (ν (L i t)), h.2.2.2.2.1 _ (h.apply_mem i t)] at h1
  have h2 : inner ℝ (deriv (L i) t) (deriv (L i) t) = 0 := by linarith
  exact L.deriv_ne_zero i t (inner_self_eq_zero.1 h2)

/-- The conormal along a boundary component of an oriented surface does not point into the
surface: its pairing with the velocity of every curve of the surface that starts on the
component is nonpositive. -/
theorem inner_edgeConormal_nonpos (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n)
    (t : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ F) (h0 : γ 0 = L i t) (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) :
    inner ℝ (edgeConormal ν (L i) t) w ≤ 0 := by
  have h1 := (h.2.2.2.2.2 γ w hγ hw).2 i t h0
  rw [h0] at h1
  rw [edgeConormal, inner_smul_left, inner_cross_eq_neg_det]
  have h2 : 0 < ‖cross (deriv (L i) t) (ν (L i t))‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (h.cross_deriv_ne_zero i t))
  simp only [RCLike.conj_to_real]
  nlinarith

/-- **Turning round the edge of a surface.**  Let `F` be a compact connected oriented surface in
`ℝ³` with oriented boundary the link `L` and positive unit normal field `ν`, and let `e` be the
conormal along the component `L i`: the unit vector normal to `ν` and to the component that points
out of the surface.  For every small enough `ε > 0` the half circle of radius `ε` from
`L i t + ε ν` through `L i t + ε e` to `L i t - ε ν` does not meet `F`. -/
theorem exists_pos_forall_add_smul_notMem (h : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ (i : Fin n) (t θ : ℝ), 0 ≤ Real.sin θ →
      L i t + ε • (Real.cos θ • ν (L i t) + Real.sin θ • edgeConormal ν (L i) t) ∉ F := by
  have hLF := h.apply_mem
  have hne := h.cross_deriv_ne_zero
  have hout := h.inner_edgeConormal_nonpos
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := h
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have hLC : ∀ i t, L i t ∈ L.carrier := fun i t => Set.mem_iUnion.2 ⟨i, t, rfl⟩
  have ho1 : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  -- the three cones
  obtain ⟨δ₁, hδ₁, hcone₁⟩ := exists_pos_forall_add_notMem_of_cone hF hint hedge
    hν.continuous.continuousOn ho1 (κ := 1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, hcone₂⟩ := exists_pos_forall_add_notMem_of_cone hF hint hedge
    (ν := fun p => -ν p) hν.continuous.neg.continuousOn
    (fun γ w hγ hw => by rw [inner_neg_left, ho1 γ w hγ hw, neg_zero]) (κ := 1 / 4) (by norm_num)
  have hδ₃ : ∃ δ₃ > 0, ∀ (i : Fin n) (t : ℝ) (u : EuclideanSpace ℝ (Fin 3)), u ≠ 0 → ‖u‖ < δ₃ →
      1 / 4 * ‖u‖ ≤ inner ℝ (edgeConormal ν (L i) t) u → L i t + u ∉ F := by
    have hi : ∀ i : Fin n, ∃ δ > 0, ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin 3)), u ≠ 0 → ‖u‖ < δ →
        1 / 4 * ‖u‖ ≤ inner ℝ (edgeConormal ν (L i) t) u → L i t + u ∉ F := fun i =>
      exists_pos_forall_add_notMem_of_edge_cone hedge (L.contDiff i).continuous
        (continuous_edgeConormal hν.continuous ((L.contDiff i).of_le (by simp)) (hne i))
        (hLC i) Real.two_pi_pos (L.periodic i) (periodic_edgeConormal ν (L.periodic i))
        (fun t γ w hγ h0 hw => hout i t hγ h0 hw) (by norm_num)
    choose d hd hd' using hi
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty d, (Finset.lt_inf'_iff _).2 fun i _ => hd i,
        fun i t u hu hur => hd' i t u hu
          (lt_of_lt_of_le hur (Finset.inf'_le _ (Finset.mem_univ i)))⟩
  obtain ⟨δ₃, hδ₃, hcone₃⟩ := hδ₃
  refine ⟨min δ₁ (min δ₂ δ₃) / 2, by positivity, ?_⟩
  intro ε hε hε₁ i t θ hθ
  have hεδ : 2 * ε < min δ₁ (min δ₂ δ₃) := by linarith
  set a := ν (L i t) with ha
  set b := edgeConormal ν (L i) t with hb
  have haa : inner ℝ a a = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit _ (hLF i t)]
    norm_num
  have hbn : ‖b‖ = 1 := norm_edgeConormal (hne i t)
  have hbb : inner ℝ b b = 1 := by
    rw [real_inner_self_eq_norm_sq, hbn]
    norm_num
  have hba : inner ℝ b a = 0 := inner_edgeConormal_self ν (L i) t
  have hab : inner ℝ a b = 0 := by rw [real_inner_comm, hba]
  set u := ε • (Real.cos θ • a + Real.sin θ • b) with hu
  have hun : ‖u‖ ≤ 2 * ε := by
    rw [hu, norm_smul, Real.norm_of_nonneg hε.le]
    have h1 : ‖Real.cos θ • a + Real.sin θ • b‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hbn, ha, hunit _ (hLF i t), mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have := Real.abs_cos_le_one θ
      have := Real.abs_sin_le_one θ
      linarith
    nlinarith
  have hau : inner ℝ a u = ε * Real.cos θ := by
    rw [hu, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, haa, hab]
    ring
  have hbu : inner ℝ b u = ε * Real.sin θ := by
    rw [hu, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hbb, hba]
    ring
  have hu0 : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < inner ℝ v u → u ≠ 0 := by
    intro v hv h0
    rw [h0, inner_zero_right] at hv
    exact lt_irrefl _ hv
  have hlt₁ : ‖u‖ < δ₁ := lt_of_le_of_lt hun (lt_of_lt_of_le hεδ (min_le_left _ _))
  have hlt₂ : ‖u‖ < δ₂ :=
    lt_of_le_of_lt hun (lt_of_lt_of_le hεδ ((min_le_right _ _).trans (min_le_left _ _)))
  have hlt₃ : ‖u‖ < δ₃ :=
    lt_of_le_of_lt hun (lt_of_lt_of_le hεδ ((min_le_right _ _).trans (min_le_right _ _)))
  rcases le_or_gt (1 / 2) (Real.cos θ) with hc | hc
  · have h1 : ε / 2 ≤ inner ℝ a u := by rw [hau]; nlinarith
    exact hcone₁ _ (hLF i t) u (hu0 a (by linarith)) hlt₁ (by linarith)
  rcases le_or_gt (Real.cos θ) (-(1 / 2)) with hc' | hc'
  · have h1 : ε / 2 ≤ inner ℝ (-a) u := by rw [inner_neg_left, hau]; nlinarith
    exact hcone₂ _ (hLF i t) u (hu0 (-a) (by linarith)) hlt₂ (by linarith)
  · have hs : 1 / 2 ≤ Real.sin θ := by
      by_contra hlt
      have := Real.sin_sq_add_cos_sq θ
      nlinarith
    have h1 : ε / 2 ≤ inner ℝ b u := by rw [hbu]; nlinarith
    exact hcone₃ i t u (hu0 b (by linarith)) hlt₃ (by linarith)

end IsSeifertMatrix.IsOrientedSurface

/-- **The two push-offs of a boundary curve.**  Let `F` be a compact connected oriented surface in
`ℝ³` with oriented boundary the link `L` and positive unit normal field `ν`.  For every small
enough `s > 0` and every component `L i` of the link, the closed curves `L i + s ν` and
`L i - s ν`, the push-offs of the component to the two sides of the surface, are homotopic in the
complement of the surface: one is turned into the other round the edge of the surface. -/
theorem exists_pos_forall_homotopic_pushOff_component {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hsurf : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (i : Fin n)
      (cp cm : C(Circle, ↥(cutOpen F L.carrier))),
      (∀ t : ℝ, ((cp (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
        L i t + s • ν (L i t)) →
      (∀ t : ℝ, ((cm (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
        L i t - s • ν (L i t)) →
      cp.Homotopic cm := by
  obtain ⟨ε₁, hε₁, hoff⟩ := hsurf.exists_pos_forall_add_smul_notMem
  have hne := hsurf.cross_deriv_ne_zero
  obtain ⟨-, -, hedge, hν, -, -⟩ := hsurf
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  refine ⟨ε₁ / 2, by positivity, fun ε hε hεle i cp cm hcp hcm => ?_⟩
  have hεlt : ε < ε₁ := by linarith
  -- the conormal along the component, as a map of the circle
  let G : C(ℝ, EuclideanSpace ℝ (Fin 3)) := ⟨edgeConormal ν (L i),
    continuous_edgeConormal hν.continuous ((L.contDiff i).of_le (by simp)) (hne i)⟩
  have hGdef : ∀ t, G t = edgeConormal ν (L i) t := fun t => rfl
  have hGper : Function.Periodic G (2 * Real.pi) := fun t => by
    rw [hGdef, hGdef, periodic_edgeConormal ν (L.periodic i) t]
  have hfac : Function.FactorsThrough G Circle.exp := by
    intro a b hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    rw [hm]
    exact hGper.int_mul m b
  let E : C(Circle, EuclideanSpace ℝ (Fin 3)) := Manifold.isQuotientMap_circleExp.lift G hfac
  have hE : ∀ t, E (Circle.exp t) = G t := fun t =>
    ContinuousMap.congr_fun (Manifold.isQuotientMap_circleExp.lift_comp G hfac) t
  -- the component as a map of the circle
  let base : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => (1 / 2 : ℝ) • (((cp z : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) +
      ((cm z : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))), by fun_prop⟩
  have hbase : ∀ t, base (Circle.exp t) = L i t := by
    intro t
    show (1 / 2 : ℝ) • (((cp (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) +
      ((cm (Circle.exp t) : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3))) = L i t
    rw [hcp, hcm]
    module
  have hνc : Continuous ν := hν.continuous
  -- the half turn round the edge
  let H : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => base x.2 + ε • (Real.cos (Real.pi * (x.1 : ℝ)) • ν (base x.2) +
      Real.sin (Real.pi * (x.1 : ℝ)) • E x.2), by fun_prop⟩
  have hH : ∀ x, H x ∉ F := by
    rintro ⟨s, z⟩
    obtain ⟨t, rfl⟩ := Manifold.isQuotientMap_circleExp.surjective z
    show base (Circle.exp t) + ε • (Real.cos (Real.pi * (s : ℝ)) • ν (base (Circle.exp t)) +
      Real.sin (Real.pi * (s : ℝ)) • E (Circle.exp t)) ∉ F
    rw [hbase, hE, hGdef]
    refine hoff ε hε hεlt i t _ (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · exact mul_nonneg Real.pi_pos.le s.2.1
    · nlinarith [Real.pi_pos, s.2.2]
  refine ⟨⟨toCutOpen hCF H hH, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := Manifold.isQuotientMap_circleExp.surjective z
    refine Subtype.ext (Subtype.ext ?_)
    show base (Circle.exp t) + ε • (Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) •
      ν (base (Circle.exp t)) + Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) •
        E (Circle.exp t)) = _
    rw [hbase, hcp]
    simp
  · obtain ⟨t, rfl⟩ := Manifold.isQuotientMap_circleExp.surjective z
    refine Subtype.ext (Subtype.ext ?_)
    show base (Circle.exp t) + ε • (Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) •
      ν (base (Circle.exp t)) + Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) •
        E (Circle.exp t)) = _
    rw [hbase, hcm]
    simp [sub_eq_add_neg]

end Knot

