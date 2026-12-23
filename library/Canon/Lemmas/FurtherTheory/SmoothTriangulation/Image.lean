/-
A closed manifold that is the injective image of a polyhedron is triangulated.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Complex
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.LocalGraph

/-!
# Triangulations from expanding maps of polyhedra

Let `e` embed a closed manifold in a vector space `F`, and let `h` be a map of class `C¹` of `ℝ^q`
to `F` that does not contract distances on the polyhedron of a finite complex by more than a
constant factor and carries this polyhedron onto the manifold.  Then the complex triangulates the
manifold, and the triangulation is of class `C¹`.

## Main results

* `FurtherTheory.SmoothTriangulation.contMDiffOn_of_comp`: a map into the manifold is of class
  `C¹` if it is so after the embedding.
* `FurtherTheory.SmoothTriangulation.exists_isOfClass_of_image`: the triangulation.
-/

open Set Filter Manifold Topology AbstractSimplicialComplex
open scoped ContDiff

namespace FurtherTheory.SmoothTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A continuous map of a subset of a vector space into the manifold is of class `C¹` if it is so
after an immersion of the manifold in a vector space. -/
theorem contMDiffOn_of_comp {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) e x)) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : G → M} {S : Set G} (hf : ContinuousOn f S)
    (h : ContDiffOn ℝ 1 (fun y => e (f y)) S) : ContMDiffOn 𝓘(ℝ, G) I 1 f S := by
  intro y hy
  obtain ⟨π, -, Ψ, -, hxΨ, hΨ, hΨe, hsymm⟩ := exists_linear_chart he (f y) (hinj (f y))
  refine contMDiffWithinAt_iff_target.2 ⟨hf y hy, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
  have hc : ContinuousWithinAt (extChartAt I (f y) ∘ f) S y :=
    (continuousAt_extChartAt (f y)).comp_continuousWithinAt (hf y hy)
  have hy' : π (e (f y)) ∈ Ψ.target := by
    have h := Ψ.map_source hxΨ
    rwa [hΨe, extChartAt_to_inv] at h
  have h1 : ContDiffWithinAt ℝ 1 (fun z => Ψ.symm (π (e (f z)))) S y :=
    ContDiffAt.comp_contDiffWithinAt (g := Ψ.symm) y
      (hsymm.contDiffAt (Ψ.open_target.mem_nhds hy'))
      (π.contDiff.contDiffAt.comp_contDiffWithinAt y (h y hy))
  have key : ∀ z, extChartAt I (f y) (f z) ∈ Ψ.source → f z ∈ (extChartAt I (f y)).source →
      extChartAt I (f y) (f z) = Ψ.symm (π (e (f z))) := fun z hz hz' => by
    rw [← Ψ.left_inv hz, hΨe, (extChartAt I (f y)).left_inv hz']
  refine h1.congr_of_eventuallyEq ?_ (key y hxΨ (mem_extChartAt_source _))
  filter_upwards [hc.eventually (Ψ.open_source.mem_nhds hxΨ),
    (hf y hy).eventually (extChartAt_source_mem_nhds (I := I) (f y))] with z hz hz'
  exact key z hz hz'

omit [FiniteDimensional ℝ F] in
/-- If a strictly differentiable map does not contract, by more than the factor `c`, short
segments in the direction `u` near a point, then neither does its differential. -/
theorem le_norm_of_expanding {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {h : G → F}
    {D : G →L[ℝ] F} {a : G} (hD : HasStrictFDerivAt h D a) {c : ℝ} {u : G} {x x' : ℝ → G}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 a)) (hx' : Tendsto x' (𝓝[>] 0) (𝓝 a))
    (hu : ∀ᶠ t in 𝓝[>] 0, x t - x' t = t • u)
    (hc : ∀ᶠ t in 𝓝[>] 0, c * ‖x t - x' t‖ ≤ ‖h (x t) - h (x' t)‖) : c * ‖u‖ ≤ ‖D u‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := (hx.prodMk_nhds hx').eventually
    (hD.isLittleO.bound (c := ε / (‖u‖ + 1)) (by positivity))
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, ht2, ht3⟩ := (h0.and (h1.and (hu.and hc))).exists
  simp only [ht2, map_smul, norm_smul, Real.norm_of_nonneg ht.le] at ht1 ht3
  have h2 : ‖h (x t) - h (x' t)‖ ≤ ε / (‖u‖ + 1) * (t * ‖u‖) + t * ‖D u‖ := by
    have := norm_le_norm_add_norm_sub (t • D u) (h (x t) - h (x' t))
    rw [norm_smul, Real.norm_of_nonneg ht.le, norm_sub_rev (t • D u)] at this
    linarith
  have h3 : t * (c * ‖u‖) ≤ t * (‖D u‖ + ε * (‖u‖ / (‖u‖ + 1))) := by
    calc t * (c * ‖u‖) = c * (t * ‖u‖) := by ring
      _ ≤ _ := ht3.trans h2
      _ = _ := by ring
  refine (le_of_mul_le_mul_left h3 ht).trans ?_
  have h4 : ‖u‖ / (‖u‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  nlinarith

/-- **A closed manifold that is the image of a polyhedron is triangulated.**  If a map `h` of
class `C¹` is expanding on the polyhedron of a finite complex and carries it onto the manifold
embedded by `e`, the complex triangulates the manifold, and the triangulation is of class `C¹`. -/
theorem exists_isOfClass_of_image {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hemb : IsEmbedding e) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) e x)) {q : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin q → ℝ)) (hK : K.faces.Finite) {h : (Fin q → ℝ) → F}
    (hh : ContDiff ℝ 1 h) {c : ℝ} (hc : 0 < c)
    (hexp : ∀ x ∈ K.space, ∀ y ∈ K.space, c * ‖x - y‖ ≤ ‖h x - h y‖)
    (himage : h '' K.space = range e) : ∃ T : TriangulationB M, T.IsOfClass I 1 := by
  classical
  have hinjK : InjOn h K.space := fun x hx y hy hxy => by
    have := hexp x hx y hy
    rw [hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (x - y)])
      (norm_nonneg _)))
  -- the homeomorphism of the polyhedron with the manifold
  have hex : ∀ x : K.space, ∃ m, e m = h x := fun x =>
    (himage ▸ mem_image_of_mem h x.2 : h x ∈ range e)
  choose f hf using hex
  have hfb : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (hinjK x.2 y.2 ?_), fun m => ?_⟩
    · rw [← hf, ← hf, hxy]
    · obtain ⟨x, hx, hxm⟩ : e m ∈ h '' K.space := himage ▸ mem_range_self m
      exact ⟨⟨x, hx⟩, hemb.injective ((hf _).trans hxm)⟩
  have hfc : Continuous f := hemb.continuous_iff.2 (by
    rw [show e ∘ f = fun x : K.space => h x from funext hf]
    exact hh.continuous.comp continuous_subtype_val)
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  have : T2Space M := hemb.t2Space
  obtain ⟨T, p, hp, hT⟩ := exists_triangulation_of_space K hK
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc)
  refine ⟨T, le_rfl, fun s hs => ?_⟩
  let Φ : (Fin T.numVertices → ℝ) →L[ℝ] (Fin q → ℝ) :=
    (Fintype.linearCombination ℝ p).toContinuousLinearMap
  have hmem : ∀ y ∈ closedFace s, Φ y ∈ K.space := fun y hy =>
    (hT ⟨y, closedFace_subset_realization T.complex hs hy⟩).1
  obtain ⟨i₀, hi₀⟩ := T.nonempty_of_mem s hs
  let g : (Fin T.numVertices → ℝ) → M := fun y =>
    if hy : Φ y ∈ K.space then f ⟨Φ y, hy⟩ else T.toHomeomorph (T.complex.vertex i₀)
  have hg : ∀ y ∈ closedFace s, e (g y) = h (Φ y) := fun y hy => by
    simp only [g, dif_pos (hmem y hy), hf]
  have hhΦ : ContDiff ℝ 1 fun y => h (Φ y) := hh.comp Φ.contDiff
  refine ⟨g, fun y hy => ?_, contMDiffOn_of_comp he hinj ?_ (hhΦ.contDiffOn.congr hg), ?_⟩
  · obtain ⟨hy', hTy⟩ := hT y
    rw [hTy]
    exact dif_pos hy'
  · exact hemb.isInducing.continuousOn_iff.2 (hhΦ.continuous.continuousOn.congr hg)
  intro y hy L hL v hvs hv0 hLv
  -- both ways to differentiate the map to the vector space agree on the face
  have hD : HasStrictFDerivAt h (fderiv ℝ h (Φ y)) (Φ y) :=
    hh.contDiffAt.hasStrictFDerivAt one_ne_zero
  let L' : (Fin T.numVertices → ℝ) →L[ℝ] E := L
  let A : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) e (g y)
  have h1 : HasFDerivWithinAt (fun z => e (g z)) (A.comp L') (closedFace s) y :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (((he.mdifferentiable (by simp)) (g y)).hasMFDerivAt.comp_hasMFDerivWithinAt y hL)
  have h2 : HasFDerivWithinAt (fun z => e (g z)) ((fderiv ℝ h (Φ y)).comp Φ) (closedFace s) y :=
    (hD.hasFDerivAt.comp y Φ.hasFDerivAt).hasFDerivWithinAt.congr hg (hg y hy)
  have h3 : ∀ z ∈ closedFace s, A (L' (z - y)) = fderiv ℝ h (Φ y) (Φ (z - y)) := fun z hz => by
    have ht : z - y ∈ tangentConeAt ℝ (closedFace s) y :=
      mem_tangentConeAt_of_segment_subset ((convex_closedFace s).segment_subset hy hz)
    exact h1.unique_on h2 ht
  -- two points of the face that differ by a multiple of `v`
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
  let b : Fin T.numVertices → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hb1 : ∑ i, b i = 1 := by
    simp [b, hcard.ne']
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, |δ * v i| ≤ (s.card : ℝ)⁻¹ := by
    refine ⟨(s.card : ℝ)⁻¹ / (‖v‖ + 1), by positivity, fun i => ?_⟩
    have hvi : |v i| ≤ ‖v‖ + 1 := (norm_le_pi_norm v i).trans (by linarith)
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
  have hb : b ∈ closedFace s := ⟨⟨fun i => by simp only [b]; split_ifs <;> positivity, hb1⟩,
    fun i hi => if_neg hi⟩
  have hbv : b + δ • v ∈ closedFace s := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [b, hi, hvs i hi]⟩
    · by_cases hi : i ∈ s
      · have := (abs_le.1 (hδv i)).1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b, if_pos hi]
        linarith
      · simp [b, hi, hvs i hi]
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, hb1, ← Finset.smul_sum, hv0,
        smul_zero, add_zero]
  have hLv' : L' v = 0 := hLv
  have hDv : fderiv ℝ h (Φ y) (Φ (δ • v)) = 0 := by
    have e1 := h3 _ hbv
    rw [add_sub_right_comm, map_add, map_add, map_add, map_add, h3 _ hb, map_smul L', hLv',
      smul_zero, map_zero, add_zero] at e1
    exact (left_eq_add.1 e1)
  -- the map does not contract segments in the direction `v`
  have hpath : ∀ z : Fin T.numVertices → ℝ,
      Tendsto (fun t : ℝ => Φ (y + t • (z - y))) (𝓝[>] 0) (𝓝 (Φ y)) := fun z => by
    have hc : Continuous fun t : ℝ => Φ (y + t • (z - y)) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hmemp : ∀ z ∈ closedFace s, ∀ t ∈ Ioo (0 : ℝ) 1, Φ (y + t • (z - y)) ∈ K.space :=
    fun z hz t ht => hmem _ ((convex_closedFace s).add_smul_sub_mem hy hz ⟨ht.1.le, ht.2.le⟩)
  have hle := le_norm_of_expanding hD (c := c) (hpath (b + δ • v)) (hpath b) (u := Φ (δ • v))
    (Eventually.of_forall fun t => by
      rw [← map_sub, ← map_smul]
      congr 1
      module)
    (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact hexp _ (hmemp _ hbv t ht) _ (hmemp _ hb t ht))
  rw [hDv, norm_zero] at hle
  have hΦv : Φ v = 0 := by
    have h0 : ‖Φ (δ • v)‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (Φ (δ • v))])
      (norm_nonneg _)
    rw [norm_eq_zero, map_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left hδ.ne'
  -- so `v` is zero, the vertices of the simplex being affinely independent
  have hind := affineIndependent_iff.1 (hp s hs) Finset.univ (fun i => v i)
    (by rw [Finset.sum_coe_sort s fun i => v i, ← hv0]
        exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hvs i hi)
    (by rw [Finset.sum_coe_sort s fun i => v i • p i]
        refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).trans ?_
        · rw [hvs i hi, zero_smul]
        · rw [← hΦv]
          exact (Fintype.linearCombination_apply ℝ p v).symm)
  funext i
  by_cases hi : i ∈ s
  · exact hind ⟨i, hi⟩ (Finset.mem_univ _)
  · exact hvs i hi

end FurtherTheory.SmoothTriangulation
