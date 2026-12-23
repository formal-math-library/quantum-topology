/-
Charts at the points of a simple polyhedron.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.PlanarPoint
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Topology.PiecewiseLinear.Shadow.Embedding

/-!
# Charts of a simple polyhedron

Each point of a simple polyhedron is the image of the centre of a model under a piecewise linear
embedding onto a neighbourhood.  The disc points are the points with a neighbourhood that embeds in
the plane, so that the embedding sees which points near the centre go to disc points.

## Main results

* `FurtherTheory.SimpleComplex.mem_discPoints_iff_isPlanarAt`: the disc points.
* `FurtherTheory.SimpleComplex.exists_chart`: charts at all points.
* `FurtherTheory.SimpleComplex.eventually_segment`: charts are affine near the centre.
* `FurtherTheory.SimpleComplex.exists_punctured`: small neighbourhoods of disc points.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex SpineWitness SpineModel
  SimplePolyhedronSanity

namespace FurtherTheory.SimpleComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X U : Set E} {x : E}

/-- The points of a simple polyhedron with a disc neighbourhood are those with one in the plane. -/
theorem mem_discPoints_iff_isPlanarAt (hX : IsClosedPLSimplePolyhedron X) (x : X) :
    (x : E) ∈ discPoints X ↔ IsPlanarAt x := by
  have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := mem_tripleLine_iff.2 ⟨by simp, by simp⟩
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone := by
    simp only [vertexCone, mem_iUnion]
    exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨N, hN, -, e, he, -⟩ := isSpinePointOfKind_of_isPLPointOfKind (by simp [disc]) hx h
    exact (isPlanarAt_iff e (y := ⟨_, he⟩) hN).2 (isPlanarAt_disc _)
  · exact fun h => ⟨x.2, (hX.2.2 x x.2).resolve_right fun h' => h'.elim
      (not_kind_of_isPlanarAt x.2 h3 h (not_isPlanarAt_tripleLine h3))
      (not_kind_of_isPlanarAt x.2 h4 h (not_isPlanarAt_vertexCone h4))⟩

/-- A piecewise linear embedding is affine on short segments from `0`. -/
theorem eventually_segment {m : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → E} (hf : IsPLEmbeddingOn m f)
    (h0 : (0 : Fin 3 → ℝ) ∈ m) : ∀ᶠ p in 𝓝[m] 0, ∀ t ∈ Icc (0 : ℝ) 1,
      t • p ∈ m ∧ f (t • p) = AffineMap.lineMap (f 0) (f p) t := by
  classical
  obtain ⟨-, K, rfl, -, S, hS, hSK, hpl⟩ := hf
  rw [← hSK] at h0 ⊢
  filter_upwards [eventually_support_subset hS h0, self_mem_nhdsWithin] with p hp hpS t ht
  have hs := (weights_spec hpS).2.2.1
  have hp' := (mem_convexHull_iff hs hpS).2 subset_rfl
  have h0' := (mem_convexHull_iff hs h0).2 hp
  have htp := (convex_convexHull ℝ _).smul_mem_of_zero_mem h0' hp' ht
  obtain ⟨g, hg⟩ := hpl _ hs
  have hg' : ∀ q ∈ convexHull ℝ ((weights S p).support : Set (Fin 3 → ℝ)), f q = g q := fun q hq =>
    hg ⟨q, hSK ▸ S.convexHull_subset_space hs hq⟩ hq
  refine ⟨S.convexHull_subset_space hs htp, ?_⟩
  rw [hg' _ htp, hg' _ h0', hg' _ hp', ← AffineMap.apply_lineMap, AffineMap.lineMap_apply]
  simp

/-- A neighbourhood of a point holds points of each segment from it. -/
theorem exists_segment_mem {Y G : Set E} {p v : E} (hG : G ∈ 𝓝[Y] p)
    (hY : ∀ t ∈ Ioo (0 : ℝ) 1, p + t • v ∈ Y) : ∃ t ∈ Ioo (0 : ℝ) 1, p + t • v ∈ G := by
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]
    infer_instance
  have : Tendsto (fun t : ℝ => p + t • v) (𝓝[Ioo 0 1] 0) (𝓝[Y] p) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun t : ℝ => p + t • v).tendsto 0),
      eventually_mem_nhdsWithin.mono hY⟩
  obtain ⟨t, h, ht⟩ := ((this.eventually hG).and eventually_mem_nhdsWithin).exists
  exact ⟨t, ht, h⟩

/-- A chart at a point of a simple polyhedron: a piecewise linear embedding of one of the three
models that carries neighbourhoods of `0` to neighbourhoods of the point, and points near `0` that
have neighbourhoods in the plane to disc points, and no others. -/
theorem exists_chart (hX : IsClosedPLSimplePolyhedron X) (hx : x ∈ X) :
    ∃ (m : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → E), (m = disc ∨ m = tripleLine ∨ m = vertexCone) ∧
      (0 : Fin 3 → ℝ) ∈ m ∧ IsPLEmbeddingOn m f ∧ f 0 = x ∧ MapsTo f m X ∧
      (∀ U ∈ 𝓝[m] 0, f '' U ∈ 𝓝[X] x) ∧
      ∀ᶠ p in 𝓝[m] 0, ∀ h : p ∈ m, f p ∈ discPoints X ↔ IsPlanarAt (⟨p, h⟩ : m) := by
  have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := mem_tripleLine_iff.2 ⟨by simp, by simp⟩
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone := by
    simp only [vertexCone, mem_iUnion]
    exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩
  obtain ⟨m, hm, h0, f, hf, hf0, hsub, hn⟩ : ∃ m : Set (Fin 3 → ℝ),
      (m = disc ∨ m = tripleLine ∨ m = vertexCone) ∧ (0 : Fin 3 → ℝ) ∈ m ∧
        IsPLPointOfKind X m x := by
    rcases hX.2.2 x hx with h | h | h
    exacts [⟨_, .inl rfl, by simp [disc], h⟩, ⟨_, .inr (.inl rfl), h3, h⟩,
      ⟨_, .inr (.inr rfl), h4, h⟩]
  have hc : IsCompact m := by
    obtain ⟨-, K, rfl, hK⟩ := hf
    exact isCompact_space_of_finite_faces hK.1
  have hmaps : MapsTo f m X := fun p hp => hsub (mem_image_of_mem f hp)
  refine ⟨m, f, hm, h0, hf, hf0, hmaps, fun U hU => ?_, ?_⟩
  · have := image_mem_nhdsWithin_image hc hf.continuousOn hf.1 h0 hU
    rw [hf0] at this
    exact nhdsWithin_le_of_mem hn this
  · have : CompactSpace m := isCompact_iff_compactSpace.1 hc
    let φ : m → X := hmaps.restrict f m X
    have hφ : IsEmbedding φ := (Continuous.isClosedEmbedding
      (hf.continuousOn.mapsToRestrict hmaps) (hmaps.restrict_inj.2 hf.1)).isEmbedding
    have hev : ∀ᶠ p in 𝓝[m] 0, f '' m ∈ 𝓝[X] f p :=
      (hf0 ▸ (hf.continuousOn 0 h0).tendsto_nhdsWithin hmaps :
        Tendsto f (𝓝[m] 0) (𝓝[X] x)).eventually (eventually_eventually_nhdsWithin.2 hn)
    filter_upwards [hev] with p hp hpm
    have hr : Subtype.val '' range φ = f '' m := by
      rw [← range_comp, image_eq_range]
      rfl
    have hφp : range φ ∈ 𝓝 (φ ⟨p, hpm⟩) := mem_nhds_subtype_iff_nhdsWithin.2 (hr ▸ hp)
    exact (mem_discPoints_iff_isPlanarAt hX (φ ⟨p, hpm⟩)).trans (isPlanarAt_apply_iff hφ hφp)

/-- A disc point has small neighbourhoods that are open discs. -/
theorem exists_disc_chart (hx : x ∈ discPoints X) (hU : U ∈ 𝓝[X] x) :
    ∃ g : ℝ × ℝ → E, ∃ ρ > 0, ContinuousOn g (Metric.ball 0 ρ) ∧ InjOn g (Metric.ball 0 ρ) ∧
      g 0 = x ∧ MapsTo g (Metric.ball 0 ρ) (X ∩ U) ∧ g '' Metric.ball 0 ρ ∈ 𝓝[X] x := by
  obtain ⟨-, f, hf, hf0, hsub, hn⟩ := hx
  have hc : IsCompact disc := disc_eq_Icc ▸ isCompact_Icc
  have h0 : (0 : Fin 3 → ℝ) ∈ disc := by simp [disc]
  have hmaps : MapsTo f disc X := fun p hp => hsub (mem_image_of_mem f hp)
  have hf' : Tendsto f (𝓝[disc] 0) (𝓝[X] x) :=
    hf0 ▸ (hf.continuousOn 0 h0).tendsto_nhdsWithin hmaps
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hf' hU)
  let ι : ℝ × ℝ → Fin 3 → ℝ := fun t => ![t.1, t.2, 0]
  have hι : ∀ t, ‖ι t‖ ≤ ‖t‖ := fun t => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    fin_cases i
    exacts [norm_fst_le t, norm_snd_le t, by simp [ι]]
  have hρ : 0 < min ε 1 := lt_min hε one_pos
  have hd : MapsTo ι (Metric.ball 0 (min ε 1)) (Metric.ball 0 ε ∩ disc) := fun t ht => by
    rw [mem_ball_zero_iff, lt_min_iff] at ht
    exact ⟨mem_ball_zero_iff.2 ((hι t).trans_lt ht.1), by simp [ι],
      ((norm_fst_le t).trans_lt ht.2).le, ((norm_snd_le t).trans_lt ht.2).le⟩
  refine ⟨f ∘ ι, min ε 1, hρ, hf.continuousOn.comp (by fun_prop) fun t ht => (hd ht).2,
    fun t ht t' ht' h => ?_, ?_, fun t ht => ⟨hmaps (hd ht).2, hball (hd ht)⟩, ?_⟩
  · have := hf.1 (hd ht).2 (hd ht').2 h
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · show f (ι 0) = x
    rw [show ι 0 = 0 by ext i; fin_cases i <;> rfl, hf0]
  · have := image_mem_nhdsWithin_image hc hf.continuousOn hf.1 h0
      (inter_mem_nhdsWithin disc (Metric.ball_mem_nhds 0 hρ))
    rw [hf0] at this
    refine mem_of_superset (nhdsWithin_le_of_mem hn this) ?_
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    refine ⟨(q 0, q 1), mem_ball_zero_iff.2 ?_, congrArg f ?_⟩
    · exact (max_le (norm_le_pi_norm q 0) (norm_le_pi_norm q 1)).trans_lt (mem_ball_zero_iff.1 hq')
    · ext i
      fin_cases i
      exacts [rfl, rfl, hq.1.symm]

/-- A disc point has small neighbourhoods that it does not cut. -/
theorem exists_punctured (hx : x ∈ discPoints X) (hU : U ∈ 𝓝[X] x) :
    ∃ N ∈ 𝓝[X] x, N ⊆ X ∩ U ∧ IsPreconnected (N \ {x}) := by
  obtain ⟨g, ρ, hρ, hg, hgi, hg0, hm, hn⟩ := exists_disc_chart hx hU
  refine ⟨_, hn, hm.image_subset, ?_⟩
  have h0 : (0 : ℝ × ℝ) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have he : g '' Metric.ball 0 ρ \ {x} = g '' (Metric.ball 0 ρ \ {0}) := by
    rw [hgi.image_sdiff_subset (singleton_subset_iff.2 h0), image_singleton, hg0]
  rw [he]
  refine (PunctureExtension.isPreconnected_ball_diff_center ?_ _ _).image _ (hg.mono sdiff_subset)
  rw [← Module.finrank_eq_rank, Module.finrank_prod]
  norm_num

end FurtherTheory.SimpleComplex
