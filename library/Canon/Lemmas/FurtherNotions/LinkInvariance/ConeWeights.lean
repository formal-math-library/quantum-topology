/-
The cone over the link of a vertex, in barycentric weights.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.SimplicialComplex.StellarPoint
import Mathlib.Data.Finsupp.Pointwise

/-!
# The cone over the link of a vertex

Near a vertex `v` a simplicial complex is the cone with apex `v` over the link of `v`. A point of
the infinite cone is given by nonnegative weights on the vertices of the link, supported on one of
its faces; it stands for the vector `∑ a, c a • (a - v)`.

* `FurtherNotions.LinkInvariance.coneWeights`: the points of the infinite cone over a complex;
  `FurtherNotions.LinkInvariance.offset`: their vectors.
* `FurtherNotions.LinkInvariance.injOn_offset`: the vector of a point of the cone over the link of a
  vertex determines the point.
* `FurtherNotions.LinkInvariance.exists_coneWeights_of_ray`: the directions in which the polyhedron of
  a finite complex begins at a vertex are such vectors.
* `FurtherNotions.LinkInvariance.exists_bijOn_link`: let an abstract complex be given with a position
  for each of its vertices, such that the vectors of the cone over it are, without repetition,
  those of the cone over the link of `w` in a complex `L`, and each of its faces lies with `w` in
  one simplex of `L`. If the vertices are moved along the rays from `w` into the link, the linear
  extension is a bijection of the polyhedra.
-/

open Finsupp Set Geometry Geometry.SimplicialComplex

noncomputable section

namespace FurtherNotions.LinkInvariance

variable {ι E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The points of the infinite cone over the abstract complex `P`: nonnegative weights that vanish
or are supported on a face. -/
def coneWeights (P : PreAbstractSimplicialComplex ι) : Set (ι →₀ ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ (c.support.Nonempty → c.support ∈ P.faces)}

/-- The vector from `w` of a combination of points `φ i`, that is, `∑ i, c i • (φ i - w)`. -/
def offset (w : F) (φ : ι → F) : (ι →₀ ℝ) →ₗ[ℝ] F := linearCombination ℝ fun i => φ i - w

/-- The vector is the difference of the combination of the points and the same multiple of `w`. -/
theorem offset_eq (w : F) (φ : ι → F) (c : ι →₀ ℝ) :
    offset w φ c = linearCombination ℝ φ c - coordSum ι c • w := by
  simp [offset, coordSum, linearCombination_apply, Finsupp.sum, smul_sub, Finset.sum_smul]

/-- The weight at `v` does not contribute to the vector from `v`. -/
theorem offset_erase (v : E) (l : E →₀ ℝ) : offset v id (l.erase v) = offset v id l := by
  conv_rhs => rw [← erase_add_single v l]
  simp [offset]

/-- Nonnegative weights supported on a face are a point of the cone. -/
theorem mem_coneWeights_of_support_subset {P : PreAbstractSimplicialComplex ι} {s : Finset ι}
    (hs : s ∈ P.faces) {c : ι →₀ ℝ} (hc : c.support ⊆ s) (h0 : ∀ i, 0 ≤ c i) :
    c ∈ coneWeights P :=
  ⟨h0, (P.isRelLowerSet_faces hs).2 hc⟩

/-- Nonnegative weights that are not all zero have a positive sum. -/
theorem coordSum_pos {c : ι →₀ ℝ} (h0 : ∀ i, 0 ≤ c i) (hc : c ≠ 0) : 0 < coordSum ι c := by
  rw [coordSum, linearCombination_apply]
  refine Finset.sum_pos (fun i hi => ?_) (support_nonempty_iff.2 hc)
  simpa using (h0 i).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.1 hi))

/-- Some positive factor brings two numbers below `1`. -/
theorem exists_pos_mul_le_one (a b : ℝ) : ∃ r : ℝ, 0 < r ∧ r * a ≤ 1 ∧ r * b ≤ 1 := by
  have hpos : 0 < |a| + |b| + 1 := by positivity
  refine ⟨(|a| + |b| + 1)⁻¹, inv_pos.2 hpos, ?_, ?_⟩ <;>
    rw [inv_mul_le_iff₀ hpos, mul_one] <;>
    linarith [le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b]

/-! ### The beginning of a ray -/

/-- The parameters at which a line lies in a simplex form a closed set. -/
theorem isClosed_setOf_mem_convexHull (s : Finset E) (x u : E) :
    IsClosed {t : ℝ | x + t • u ∈ convexHull ℝ (s : Set E)} := by
  -- the topology of the coordinates with respect to a basis
  let φ : E →ₗ[ℝ] (Module.Basis.ofVectorSpaceIndex ℝ E → ℝ) :=
    lcoeFun ∘ₗ (Module.Basis.ofVectorSpace ℝ E).repr.toLinearMap
  have hφ : Function.Injective φ :=
    DFunLike.coe_injective.comp (Module.Basis.ofVectorSpace ℝ E).repr.injective
  let _ : TopologicalSpace E := TopologicalSpace.induced φ inferInstance
  have hind : Topology.IsInducing φ := ⟨rfl⟩
  have : IsTopologicalAddGroup E := topologicalAddGroup_induced φ
  have : ContinuousSMul ℝ E := hind.continuousSMul continuous_id fun {c x} => map_smul φ c x
  have : T2Space E := Topology.IsEmbedding.t2Space ⟨hind, hφ⟩
  exact (s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).preimage
    (f := fun t : ℝ => x + t • u) (by fun_prop)

/-- If the beginning of a ray lies in the polyhedron of a finite complex, its starting point and
another of its points lie in one simplex. -/
theorem exists_face_of_ray {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {x u : E} {ε : ℝ}
    (hε : 0 < ε) (h : ∀ t ∈ Ioc 0 ε, x + t • u ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
      ∃ t ∈ Ioc 0 ε, x + t • u ∈ convexHull ℝ (s : Set E) := by
  have hC : IsClosed (⋃ s ∈ {s ∈ K.faces | x ∉ convexHull ℝ (s : Set E)},
      {t : ℝ | x + t • u ∈ convexHull ℝ (s : Set E)}) :=
    (hK.sep _).isClosed_biUnion fun s _ => isClosed_setOf_mem_convexHull s x u
  have h0 : (0 : ℝ) ∈ (⋃ s ∈ {s ∈ K.faces | x ∉ convexHull ℝ (s : Set E)},
      {t : ℝ | x + t • u ∈ convexHull ℝ (s : Set E)})ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro s hs h
    exact hs.2 (by simpa using h)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isOpen_compl 0 h0
  have ht : min (δ / 2) ε ∈ Ioc 0 ε := ⟨lt_min (half_pos hδ) hε, min_le_right _ _⟩
  obtain ⟨s, hs, hts⟩ := mem_space_iff.1 (h _ ht)
  refine ⟨s, hs, ?_, _, ht, hts⟩
  by_contra hx
  refine hball (a := min (δ / 2) ε) ?_ (mem_biUnion (x := s) ⟨hs, hx⟩ hts)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

/-! ### The cone over the link of a vertex -/

section Link

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {v : E}

/-- A point of the cone over the link of `v` is supported, with `v`, on a face of the complex, and
gives `v` no weight. -/
theorem exists_face_of_mem_coneWeights (hv : {v} ∈ K.faces) {c : E →₀ ℝ}
    (hc : c ∈ coneWeights (K.link {v}).toPreAbstractSimplicialComplex) :
    (∃ s ∈ K.faces, v ∈ s ∧ c.support ⊆ s) ∧ c v = 0 := by
  rcases c.support.eq_empty_or_nonempty with h | h
  · exact ⟨⟨{v}, hv, Finset.mem_singleton_self v, h ▸ Finset.empty_subset _⟩,
      notMem_support_iff.1 (h ▸ Finset.notMem_empty v)⟩
  · obtain ⟨-, hd, hu⟩ := hc.2 h
    exact ⟨⟨_, hu, Finset.mem_union_left _ (Finset.mem_singleton_self v),
      Finset.subset_union_right⟩, notMem_support_iff.1 (Finset.disjoint_singleton_left.1 hd)⟩

/-- Weights supported on a simplex with vertex `v` give, without the weight at `v`, a point of the
cone over the link of `v`. -/
theorem erase_mem_coneWeights {s : Finset E} (hs : s ∈ K.faces) (hvs : v ∈ s) {l : E →₀ ℝ}
    (hls : l.support ⊆ s) (h0 : ∀ a, 0 ≤ l a) :
    l.erase v ∈ coneWeights (K.link {v}).toPreAbstractSimplicialComplex := by
  have hsub : (l.erase v).support ⊆ s.erase v := by
    rw [Finsupp.support_erase]
    exact Finset.erase_subset_erase v hls
  refine ⟨fun a => ?_, fun hne => ⟨K.down_closed hs (hsub.trans (Finset.erase_subset _ _)) hne,
    Finset.disjoint_singleton_left.2 fun h => Finset.notMem_erase v s (hsub h), ?_⟩⟩
  · rcases eq_or_ne a v with rfl | ha
    · rw [erase_same]
    · rw [erase_ne ha]
      exact h0 a
  · exact K.down_closed hs (Finset.union_subset (Finset.singleton_subset_iff.2 hvs)
      (hsub.trans (Finset.erase_subset _ _))) ⟨v, Finset.mem_union_left _ (by simp)⟩

/-- A small multiple of a point of the cone over the link of `v`, completed by a weight at `v`,
consists of barycentric weights on the complex. -/
theorem smul_add_single_mem_weights (hv : {v} ∈ K.faces) {c : E →₀ ℝ}
    (hc : c ∈ coneWeights (K.link {v}).toPreAbstractSimplicialComplex) {r : ℝ} (hr : 0 ≤ r)
    (hrc : r * coordSum E c ≤ 1) :
    r • c + Finsupp.single v (1 - r * coordSum E c) ∈ weights K.faces := by
  obtain ⟨⟨s, hs, hvs, hcs⟩, -⟩ := exists_face_of_mem_coneWeights hv hc
  refine mem_weights_of_support_subset hs (support_add.trans (Finset.union_subset
    (support_smul.trans hcs) (support_single_subset.trans (Finset.singleton_subset_iff.2 hvs))))
    (fun a => ?_) ?_
  · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, single_apply]
    have := mul_nonneg hr (hc.1 a)
    split <;> linarith
  · change coordSum E _ = 1
    rw [map_add, map_smul, coordSum_single, smul_eq_mul, add_sub_cancel]

omit [DecidableEq E] in
/-- The point with these weights lies on the ray from `v` in the direction of the vector. -/
theorem linearCombination_smul_add_single (v : E) (c : E →₀ ℝ) (r : ℝ) :
    linearCombination ℝ id (r • c + Finsupp.single v (1 - r * coordSum E c)) =
      v + r • offset v id c := by
  rw [map_add, map_smul, linearCombination_single, offset_eq, id]
  module

/-- The vector of a point of the cone over the link of a vertex determines the point. -/
theorem injOn_offset (hv : {v} ∈ K.faces) :
    InjOn (offset v id) (coneWeights (K.link {v}).toPreAbstractSimplicialComplex) := by
  intro c hc d hd h
  obtain ⟨r, hr, hrc, hrd⟩ := exists_pos_mul_le_one (coordSum E c) (coordSum E d)
  have key := K.injOn_weights (smul_add_single_mem_weights hv hc hr.le hrc)
    (smul_add_single_mem_weights hv hd hr.le hrd)
    (by rw [linearCombination_smul_add_single, linearCombination_smul_add_single, h])
  ext a
  rcases eq_or_ne a v with rfl | hav
  · rw [(exists_face_of_mem_coneWeights hv hc).2, (exists_face_of_mem_coneWeights hv hd).2]
  · have := DFunLike.congr_fun key a
    rw [Finsupp.add_apply, Finsupp.add_apply, single_eq_of_ne hav, single_eq_of_ne hav, add_zero,
      add_zero, Finsupp.smul_apply, Finsupp.smul_apply] at this
    exact smul_right_injective ℝ hr.ne' this

/-- A direction in which the polyhedron of a finite complex begins at the vertex `v` is the vector
of a point of the cone over the link of `v`. -/
theorem exists_coneWeights_of_ray (hK : K.faces.Finite) (hv : {v} ∈ K.faces) {u : E} {ε : ℝ}
    (hε : 0 < ε) (h : ∀ t ∈ Ioc 0 ε, v + t • u ∈ K.space) :
    ∃ c ∈ coneWeights (K.link {v}).toPreAbstractSimplicialComplex, offset v id c = u := by
  obtain ⟨s, hs, hvs, t, ht, hts⟩ := exists_face_of_ray hK hε h
  obtain ⟨l, hls, h0, h1, hl⟩ := mem_convexHull_iff_exists_finsupp.1 hts
  refine ⟨(t⁻¹ • l).erase v, erase_mem_coneWeights hs ((K.vertex_mem_convexHull_iff hv hs).1 hvs)
    (support_smul.trans hls) fun a => mul_nonneg (inv_nonneg.2 ht.1.le) (h0 a), ?_⟩
  rw [offset_erase, map_smul, offset_eq, hl, coordSum, h1, one_smul, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ ht.1.ne', one_smul]

end Link

/-! ### Moving vertices into a link -/

/-- **Moving the vertices of a complex into a link.**  Let the abstract complex `P` have its vertex
`i` at `φ i`, each face of `P` lying with `w` in one simplex of `L`, such that the vectors from `w`
of the cone over `P` are all different and are those of the cone over the link of `w`. Moving each
`φ i` along the ray from `w` into the link gives a bijection of the polyhedra. -/
theorem exists_bijOn_link [DecidableEq ι] [DecidableEq F] (P : PreAbstractSimplicialComplex ι)
    (L : SimplicialComplex ℝ F) {w : F} (hw : {w} ∈ L.faces) (φ : ι → F)
    (hinj : InjOn (offset w φ) (coneWeights P))
    (hsurj : ∀ c ∈ coneWeights (L.link {w}).toPreAbstractSimplicialComplex,
      ∃ μ ∈ coneWeights P, offset w φ μ = offset w id c)
    (hface : ∀ t ∈ P.faces, ∃ s ∈ L.faces, w ∈ s ∧ ∀ i ∈ t, φ i ∈ convexHull ℝ (s : Set F)) :
    ∃ ψ : ι → F, BijOn (linearCombination ℝ ψ) (onFinsupp (𝕜 := ℝ) P).space
      (L.link {w}).space := by
  -- the barycentric weights in the link of the moved vertices, and the factors of the moves
  have key : ∀ i, ∃ k : ℝ, 0 < k ∧ ∃ D : F →₀ ℝ, {i} ∈ P.faces → (∀ a, 0 ≤ D a) ∧
      coordSum F D = 1 ∧ offset w id D = k • (φ i - w) ∧
      ∀ s ∈ L.faces, w ∈ s → φ i ∈ convexHull ℝ (s : Set F) → D.support ⊆ s.erase w := by
    intro i
    by_cases hi : {i} ∈ P.faces
    swap
    · exact ⟨1, one_pos, 0, fun h => absurd h hi⟩
    obtain ⟨s, hs, hws, hφ⟩ := hface _ hi
    obtain ⟨l, hls, h0, h1, hl⟩ := mem_convexHull_iff_exists_finsupp.1
      (hφ i (Finset.mem_singleton_self i))
    have hoff : offset w id (l.erase w) = φ i - w := by
      rw [offset_erase, offset_eq, hl, coordSum, h1, one_smul]
    have h0' : ∀ a, 0 ≤ l.erase w a := (erase_mem_coneWeights hs hws hls h0).1
    have hne : l.erase w ≠ 0 := by
      intro h
      rw [h, map_zero] at hoff
      have h1 : Finsupp.single i (1 : ℝ) = 0 := hinj
        (mem_coneWeights_of_support_subset hi support_single_subset
          (single_nonneg.2 zero_le_one : (0 : ι →₀ ℝ) ≤ Finsupp.single i 1))
        (mem_coneWeights_of_support_subset hi (by simp) fun _ => le_rfl)
        (by rw [map_zero, hoff, offset, linearCombination_single, one_smul])
      exact one_ne_zero (single_eq_zero.1 h1)
    have hpos := coordSum_pos h0' hne
    refine ⟨_, inv_pos.2 hpos, (coordSum F (l.erase w))⁻¹ • l.erase w, fun _ =>
      ⟨fun a => mul_nonneg (inv_nonneg.2 hpos.le) (h0' a), ?_, ?_, fun s' hs' hws' hφ' => ?_⟩⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · rw [map_smul, hoff]
    · obtain ⟨l', hls', h0', h1', hl'⟩ := mem_convexHull_iff_exists_finsupp.1 hφ'
      have hll' : l = l' := L.injOn_weights (mem_weights_of_support_subset hs hls h0 h1)
        (mem_weights_of_support_subset hs' hls' h0' h1') (hl.trans hl'.symm)
      refine support_smul.trans ?_
      rw [Finsupp.support_erase, hll']
      exact Finset.erase_subset_erase w hls'
  choose k hk D hD using key
  have hvert : ∀ {μ : ι →₀ ℝ}, μ ∈ coneWeights P → ∀ i ∈ μ.support, {i} ∈ P.faces :=
    fun hμ i hi => (P.isRelLowerSet_faces (hμ.2 ⟨i, hi⟩)).2 (Finset.singleton_subset_iff.2 hi)
      (Finset.singleton_nonempty i)
  -- the weights in the link of a combination of the moved vertices
  have hsum : ∀ μ ∈ coneWeights P, coordSum F (linearCombination ℝ D μ) = coordSum ι μ := by
    intro μ hμ
    rw [linearCombination_apply, map_finsuppSum,
      coordSum_eq_sum (s := μ.support) fun i hi => notMem_support_iff.1 hi]
    refine Finset.sum_congr rfl fun i hi => ?_
    change coordSum F (μ i • D i) = μ i
    rw [map_smul, (hD i (hvert hμ i hi)).2.1, smul_eq_mul, mul_one]
  have hsupp : ∀ {c : ι → ℝ}, (∀ i, 0 < c i) → ∀ μ : ι →₀ ℝ, (c • μ).support = μ.support :=
    fun {c} hc μ => Finset.ext fun i => by
      rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, coe_pointwise_smul, Pi.smul_apply',
        smul_eq_mul, mul_ne_zero_iff_left (hc i).ne']
  have hoffset : ∀ μ ∈ coneWeights P,
      offset w id (linearCombination ℝ D μ) = offset w φ (k • μ) := by
    intro μ hμ
    have hR : offset w φ (k • μ) = ∑ i ∈ μ.support, (k i * μ i) • (φ i - w) := by
      rw [offset, linearCombination_apply, Finsupp.sum, hsupp hk]
      rfl
    rw [hR, linearCombination_apply ℝ μ, map_finsuppSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    change offset w id (μ i • D i) = _
    rw [map_smul, (hD i (hvert hμ i hi)).2.2.1, smul_smul, mul_comm]
  have hscale : ∀ {c : ι → ℝ}, (∀ i, 0 < c i) → ∀ μ ∈ coneWeights P, c • μ ∈ coneWeights P := by
    intro c hc μ hμ
    refine ⟨fun i => ?_, hsupp hc μ ▸ hμ.2⟩
    rw [coe_pointwise_smul]
    exact mul_nonneg (hc i).le (hμ.1 i)
  have hcone : ∀ μ ∈ coneWeights P,
      linearCombination ℝ D μ ∈ coneWeights (L.link {w}).toPreAbstractSimplicialComplex := by
    intro μ hμ
    rcases μ.support.eq_empty_or_nonempty with h | h
    · rw [support_eq_empty.1 h, map_zero]
      exact ⟨fun _ => le_rfl, by simp⟩
    obtain ⟨s, hs, hws, hsφ⟩ := hface _ (hμ.2 h)
    have hsub : (linearCombination ℝ D μ).support ⊆ s.erase w := by
      rw [linearCombination_apply]
      refine support_finsetSum.trans (Finset.biUnion_subset.2 fun i hi => ?_)
      exact support_smul.trans ((hD i (hvert hμ i hi)).2.2.2 s hs hws (hsφ i hi))
    rw [← erase_of_notMem_support fun h => Finset.notMem_erase w s (hsub h)]
    refine erase_mem_coneWeights hs hws (hsub.trans (Finset.erase_subset _ _)) fun a => ?_
    rw [linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hμ.1 i) ((hD i (hvert hμ i hi)).1 a)
  refine ⟨fun i => linearCombination ℝ id (D i), ?_⟩
  have hval : ∀ μ, linearCombination ℝ (fun i => linearCombination ℝ id (D i)) μ =
      linearCombination ℝ id (linearCombination ℝ D μ) := by
    intro μ
    simp only [linearCombination_apply ℝ μ, map_finsuppSum, map_smul]
  have hmem : ∀ μ, μ ∈ (onFinsupp (𝕜 := ℝ) P).space ↔ μ ∈ coneWeights P ∧ coordSum ι μ = 1 := by
    intro μ
    rw [mem_space_onFinsupp_iff_support]
    exact ⟨fun h => ⟨⟨h.1, fun _ => h.2.2⟩, h.2.1⟩,
      fun h => ⟨h.1.1, h.2, h.1.2 (support_nonempty_of_weight_sum h.2)⟩⟩
  have hweights : ∀ c ∈ coneWeights (L.link {w}).toPreAbstractSimplicialComplex,
      coordSum F c = 1 → c ∈ weights (L.link {w}).faces :=
    fun c hc h1 => ⟨hc.2 (support_nonempty_of_weight_sum h1), hc.1, h1⟩
  refine ⟨fun μ hμ => ?_, fun μ hμ ν hν h => ?_, fun z hz => ?_⟩
  · obtain ⟨hμ, h1⟩ := (hmem μ).1 hμ
    exact mem_space_iff_exists_weights.2
      ⟨_, hweights _ (hcone μ hμ) ((hsum μ hμ).trans h1), (hval μ).symm⟩
  · obtain ⟨hμ, hμ1⟩ := (hmem μ).1 hμ
    obtain ⟨hν, hν1⟩ := (hmem ν).1 hν
    rw [hval, hval] at h
    have hD' := (L.link {w}).injOn_weights (hweights _ (hcone μ hμ) ((hsum μ hμ).trans hμ1))
      (hweights _ (hcone ν hν) ((hsum ν hν).trans hν1)) h
    have hk' : k • μ = k • ν := hinj (hscale hk μ hμ) (hscale hk ν hν) (by
      rw [← hoffset μ hμ, ← hoffset ν hν, hD'])
    ext i
    have := DFunLike.congr_fun hk' i
    rw [coe_pointwise_smul, coe_pointwise_smul] at this
    exact mul_left_cancel₀ (hk i).ne' this
  · obtain ⟨c, ⟨hc, h0, h1⟩, rfl⟩ := mem_space_iff_exists_weights.1 hz
    have hc' : c ∈ coneWeights (L.link {w}).toPreAbstractSimplicialComplex := ⟨h0, fun _ => hc⟩
    obtain ⟨ν, hν, hνc⟩ := hsurj c hc'
    have hμ := hscale (fun i => inv_pos.2 (hk i)) ν hν
    have hkμ : k • ((fun i => (k i)⁻¹) • ν) = ν := Finsupp.ext fun i => by
      rw [coe_pointwise_smul, Pi.smul_apply', coe_pointwise_smul, Pi.smul_apply', smul_smul,
        mul_inv_cancel₀ (hk i).ne', one_smul]
    have hDc : linearCombination ℝ D ((fun i => (k i)⁻¹) • ν) = c :=
      injOn_offset hw (hcone _ hμ) hc' (by rw [hoffset _ hμ, hkμ, hνc])
    refine ⟨(fun i => (k i)⁻¹) • ν, (hmem _).2 ⟨hμ, ?_⟩, ?_⟩
    · rw [← hsum _ hμ, hDc]
      exact h1
    · rw [hval, hDc]

end FurtherNotions.LinkInvariance
