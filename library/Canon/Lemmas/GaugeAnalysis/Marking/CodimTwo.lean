/-
Submanifolds of codimension two as level sets of two coordinates.
-/
import Mathlib.Analysis.Calculus.Implicit
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.TopManifold.FlatChart
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Submanifolds of codimension two

A set is a submanifold of codimension two near a point when in a chart it is a level set of a linear
map onto a plane.

## Main results

* `GaugeAnalysis.Marking.isCodimTwoAt_of_chart`, `GaugeAnalysis.Marking.isCodimTwoAt_of_coordinates`: the
  criterion, in a chart to any space and for two coordinates.
* `GaugeAnalysis.Marking.isCodimTwoAt_of_parametrisation`, `GaugeAnalysis.Marking.isCodimTwoAt_chart`: the
  same for a map from Euclidean space and for an orbifold chart.
* `GaugeAnalysis.Marking.exists_chart_of_isCodimTwoAt`: there is such a chart to Euclidean space.
* `GaugeAnalysis.Marking.isCodimTwoAt_prod`: the product with a line.
-/

open scoped Topology
open Set Filter Module InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup G] [Module ℝ G] {M : Type*} [TopologicalSpace M] {V w : Set M} {m : M} {n : ℕ}

/-- A linear map onto a plane is in suitable linear coordinates the projection to the last two. -/
theorem exists_lastTwo {l : F →ₗ[ℝ] G} (hl : Function.Surjective l) (hG : finrank ℝ G = 2) :
    ∃ k, k + 2 = finrank ℝ F ∧ ∃ e : F ≃L[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 2),
      ∀ x, (e x).2 = 0 ↔ l x = 0 := by
  have : FiniteDimensional ℝ G := Module.finite_of_finrank_eq_succ hG
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.ker l)
  let p := (LinearMap.ker l).projectionOnto q hq
  let e₁ : F ≃ₗ[ℝ] LinearMap.ker l × G := LinearMap.equivProdOfSurjectiveOfIsCompl p l
    (by simp [p]) (LinearMap.range_eq_top.2 hl) (by simpa [p] using hq.symm)
  refine ⟨finrank ℝ (LinearMap.ker l), ?_, (e₁.trans
    ((LinearEquiv.ofFinrankEq _ _ (by simp)).prodCongr
      (LinearEquiv.ofFinrankEq _ _ (by simp [hG])))).toContinuousLinearEquiv, fun x => ?_⟩
  · have := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hl, finrank_top, hG] at this
    omega
  · simp [e₁]

/-- **Level sets of two coordinates.** If near `m` the set `w` is a level set of a linear map onto a
plane, in a chart, then it is there a submanifold of codimension two. -/
theorem isCodimTwoAt_of_chart (hF : finrank ℝ F = n) (hG : finrank ℝ G = 2)
    (φ : OpenPartialHomeomorph M F) (hm : m ∈ φ.source) {l : F →ₗ[ℝ] G}
    (hl : Function.Surjective l) (h : ∀ᶠ z in 𝓝 m, z ∈ w ↔ l (φ z) = l (φ m)) (hV : V ∈ 𝓝 m) :
    IsCodimTwoAt n V w m := by
  obtain ⟨k, hk, e, he⟩ := exists_lastTwo hl hG
  obtain ⟨O, hO, hOo, hmO⟩ := eventually_nhds_iff.1 h
  refine ⟨hV, k, hk.trans hF, ?_⟩
  subst hF
  rw [← hk]
  let Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 2))) :=
    (φ.restrOpen O hOo).trans (((Homeomorph.addRight (-φ m)).trans (e.toHomeomorph.trans
      (TopManifold.euclideanAppend k 2))).toOpenPartialHomeomorph)
  have hΦ : ∀ z ∈ Φ.source, z ∈ w ↔ Φ z ∈ TopManifold.coordPlane (k + 2) k := fun z hz => by
    have hzO : z ∈ O := by simpa [Φ] using (show z ∈ φ.source ∩ O by simpa [Φ] using hz).2
    rw [hO z hzO]
    show _ ↔ TopManifold.euclideanAppend k 2 ((e (φ z + -φ m)).1, (e (φ z + -φ m)).2) ∈ _
    rw [TopManifold.euclideanAppend_mem_coordPlane, he, map_add, map_neg, ← sub_eq_add_neg,
      sub_eq_zero]
  refine ⟨Φ, by simpa [Φ] using ⟨hm, hmO⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hzw⟩, rfl⟩
    exact ⟨Φ.map_source hz, (hΦ z hz).1 hzw⟩
  · rintro ⟨hy, hyp⟩
    refine ⟨Φ.symm y, ⟨Φ.map_target hy, (hΦ _ (Φ.map_target hy)).2 ?_⟩, Φ.right_inv hy⟩
    rwa [Φ.right_inv hy]

/-- The same for a map to a plane whose derivative is onto. -/
theorem isCodimTwoAt_of_submersion {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hF : finrank ℝ F = n) (hG : finrank ℝ G = 2) (φ : OpenPartialHomeomorph M F)
    (hm : m ∈ φ.source) {f : F → G} {f' : F →L[ℝ] G} (hf : HasStrictFDerivAt f f' (φ m))
    (hf' : f'.range = ⊤) (h : ∀ᶠ z in 𝓝 m, z ∈ w ↔ f (φ z) = f (φ m)) (hV : V ∈ 𝓝 m) :
    IsCodimTwoAt n V w m := by
  have : FiniteDimensional ℝ G := Module.finite_of_finrank_eq_succ hG
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  have e := f'.toLinearMap.finrank_range_add_finrank_ker
  refine isCodimTwoAt_of_chart (F := G × f'.ker) (l := LinearMap.fst ℝ G f'.ker) ?_ hG
    (φ.trans (hf.implicitToOpenPartialHomeomorph f f' hf'))
    (by simpa [hm] using hf.mem_implicitToOpenPartialHomeomorph_source hf') Prod.fst_surjective
    (by simpa using h) hV
  rw [finrank_prod, ← hF, ← e, show f'.toLinearMap.range = ⊤ from hf', finrank_top]

/-- The same for two coordinates of a chart to Euclidean space. -/
theorem isCodimTwoAt_of_coordinates (φ : OpenPartialHomeomorph M (Coord n)) (hm : m ∈ φ.source)
    {i j : Fin n} (hij : i ≠ j) (h : ∀ᶠ z in 𝓝 m, z ∈ w ↔ φ z i = φ m i ∧ φ z j = φ m j)
    (hV : V ∈ 𝓝 m) : IsCodimTwoAt n V w m := by
  refine isCodimTwoAt_of_chart (G := ℝ × ℝ) (by simp) (by simp) φ hm
    (l := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.prod (EuclideanSpace.proj j).toLinearMap)
    (fun p => ⟨EuclideanSpace.single i p.1 + EuclideanSpace.single j p.2, ?_⟩) ?_ hV
  · simp [hij, hij.symm]
  · filter_upwards [h] with z hz
    simp [hz]

/-- An equation for `w` in a parametrisation, read in the inverse chart. -/
theorem eventually_symm {X Z : Type*} [TopologicalSpace X] (φ : OpenPartialHomeomorph X M) {x : X}
    (hx : x ∈ φ.source) {f : X → Z} (h : ∀ᶠ y in 𝓝 x, φ y ∈ w ↔ f y = f x) :
    ∀ᶠ z in 𝓝 (φ x), z ∈ w ↔ f (φ.symm z) = f (φ.symm (φ x)) := by
  have hc := φ.symm.continuousAt (φ.map_source hx)
  rw [ContinuousAt, φ.left_inv hx] at hc
  rw [φ.left_inv hx]
  filter_upwards [hc.eventually h, φ.open_target.mem_nhds (φ.map_source hx)] with z hz hzt
  rwa [φ.right_inv hzt] at hz

/-- The same for two coordinates of a map from Euclidean space. -/
theorem isCodimTwoAt_of_parametrisation (φ : OpenPartialHomeomorph (Coord n) M) {x : Coord n}
    (hx : x ∈ φ.source) {i j : Fin n} (hij : i ≠ j)
    (h : ∀ᶠ y in 𝓝 x, φ y ∈ w ↔ y i = x i ∧ y j = x j) (hV : V ∈ 𝓝 (φ x)) :
    IsCodimTwoAt n V w (φ x) :=
  isCodimTwoAt_of_coordinates φ.symm (φ.map_source hx) hij (by
    simpa using eventually_symm φ hx (f := fun y => (y i, y j)) (by simpa using h)) hV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A chart is injective near each free point. -/
theorem exists_injOn_chart {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) :
    ∃ W ∈ 𝓝 x, InjOn (A.chart i) (W ∩ A.domain i) := by
  have hfin : ((signGroup (A.axes i)) \ {1}).Finite := Set.toFinite _
  have hcont : ∀ s : Fin n → ℤˣ, Continuous (signAct s) := fun s => by
    unfold signAct
    fun_prop
  have hex : ∀ s ∈ (signGroup (A.axes i)) \ {1}, ∃ W ∈ 𝓝 x, ∀ y ∈ W, signAct s y ∉ W := by
    intro s hs
    have hne : signAct s x ≠ x := fun h => hs.2 (hx.2 s hs.1 h)
    obtain ⟨O₁, O₂, h₁, h₂, m₁, m₂, hd⟩ := t2_separation hne
    refine ⟨O₂ ∩ signAct s ⁻¹' O₁, inter_mem (h₂.mem_nhds m₂)
      ((hcont s).continuousAt.preimage_mem_nhds (h₁.mem_nhds m₁)), fun y hy hy' => ?_⟩
    exact Set.disjoint_left.1 hd hy.2 hy'.1
  choose! W hW hWs using hex
  refine ⟨⋂ s ∈ (signGroup (A.axes i)) \ {1}, W s, (biInter_mem hfin).2 hW, ?_⟩
  rintro y ⟨hy, hyd⟩ y' ⟨hy', hyd'⟩ he
  obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i y hyd y' hyd').1 he
  by_cases h1 : s = 1
  · ext k
    simp [h1, signAct]
  · exact absurd (mem_iInter₂.1 hy' s ⟨hs, h1⟩) (hWs s ⟨hs, h1⟩ y (mem_iInter₂.1 hy s ⟨hs, h1⟩))

/-- A chart is a homeomorphism near each free point. -/
theorem exists_openPartialHomeomorph_chart {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) :
    ∃ φ : OpenPartialHomeomorph (Coord n) M, x ∈ φ.source ∧ φ = A.chart i := by
  obtain ⟨W, hW, hinj⟩ := exists_injOn_chart hx
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hW ((A.isOpen_domain i).mem_nhds hx.1))
  have hopen : IsOpenMap (O.domRestrict (A.chart i)) := fun Z hZ => by
    rw [show O.domRestrict (A.chart i) = A.chart i ∘ (↑) from rfl, image_comp]
    exact A.isOpen_image i _ (hOo.isOpenMap_subtype_val Z hZ) (by
      rintro _ ⟨y, -, rfl⟩
      exact (hO y.2).2)
  exact ⟨.ofContinuousOpenRestrict (hinj.mono hO).toPartialEquiv
    ((A.continuousOn_chart i).mono fun y hy => (hO hy).2) hopen hOo, hxO, rfl⟩

/-- The same for a map on an orbifold chart whose derivative is onto a plane. -/
theorem isCodimTwoAt_chart_of_submersion {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hG : finrank ℝ G = 2) {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    {f : Coord n → G} {f' : Coord n →L[ℝ] G} (hf : HasStrictFDerivAt f f' x) (hf' : f'.range = ⊤)
    (h : ∀ᶠ y in 𝓝 x, A.chart i y ∈ w ↔ f y = f x) (hV : V ∈ 𝓝 (A.chart i x)) :
    IsCodimTwoAt n V w (A.chart i x) := by
  obtain ⟨φ, hφ, e⟩ := exists_openPartialHomeomorph_chart hx
  rw [← e] at h hV ⊢
  exact isCodimTwoAt_of_submersion (by simp) hG φ.symm (φ.map_source hφ) (by rwa [φ.left_inv hφ])
    hf' (eventually_symm φ hφ h) hV

/-- The same for two coordinates of an orbifold chart. -/
theorem isCodimTwoAt_chart {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) {a b : Fin n}
    (hab : a ≠ b) (h : ∀ᶠ y in 𝓝 x, A.chart i y ∈ w ↔ y a = x a ∧ y b = x b)
    (hV : V ∈ 𝓝 (A.chart i x)) : IsCodimTwoAt n V w (A.chart i x) := by
  obtain ⟨φ, hφ, e⟩ := exists_openPartialHomeomorph_chart hx
  rw [← e] at h hV ⊢
  exact isCodimTwoAt_of_parametrisation φ hφ hab h hV

/-- **The chart of a submanifold.** Near a point where `w` is a submanifold of codimension two there
is a chart to Euclidean space in which `w` is given by two linear equations. -/
theorem exists_chart_of_isCodimTwoAt (h : IsCodimTwoAt n V w m) :
    ∃ (φ : OpenPartialHomeomorph M (Coord n)) (l : Coord n →ₗ[ℝ] Fin 2 → ℝ), m ∈ φ.source ∧
      Function.Surjective l ∧ ∀ z ∈ φ.source, z ∈ w ↔ l (φ z) = 0 := by
  obtain ⟨-, k, rfl, Φ, hm, hΦ⟩ := h
  refine ⟨Φ, LinearMap.pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).toLinearMap, hm,
    fun v => ⟨TopManifold.euclideanAppend k 2 (0, WithLp.toLp 2 v), funext fun j => ?_⟩,
    fun z hz => ?_⟩
  · simp [TopManifold.euclideanAppend_apply]
  · have e : z ∈ w ↔ Φ z ∈ TopManifold.coordPlane (k + 2) k := by
      refine ⟨fun hw => (hΦ.subset (mem_image_of_mem _ ⟨hz, hw⟩)).2, fun hw => ?_⟩
      obtain ⟨z', ⟨hz', hw'⟩, e⟩ := hΦ.superset ⟨Φ.map_source hz, hw⟩
      rwa [← Φ.injOn hz' hz e]
    obtain ⟨⟨a, b⟩, hab⟩ := (TopManifold.euclideanAppend k 2).surjective (Φ z)
    rw [e, ← hab, TopManifold.euclideanAppend_mem_coordPlane]
    constructor
    · rintro rfl
      exact funext fun j => by simp [TopManifold.euclideanAppend_apply]
    · exact fun h => by
        ext j
        simpa [TopManifold.euclideanAppend_apply] using congrFun h j

/-- A submanifold of codimension two meets an open subspace in one. -/
theorem isCodimTwoAt_preimage {M' : Type*} [TopologicalSpace M'] {f : M' → M}
    (hf : Topology.IsOpenEmbedding f) {m : M'} (h : IsCodimTwoAt n V w (f m)) (hm : f m ∈ w)
    {V' : Set M'} (hV : V' ∈ 𝓝 m) : IsCodimTwoAt n V' (f ⁻¹' w) m := by
  have : Nonempty M' := ⟨m⟩
  obtain ⟨φ, l, hφ, hl, hw⟩ := exists_chart_of_isCodimTwoAt h
  refine isCodimTwoAt_of_chart (by simp) (by simp) ((hf.toOpenPartialHomeomorph f).trans φ)
    (by simpa using hφ) hl ?_ hV
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ)]
    with z hz
  simp [hw _ hz, (hw _ hφ).1 hm]

/-- The product with a line keeps submanifolds of codimension two. -/
theorem isCodimTwoAt_prod (h : IsCodimTwoAt n V w m) (hm : m ∈ w) (t : ℝ) {V' : Set (ℝ × M)}
    (hV : univ ×ˢ V ⊆ V') : IsCodimTwoAt (n + 1) V' (univ ×ˢ w) (t, m) := by
  obtain ⟨φ, l, hφ, hl, hw⟩ := exists_chart_of_isCodimTwoAt h
  refine isCodimTwoAt_of_chart (F := ℝ × Coord n) (by simp [add_comm]) (by simp)
    ((OpenPartialHomeomorph.refl ℝ).prod φ) (by simpa using hφ) (l := l ∘ₗ LinearMap.snd ℝ _ _)
    (hl.comp Prod.snd_surjective) ?_
    (mem_of_superset (prod_mem_nhds univ_mem h.1) hV)
  filter_upwards [prod_mem_nhds univ_mem (φ.open_source.mem_nhds hφ)] with z hz
  simp [hw _ hz.2, (hw _ hφ).1 hm]

end GaugeAnalysis.Marking
