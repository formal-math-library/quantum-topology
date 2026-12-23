/-
The parts of a composite of cobordisms are isometric to it near given points.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalIsometries

/-!
# Isometric parts of composites

The metric of a composite may be that of its parts near some points.  Then there is an open set
around these points over which the parts are isometric to the composite.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_isIsometry_ofSet`
-/

open Set InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

namespace FurtherProofs.FoamMaps

/-- A map which is an isometry on some open sets is one over the union of their images. -/
private theorem isIsometry_trans_ofSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X X' : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [TopologicalSpace X']
    [OrbifoldSpace I X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I X' n}
    {j : OpenPartialHomeomorph X' X} {κ : Type*} {O : κ → Set X'} {hO : ∀ i, IsOpen (O i)}
    (h : ∀ i, T'.IsIsometry T (j.restrOpen (O i) (hO i))) {V : Set X} (hV : IsOpen V)
    (hj : ∀ x, j x ∈ V ↔ ∃ i, x ∈ O i) : T'.IsIsometry T (j.trans (.ofSet V hV)) := fun x hx => by
  obtain ⟨i, hi⟩ := (hj x).1 hx.2
  obtain ⟨e, he, h1⟩ := h i x ⟨hx.1, hi⟩
  exact ⟨e, he.congr fun y hy => ⟨⟨(he.proj_mem_source hy).1,
    (hj _).2 ⟨i, (he.proj_mem_source hy).2⟩⟩, rfl⟩, h1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [LindelofSpace (ℝ × M)] [T2Space M] [Nonempty M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
  {hY : ∀ i, Convex ℝ (Y.atlas.domain i)} {hZ : ∀ i, Convex ℝ (Z.atlas.domain i)} {ι₁ ι₂ : Type*}
  {q₁ : ι₁ → Bifold X.atlas} {q₂ : ι₂ → Bifold Y.atlas}

/-- **Near some points** the parts of a composite are isometric to it, if they are so at each of
them. -/
theorem Composite.exists_isIsometry_ofSet (h : Composite X Y Z)
    (h₁ : ∀ i, X.metric.IsIsometryAt Z.metric h.isPart_early.map (q₁ i))
    (h₂ : ∀ i, Y.metric.IsIsometryAt Z.metric h.isPart_late.map (q₂ i)) :
    ∃ (V : Set (Bifold Z.atlas)) (hV : IsOpen V),
      (∀ i, Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂) i ∈ V) ∧
      (metricFrame X.metric X.isOriented hX).IsIsometry (metricFrame Z.metric Z.isOriented hZ)
        (h.isPart_early.map.trans (.ofSet V hV)) ∧
      (metricFrame Y.metric Y.isOriented hY).IsIsometry (metricFrame Z.metric Z.isOriented hZ)
        (h.isPart_late.map.trans (.ofSet V hV)) := by
  choose O₁ hO₁ hq₁ hi₁ using fun i => exists_isIsometry_restrOpen Z.isOriented hZ X.isOriented hX
    (h.isPart_early.isPositive Z.metric Z.isOriented hZ X.metric X.isOriented hX) (h₁ i)
  choose O₂ hO₂ hq₂ hi₂ using fun i => exists_isIsometry_restrOpen Z.isOriented hZ Y.isOriented hY
    (h.isPart_late.isPositive Z.metric Z.isOriented hZ Y.metric Y.isOriented hY) (h₂ i)
  have hd (x : Bifold X.atlas) (y : Bifold Y.atlas) : h.isPart_early.map x ≠ h.isPart_late.map y :=
    fun hxy => by
      have h1 : h.early x.1 = h.late y.1 := congrArg Prod.fst hxy
      have h2 : h.early x.1 < h.middle 0 := h.range_early.le (mem_range_self _)
      have h3 : h.middle 0 < h.late y.1 := h.range_late.le (mem_range_self _)
      exact (h2.trans h3).ne h1
  refine ⟨h.isPart_early.map '' (⋃ i, O₁ i) ∪ h.isPart_late.map '' ⋃ i, O₂ i,
    (h.isPart_early.isOpenEmbedding.isOpenMap _ (isOpen_iUnion hO₁)).union
      (h.isPart_late.isOpenEmbedding.isOpenMap _ (isOpen_iUnion hO₂)), ?_,
    isIsometry_trans_ofSet hi₁ _ fun x => ?_, isIsometry_trans_ofSet hi₂ _ fun x => ?_⟩
  · rintro (i | i)
    exacts [.inl (mem_image_of_mem _ (mem_iUnion.2 ⟨i, hq₁ i⟩)),
      .inr (mem_image_of_mem _ (mem_iUnion.2 ⟨i, hq₂ i⟩))]
  · refine ⟨?_, fun hx => .inl (mem_image_of_mem _ (mem_iUnion.2 hx))⟩
    rintro (⟨y, hy, hxy⟩ | ⟨y, -, hxy⟩)
    exacts [mem_iUnion.1 (h.isPart_early.injective hxy ▸ hy), (hd _ _ hxy.symm).elim]
  · refine ⟨?_, fun hx => .inr (mem_image_of_mem _ (mem_iUnion.2 hx))⟩
    rintro (⟨y, -, hxy⟩ | ⟨y, hy, hxy⟩)
    exacts [(hd _ _ hxy).elim, mem_iUnion.1 (h.isPart_late.injective hxy ▸ hy)]

end FurtherProofs.FoamMaps
