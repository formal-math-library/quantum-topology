/-
Graphs of a cobordism that show other expressions in place of pieces of strands.
-/
import Canon.Lemmas.DGGPR.VariationExistence
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Expressions in place of pieces of strands

A graph in a bordism that shows one strand in each of finitely many disjoint cubes has a version
that shows given expressions between two pieces of these strands and is the same outside the
cubes.

## Main definitions

* `FurtherTheory.Orbifold.ShowsIn`: the version that shows given expressions.

## Main results

* `FurtherTheory.Orbifold.exists_showsIn`: it exists.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace FurtherTheory.Orbifold

section Figures

variable {V : Type u} [Category.{v} V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The part in a set of the part in a larger one. -/
theorem part_part_of_subset (F : ManifoldFigure V I M) {K K' : Set M} (h : K ⊆ K') :
    (F.part K').part K = F.part K :=
  Prod.ext (Set.ext fun _ => ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, h hz.2⟩, hz.2⟩⟩)
    (Set.ext fun _ => ⟨fun hw => ⟨hw.1.1, hw.2⟩,
      fun hw => ⟨⟨hw.1, hw.2.mono (inter_subset_inter_right _ h)⟩, hw.2⟩⟩)

/-- A figure is the union of its parts outside a set and in it. -/
theorem part_compl_sup_part (F : ManifoldFigure V I M) (K : Set M) :
    F.part Kᶜ ⊔ F.part K = F := by
  refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.elim And.left And.left, fun hz => ?_⟩)
    (Set.ext fun w => ⟨fun hw => hw.elim And.left And.left, fun hw => ?_⟩)
  · exact (em (z.1 ∈ K)).symm.imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  · let q : unitSquare := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
    exact (em (w.1 q ∈ K)).symm.imp (fun h => ⟨hw, w.1 q, mem_range_self q, h⟩)
      fun h => ⟨hw, w.1 q, mem_range_self q, h⟩

/-- Figures with the same parts in sets that cover `L` have the same part in `L`. -/
theorem part_eq_of_forall {F F' : ManifoldFigure V I M} {L : Set M}
    (h : ∀ x ∈ L, ∃ K : Set M, x ∈ K ∧ F.part K = F'.part K) : F.part L = F'.part L := by
  have key : ∀ {F F' : ManifoldFigure V I M}, (∀ x ∈ L, ∃ K : Set M, x ∈ K ∧
      F.part K = F'.part K) → (F.part L).1 ⊆ (F'.part L).1 ∧ (F.part L).2 ⊆ (F'.part L).2 := by
    intro F F' h
    refine ⟨fun z hz => ?_, fun w hw => ?_⟩
    · obtain ⟨K, hK, e⟩ := h _ hz.2
      exact ⟨((congrArg Prod.fst e).subset ⟨hz.1, hK⟩).1, hz.2⟩
    · obtain ⟨x, hx, hx'⟩ := hw.2
      obtain ⟨K, hK, e⟩ := h x hx'
      exact ⟨((congrArg Prod.snd e).subset ⟨hw.1, x, hx, hK⟩).1, hw.2⟩
  have h' := key h
  have h'' := key fun x hx => (h x hx).imp fun K hK => ⟨hK.1, hK.2.symm⟩
  exact Prod.ext (h'.1.antisymm h''.1) (h'.2.antisymm h''.2)

end Figures

section Column

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {a : C × Bool}

/-- The figure of an expression between two pieces of a strand, in the cube. -/
def threeFigure (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)) :
    Figure C :=
  ((RibbonDiagramB.id _).comp (E.comp (RibbonDiagramB.id _))).figure

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis in a half of the cube. -/
theorem map_squeeze_axisPoints (top : Bool) (T : Set ℝ) :
    Figure.map (squeeze top) ((axisPoints a T, ∅) : Figure C) =
      (axisPoints a ((fun t => (level top + t) / 2) '' T), ∅) := by
  refine Prod.ext ?_ (image_empty _)
  refine image_axisPoints a T (fun t => rfl) fun t => ⟨1, one_pos, 1 / 2, by norm_num,
    fun y w => ?_⟩
  rw [fderiv_squeeze, squeezeL_apply]
  simp [div_eq_inv_mul]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis in the column. -/
theorem map_slab_axisPoints (T : Set ℝ) :
    Figure.map slab ((axisPoints a T, ∅) : Figure C) =
      (axisPoints a ((fun t => 1 / 2 + t / 4) '' T), ∅) := by
  have hs (top : Bool) : Differentiable ℝ (squeeze top) :=
    (contDiff_squeeze top).differentiable (by simp)
  rw [show slab = squeeze true ∘ squeeze false from rfl, ← Figure.map_map (hs false) (hs true),
    map_squeeze_axisPoints, map_squeeze_axisPoints, image_image]
  congr 3
  funext t
  simp [level]
  ring

/-- The figure of an expression between two pieces of a strand consists of the figure in a column
and the rest of the strand. -/
theorem threeFigure_eq
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)) :
    threeFigure E = (axisPoints a (Icc 0 (1 / 4) ∪ {1}), ∅) ⊔ (columnFigure E).map slab := by
  obtain ⟨F, hF⟩ := E.isDrawn
  have hid : (RibbonDiagramB.id (FreeMonoidalCategory.of a)).figure =
      ((axisPoints a (Icc 0 1), ∅) : Figure C) := Prod.ext (cylinder_point a) rfl
  have hcol : columnFigure E = (axisPoints a (Ioc (-1) 0 ∪ Ico 1 2), ∅) ⊔ E.figure := by
    rw [columnFigure_point E F hF, ← hF]
    exact Prod.ext rfl (empty_union _).symm
  rw [threeFigure, RibbonDiagramB.figure_comp_comp, hid, hcol, Figure.map_sup,
    map_squeeze_axisPoints, map_squeeze_axisPoints, map_squeeze_axisPoints, map_slab_axisPoints,
    ← sup_assoc]
  congr 1
  refine Prod.ext ?_ (by simp)
  show _ ∪ _ = _ ∪ _
  rw [← axisPoints_union, ← axisPoints_union, image_image]
  congr 1
  ext t
  simp only [level, if_true, Bool.false_eq_true, if_false, mem_union, mem_image, mem_Icc, mem_Ioc,
    mem_Ico, mem_singleton_iff]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases le_or_gt s (1 / 2) with h | h
      · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
      · exact Or.inr ⟨2 * s - 2, Or.inl ⟨by linarith, by linarith⟩, by ring⟩
    · rcases hs.2.eq_or_lt with rfl | h
      · exact Or.inl (Or.inr (by norm_num))
      · exact Or.inr ⟨1 + s, Or.inr ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ((h | rfl) | ⟨s, hs | hs, rfl⟩)
    · exact Or.inl ⟨2 * t, ⟨by linarith, by linarith⟩, by ring⟩
    · exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
    · exact Or.inl ⟨1 + s / 2, ⟨by linarith, by linarith⟩, by ring⟩
    · exact Or.inr ⟨s - 1, ⟨by linarith, by linarith⟩, by ring⟩

/-- The figure lies in the cube. -/
theorem threeFigure_subset
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)) :
    (∀ z ∈ (threeFigure E).1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ (threeFigure E).2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨F, hF⟩ := ((RibbonDiagramB.id _).comp (E.comp (RibbonDiagramB.id _))).isDrawn
  rw [threeFigure, ← hF]
  exact ⟨F.figure_subset_cube.1, fun w hw q =>
    interior_subset (openCube_subset_interior_cube (F.figure_subset_cube.2 w hw q))⟩

/-- One strand is an expression between two pieces of it. -/
theorem threeFigure_id :
    threeFigure (RibbonDiagramB.id (FreeMonoidalCategory.of a)) =
      (RibbonDiagramB.id (FreeMonoidalCategory.of a)).figure := by
  rw [threeFigure_eq, columnFigure_id_point, map_slab_axisPoints]
  refine Prod.ext ?_ (empty_union _)
  show _ ∪ _ = (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).cylinder.1
  rw [← axisPoints_union, cylinder_point]
  congr 1
  ext t
  simp only [mem_union, mem_image, mem_Icc, mem_Ioo, mem_singleton_iff]
  constructor
  · rintro ((h | rfl) | ⟨s, hs, rfl⟩)
    · exact ⟨h.1, by linarith⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by linarith, by linarith⟩
  · intro h
    rcases le_or_gt t (1 / 4) with h' | h'
    · exact Or.inl (Or.inl ⟨h.1, h'⟩)
    · rcases h.2.eq_or_lt with rfl | h''
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨4 * t - 2, ⟨by linarith, by linarith⟩, by ring⟩

end Column

section Cube

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {β : ℝ × ℝ × ℝ → W.carrier}

/-- The column lies in the cube. -/
theorem slab_mem_Icc {p : ℝ × ℝ × ℝ} (hp : p ∈ column) : slab p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  rw [slab_apply, mem_Icc_space_iff]
  exact ⟨h1, h2, by dsimp only; linarith, by dsimp only; linarith⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A smooth map of space to a bordism that keeps the orientation and is injective on a compact set
is injective near this set. -/
theorem exists_open_injOn (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β)
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves W.orientation β)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hinj : InjOn β K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn β U := by
  obtain ⟨N, hN, hNi⟩ := hinj.exists_mem_nhdsSet hK (fun p _ => hs.continuous.continuousAt)
    fun p _ => by
      obtain ⟨Φ, h, e⟩ := (hp p).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (.of_forall fun q => hs q)
      exact ⟨Φ.source, Φ.open_source.mem_nhds h, (Φ.toPartialEquiv.injOn.congr e.symm)⟩
  obtain ⟨U, hU, hKU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  exact ⟨U, hU, hKU, hNi.mono hUN⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The column of a cube lies in the domain of a chart of space. -/
theorem exists_slab_domain (hβ : IsOrientedCube W.orientation β) :
    ∃ U, IsOpen U ∧ column ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (β ∘ slab) U ∧
      InjOn (β ∘ slab) U ∧ ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt W.orientation (β ∘ slab) p := by
  obtain ⟨hs, hp, -⟩ := hβ.comp_slab
  obtain ⟨U, hU, hcU, hUi⟩ := exists_open_injOn hs hp isCompact_column
    (hβ.2.2.comp ((squeeze_injective true).comp (squeeze_injective false)).injOn
      fun p hp => slab_mem_Icc hp)
  exact ⟨U, hU, hcU, hs.contMDiffOn, hUi, fun p _ => hp p⟩

variable {a : C × Bool}

/-- A figure that shows an expression between two pieces of a strand in a cube consists of the
figure in the column and of a figure that only depends on what is outside the cube. -/
theorem exists_rest (hβ : IsOrientedCube W.orientation β) (F : BordismFigure C W.carrier)
    (hF : ∀ w ∈ F.2, (range w.1 ∩ β '' Icc 0 1).Nonempty → range w.1 ⊆ β '' Icc 0 1) :
    ∃ rest : BordismFigure C W.carrier,
      (∀ z ∈ rest.1, z.1 ∉ (β ∘ slab) '' columnSlab) ∧
      (∀ w ∈ rest.2, ∀ q, w.1 q ∉ (β ∘ slab) '' column) ∧
      ∀ E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a),
        ManifoldFigure.part F (β '' Icc 0 1)ᶜ ⊔ Figure.image (𝓡∂ (2 + 1)) β (threeFigure E) =
          rest ⊔ Figure.image (𝓡∂ (2 + 1)) (β ∘ slab) (columnFigure E) := by
  have hβd : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β :=
    fun p => (hβ.1 p).mdifferentiableAt (by simp)
  have hK : (β ∘ slab) '' column ⊆ β '' Icc 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem β (slab_mem_Icc hp)
  refine ⟨ManifoldFigure.part F (β '' Icc 0 1)ᶜ ⊔
    Figure.image (𝓡∂ (2 + 1)) β (axisPoints a (Icc 0 (1 / 4) ∪ {1}), ∅), ?_, ?_, fun E => ?_⟩
  · rintro _ (hz | ⟨z, ⟨t, ht, x, -, y, -, w, rfl⟩, rfl⟩) h
    · exact hz.2 (hK (image_mono columnSlab_subset_column h))
    · obtain ⟨p, hp, e⟩ := h
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rcases ht with ht | rfl
        exacts [⟨ht.1, by linarith [ht.2]⟩, ⟨zero_le_one, le_rfl⟩]
      have e' := hβ.2.2 (slab_mem_Icc (columnSlab_subset_column hp))
        (mem_Icc_space_iff.2 ⟨by norm_num, by norm_num, ht'⟩) e
      rw [slab_apply] at e'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨-, h1, h2⟩ := hp
      rcases ht with ht | rfl
      · linarith [ht.2]
      · linarith
  · rintro w (hw | ⟨_, hw, -⟩) q h
    · obtain ⟨x, hx, hx'⟩ := hw.2
      exact hx' (hF w hw.1 ⟨w.1 q, mem_range_self q, hK h⟩ hx)
    · exact hw.elim
  · rw [threeFigure_eq, Figure.image_sup, Figure.image_map hβd
      (contDiff_slab.differentiable (by simp)), sup_assoc]

/-- **An expression in place of a strand**, drawn in the same part of space. -/
theorem exists_graph_three (G₀ : CobordismGraph W) (hβ : IsOrientedCube W.orientation β)
    (h₀ : ManifoldFigure.part G₀.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.id (FreeMonoidalCategory.of a)).figure)
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)) :
    ∃ G : CobordismGraph W, G.nhd = G₀.nhd ∧
      ManifoldFigure.part G.figure (β '' Icc 0 1) =
        Figure.image (𝓡∂ (2 + 1)) β (threeFigure E) ∧
      ManifoldFigure.part G.figure (β '' Icc 0 1)ᶜ =
        ManifoldFigure.part G₀.figure (β '' Icc 0 1)ᶜ := by
  have hno : ∀ w ∈ G₀.figure.2, Disjoint (range w.1) (β '' Icc 0 1) := fun w hw => by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro h
    obtain ⟨_, h', -⟩ := (congrArg Prod.snd h₀).subset ⟨hw, h⟩
    exact h'.elim
  obtain ⟨rest, hr₁, hr₂, hr⟩ := exists_rest (a := a) hβ G₀.figure fun w hw h =>
    absurd h (not_nonempty_iff_eq_empty.2 (disjoint_iff_inter_eq_empty.1 (hno w hw)))
  obtain ⟨U, hU, hcU, hs, hinj, hpos⟩ := exists_slab_domain hβ
  obtain ⟨G, hN, hG⟩ := exists_graph_of_id G₀ hU hcU hs hinj hpos hr₁ hr₂
    (by rw [← hr, threeFigure_id, ← h₀, part_compl_sup_part]) E
  rw [← hr] at hG
  obtain ⟨h1, h2⟩ := threeFigure_subset E
  obtain ⟨h, h'⟩ := ManifoldFigure.part_sup
    (F₀ := ManifoldFigure.part G₀.figure (β '' Icc 0 1)ᶜ)
    (F := Figure.image (𝓡∂ (2 + 1)) β (threeFigure E)) (K := β '' Icc 0 1)
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem β (h1 z hz))
    (by
      rintro w ⟨w₀, hw₀, -, hs⟩
      rw [hs.range_eq]
      rintro _ ⟨q, rfl⟩
      exact mem_image_of_mem β (h2 w₀ hw₀ q))
    (fun z hz hz' => absurd hz' hz.2) fun w hw => hno w hw.1
  refine ⟨G, hN, by rw [hG, h], by rw [hG, h', part_part_of_subset _ subset_rfl]⟩

variable {ι : Type*}

/-- The graph `G` shows the expressions `E` in the cubes `β`, between two pieces of the strands
that `G₀` shows there, and is `G₀` outside them. -/
def ShowsIn (G₀ : CobordismGraph W) (β : ι → ℝ × ℝ × ℝ → W.carrier) {a : ι → C × Bool}
    (E : ∀ i, RibbonDiagramB C (FreeMonoidalCategory.of (a i)) (FreeMonoidalCategory.of (a i)))
    (G : CobordismGraph W) : Prop :=
  (∀ i, ManifoldFigure.part G.figure (β i '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) (β i)
    ((RibbonDiagramB.id _).comp ((E i).comp (RibbonDiagramB.id _))).figure) ∧
  ManifoldFigure.part G.figure (⋃ i, β i '' Icc 0 1)ᶜ =
    ManifoldFigure.part G₀.figure (⋃ i, β i '' Icc 0 1)ᶜ

/-- **Expressions in place of strands.** A graph that shows one strand in each of finitely many
disjoint cubes has a version that shows given expressions there, drawn in the same part of space. -/
theorem exists_showsIn [Finite ι] (G₀ : CobordismGraph W) {β : ι → ℝ × ℝ × ℝ → W.carrier}
    (hβ : ∀ i, IsOrientedCube W.orientation (β i))
    (hd : Pairwise (Function.onFun Disjoint fun i => β i '' Icc 0 1)) {a : ι → C × Bool}
    (h₀ : ∀ i, ManifoldFigure.part G₀.figure (β i '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) (β i)
      (RibbonDiagramB.id (FreeMonoidalCategory.of (a i))).figure)
    (E : ∀ i, RibbonDiagramB C (FreeMonoidalCategory.of (a i)) (FreeMonoidalCategory.of (a i))) :
    ∃ G, ShowsIn G₀ β E G ∧ G.nhd = G₀.nhd := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ G : CobordismGraph W, G.nhd = G₀.nhd ∧
      (∀ i ∈ s, ManifoldFigure.part G.figure (β i '' Icc 0 1) =
        Figure.image (𝓡∂ (2 + 1)) (β i) (threeFigure (E i))) ∧
      ∀ L : Set W.carrier, (∀ i ∈ s, Disjoint L (β i '' Icc 0 1)) →
        ManifoldFigure.part G.figure L = ManifoldFigure.part G₀.figure L by
    obtain ⟨G, hN, h, h'⟩ := key Finset.univ
    exact ⟨G, ⟨fun i => h i (Finset.mem_univ i), h' _ fun i _ =>
      disjoint_compl_left_iff_subset.2 (subset_iUnion (fun i => β i '' Icc 0 1) i)⟩, hN⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨G₀, rfl, by simp, fun L _ => rfl⟩
  | insert j s hj ih =>
    obtain ⟨G₁, hN₁, h, h'⟩ := ih
    have hdj : ∀ i ∈ s, Disjoint (β i '' Icc 0 1) (β j '' Icc 0 1) := fun i hi =>
      hd fun e => hj (e ▸ hi)
    obtain ⟨G₂, hN₂, h₁, h₂⟩ := exists_graph_three G₁ (hβ j)
      ((h' _ fun i hi => (hdj i hi).symm).trans (h₀ j)) (E j)
    have hL : ∀ L : Set W.carrier, Disjoint L (β j '' Icc 0 1) →
        ManifoldFigure.part G₂.figure L = ManifoldFigure.part G₁.figure L := fun L hL => by
      rw [← part_part_of_subset _ hL.subset_compl_right, h₂,
        part_part_of_subset _ hL.subset_compl_right]
    refine ⟨G₂, hN₂.trans hN₁, fun i hi => ?_, fun L hL' => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [h₁, (hL _ (hdj i hi)).trans (h i hi)]
    · exact (hL L (hL' j (Finset.mem_insert_self j s))).trans
        (h' L fun i hi => hL' i (Finset.mem_insert_of_mem hi))

end Cube

end FurtherTheory.Orbifold
