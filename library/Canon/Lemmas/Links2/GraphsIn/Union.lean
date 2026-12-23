/-
Two disjoint ribbon graphs of a Hausdorff manifold are drawn together.
-/
import Canon.Lemmas.CGP.Union.Drawing
import Canon.Lemmas.Links2.GraphsIn.Embedding
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# One drawing of two disjoint ribbon graphs

Two drawings in a Hausdorff manifold whose graphs have no common point are put side by side: their
diagrams are shrunk into the two halves of the cube, and their embeddings are restricted to parts of
space with disjoint images.

## Main results

* `Published2.GraphsIn.exists_drawing_union`: the two graphs together have a drawing.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The image in a manifold of a figure of space moved by `σ` is the image of the figure under a map
that agrees near the points of the figure with `σ` followed by the embedding. -/
theorem image_map_eq_of_eventuallyEq {χ ψ : ℝ × ℝ × ℝ → M} {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {F : Figure C} (hσ : Differentiable ℝ σ)
    (hχ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I χ (σ z.1))
    (h : ∀ p ∈ Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1, χ ∘ σ =ᶠ[𝓝 p] ψ) :
    Figure.image I χ (F.map σ) = Figure.image I ψ F := by
  refine Prod.ext ?_ ?_
  · change _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hz' := h z.1 (Or.inl (mem_image_of_mem _ hz))
    have hv : ∀ v : ℝ × ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 v : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I χ (σ z.1) (fderiv ℝ σ z.1 v) := fun v => by
      rw [← mfderiv_comp_apply_of_eq rfl (hχ z hz) (hσ z.1) v, hz'.mfderiv_eq]
      rfl
    exact sigma_tangent_ext hz'.self_of_nhds (Prod.ext (hv _).symm (Prod.ext (hv _).symm rfl))
  · have hw : ∀ w ∈ F.2, χ ∘ σ ∘ w.1 = ψ ∘ w.1 := fun w hw => funext fun q =>
      (h _ (Or.inr (mem_biUnion hw (mem_range_self q)))).self_of_nhds
    ext w
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, hcol, hs⟩
      exact ⟨w₀, hw₀, hcol, hw w₀ hw₀ ▸ hs⟩
    · rintro ⟨w₀, hw₀, hcol, hs⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, hcol, (hw w₀ hw₀).symm ▸ hs⟩

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- The map of space given by a block of positive determinant embeds a neighbourhood of every set.
-/
theorem embedsNear_tube {m : Block} (hm : 0 < m.det) (K : Set (ℝ × ℝ × ℝ)) :
    EmbedsNear (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (Block.tube fun _ => m) K :=
  ⟨univ, isOpen_univ, subset_univ K, (Block.contDiff_tube_const m).contMDiff.contMDiffOn,
    (Block.tube_const_injective hm.ne').injOn, fun p _ => Block.preservesAt_tube_const hm p⟩

/-- The embedding of a drawing, moved with its diagram by a block. -/
theorem embedsNear_chart_comp_tube (P : InManifold.Drawing C o) {m : Block} (hm : 0 < m.det) :
    EmbedsNear (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) o
      (P.chart ∘ Block.tube fun _ => m.inv) (Block.tube (fun _ => m) '' P.diagram.support) := by
  have hinv : 0 < m.inv.det := by
    rw [Block.det_inv hm.ne']
    exact inv_pos.2 hm
  refine EmbedsNear.comp ⟨P.nhd, P.isOpen_nhd, ?_, P.contMDiffOn_chart, P.injOn_chart,
    P.preservesAt_chart⟩ (embedsNear_tube hinv _)
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  rw [Block.tube_inv_tube (P := fun _ => m) fun _ => hm.ne']
  exact P.support_subset_nhd hp

/-- **Two disjoint graphs have one drawing**, in a Hausdorff manifold. -/
theorem exists_drawing_union [T2Space M] (P Q : InManifold.Drawing C o)
    (hd : Disjoint (P.chart '' P.diagram.support) (Q.chart '' Q.diagram.support)) :
    ∃ R : InManifold.Drawing C o,
      R.chart '' R.diagram.support = P.chart '' P.diagram.support ∪ Q.chart '' Q.diagram.support ∧
        R.graph.figure = P.graph.figure ⊔ Q.graph.figure := by
  classical
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Block.shrinkLow (1 / 8) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = Block.shrinkHigh (1 / 8) := ⟨_, rfl⟩
  have hdet : 0 < m.det := hm ▸ Block.det_shrinkLow_pos hδ
  have hdet' : 0 < m'.det := hm' ▸ Block.det_shrinkHigh_pos hδ
  have hlow : ∀ p ∈ openSquare, (m.app p).2 < 1 / 2 := fun p hp =>
    hm ▸ Block.shrinkLow_snd_lt hδ hp
  have hhigh : ∀ p ∈ openSquare, 1 / 2 < (m'.app p).2 := fun p hp =>
    hm' ▸ Block.lt_shrinkHigh_snd hδ hp
  obtain ⟨D, hD⟩ := exists_diagram_juxtapose (X := (Boundary.empty : Boundary C))
    (Y := (Boundary.empty : Boundary C)) P.diagram Q.diagram hdet
    (hm ▸ Block.shrinkLow_mem_openSquare hδ) hdet' (hm' ▸ Block.shrinkHigh_mem_openSquare hδ)
    (fun p hp q hq e => lt_asymm ((congrArg Prod.snd e) ▸ hlow p hp) (hhigh q hq))
    (by simp [Boundary.empty_pts]) (by simp [Boundary.empty_pts])
  have hDs := Diagram.support_eq_of_figure_eq_map_sup P.diagram Q.diagram hdet
    (hm ▸ Block.shrinkLow_mem_openSquare hδ) hdet' (hm' ▸ Block.shrinkHigh_mem_openSquare hδ) D hD
  have hW : IsOpen {q : ℝ × ℝ × ℝ | q.2.1 < 1 / 2} := isOpen_lt continuous_snd.fst continuous_const
  have hW' : IsOpen {q : ℝ × ℝ × ℝ | 1 / 2 < q.2.1} := isOpen_lt continuous_const continuous_snd.fst
  have hK : Block.tube (fun _ => m) '' P.diagram.support ⊆ {q : ℝ × ℝ × ℝ | q.2.1 < 1 / 2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact hlow _ (P.diagram.fst_mem_openSquare_of_mem_support hp)
  have hL : Block.tube (fun _ => m') '' Q.diagram.support ⊆ {q : ℝ × ℝ × ℝ | 1 / 2 < q.2.1} := by
    rintro _ ⟨p, hp, rfl⟩
    exact hhigh _ (Q.diagram.fst_mem_openSquare_of_mem_support hp)
  have e : ∀ p, (P.chart ∘ Block.tube fun _ => m.inv) (Block.tube (fun _ => m) p) = P.chart p :=
    fun p => congrArg P.chart (Block.tube_inv_tube (P := fun _ => m) (fun _ => hdet.ne') p)
  have e' : ∀ p, (Q.chart ∘ Block.tube fun _ => m'.inv) (Block.tube (fun _ => m') p) = Q.chart p :=
    fun p => congrArg Q.chart (Block.tube_inv_tube (P := fun _ => m') (fun _ => hdet'.ne') p)
  have hn : SeparatedNhds
      ((P.chart ∘ Block.tube fun _ => m.inv) '' (Block.tube (fun _ => m) '' P.diagram.support))
      ((Q.chart ∘ Block.tube fun _ => m'.inv) ''
        (Block.tube (fun _ => m') '' Q.diagram.support)) := by
    rw [image_image, image_image, image_congr fun p _ => e p, image_congr fun p _ => e' p]
    exact SeparatedNhds.of_isCompact_isCompact
      (P.diagram.isCompact_support.image_of_continuousOn
        (P.continuousOn_chart.mono P.support_subset_nhd))
      (Q.diagram.isCompact_support.image_of_continuousOn
        (Q.continuousOn_chart.mono Q.support_subset_nhd)) hd
  have hχ := (embedsNear_chart_comp_tube P hdet).piecewise (embedsNear_chart_comp_tube Q hdet') hW
    hW'
    (disjoint_left.2 fun q (hq : q.2.1 < 1 / 2) hq' => lt_asymm hq hq') hK hL hn
  obtain ⟨χ, hχd⟩ : ∃ χ, χ = {q : ℝ × ℝ × ℝ | q.2.1 < 1 / 2}.piecewise
    (P.chart ∘ Block.tube fun _ => m.inv) (Q.chart ∘ Block.tube fun _ => m'.inv) := ⟨_, rfl⟩
  rw [← hχd] at hχ
  have c : ∀ p ∈ P.diagram.support, χ ∘ Block.tube (fun _ => m) =ᶠ[𝓝 p] P.chart := fun p hp => by
    filter_upwards [(hW.preimage (Block.contDiff_tube_const m).continuous).mem_nhds
      (hK (mem_image_of_mem _ hp))] with q hq
    have hq' : Block.tube (fun _ => m) q ∈ {q : ℝ × ℝ × ℝ | q.2.1 < 1 / 2} := hq
    exact (congrFun hχd _).trans ((piecewise_eq_of_mem _ _ _ hq').trans (e q))
  have c' : ∀ p ∈ Q.diagram.support, χ ∘ Block.tube (fun _ => m') =ᶠ[𝓝 p] Q.chart := fun p hp => by
    filter_upwards [(hW'.preimage (Block.contDiff_tube_const m').continuous).mem_nhds
      (hL (mem_image_of_mem _ hp))] with q hq
    have hq' : Block.tube (fun _ => m') q ∉ {q : ℝ × ℝ × ℝ | q.2.1 < 1 / 2} :=
      lt_asymm (show 1 / 2 < (Block.tube (fun _ => m') q).2.1 from hq)
    exact (congrFun hχd _).trans ((piecewise_eq_of_notMem _ _ _ hq').trans (e' q))
  have him : χ '' D.support =
      P.chart '' P.diagram.support ∪ Q.chart '' Q.diagram.support := by
    rw [hDs, image_union, image_image, image_image]
    exact congrArg₂ _ (image_congr fun p hp => (c p hp).self_of_nhds)
      (image_congr fun p hp => (c' p hp).self_of_nhds)
  have hfig : Figure.image I χ D.figure = P.graph.figure ⊔ Q.graph.figure := by
    rw [hD, Figure.image_sup]
    refine congrArg₂ _ (image_map_eq_of_eventuallyEq
      ((Block.contDiff_tube_const m).differentiable (by simp)) (fun z hz => ?_) fun p hp => ?_)
      (image_map_eq_of_eventuallyEq ((Block.contDiff_tube_const m').differentiable (by simp))
        (fun z hz => ?_) fun p hp => ?_)
    · refine hχ.mdifferentiableAt (Or.inl (mem_image_of_mem _ ?_))
      rw [Diagram.support_eq_figure]
      exact Or.inl (mem_image_of_mem _ hz)
    · exact c p (P.diagram.support_eq_figure ▸ hp)
    · refine hχ.mdifferentiableAt (Or.inr (mem_image_of_mem _ ?_))
      rw [Diagram.support_eq_figure]
      exact Or.inl (mem_image_of_mem _ hz)
    · exact c' p (Q.diagram.support_eq_figure ▸ hp)
  obtain ⟨U, hU, hsub, hs, hi, ho⟩ := hχ
  exact ⟨InManifold.Drawing.mk D U χ hU (hDs.trans_subset hsub) hs hi ho, him, hfig⟩

end Published2.GraphsIn
