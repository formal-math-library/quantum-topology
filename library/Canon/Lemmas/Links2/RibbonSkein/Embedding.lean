/-
Embeddings carry isotopic ribbon graphs to isotopic ribbon graphs, and skein relations to skein
relations.
-/
import Canon.Lemmas.Links2.Manifold.FollowPiece
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph
import Canon.Published2.RibbonSkein.GraphImage

/-!
# Ribbon graphs and embeddings

Let `φ : M → M'` be an orientation-preserving embedding of oriented manifolds.  An ambient isotopy
of `M` need not extend to `M'`, and it may move all of `M`.  But it moves a drawing of a ribbon
graph through drawings, and graphs with a smooth family of drawings in a Hausdorff manifold are
isotopic.

## Main results

* `RibbonSkein.EmbeddedRibbonGraph.isotopic_graph_of_family`: drawings that depend smoothly on a
  real parameter draw isotopic graphs.
* `Published2.RibbonSkein.isotopic_graphImage`: isotopic graphs have isotopic images.
* `Published2.RibbonSkein.isRelationInstance_graphImage`: the image of an instance of the skein
  relation is such an instance.
-/

universe v u

open CategoryTheory Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The image of a figure depends only on the germ of the map along the figure. -/
theorem Figure.image_congr {ψ ψ' : ℝ × ℝ × ℝ → M} {F : Figure C}
    (h1 : ∀ z ∈ F.1, ψ =ᶠ[𝓝 z.1] ψ') (h2 : ∀ w ∈ F.2, ψ ∘ w.1 = ψ' ∘ w.1) :
    Figure.image I ψ F = Figure.image I ψ' F := by
  refine Prod.ext (Set.image_congr fun z hz => ?_) ?_
  · have hd (v : ℝ × ℝ × ℝ) : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 v : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' z.1 v := DFunLike.congr_fun (h1 z hz).mfderiv_eq v
    exact sigma_tangent_ext (h1 z hz).eq_of_nhds
      (Prod.ext (hd z.2.1) (Prod.ext (hd z.2.2.1) rfl))
  · ext w
    exact exists_congr fun w₀ => and_congr_right fun hw₀ => by rw [h2 w₀ hw₀]

/-- The part outside the image of a set `K` of the image of a figure under an injective map is the
image of the part of the figure outside `K`. -/
theorem ManifoldFigure.part_compl_map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {φ : M → M'} (hφ : Injective φ)
    (F : ManifoldFigure C I M) (K : Set M) :
    (F.map I' φ).part (φ '' K)ᶜ = (F.part Kᶜ).map I' φ := by
  have hmem : ∀ x, φ x ∈ (φ '' K)ᶜ ↔ x ∈ Kᶜ := fun x => not_congr hφ.mem_set_image
  refine Prod.ext ?_ ?_
  · ext z'
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hK⟩
      exact ⟨z, ⟨hz, (hmem _).1 hK⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hmem _).2 hK⟩
  · ext w'
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, y, ⟨q, rfl⟩, hy⟩
      exact ⟨w, ⟨hw, w.1 q, mem_range_self q, (hmem _).1 hy⟩, rfl⟩
    · rintro ⟨w, ⟨hw, y, ⟨q, rfl⟩, hy⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, φ (w.1 q), ⟨q, rfl⟩, (hmem _).2 hy⟩

end RibbonGraphB

namespace RibbonSkein.EmbeddedRibbonGraph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- An ambient isotopy that carries one embedding of a diagram to another one, near the diagram,
carries the one graph to the other. -/
theorem isotopic_graph_of_comp_eq {P P' : InManifold.Drawing V o} (hD : P'.diagram = P.diagram)
    (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun x : ℝ × M => Ξ x.1 x.2)
    (h0 : ∀ x, Ξ 0 x = x) (h1 : ∀ p ∈ P.diagram.support, Ξ 1 ∘ P.chart =ᶠ[𝓝 p] P'.chart) :
    Isotopic P.graph P'.graph := by
  refine IsAmbientIsotopy.isotopic (Φ := fun t => Ξ t) ⟨hΞ, h0, fun t => ⟨Ξ t, rfl⟩, ?_⟩
  have hsupp : ∀ p, p ∈ P.diagram.support ↔ _ := fun p => by rw [Diagram.support_eq_figure]
  have hF : Figure.image I (Ξ 1 ∘ P.chart) P.diagram.figure =
      Figure.image I P'.chart P.diagram.figure :=
    Figure.image_congr (fun z hz => h1 _ ((hsupp _).2 (Or.inl ⟨z, hz, rfl⟩))) fun w hw =>
      funext fun q => (h1 _ ((hsupp _).2 (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)))).eq_of_nhds
  have hP : ∀ z ∈ P.diagram.figure.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart z.1 :=
    fun z hz => (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds (P.support_subset_nhd
      ((hsupp _).2 (Or.inl ⟨z, hz, rfl⟩))))).mdifferentiableAt (by simp)
  rw [Figure.image_comp (I := I) P.chart (Ξ 1) P.diagram.figure hP fun z _ =>
    (Ξ 1).mdifferentiable (by simp) _, ← hD, ← P'.figure_graph, hD] at hF
  exact ⟨(congrArg Prod.fst hF).symm, (congrArg Prod.snd hF).symm⟩

/-- **Drawings that depend smoothly on a real parameter draw isotopic graphs.** -/
theorem isotopic_graph_of_family [T2Space M] {Q : ℝ → InManifold.Drawing V o}
    {U : Set (ℝ × ℝ × ℝ)} (hU : ∀ t, (Q t).nhd = U) (hD : ∀ t, (Q t).diagram = (Q 0).diagram)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) I ∞ (fun x => (Q x.1).chart x.2) (univ ×ˢ U))
    (s t : ℝ) : Isotopic (Q s).graph (Q t).graph := by
  have hloc : ∀ t, ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Q t).chart p := by
    intro t p hp
    have hn : (Q t).nhd ∈ 𝓝 p := (Q t).isOpen_nhd.mem_nhds (hU t ▸ hp)
    obtain ⟨A, hA, -⟩ := (Q t).preservesAt_chart p (hU t ▸ hp)
    have : FiniteDimensional ℝ E :=
      LinearEquiv.finiteDimensional (show (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E from A)
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hb : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (Q t).chart p) = ⇑A := funext fun v => (hA v).symm
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (hb ▸ A.bijective)
    filter_upwards [eventually_mem_nhds_iff.2 hn] with q hq
    exact (Q t).contMDiffOn_chart.contMDiffAt hq
  refine PreconnectedSpace.induction₂' (fun s t => Isotopic (Q s).graph (Q t).graph)
    (fun s₀ => ?_) ⟨fun _ _ _ => Isotopic.trans⟩ s t
  filter_upwards [Manifold.eventually_exists_diffeotopy_comp_eq (I := I) (G := fun t => (Q t).chart)
    (hU 0 ▸ (Q 0).isOpen_nhd) (Q 0).diagram.isCompact_support (hU 0 ▸ (Q 0).support_subset_nhd) hQ
    (fun t => hU t ▸ (Q t).injOn_chart) hloc s₀] with r ⟨Ξ, hΞ, hΞ0, h1⟩
  have h := isotopic_graph_of_comp_eq (P := Q s₀) (P' := Q r) ((hD r).trans (hD s₀).symm) Ξ hΞ hΞ0
    (hD s₀ ▸ h1)
  exact ⟨h, h.symm⟩

end RibbonSkein.EmbeddedRibbonGraph

namespace Published2.RibbonSkein

open RibbonSkein.EmbeddedRibbonGraph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {φ : M → M'}

/-- A drawing of a ribbon graph followed by an orientation-preserving embedding. -/
def mapDrawing (P : InManifold.Drawing V o) (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ)
    (ho : o.Preserves o' φ) : InManifold.Drawing V o' :=
  .mk P.diagram P.nhd (φ ∘ P.chart) P.isOpen_nhd P.support_subset_nhd
    (hφ.comp_contMDiffOn P.contMDiffOn_chart) (hinj.comp_injOn P.injOn_chart) fun p hp =>
      (ho _).comp (P.preservesAt_chart p hp) (hφ.mdifferentiable (by simp) _)
        ((P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp))

/-- A drawing followed by an embedding draws the image of the ribbon graph. -/
theorem graph_mapDrawing (P : InManifold.Drawing V o) (hφ : ContMDiff I I' ∞ φ)
    (hinj : Injective φ) (ho : o.Preserves o' φ) :
    (mapDrawing P hφ hinj ho).graph = graphImage P.graph hφ hinj ho := by
  refine InManifold.ext_figure (Figure.image_comp P.chart φ P.diagram.figure (fun z hz => ?_)
    fun z _ => hφ.mdifferentiable (by simp) _)
  refine (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds
    (P.support_subset_nhd ?_))).mdifferentiableAt (by simp)
  rw [Diagram.support_eq_figure]
  exact Or.inl ⟨z, hz, rfl⟩

/-- **Isotopic ribbon graphs have isotopic images under an embedding into a Hausdorff manifold.** -/
theorem isotopic_graphImage [T2Space M'] (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ)
    (ho : o.Preserves o' φ) {T T' : InManifold V o} (h : Isotopic T T') :
    Isotopic (graphImage T hφ hinj ho) (graphImage T' hφ hinj ho) := by
  induction h with
  | rel T T' h =>
    obtain ⟨Φ, hΦ, h0, hd, him⟩ | ⟨P, P', hn, hc, hdef, rfl, rfl⟩ := h
    · by_cases hT : T.support = ∅
      · have hT' : T'.support = ∅ := by rw [← him.image_support, hT, image_empty]
        rw [InManifold.eq_of_support_eq_empty hT hT']
        exact Isotopic.refl _
      have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos
        (T.finrank_eq_three (nonempty_iff_ne_empty.2 hT) ▸ three_pos)
      obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
      · exact absurd (InManifold.void_support o) hT
      choose e he using hd
      have he0 : e 0 = Diffeomorph.refl I M ∞ := Diffeomorph.ext fun x => (he 0 ▸ h0 x :)
      have hes : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun x : ℝ × M => e x.1 x.2 := by
        simpa only [he] using hΦ
      have hoe := o.preserves_of_diffeomorph_family e hes he0
      have key : ∀ t {T'' : InManifold V o}, InManifold.IsImage (Φ t) P.graph T'' →
          (mapDrawing P (e t).contMDiff (e t).injective (hoe t)).graph = T'' := fun t T'' h => by
        rw [graph_mapDrawing]
        rw [← he t] at h
        exact InManifold.ext_figure (Prod.ext h.1 h.2).symm
      have h1 := isotopic_graph_of_family (U := P.nhd) (Q := fun t => mapDrawing
        (mapDrawing P (e t).contMDiff (e t).injective (hoe t)) hφ hinj ho) (fun _ => rfl)
        (fun _ => rfl) (hφ.comp_contMDiffOn (hes.comp_contMDiffOn (contMDiffOn_fst.prodMk
          (P.contMDiffOn_chart.comp contMDiffOn_snd fun _ hx => hx.2)))) 0 1
      simp only [graph_mapDrawing _ hφ hinj ho] at h1
      rwa [key 1 him, key 0 (by
        rw [show Φ 0 = id from funext h0]
        exact (InManifold.carries_id _).isImage)] at h1
    · exact IsDrawnIsotopy.isotopic ⟨mapDrawing P hφ hinj ho, mapDrawing P' hφ hinj ho, hn,
        congrArg (φ ∘ ·) hc, hdef, graph_mapDrawing P hφ hinj ho, graph_mapDrawing P' hφ hinj ho⟩
  | refl T => exact Isotopic.refl _
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

/-- The image under an orientation-preserving embedding `φ` of an instance of the skein relation in
the cube `β` is an instance in the cube `φ ∘ β`, drawn by the same diagrams. -/
theorem isRelationInstance_graphImage (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ)
    (ho : o.Preserves o' φ) {n : ℕ} {c : Fin n → k} {T : Fin n → InManifold V o}
    {β : ℝ × ℝ × ℝ → M} {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : RibbonSkein.IsRelationInstance θ o c T β D) :
    RibbonSkein.IsRelationInstance θ o' c (fun i => graphImage (T i) hφ hinj ho) (φ ∘ β) D := by
  obtain ⟨hθ, hβ, hout, hin, hsum⟩ := h
  refine ⟨hθ, ⟨hφ.comp hβ.1, fun p => (ho (β p)).comp (hβ.2.1 p) (hφ.mdifferentiable (by simp) _)
    ((hβ.1 p).mdifferentiableAt (by simp)), hinj.comp_injOn hβ.2.2⟩, fun i j => ?_, fun i => ?_,
    hsum⟩
  · change (ManifoldFigure.map I' φ (T i).figure).part ((φ ∘ β) '' Icc 0 1)ᶜ =
      (ManifoldFigure.map I' φ (T j).figure).part ((φ ∘ β) '' Icc 0 1)ᶜ
    rw [image_comp, ManifoldFigure.part_compl_map hinj, ManifoldFigure.part_compl_map hinj,
      hout i j]
  · change (ManifoldFigure.map I' φ (T i).figure).part ((φ ∘ β) '' Icc 0 1) = _
    rw [image_comp, ManifoldFigure.part_map hinj, hin i]
    exact (Figure.image_comp β φ (D i).figure (fun z _ => (hβ.1 z.1).mdifferentiableAt (by simp))
      fun z _ => hφ.mdifferentiable (by simp) _).symm

end Published2.RibbonSkein
