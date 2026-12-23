/-
A closed ribbon diagram put in a free place of another one.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.Export.CGP.DeformableCube
import Canon.Lemmas.FurtherTheory.GraphTheory.Regular
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Closed diagrams in free places

A diagram of annuli projects to curves of the square, so some small square is free.  A closed
diagram squeezed into the column over it does not meet the annuli, and the value of the union, for
any colours of the annuli, is the product of the two values.

## Main results

* `FurtherTheory.FRSCorrelator.exists_block_forall_ne`: there is a free place.
* `FurtherTheory.FRSCorrelator.eval_eq_of_union`: the value of the union.
* `FurtherTheory.FRSCorrelator.isRecolouring_union`: the annuli of the union recoloured.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set TensorCat
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram without coupons leaves a place free: some block carries the square into the open
square and misses the points under the diagram. -/
theorem exists_block_forall_ne {A B : Boundary C} (D : Diagram A B) (h : D.graph.coupons = 0) :
    ∃ m : Block, 0 < m.det ∧ (∀ q ∈ unitSquare, m.app q ∈ openSquare) ∧
      ∀ p ∈ D.support, ∀ q ∈ unitSquare, (p.1, p.2.1) ≠ m.app q := by
  have hc : ∀ r, ContDiff ℝ ∞ fun s => ((D.strand r s).1, (D.strand r s).2.1) := fun r =>
    (D.strand_contDiff r).fst.prodMk (D.strand_contDiff r).snd.fst
  set K : Set (ℝ × ℝ) := ⋃ r, (fun s => ((D.strand r s).1, (D.strand r s).2.1)) '' Icc 0 1
    with hK
  have hKc : IsClosed K := (isCompact_iUnion fun r =>
    isCompact_Icc.image (hc r).continuous).isClosed
  have hd : dimH K < Module.finrank ℝ (ℝ × ℝ) := by
    refine lt_of_le_of_lt (b := (1 : ENNReal)) ?_ (by simp)
    rw [hK, dimH_iUnion]
    refine iSup_le fun r => (dimH_mono (image_subset_range _ _)).trans ?_
    simpa using ((hc r).of_le (by simp) : ContDiff ℝ 1 _).dimH_range_le
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨x, hx, hxK⟩ := (dense_compl_of_dimH_lt_finrank hd).inter_open_nonempty openSquare
    ho ⟨(1 / 2, 1 / 2), by norm_num [openSquare]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (ho.inter hKc.isOpen_compl) x ⟨hx, hxK⟩
  have hq : ∀ q ∈ unitSquare, (Block.rect x.1 (δ / 2) x.2 (δ / 2)).app q ∈ openSquare ∩ Kᶜ := by
    rintro ⟨s, t⟩ ⟨⟨hs, hs'⟩, ht, ht'⟩
    refine hball ?_
    rw [Block.app_rect, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      add_sub_cancel_left, add_sub_cancel_left, abs_lt, abs_lt]
    dsimp only at *
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  refine ⟨Block.rect x.1 (δ / 2) x.2 (δ / 2), by rw [Block.det_rect]; positivity,
    fun q hq' => (hq q hq').1, fun p hp q hq' e => (hq q hq').2 ?_⟩
  rw [← e]
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨r, s, hs, rfl⟩
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    exact (h ▸ c).elim0

/-- A block that carries the square into the open square makes of the cube an embedded cube. -/
theorem isSurfaceCube_tube {m : Block} (hdet : 0 < m.det)
    (hm : ∀ q ∈ unitSquare, m.app q ∈ openSquare) :
    IsSurfaceCube openSquareOpens fun p => surfacePt (Block.tube (fun _ => m) p) := by
  have hs := Block.contDiff_tube_const m
  refine ⟨contMDiff_iff_contDiff.2 (hs.fst.prodMk hs.snd.fst), hs.snd.snd,
    fun x _ y _ h => Block.tube_const_injective hdet.ne' (surfacePt_injective h), fun x hx =>
    ⟨hm _ ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2.1, hx.2.2.1⟩, ⟨hx.1.2.2, hx.2.2.2⟩, ?_⟩⟩
  have hd : ∀ v, spaceDeriv (M := ℝ × ℝ) (fun p => surfacePt (Block.tube (fun _ => m) p)) x v =
      m.linTube v := fun v =>
    (spaceDeriv_plane (hs.differentiable (by simp) x) v).trans (Block.fderiv_tube_const m x v)
  rw [hd, hd, hd, Block.det3_linTube]
  exact mul_pos hdet (by simp [det3])

/-- **A diagram put in a free place.**  The diagram and its union with the image of another one are
pictured in the cube over the free place by the empty figure and by the figure of that other one. -/
theorem isCubePicture_union {D D' N Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {m : Block} (hdet : 0 < m.det) (hm : ∀ q ∈ unitSquare, m.app q ∈ openSquare)
    (hD : ∀ p ∈ D.support, ∀ q ∈ unitSquare, (p.1, p.2.1) ≠ m.app q) (hN : N.figure = (∅, ∅))
    (hD' : D'.figure = D.figure ⊔ Λ.figure.map (Block.tube fun _ => m)) :
    SurfaceDiagram.IsCubePicture (fun p => surfacePt (Block.tube (fun _ => m) p))
      (fun i => (![N, Λ] i).figure) fun i => (![D, D'] i).toSurface := by
  set ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun p => surfacePt (Block.tube (fun _ => m) p) with hε
  have hcube : IsSurfaceCube openSquareOpens ε := isSurfaceCube_tube hdet hm
  have hoff : ∀ p ∈ D.support, surfacePt p ∉ ε '' Icc 0 1 := by
    rintro p hp ⟨x, hx, e⟩
    exact hD p hp (x.1, x.2.1) ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2.1, hx.2.2.1⟩ (congrArg Prod.fst e).symm
  have hpush : (Λ.figure.map (Block.tube fun _ => m)).toSurface = Λ.figure.push ε := by
    have hs := (Block.contDiff_tube_const m).differentiable (by simp)
    refine Prod.ext ?_ ((image_image _ _ _).trans rfl)
    refine (image_image _ _ _).trans (image_congr fun z _ => ?_)
    rw [← spaceDeriv_plane (hs z.1), ← spaceDeriv_plane (hs z.1)]
    rfl
  have hfig : ∀ i, (![D, D'] i).toSurface.figure =
      D.figure.toSurface ⊔ (![N, Λ] i).figure.push ε := Fin.forall_fin_two.2 ⟨by
    rw [Diagram.figure_toSurface]
    refine (sup_eq_left.2 ?_).symm
    rw [show (![N, Λ] 0).figure = (∅, ∅) from hN, Figure.push, image_empty, image_empty]
    exact bot_le, by
    rw [Diagram.figure_toSurface]
    exact (congrArg Figure.toSurface hD').trans
      ((Figure.toSurface_sup _ _).trans (congrArg (_ ⊔ ·) hpush))⟩
  have hO₁ : ∀ z ∈ D.figure.toSurface.1, z.1 ∉ ε '' Icc 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hoff _ (D.fst_mem_support_of_mem_figure hz)
  have hO₂ : ∀ w ∈ D.figure.toSurface.2, Disjoint (range w.1) (ε '' Icc 0 1) := by
    rintro _ ⟨w, hw, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩
    exact hoff _ (D.apply_mem_support_of_mem_figure hw q)
  have hP₁ : ∀ i, ∀ z ∈ ((![N, Λ] i).figure.push ε).1, z.1 ∈ ε '' Icc 0 1 := by
    rintro i _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem ε ((![N, Λ] i).mem_Icc_of_mem_figure.1 z hz)
  have hP₂ : ∀ i, ∀ w ∈ ((![N, Λ] i).figure.push ε).2, (range w.1 ∩ ε '' Icc 0 1).Nonempty := by
    rintro i _ ⟨w, hw, rfl⟩
    have q : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    exact ⟨_, mem_range_self q, mem_image_of_mem ε ((![N, Λ] i).mem_Icc_of_mem_figure.2 w hw q)⟩
  refine ⟨hcube, fun i => ?_, fun i j => ?_⟩
  · rw [hfig]
    refine Prod.ext (Set.ext fun z => ⟨?_, fun h => ⟨Or.inr h, hP₁ i z h⟩⟩)
      (Set.ext fun w => ⟨?_, fun h => ⟨Or.inr h, hP₂ i w h⟩⟩)
    · rintro ⟨h | h, hK⟩
      exacts [absurd hK (hO₁ z h), h]
    · rintro ⟨h | h, hK⟩
      exacts [absurd hK (not_nonempty_iff_eq_empty.2 (hO₂ w h).inter_eq), h]
  · have key : ∀ i, (![D, D'] i).toSurface.figure.outside (ε '' Icc 0 1) = D.figure.toSurface := by
      intro i
      rw [hfig]
      refine Prod.ext (Set.ext fun z => ⟨?_, fun h => ⟨Or.inl h, hO₁ z h⟩⟩)
        (Set.ext fun w => ⟨?_, fun h => ⟨Or.inl h, hO₂ w h⟩⟩)
      · rintro ⟨h | h, hK⟩
        exacts [h, absurd (hP₁ i z h) hK]
      · rintro ⟨h | h, hK⟩
        exacts [h, absurd hK.inter_eq (hP₂ i w h).ne_empty]
    rw [key, key]

/-- The points of a diagram are on the diagram it recolours. -/
theorem support_subset_of_isRecolouring {A B : Boundary C} {n : ℕ} {Λ Λ' : Diagram A B}
    {κ : Fin n → Fin Λ.graph.ribbons} {V : Fin n → C} (h : Λ.IsRecolouring κ V Λ') :
    Λ'.support ⊆ Λ.support := by
  rw [Λ.support_eq_figure, Λ'.support_eq_figure, h.1]
  refine union_subset_union_left _ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [h.2] at hz
  obtain ⟨X, hX, -⟩ := hz
  exact ⟨_, hX, rfl⟩

/-- Ribbons recoloured beside a diagram are recoloured in the union. -/
theorem isRecolouring_union {A B A' B' X Y : Boundary C} {n : ℕ} {Λ Λ' : Diagram A B}
    {κ : Fin n → Fin Λ.graph.ribbons} {V : Fin n → C} (h : Λ.IsRecolouring κ V Λ')
    {G : Diagram A' B'} (hd : Disjoint Λ.support G.support) (hd' : Disjoint Λ'.support G.support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) :
    (Λ.union G hd hX hY).IsRecolouring (fun i => Fin.castAdd _ (κ i)) V
      (Λ'.union G hd' hX hY) := by
  have hs : ∀ i, (Λ.union G hd hX hY).strand (Fin.castAdd _ (κ i)) = Λ.strand (κ i) := fun i =>
    Fin.addCases_left (motive := fun _ => ℝ → ℝ × ℝ × ℝ) (κ i)
  unfold Diagram.IsRecolouring
  rw [Diagram.figure_union, Diagram.figure_union]
  refine ⟨congrArg (· ∪ G.figure.2) h.1, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro (hz | hz)
    · rw [h.2] at hz
      obtain ⟨W, hW, hc⟩ := hz
      exact ⟨W, Or.inl hW, by simpa only [hs] using hc⟩
    · refine ⟨z.2.2.2, Or.inr hz, Or.inl ⟨fun i s hs' e => ?_, rfl⟩⟩
      rw [hs] at e
      exact disjoint_left.1 hd (e ▸ Λ.strand_mem_support (κ i) hs')
        (G.fst_mem_support_of_mem_figure hz)
  · rintro ⟨W, hW | hW, hc⟩
    · refine Or.inl ?_
      rw [h.2]
      exact ⟨W, hW, by simpa only [hs] using hc⟩
    · refine Or.inr ?_
      rcases hc with ⟨-, rfl⟩ | ⟨i, s, hs', e, -⟩
      · exact hW
      · rw [hs] at e
        exact absurd (G.fst_mem_support_of_mem_figure hW)
          (disjoint_left.1 hd (e ▸ Λ.strand_mem_support (κ i) hs'))

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The value of a diagram with another one put in a free place is the product of the values. -/
theorem eval_eq_of_union (hθ : IsModular k θ)
    {D D' N Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {m : Block} (hdet : 0 < m.det) (hm : ∀ q ∈ unitSquare, m.app q ∈ openSquare)
    (hD : ∀ p ∈ D.support, ∀ q ∈ unitSquare, (p.1, p.2.1) ≠ m.app q) (hN : N.figure = (∅, ∅))
    (hD' : D'.figure = D.figure ⊔ Λ.figure.map (Block.tube fun _ => m))
    {G₀ G G' : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h₀ : D.IsPresentedBy G₀) (h : Λ.IsPresentedBy G) (h' : D'.IsPresentedBy G') {a b : k}
    (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) (hb : RibbonDiagramB.eval θ G₀ = b • 𝟙 (𝟙_ C)) :
    RibbonDiagramB.eval θ G' = (a * b) • 𝟙 (𝟙_ C) := by
  have := hθ.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hend := hθ.1.1.unit_end
  obtain ⟨D₁, hD₁, hdef⟩ := h
  have key := Export.sum_mul_eq_zero_of_deformable_parts hθ.1.2
    (fun L => endScalar k (RibbonDiagramB.eval θ L))
    (fun A B hAB => by rw [RibbonDiagramB.eval_eq_of_isotopic hθ.1.2 hAB])
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) ![D, D']
    ![RibbonDiagramB.id FreeMonoidalCategory.unit, G] ![N, Λ]
    (Fin.forall_fin_two.2 ⟨⟨N, .refl N, hN.trans figure_id_unit.symm⟩, ⟨D₁, hdef.symm, hD₁⟩⟩)
    (isCubePicture_union hdet hm hD hN hD') ![G₀, G'] (Fin.forall_fin_two.2 ⟨h₀, h'⟩) ![a, -1]
    fun Z A B => GraphTheory.sum_mul_endScalar_eval_comp θ hend A B _ (by
      rw [Fin.sum_univ_two]
      refine (congrArg (fun f : 𝟙_ C ⟶ 𝟙_ C => a • 𝟙 (𝟙_ C) + (-1 : k) • f) ha).trans ?_
      rw [neg_one_smul, add_neg_cancel]
      rfl)
  rw [Fin.sum_univ_two] at key
  have e : a * endScalar k (X := 𝟙_ C) (RibbonDiagramB.eval θ G₀) +
      -1 * endScalar k (X := 𝟙_ C) (RibbonDiagramB.eval θ G') = 0 := key
  have e₀ : endScalar k (X := 𝟙_ C) (RibbonDiagramB.eval θ G₀) = b :=
    (congrArg (endScalar k (X := 𝟙_ C)) hb).trans
      (endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hend) b)
  rw [e₀, neg_one_mul, add_neg_eq_zero] at e
  exact e ▸ (endScalar_smul_id_eq hend _).symm

end FurtherTheory.FRSCorrelator

end
