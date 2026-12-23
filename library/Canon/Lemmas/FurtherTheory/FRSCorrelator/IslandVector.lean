/-
A closed ribbon diagram in a ball of a filling multiplies its vector.
-/
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.FurtherTheory.FRSCorrelator.Island

/-!
# Islands in fillings

If the space of a surface without marked points is a line, then a closed ribbon diagram in a ball of
a filling without other graph multiplies the vector of the filling by the value of the diagram: the
numbers of a closing of the filling tell the factor.

## Main definitions

* `FurtherTheory.FRSCorrelator.chartGraph`: a closed diagram drawn by a chart.

## Main results

* `FurtherTheory.FRSCorrelator.fillingVector_chart`: the vector.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR BordismB DefectTQFT Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSCorrelator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A graph without figure, between surfaces without marked points, has no point. -/
theorem support_eq_empty_iff {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
    {W : BordismB S.surface T.surface} {G : CobordismGraph (S := S) (S' := T) W} :
    G.support = Sigma.fst '' G.figure.1 ∪ ⋃ w ∈ G.figure.2, range w.1 := by
  rw [← G.iUnion_chart_image_support_eq, CobordismGraph.support, hS, hT]
  simp

theorem figure_eq_empty_of_support {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
    {W : BordismB S.surface T.surface} {G : CobordismGraph (S := S) (S' := T) W}
    (h : G.support = ∅) : G.figure = (∅, ∅) := by
  rw [support_eq_empty_iff hS hT, union_empty_iff, image_eq_empty] at h
  refine Prod.ext h.1 (eq_empty_of_forall_notMem fun w hw => ?_)
  exact (h.2 ▸ notMem_empty (w.1 ⟨(0, 0), by simp [unitSquare]⟩))
    (mem_iUnion₂.2 ⟨w, hw, mem_range_self _⟩)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure in a chart, carried on by a map. -/
theorem map_figureImage {W V : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) V] {j : W → V} {χ : ℝ × ℝ × ℝ → W} (F : Figure C)
    (hχ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z.1)
    (hj : ∀ z ∈ F.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (χ z.1)) :
    BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) χ F) =
      Figure.image (𝓡∂ (2 + 1)) (j ∘ χ) F := by
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [mfderiv_comp z.1 (hj z hz) (hχ z hz)]
    rfl
  · rintro ⟨w', ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩, rfl⟩
    exact ⟨w₀, hw₀, hc, ρ, fun q => congrArg j (hρ q), hρ'⟩
  · rintro ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩
    exact ⟨(χ ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, hc, ρ, fun q => rfl, hρ'⟩,
      Prod.ext (funext fun q => (hρ q).symm) rfl⟩

/-- A closed diagram drawn by a chart. -/
def chartGraph {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
    {W : BordismB S.surface T.surface} (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    {χ : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hcube : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation χ p) : CobordismGraph (S := S) (S' := T) W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := Λ
  nhd := U
  chart _ := χ
  isOpen_nhd := hU
  support_subset_nhd _ hp := hcube ⟨Ioo_subset_Icc_self hp.2.1.1, Ioo_subset_Icc_self hp.2.1.2,
    Ioo_subset_Icc_self hp.2.2⟩
  contMDiffOn_chart _ := hχ
  injOn_chart _ := hinj
  preservesAt_chart _ := ho
  bottom_end _ h := h.elim
  marks_bottom _ h := (hS ▸ h : _ ∈ (∅ : Set _)).elim
  top_end _ h := h.elim
  marks_top _ h := (hT ▸ h : _ ∈ (∅ : Set _)).elim

section Chart

variable {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
  {W : BordismB S.surface T.surface} {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {χ : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
  (hcube : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U)
  (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
  (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
    W.orientation χ p)

theorem figure_mem_openCube (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (∀ z ∈ Λ.figure.1, z.1 ∈ openCube) ∧ ∀ w ∈ Λ.figure.2, ∀ q, w.1 q ∈ openCube := by
  have h := RibbonGraphB.support_subset_openCube_of_pts_eq_empty Λ rfl rfl
  rw [Λ.support_eq_figure] at h
  exact ⟨fun z hz => h (Or.inl ⟨z, hz, rfl⟩),
    fun w hw q => h (Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩))⟩

theorem figure_chartGraph : (chartGraph hS hT Λ hU hcube hχ hinj ho).figure =
    Figure.image (𝓡∂ (2 + 1)) χ Λ.figure := by
  have hne : U.Nonempty := ⟨(0, 0, 0), hcube (by simp)⟩
  refine (iSup_pos hne).trans (congrArg _ (Prod.ext ?_ rfl))
  exact sep_eq_self_iff_mem_true.2 fun z hz => (figure_mem_openCube Λ).1 z hz

end Chart

/-- **A diagram in a filling closes to one in the closed manifold.** -/
theorem exists_isGluing_chartGraph {T : DecoratedSurface C} (hT : T.marks = ∅)
    {M : DecoratedCobordism DecoratedSurface.empty T}
    {N : DecoratedCobordism T DecoratedSurface.empty}
    {V : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : M.IsGluing N V) (hM : M.graph.figure = (∅, ∅)) (hN : N.graph.figure = (∅, ∅))
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {χ : ℝ × ℝ × ℝ → M.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hcube : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.toBordismB.orientation χ p) (hend : ∀ p ∈ U, ∀ y, χ p ≠ M.toBordismB.outEnd y)
    {G : CobordismGraph (S := DecoratedSurface.empty) (S' := T) M.toBordismB}
    (hG : G.figure = Figure.image (𝓡∂ (2 + 1)) χ Λ.figure) :
    V.graph.figure = (∅, ∅) ∧ ∃ (ψ : ℝ × ℝ × ℝ → V.toBordismB.carrier)
      (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ψ U) (hi : InjOn ψ U)
      (hp : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        V.toBordismB.orientation ψ p),
      (⟨M.toBordismB, G, M.weight⟩ : DecoratedCobordism DecoratedSurface.empty T).IsGluing N
        ⟨V.toBordismB, chartGraph rfl rfl Λ hU hcube hψ hi hp, V.weight⟩ := by
  obtain ⟨j₁, j₂, hj, hs, -, -, β, hβ, hw⟩ := h
  have hsM : M.graph.support = ∅ := by
    rw [support_eq_empty_iff rfl hT, hM]
    simp
  have hsN : N.graph.support = ∅ := by
    rw [support_eq_empty_iff hT rfl, hN]
    simp
  rw [hsM, hsN, image_empty, image_empty, union_empty] at hs
  -- the chart stays off the seam, where the inclusion is a local diffeomorphism
  have hoff : ∀ p ∈ U, χ p ∉ M.toBordismB.outCollar '' {q | q.1.1 0 = 0} := by
    rintro p hp ⟨⟨t, y⟩, ht, e⟩
    obtain rfl : t = halfLineMk 0 := by
      rw [← halfLineMk_coord t]
      exact congrArg halfLineMk ht
    exact hend p hp y e.symm
  have hd : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ (χ p) := fun p hp =>
    hj.isLocalDiffeomorphAt_left _ (hoff p hp)
  have hχd : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ p := fun p hp =>
    (hχ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hUc : ∀ p ∈ openCube, p ∈ U := fun p hp => hcube ⟨Ioo_subset_Icc_self hp.1.1,
    Ioo_subset_Icc_self hp.1.2, Ioo_subset_Icc_self hp.2⟩
  have hmap : G.figure.map j₁ = Figure.image (𝓡∂ (2 + 1)) (j₁ ∘ χ) Λ.figure := by
    rw [hG]
    exact map_figureImage _ (fun z hz => hχd _ (hUc _ ((figure_mem_openCube Λ).1 z hz)))
      fun z hz => (hd _ (hUc _ ((figure_mem_openCube Λ).1 z hz))).mdifferentiableAt (by simp)
  have hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (j₁ ∘ χ) U := fun p hp =>
    (hd p hp).contMDiffAt.comp_contMDiffWithinAt p (hχ p hp)
  have hi : InjOn (j₁ ∘ χ) U := hj.injective_left.comp_injOn hinj
  have hp : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.toBordismB.orientation (j₁ ∘ χ) p := fun p hp => Manifold.Orientation.PreservesAt.comp
    (hj.preservesAt_left _ (hoff p hp)) (ho p hp) ((hd p hp).mdifferentiableAt (by simp)) (hχd p hp)
  have hX := (figure_chartGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
    (T := DecoratedSurface.empty) (W := V.toBordismB) (Λ := Λ) rfl rfl hU hcube hψ hi hp).trans
    hmap.symm
  refine ⟨figure_eq_empty_of_support rfl rfl hs, j₁ ∘ χ, hψ, hi, hp, j₁, j₂, hj, ?_, ?_, ?_,
    β, hβ, hw⟩
  · refine (support_eq_empty_iff rfl rfl).trans ?_
    rw [hsN, image_empty, union_empty]
    refine Eq.trans ?_ (congrArg (j₁ '' ·) (support_eq_empty_iff rfl hT).symm)
    refine (congrArg (fun F : BordismFigure C V.toBordismB.carrier =>
      Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) hX).trans ?_
    simp only [BordismFigure.map, image_union, image_image, image_iUnion₂, biUnion_image,
      ← range_comp]
  · rw [hN]
    refine Eq.trans ?_ (congrArg _ (image_empty _).symm)
    rw [union_empty]
    refine (congrArg (fun F : BordismFigure C V.toBordismB.carrier =>
      {z ∈ F.1 | z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd)}) hX).trans ?_
    refine sep_eq_self_iff_mem_true.2 fun z hz => ?_
    rw [hmap] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    rintro ⟨y, hy⟩
    exact hend _ (hUc _ ((figure_mem_openCube Λ).1 z₀ hz₀)) y (hj.injective_left hy).symm
  · rw [hN]
    refine Eq.trans ?_ (congrArg _ (image_empty _).symm)
    rw [union_empty]
    exact congrArg Prod.snd hX

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k}

/-- The number of a closed manifold is read on a filling. -/
theorem closedValue_of_isGluing (Z : RTTheory k θ D) {T : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty T}
    {N : DecoratedCobordism T DecoratedSurface.empty}
    {V : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : M.IsGluing N V) : closedValue Z.map Z.unit V =
      Z.unit.inv.hom ((Z.map N).hom (fillingVector Z.map Z.unit M)) := by
  rw [closedValue, fillingVector, show Z.map V = Z.map M ≫ Z.map N from
    Z.isGraphTQFT.1.map_comp M N V h]
  rfl

/-- **A closed diagram in a ball multiplies the vector of a filling by its value**, where the
space of the surface is a line. -/
theorem fillingVector_chart (Z : RTTheory k θ D) {T : DecoratedSurface C} (hT : T.marks = ∅)
    (hline : Module.finrank k (Z.obj T) = 1) {M : DecoratedCobordism DecoratedSurface.empty T}
    {N : DecoratedCobordism T DecoratedSurface.empty}
    {V : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : M.IsGluing N V) (hM : M.graph.figure = (∅, ∅)) (hN : N.graph.figure = (∅, ∅))
    [ConnectedSpace V.toBordismB.carrier] (hV : closedValue Z.map Z.unit V ≠ 0)
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {χ : ℝ × ℝ × ℝ → M.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hcube : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (ho : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.toBordismB.orientation χ p) (hend : ∀ p ∈ U, ∀ y, χ p ≠ M.toBordismB.outEnd y)
    {G : CobordismGraph (S := DecoratedSurface.empty) (S' := T) M.toBordismB}
    (hG : G.figure = Figure.image (𝓡∂ (2 + 1)) χ Λ.figure)
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) {a : k} (ha : RibbonDiagramB.eval θ E = a • 𝟙 (𝟙_ C)) :
    fillingVector Z.map Z.unit ⟨M.toBordismB, G, M.weight⟩ = a • fillingVector Z.map Z.unit M := by
  obtain ⟨hV0, ψ, hψ, hi, hp, hg⟩ :=
    exists_isGluing_chartGraph hT h hM hN hU hcube hχ hinj ho hend hG
  have h1 := closedValue_island Z V.weight hU hcube hψ hi hp hE ha _ V.graph
    (figure_chartGraph rfl rfl hU hcube hψ hi hp) hV0
  have h2 := (closedValue_of_isGluing Z hg).symm.trans (h1.trans
    (congrArg (a * ·) (closedValue_of_isGluing Z h)))
  rw [closedValue_of_isGluing Z h] at hV
  have h0 : fillingVector Z.map Z.unit M ≠ 0 := fun h0 => hV (by rw [h0]; simp)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hline h0
    (fillingVector Z.map Z.unit ⟨M.toBordismB, G, M.weight⟩)
  rw [← hc] at h2 ⊢
  rw [map_smul, map_smul, smul_eq_mul] at h2
  rw [mul_right_cancel₀ hV h2]

end FurtherTheory.FRSCorrelator

end
