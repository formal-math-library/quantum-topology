/-
A small circle beside a graph acts as the dimension of its colour.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.BesideCube
import Canon.Lemmas.RibbonDiagram.EmptyFigure
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Lemmas.Skein.RibbonSkein.Instance

/-!
# The small circle

A closed expression drawn in a cube off a graph is removed by a skein relation of that cube, and
counts with its evaluation. A flat round circle framed across its disc can be deformed to the
closure of a vertical strand, so it counts with the dimension of its colour.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_sup_eq_smul`: a closed expression in a cube
  beside a graph.
* `LatticeConjectures.Skein.IsRegionInvariant.map_sup_roundAnnulus`: the round circle.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X]
  {θ : 𝟭 C ≅ 𝟭 C} {U : Set M} {f : InManifold C o → X} {β : ℝ × ℝ × ℝ → M}
  {T T' : InManifold C o}

/-- **A closed expression beside a graph** counts with its evaluation. -/
theorem IsRegionInvariant.map_sup_eq_smul (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β) (hU : β '' Icc 0 1 ⊆ U)
    (hT : T.support ⊆ U) (hdisj : Disjoint T.support (β '' Icc 0 1))
    {D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {d : k}
    (hd : RibbonDiagramB.eval θ D = d • 𝟙 _)
    (hT' : T'.figure = T.figure ⊔ Figure.image I β D.figure) : f T' = d • f T := by
  obtain ⟨Λ, hΛ⟩ := D.isDrawn
  have hcube := Λ.figure_subset_cube
  rw [hΛ] at hcube
  have hin : ∀ z ∈ (Figure.image I β D.figure).1, z.1 ∈ β '' Icc 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (hcube.1 z hz)
  have hsq : ∀ w ∈ (Figure.image I β D.figure).2, range w.1 ⊆ β '' Icc 0 1 := by
    rintro w ⟨w₀, hw₀, -, hs⟩
    rw [hs.range_eq]
    rintro _ ⟨q, rfl⟩
    exact ⟨w₀.1 q, interior_subset (openCube_subset_interior_cube (hcube.2 w₀ hw₀ q)), rfl⟩
  have hTpts : ∀ z ∈ T.figure.1, z.1 ∈ T.support := fun z hz =>
    T.fst_mem_support_of_mem_strands hz
  have hTsq : ∀ w ∈ T.figure.2, range w.1 ⊆ T.support := fun w hw =>
    T.range_subset_support_of_mem_coupons hw
  obtain ⟨hin', hout'⟩ : ManifoldFigure.part T'.figure (β '' Icc 0 1) = Figure.image I β D.figure ∧
      ManifoldFigure.part T'.figure (β '' Icc 0 1)ᶜ =
        ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ := by
    rw [hT']
    exact ManifoldFigure.part_sup hin hsq
      (fun z hz hK => absurd hK (disjoint_left.1 hdisj (hTpts z hz)))
      fun w hw => hdisj.mono_left (hTsq w hw)
  have hTin : ManifoldFigure.part T.figure (β '' Icc 0 1) =
      Figure.image I β (RibbonDiagramB.id FreeMonoidalCategory.unit :
        RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit).figure := by
    have e : (RibbonDiagramB.id FreeMonoidalCategory.unit :
        RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit).figure = ⊥ :=
      (Boundary.cylinder_eq_bot_iff _).2 Boundary.empty_pts
    rw [e]
    refine Prod.ext ?_ ?_
    · refine (eq_empty_of_forall_notMem fun z hz => ?_).trans (image_empty _).symm
      exact disjoint_left.1 hdisj (hTpts z hz.1) hz.2
    · refine (eq_empty_of_forall_notMem fun w hw => ?_).trans
        (eq_empty_of_forall_notMem (s := (Figure.image I β (⊥ : Figure C)).2) ?_).symm
      swap
      · rintro w ⟨_, hw₀, -⟩
        exact hw₀
      obtain ⟨hw, x, hx, hK⟩ := hw
      exact disjoint_left.1 hdisj (hTsq w hw hx) hK
  have hrel : IsRelationInstance θ o ![(1 : k), -d] ![T', T] β
      ![D, RibbonDiagramB.id FreeMonoidalCategory.unit] := by
    refine ⟨hθ, hβ, fun i j => ?_, fun i => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | exact hout' | exact hout'.symm
    · fin_cases i
      exacts [hin', hTin]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, hd,
        RibbonDiagramB.eval_id, neg_smul, add_neg_cancel]
  have hT'U : T'.support ⊆ U := fun x hx => by
    by_cases hK : x ∈ β '' Icc 0 1
    · exact hU hK
    · exact hT ((hrel.support_diff_eq 0 1).subset ⟨hx, hK⟩).1
  have h := hf.map_relation 2 _ _ _ _ _ _ hrel
    (fun i => by fin_cases i; exacts [hT'U, hT]) hU
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    add_neg_eq_zero] at h
  exact h

/-- **A flat round circle beside a graph counts with the dimension of its colour.** The circle
is `RibbonGraphB.Diagram.roundAnnulus` drawn in a cube that does not meet the graph: it is
directed counterclockwise in its plane and framed by the normal of the plane. -/
theorem IsRegionInvariant.map_sup_roundAnnulus [T2Space M]
    (hf : IsRegionInvariant k θ U f) (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β)
    (hU : β '' Icc 0 1 ⊆ U) (hT : T.support ⊆ U) (hdisj : Disjoint T.support (β '' Icc 0 1))
    {V : C} {d : k} (hd : TensorCat.ribbonDim θ V = d • 𝟙 (𝟙_ C))
    (hT' : T'.figure = T.figure ⊔ Figure.image I β (Diagram.roundAnnulus V true).figure) :
    f T' = d • f T := by
  obtain ⟨D, hD, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus V
  obtain ⟨T₁, hT₁⟩ := exists_graph_beside hβ T hdisj D
  have hmove := isLooseIsotopic_beside hβ hU hT hdisj
    (hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty) hT₁ hT'
  rw [← hf.map_isotopic hmove]
  refine hf.map_sup_eq_smul hθ hβ hU hT hdisj ?_ (hD ▸ hT₁)
  exact (RibbonDiagramB.eval_closure_row hθ _).trans hd

end LatticeConjectures.Skein
