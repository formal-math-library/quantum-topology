/-
The value of a graph of space with diagrams in boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.LatticeConjectures.Skein.Evaluation.RingCut
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.SpaceRelation

/-!
# The value of a graph of space with diagrams in boxes

The parts of a graph of space in disjoint boxes may be given by diagrams between rows in place of
the drawings of expressions: the value of the graph depends only on the values of the diagrams.

## Main results

* `LatticeConjectures.Skein.spaceVal_eq_boxGraph`: the value of a graph with diagrams in boxes
  is the value of the graph of expressions with the same values.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {ι : Type} [Finite ι] {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X Y : ι → FreeMonoidalCategory (C × Bool)} {S : Shape C}

include k in
/-- **Diagrams in boxes.** A graph of space whose figure consists of data outside boxes and of
diagrams `Λ j` between rows in the boxes has the value of the graph of expressions `D j` in the
boxes, if the value of every `Λ j` is the evaluation of `D j`. -/
theorem spaceVal_eq_boxGraph (hθ : TensorCat.IsRibbon θ) (hσ : IsBoxes σ)
    (hS : IsOuter σ (fun j => RibbonDiagramB.boundary (X j))
      (fun j => RibbonDiagramB.boundary (Y j)) S)
    (Λ : ∀ j, Diagram (RibbonDiagramB.boundary (X j)) (RibbonDiagramB.boundary (Y j)))
    (hX : ∀ j, (RibbonDiagramB.boundary (X j)).IsCentred)
    (hY : ∀ j, (RibbonDiagramB.boundary (Y j)).IsCentred)
    (D : ∀ j, RibbonDiagramB C (X j) (Y j))
    (h : ∀ j, (Λ j).presentedVal hθ (hX j) (hY j) = (RibbonDiagramB.rowEval (X j)).hom ≫
      RibbonDiagramB.eval θ (D j) ≫ (RibbonDiagramB.rowEval (Y j)).inv)
    {T : InManifold C spaceManifoldOrientation}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (shapeFigure S ⊔ ⨆ j, (Λ j).figure.map (σ j))) :
    spaceVal hθ T = spaceVal hθ (boxGraph (o := spaceManifoldOrientation) isSpaceChart_id hσ
      (fun _ => subset_univ _) hS (subset_univ _) D) := by
  classical
  have := Fintype.ofFinite ι
  choose Λ' hΛ' using fun j => (D j).isDrawn
  choose D₀ E hE hdef hval using fun j => exists_drawn_eval_eq hθ (Λ j) (hX j) (hY j)
  have heval : ∀ j, RibbonDiagramB.eval θ (D₀ j) = RibbonDiagramB.eval θ (D j) := fun j =>
    (cancel_mono (RibbonDiagramB.rowEval (Y j)).inv).1
      ((cancel_epi (RibbonDiagramB.rowEval (X j)).hom).1 ((hval j).symm.trans (h j)))
  have hex : ∀ s : Finset ι, ∃ T' : InManifold C spaceManifoldOrientation,
      T'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        (shapeFigure S ⊔ ⨆ j, ((s.piecewise Λ' Λ) j).figure.map (σ j)) := fun s => by
    obtain ⟨S', h1, h2⟩ := exists_isLoose_boxes hσ hS (s.piecewise Λ' Λ)
    exact ⟨looseGraph isSpaceChart_id h1 (subset_univ _), by rw [figure_looseGraph, h2]⟩
  choose W hW using hex
  have key : ∀ s, spaceVal hθ (W s) = spaceVal hθ T := fun s => by
    induction s using Finset.induction with
    | empty =>
      refine congrArg (spaceVal hθ) (InManifold.ext_figure ?_)
      rw [hW, hT, Finset.piecewise_empty]
    | insert j s hj ih =>
      refine Eq.trans ?_ ih
      set P := s.piecewise Λ' Λ with hP
      have hPj : P j = Λ j := Finset.piecewise_eq_of_notMem _ _ _ hj
      set G : Figure C := shapeFigure S ⊔ ⨆ (i : ι) (_ : i ≠ j), (P i).figure.map (σ i) with hG
      have hsplit : ∀ (Q : ∀ i, Diagram (RibbonDiagramB.boundary (X i))
          (RibbonDiagramB.boundary (Y i))), (∀ i, i ≠ j → Q i = P i) →
          shapeFigure S ⊔ ⨆ i, (Q i).figure.map (σ i) = G ⊔ (Q j).figure.map (σ j) := fun Q hQ => by
        rw [iSup_split_single _ j, sup_comm ((Q j).figure.map (σ j)), ← sup_assoc]
        congr 2
        exact iSup_congr fun i => iSup_congr fun hi => by rw [hQ i hi]
      have hWj : (W (insert j s)).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
          (G ⊔ (Λ' j).figure.map (σ j)) := by
        rw [hW, Finset.piecewise_insert, hsplit _ fun i hi => Function.update_of_ne hi _ _,
          Function.update_self]
      have hWs : (W s).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
          (G ⊔ (Λ j).figure.map (σ j)) := by
        rw [hW, hsplit _ fun _ _ => rfl, hPj]
      have hout : ∀ i ≠ j, ∀ x ∈ σ i '' Icc 0 1, x ∉ σ j '' Icc 0 1 := fun i hi x hx =>
        disjoint_left.1 (hσ.disjoint i j hi) hx
      have hpt : ∀ (M : Diagram (RibbonDiagramB.boundary (X j)) (RibbonDiagramB.boundary (Y j))),
          ∀ z ∈ G.1, z.1 ∈ σ j '' Icc 0 1 → z ∈ (M.figure.map (σ j)).1 := by
        intro M z hz hb
        rcases hz with hz | hz
        · have h' := hS.mem_map_of_mem_box hσ (Function.update P j M) hz hb
          rwa [Function.update_self] at h'
        · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
          obtain ⟨i, hi, z₀, hz₀, rfl⟩ := hz
          exact absurd hb (hout i hi _ ⟨z₀.1, (P i).figure_subset_cube.1 z₀ hz₀, rfl⟩)
      have hsq : ∀ w ∈ G.2, Disjoint (range w.1) (σ j '' Icc 0 1) := by
        intro w hw
        refine disjoint_left.2 ?_
        rcases hw with ⟨c, rfl⟩ | hw
        · rintro _ ⟨q, rfl⟩
          exact hS.plaque_box j c q q.2
        · simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
          obtain ⟨i, hi, w₀, hw₀, rfl⟩ := hw
          rintro _ ⟨q, rfl⟩
          exact hout i hi _ ⟨w₀.1 q, interior_subset
            (openCube_subset_interior_cube ((P i).figure_subset_cube.2 w₀ hw₀ q)), rfl⟩
      obtain ⟨h1, h1'⟩ := isSpaceChart_id.part_of_figure_eq (hσ.contDiff j) (subset_univ _)
        (fun _ _ => mem_univ _) (fun _ _ => subset_univ _) (hpt (Λ' j)) hsq hWj
      obtain ⟨h2, h2'⟩ := isSpaceChart_id.part_of_figure_eq (hσ.contDiff j) (subset_univ _)
        (fun _ _ => mem_univ _) (fun _ _ => subset_univ _) (hpt (Λ j)) hsq hWs
      have hrel := sum_spaceVal_eq_zero_of_diagrams (k := k) hθ ![(1 : k), -1]
        ![W (insert j s), W s] (β := id ∘ σ j)
        (isSpaceChart_id.isOrientedCube_comp (hσ.contDiff j) (hσ.det_pos j) (hσ.injOn j)
          (subset_univ _))
        ![D j, D₀ j] ![Λ' j, Λ j]
        (Fin.forall_fin_two.2 ⟨⟨Λ' j, .refl _, hΛ' j⟩, ⟨E j, hdef j, hE j⟩⟩)
        (by
          intro a b
          fin_cases a <;> fin_cases b <;> first | rfl | exact h1'.trans h2'.symm |
            exact h2'.trans h1'.symm)
        (Fin.forall_fin_two.2 ⟨h1, h2⟩)
        (by simp [Fin.sum_univ_two, heval])
      simpa [Fin.sum_univ_two, add_neg_eq_zero] using hrel
  rw [← key Finset.univ]
  refine congrArg (spaceVal hθ) (InManifold.ext_figure ?_)
  rw [hW, figure_boxGraph, Finset.piecewise_univ]
  simp only [hΛ']

end LatticeConjectures.Skein
