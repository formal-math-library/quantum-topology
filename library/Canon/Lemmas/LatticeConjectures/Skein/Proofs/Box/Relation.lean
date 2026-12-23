/-
Graphs with filled boxes, and invariants as multilinear functions of the values in the boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Glue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.Eval
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Graphs with filled boxes

In a chart of a manifold, expressions in elementary graphs drawn in disjoint boxes and the data
outside the boxes form a ribbon graph. Graphs that differ in one box are instances of the skein
relation there, so an invariant is a multilinear function of the values of the expressions.

## Main definitions

* `LatticeConjectures.Skein.boxGraph`: the graph of expressions in boxes and the data outside.

## Main results

* `LatticeConjectures.Skein.isRelationInstance_of_figure_eq`: a criterion for graphs of a chart
  to form a skein relation in a box of it.
* `LatticeConjectures.Skein.IsRegionInvariant.exists_multilinearMap`: invariants are multilinear
  in the values of the boxes.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open RibbonSkein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- A box in the domain of a chart is an oriented coordinate cube. -/
theorem IsSpaceChart.isOrientedCube_comp (hψ : IsSpaceChart o ψ N)
    {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ σ x (1, 0, 0)) (fderiv ℝ σ x (0, 1, 0))
      (fderiv ℝ σ x (0, 0, 1)))
    (hinj : InjOn σ (Icc 0 1)) (hN : range σ ⊆ N) : IsOrientedCube o (ψ ∘ σ) :=
  ⟨hψ.contMDiffOn.comp_contMDiff hσ.contMDiff fun x => hN (mem_range_self x),
    fun p => (hψ.preservesAt _ (hN (mem_range_self p))).comp
      (preservesAt_space_of_det3_pos (hdet p)) (hψ.mdifferentiableAt (hN (mem_range_self p)))
      (hσ.differentiable (by simp) p).mdifferentiableAt,
    fun _ hx _ hy h => hinj hx hy (hψ.injOn (hN (mem_range_self _)) (hN (mem_range_self _)) h)⟩

/-- **The parts of a graph inside and outside a box of a chart.** When the figure is the image of
`G ⊔ σ(Λ)`, the squares of `G` miss the box `σ` and its coloured points in the box are points of
the diagram `Λ` drawn there, the part in the box is the image of `Λ` and the part outside is the
part outside of the image of `G`. -/
theorem IsSpaceChart.part_of_figure_eq (hψ : IsSpaceChart o ψ N)
    {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hσ : ContDiff ℝ ∞ σ) (hN : range σ ⊆ N) {G : Figure C}
    (hG : ∀ z ∈ G.1, z.1 ∈ N) (hG' : ∀ w ∈ G.2, range w.1 ⊆ N) {A B : Boundary C}
    {Λ : Diagram A B} (hpt : ∀ z ∈ G.1, z.1 ∈ σ '' Icc 0 1 → z ∈ (Λ.figure.map σ).1)
    (hsq : ∀ w ∈ G.2, Disjoint (range w.1) (σ '' Icc 0 1)) {F : ManifoldFigure C I M}
    (hF : F = Figure.image I ψ (G ⊔ Λ.figure.map σ)) :
    ManifoldFigure.part F ((ψ ∘ σ) '' Icc 0 1) = Figure.image I (ψ ∘ σ) Λ.figure ∧
      ManifoldFigure.part F ((ψ ∘ σ) '' Icc 0 1)ᶜ =
        ManifoldFigure.part (Figure.image I ψ G) ((ψ ∘ σ) '' Icc 0 1)ᶜ := by
  have hfig : F = Figure.image I ψ G ⊔ Figure.image I (ψ ∘ σ) Λ.figure := by
    rw [hF, Figure.image_sup, image_map_of_mdifferentiableAt _
      (fun z _ => hψ.mdifferentiableAt (hN (mem_range_self _)))
      (fun _ _ => hσ.differentiable (by simp) _)]
  have hcube := Λ.figure_subset_cube
  rw [hfig]
  refine ManifoldFigure.part_sup ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, hcube.1 z hz, rfl⟩
  · rintro w ⟨w₀, hw₀, -, hs⟩ x hx
    rw [hs.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨w₀.1 q, interior_subset (openCube_subset_interior_cube (hcube.2 w₀ hw₀ q)), rfl⟩
  · rintro _ ⟨g, hg, rfl⟩ ⟨u, hu, hug⟩
    have hgu : σ u = g.1 := hψ.injOn (hN (mem_range_self u)) (hG g hg) hug
    rw [← image_map_of_mdifferentiableAt _
      (fun z _ => hψ.mdifferentiableAt (hN (mem_range_self _)))
      (fun _ _ => hσ.differentiable (by simp) _)]
    exact ⟨g, hpt g hg ⟨u, hu, hgu⟩, rfl⟩
  · rintro w ⟨w₀, hw₀, -, hs⟩
    rw [hs.range_eq]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩
    have hqu : σ u = w₀.1 q :=
      hψ.injOn (hN (mem_range_self u)) (hG' w₀ hw₀ (mem_range_self q)) huq
    exact disjoint_left.1 (hsq w₀ hw₀) (mem_range_self q) ⟨u, hu, hqu⟩

variable {k : Type*} [CommRing k] [BraidedCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Relations in a box of a chart.** Let `G` be a figure in the domain of the chart `ψ` whose
squares miss the box `σ` and whose coloured points in the box are points of every `D i` drawn
there. Graphs with the figures `G ⊔ σ(D i)` form an instance of the skein relation in the box as
soon as `∑ i, c i • F(D i) = 0`. -/
theorem isRelationInstance_of_figure_eq (hθ : TensorCat.IsRibbon θ) (hψ : IsSpaceChart o ψ N)
    {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ σ x (1, 0, 0)) (fderiv ℝ σ x (0, 1, 0))
      (fderiv ℝ σ x (0, 0, 1)))
    (hinj : InjOn σ (Icc 0 1)) (hN : range σ ⊆ N) {G : Figure C}
    (hG : ∀ z ∈ G.1, z.1 ∈ N) (hG' : ∀ w ∈ G.2, range w.1 ⊆ N) {n : ℕ} {c : Fin n → k}
    {X Y : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C X Y}
    (hpt : ∀ i, ∀ z ∈ G.1, z.1 ∈ σ '' Icc 0 1 → z ∈ ((D i).figure.map σ).1)
    (hsq : ∀ w ∈ G.2, Disjoint (range w.1) (σ '' Icc 0 1))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) {T : Fin n → InManifold C o}
    (hT : ∀ i, (T i).figure = Figure.image I ψ (G ⊔ (D i).figure.map σ)) :
    IsRelationInstance θ o c T (ψ ∘ σ) D := by
  have key : ∀ i,
      ManifoldFigure.part (T i).figure ((ψ ∘ σ) '' Icc 0 1) =
          Figure.image I (ψ ∘ σ) (D i).figure ∧
      ManifoldFigure.part (T i).figure ((ψ ∘ σ) '' Icc 0 1)ᶜ =
          ManifoldFigure.part (Figure.image I ψ G) ((ψ ∘ σ) '' Icc 0 1)ᶜ := by
    intro i
    obtain ⟨Λ, hΛ⟩ := (D i).isDrawn
    rw [← hΛ]
    exact hψ.part_of_figure_eq hσ hN hG hG' (fun z hz hb => by rw [hΛ]; exact hpt i z hz hb) hsq
      (by rw [hT, hΛ])
  exact ⟨hθ, hψ.isOrientedCube_comp hσ hdet hinj hN, fun i j => by rw [(key i).2, (key j).2],
    fun i => (key i).1, h⟩

variable {ι : Type} [Finite ι] {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X Y : ι → FreeMonoidalCategory (C × Bool)} {S : Shape C}

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Expressions in boxes and the data outside them are loose data in the domain of a chart. -/
theorem exists_boxShape (hσ : IsBoxes σ) (hσN : ∀ j, range (σ j) ⊆ N)
    (hS : IsOuter σ (fun j => RibbonDiagramB.boundary (X j))
      (fun j => RibbonDiagramB.boundary (Y j)) S)
    (hN : shapePoints S ⊆ N) (D : ∀ j, RibbonDiagramB C (X j) (Y j)) :
    ∃ S' : Shape C, S'.IsLoose ∧
      shapeFigure S' = shapeFigure S ⊔ ⨆ j, (D j).figure.map (σ j) ∧ shapePoints S' ⊆ N := by
  choose Λ hΛ using fun j => (D j).isDrawn
  obtain ⟨S', h1, h2⟩ := exists_isLoose_boxes hσ hS Λ
  exact ⟨S', h1, by simpa only [hΛ] using h2,
    shapePoints_subset_of_figure_eq h2 hN fun j => (image_subset_range _ _).trans (hσN j)⟩

/-- **The graph of expressions in boxes and the data outside them.** -/
def boxGraph (hψ : IsSpaceChart o ψ N) (hσ : IsBoxes σ) (hσN : ∀ j, range (σ j) ⊆ N)
    (hS : IsOuter σ (fun j => RibbonDiagramB.boundary (X j))
      (fun j => RibbonDiagramB.boundary (Y j)) S)
    (hN : shapePoints S ⊆ N) (D : ∀ j, RibbonDiagramB C (X j) (Y j)) : InManifold C o :=
  looseGraph hψ (exists_boxShape hσ hσN hS hN D).choose_spec.1
    (exists_boxShape hσ hσN hS hN D).choose_spec.2.2

variable {hψ : IsSpaceChart o ψ N} {hσ : IsBoxes σ} {hσN : ∀ j, range (σ j) ⊆ N}
  {hS : IsOuter σ (fun j => RibbonDiagramB.boundary (X j))
    (fun j => RibbonDiagramB.boundary (Y j)) S}
  {hN : shapePoints S ⊆ N}

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The figure of a graph with filled boxes. -/
theorem figure_boxGraph (D : ∀ j, RibbonDiagramB C (X j) (Y j)) :
    (boxGraph hψ hσ hσN hS hN D).figure =
      Figure.image I ψ (shapeFigure S ⊔ ⨆ j, (D j).figure.map (σ j)) := by
  rw [boxGraph, figure_looseGraph, (exists_boxShape hσ hσN hS hN D).choose_spec.2.1]

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The points of a graph with filled boxes are points of the data outside or of the boxes. -/
theorem support_boxGraph_subset (D : ∀ j, RibbonDiagramB C (X j) (Y j)) :
    (boxGraph hψ hσ hσN hS hN D).support ⊆
      ψ '' shapePoints S ∪ ⋃ j, (ψ ∘ σ j) '' Icc 0 1 := by
  choose Λ hΛ using fun j => (D j).isDrawn
  have h : shapeFigure (exists_boxShape hσ hσN hS hN D).choose =
      shapeFigure S ⊔ ⨆ j, (Λ j).figure.map (σ j) :=
    (exists_boxShape hσ hσN hS hN D).choose_spec.2.1.trans (by simp only [hΛ])
  rw [boxGraph, support_of_figure_eq (figure_looseGraph _ _ _)]
  have hK := shapePoints_subset_of_figure_eq h (K := shapePoints S ∪ ⋃ j, σ j '' Icc 0 1)
    subset_union_left fun j => subset_union_of_subset_right
      (subset_iUnion (fun j => σ j '' Icc 0 1) j) _
  refine Set.Subset.trans (image_mono (f := ψ) hK) (Eq.subset ?_)
  simp only [image_union, image_iUnion, image_comp]

variable [DecidableEq ι] {Z : Type*} [AddCommGroup Z] [Module k Z] {f : InManifold C o → Z}
  {U : Set M}

/-- An invariant satisfies every relation of the values in one box. -/
theorem IsRegionInvariant.sum_smul_boxGraph_update (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hSU : ψ '' shapePoints S ⊆ U)
    (hσU : ∀ j, (ψ ∘ σ j) '' Icc 0 1 ⊆ U) (D : ∀ j, RibbonDiagramB C (X j) (Y j)) (j : ι)
    {n : ℕ} {c : Fin n → k} {D' : Fin n → RibbonDiagramB C (X j) (Y j)}
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D' i) = 0) :
    ∑ i, c i • f (boxGraph hψ hσ hσN hS hN (Function.update D j (D' i))) = 0 := by
  refine hf.map_relation n c _ (ψ ∘ σ j) _ _ D' ?_
    (fun i => (support_boxGraph_subset _).trans (union_subset hSU (iUnion_subset hσU)))
    (hσU j)
  set G : Figure C := shapeFigure S ⊔ ⨆ (i : ι) (_ : i ≠ j), (D i).figure.map (σ i)
  have hmem : ∀ z ∈ G.1, z ∈ (shapeFigure S).1 ∨
      ∃ i ≠ j, z ∈ ((D i).figure.map (σ i)).1 := fun z hz => by
    simpa [G, Prod.fst_iSup] using hz
  have hmem' : ∀ w ∈ G.2, w ∈ (shapeFigure S).2 ∨
      ∃ i ≠ j, w ∈ ((D i).figure.map (σ i)).2 := fun w hw => by
    simpa [G, Prod.snd_iSup] using hw
  choose Λ hΛ using fun i => (D i).isDrawn
  have hout : ∀ i ≠ j, ∀ x ∈ σ i '' Icc 0 1, x ∉ σ j '' Icc 0 1 := fun i hi x hx =>
    disjoint_left.1 (hσ.disjoint i j hi) hx
  refine isRelationInstance_of_figure_eq hθ hψ (hσ.contDiff j) (hσ.det_pos j) (hσ.injOn j)
    (hσN j) (G := G) ?_ ?_ ?_ ?_ h fun i => ?_
  · intro z hz
    rcases hmem z hz with hz | ⟨i, -, hz⟩
    · exact hN (fst_mem_shapePoints hz)
    · obtain ⟨z₀, -, rfl⟩ := hz
      exact hσN i (mem_range_self _)
  · intro w hw
    rcases hmem' w hw with hw | ⟨i, -, w₀, -, rfl⟩
    · obtain ⟨c, rfl⟩ := hw
      rintro _ ⟨q, rfl⟩
      exact hN (plaque_mem_shapePoints c q.2)
    · rintro _ ⟨q, rfl⟩
      exact hσN i (mem_range_self _)
  · intro i z hz hb
    rcases hmem z hz with hz | ⟨l, hl, z₀, hz₀, rfl⟩
    · obtain ⟨Λ', hΛ'⟩ := (D' i).isDrawn
      have h' := hS.mem_map_of_mem_box hσ (Function.update Λ j Λ') hz hb
      rwa [Function.update_self, hΛ'] at h'
    · rw [← hΛ] at hz₀
      exact absurd hb (hout l hl _ ⟨z₀.1, (Λ l).figure_subset_cube.1 z₀ hz₀, rfl⟩)
  · intro w hw
    rcases hmem' w hw with ⟨c, rfl⟩ | ⟨l, hl, w₀, hw₀, rfl⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩
      exact hS.plaque_box j c q q.2
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩
      rw [← hΛ] at hw₀
      exact hout l hl _ ⟨w₀.1 q, interior_subset
        (openCube_subset_interior_cube ((Λ l).figure_subset_cube.2 w₀ hw₀ q)), rfl⟩
  · rw [figure_boxGraph, iSup_split_single _ j, Function.update_self, sup_comm _ (⨆ _, _),
      ← sup_assoc]
    congr 3
    refine iSup_congr fun l => iSup_congr fun hl => ?_
    rw [Function.update_of_ne hl]

/-- An invariant takes on a box a linear combination of its values on other fillings when the
value in the box is that combination. -/
theorem IsRegionInvariant.map_boxGraph_eq_sum (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hSU : ψ '' shapePoints S ⊆ U)
    (hσU : ∀ j, (ψ ∘ σ j) '' Icc 0 1 ⊆ U) (D : ∀ j, RibbonDiagramB C (X j) (Y j)) (j : ι)
    {n : ℕ} {c : Fin n → k} {D' : Fin n → RibbonDiagramB C (X j) (Y j)}
    (h : RibbonDiagramB.eval θ (D j) = ∑ i, c i • RibbonDiagramB.eval θ (D' i)) :
    f (boxGraph hψ hσ hσN hS hN D) =
      ∑ i, c i • f (boxGraph hψ hσ hσN hS hN (Function.update D j (D' i))) := by
  have key := hf.sum_smul_boxGraph_update (hψ := hψ) (hσ := hσ) (hσN := hσN)
      (hS := hS) (hN := hN) hθ hSU
    hσU D j (c := Fin.cons (1 : k) fun i => -c i) (D' := Fin.cons (D j) D')
    (by simp [Fin.sum_univ_succ, h])
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul,
    Finset.sum_neg_distrib, Function.update_eq_self, add_neg_eq_zero] at key
  exact key

omit [DecidableEq ι] in
/-- **An invariant is multilinear in the values of the boxes.** -/
theorem IsRegionInvariant.exists_multilinearMap (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hSU : ψ '' shapePoints S ⊆ U)
    (hσU : ∀ j, (ψ ∘ σ j) '' Icc 0 1 ⊆ U) :
    ∃ Φ : MultilinearMap k (fun j => RibbonDiagramB.obj (X j) ⟶ RibbonDiagramB.obj (Y j)) Z,
      ∀ D : ∀ j, RibbonDiagramB C (X j) (Y j),
        f (boxGraph hψ hσ hσN hS hN D) = Φ fun j => RibbonDiagramB.eval θ (D j) := by
  classical
  let P := fun (φ : ∀ j, RibbonDiagramB.obj (X j) ⟶ RibbonDiagramB.obj (Y j)) =>
    f (boxGraph hψ hσ hσN hS hN fun j => RibbonDiagramB.coupon (X j) (Y j) (φ j))
  have hcoupon : ∀ [DecidableEq ι]
      (φ : ∀ j, RibbonDiagramB.obj (X j) ⟶ RibbonDiagramB.obj (Y j)) (j : ι)
      (x : RibbonDiagramB.obj (X j) ⟶ RibbonDiagramB.obj (Y j)),
      (fun i => RibbonDiagramB.coupon (X i) (Y i) (Function.update φ j x i)) =
        Function.update (fun i => RibbonDiagramB.coupon (X i) (Y i) (φ i)) j
          (RibbonDiagramB.coupon (X j) (Y j) x) := fun {_} φ j x =>
    funext fun i => Function.apply_update (fun i => RibbonDiagramB.coupon (X i) (Y i)) φ j x i
  refine ⟨⟨P, fun φ j x y => ?_, fun φ j c x => ?_⟩, fun D => ?_⟩
  · have h := hf.map_boxGraph_eq_sum (hψ := hψ) (hσ := hσ) (hσN := hσN)
      (hS := hS) (hN := hN) hθ hSU hσU
      (fun i => RibbonDiagramB.coupon (X i) (Y i) (Function.update φ j (x + y) i)) j
      (c := ![(1 : k), 1])
      (D' := ![RibbonDiagramB.coupon _ _ x, RibbonDiagramB.coupon _ _ y])
      (by simp [Fin.sum_univ_two, RibbonDiagramB.eval_coupon])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at h
    rw [hcoupon φ j (x + y), Function.update_idem, Function.update_idem] at h
    simp only [P]
    rw [hcoupon φ j (x + y), hcoupon φ j x, hcoupon φ j y]
    exact h
  · have h := hf.map_boxGraph_eq_sum (hψ := hψ) (hσ := hσ) (hσN := hσN)
      (hS := hS) (hN := hN) hθ hSU hσU
      (fun i => RibbonDiagramB.coupon (X i) (Y i) (Function.update φ j (c • x) i)) j
      (c := ![c]) (D' := ![RibbonDiagramB.coupon _ _ x])
      (by simp [RibbonDiagramB.eval_coupon])
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one] at h
    rw [hcoupon φ j (c • x), Function.update_idem] at h
    simp only [P]
    rw [hcoupon φ j (c • x), hcoupon φ j x]
    exact h
  · cases nonempty_fintype ι
    let W := fun s : Finset ι => f (boxGraph hψ hσ hσN hS hN (s.piecewise
      (fun i => RibbonDiagramB.coupon (X i) (Y i) (RibbonDiagramB.eval θ (D i))) D))
    have hW : ∀ s, W s = W ∅ := fun s => by
      induction s using Finset.induction with
      | empty => rfl
      | insert j s hj ih =>
        refine Eq.trans ?_ ih
        have h := hf.map_boxGraph_eq_sum (hψ := hψ) (hσ := hσ) (hσN := hσN) (hS := hS)
          (hN := hN) hθ hSU hσU (s.piecewise
            (fun i => RibbonDiagramB.coupon (X i) (Y i) (RibbonDiagramB.eval θ (D i))) D) j
          (c := ![(1 : k)])
          (D' := ![RibbonDiagramB.coupon (X j) (Y j) (RibbonDiagramB.eval θ (D j))])
          (by simp [RibbonDiagramB.eval_coupon, hj])
        simp only [W, Finset.piecewise_insert]
        simpa using h.symm
    change f _ = P _
    have h := hW Finset.univ
    simp only [W, Finset.piecewise_empty, Finset.piecewise_univ] at h
    exact h.symm

end LatticeConjectures.Skein
