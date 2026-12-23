/-
A straight line beside a weighted ring and the line alone, in a box through which `A` runs.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.Invariant
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.RingCube
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Stage

/-!
# The weighted stage

In a box of a chart that `A` meets in its middle horizontal line, let a stage be drawn and the data
outside the box avoid `A`. Its ring is deformed off `A` onto a small round meridian, so the stages
weighted by the dimensions have the value of the line alone times the sum of the squared
dimensions.

## Main results

* `LatticeConjectures.Skein.sum_smul_boxGraph_eq_smul`: the value of the weighted stages.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists TensorCat
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
  {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Shape C} {a : C × Bool} {W A : Set M}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a moved figure under a cube is the image under the composite. -/
theorem image_map_of_isOrientedCube {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : Differentiable ℝ g) (F : Figure C) :
    Figure.image I β (F.map g) = Figure.image I (β ∘ g) F :=
  image_map_of_mdifferentiableAt F (fun z _ => (hβ.1 (g z.1)).mdifferentiableAt (by simp))
    fun z _ => hg z.1

/-- Data outside a box and a line in it miss the part of the box that a map reaches off the line
and off its two faces. -/
theorem disjoint_support_image (hψ : IsSpaceChart o ψ N) (hσ : IsBoxes fun _ : Unit => τ)
    (hσN : ∀ _ : Unit, range τ ⊆ N)
    (hS : IsOuter (fun _ : Unit => τ)
      (fun _ => RibbonDiagramB.boundary (FreeMonoidalCategory.of a))
      (fun _ => RibbonDiagramB.boundary (FreeMonoidalCategory.of a)) S)
    (hN : shapePoints S ⊆ N) {w : ℝ → ℝ} (hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Icc (0 : ℝ) 1)
    {Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hQmem : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Q p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
      (Q p).2.2 ∈ Ioo (0 : ℝ) 1 ∧ (Q p).2.1 ≠ w (Q p).2.2)
    {T : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure S ⊔ (lane w a (Icc 0 1)).map τ)) :
    Disjoint T.support ((ψ ∘ (τ ∘ Q)) '' Icc 0 1) := by
  rw [InManifold.support_eq_figure, disjoint_left]
  rintro x hx ⟨p, hp, rfl⟩
  obtain ⟨hcube, hheight, hne⟩ := hQmem p hp
  have hQN : τ (Q p) ∈ N := hσN () (mem_range_self _)
  rw [show T.strands = T.figure.1 from rfl, show T.coupons = T.figure.2 from rfl, hT,
    Figure.image_fst_union_iUnion_range] at hx
  obtain ⟨x₀, hx₀, he⟩ := hx
  simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, mem_union] at hx₀
  rcases hx₀ with (hx₀ | hx₀) | hx₀
  · obtain ⟨z, hz, rfl⟩ := hx₀
    have hzQ := hψ.injOn (hN (fst_mem_shapePoints hz)) hQN he
    obtain ⟨r, s, hs, a', -, b', -, c', rfl⟩ := hz
    obtain ⟨e, hfree, rfl⟩ := hS.strand_box () r s hs ⟨_, hcube, hzQ.symm⟩
    obtain ⟨-, top, pt, hpt, -, -, hend⟩ := hS.free_end _ hfree
    have hfp := hσ.injOn () (facePoint_mem ((RibbonDiagramB.boundary _).mem_openSquare pt
      (by cases top <;> exact hpt))) hcube (hend.apply_level.symm.trans hzQ)
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hfp
    cases top <;> simp [facePoint, level] at this <;> linarith [hheight.1, hheight.2]
  · obtain ⟨z, ⟨z₀, ⟨s, hs, a', -, b', -, c', rfl⟩, rfl⟩, rfl⟩ := hx₀
    have he' := hψ.injOn (hσN () (mem_range_self _)) hQN he
    have hmem : laneCurve w s ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      mem_Icc_space_iff.2 ⟨by norm_num [laneCurve], hw s hs, hs⟩
    have := hσ.injOn () hmem hcube he'
    rw [← this] at hne
    exact hne rfl
  · obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.1 hx₀
    rcases hq with ⟨κ, rfl⟩ | ⟨q₀, hq₀, -⟩
    · obtain ⟨v, rfl⟩ := hqx
      obtain h := hψ.injOn (hN (plaque_mem_shapePoints κ v.2)) hQN he
      exact hS.plaque_box () κ v v.2 ⟨_, hcube, h.symm⟩
    · exact (notMem_empty _ hq₀).elim

variable [BraidedCategory C] {k : Type*} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (SimpleClass C)] [T2Space M]
  {θ : 𝟭 C ≅ 𝟭 C} {Z : Type*} [AddCommGroup Z] [Module k Z] {f : InManifold C o → Z}
  {hψ : IsSpaceChart o ψ N} {hσ : IsBoxes fun _ : Unit => τ} {hσN : ∀ _ : Unit, range τ ⊆ N}
  {hS : IsOuter (fun _ : Unit => τ)
    (fun _ => RibbonDiagramB.boundary (FreeMonoidalCategory.of a))
    (fun _ => RibbonDiagramB.boundary (FreeMonoidalCategory.of a)) S}
  {hN : shapePoints S ⊆ N}

/-- **The weighted stages have the value of the line alone times the sum of the squared
dimensions.** The line is the graph of `w`; the map `Q` carries the closure of a vertical strand
onto the ring, and the line through the closure onto the middle line of the box. -/
theorem sum_smul_boxGraph_eq_smul (hf : IsRegionInvariant k θ (W \ A) f)
    (hm : IsMeridianScalar k θ W A f) (hW : (ψ ∘ τ) '' Icc 0 1 ⊆ W)
    (hA : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ y) ∈ A ↔ y.2 = (1 / 2, 1 / 2))
    {w : ℝ → ℝ} (hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Icc (0 : ℝ) 1) {Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hQ : ContDiff ℝ ∞ Q)
    (hQdet : ∀ x, 0 < det3 (fderiv ℝ Q x (1, 0, 0)) (fderiv ℝ Q x (0, 1, 0))
      (fderiv ℝ Q x (0, 0, 1)))
    (hQinj : Function.Injective Q)
    (hQmem : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Q p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
      (Q p).2.2 ∈ Ioo (0 : ℝ) 1 ∧ (Q p).2.1 ≠ w (Q p).2.2)
    (hQaxis : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, (Q p).2 = (1 / 2, 1 / 2) ↔ p.2 = (1 / 2, 9 / 16))
    (hQdet' : ∀ x, 0 < det3 (fderiv ℝ (Q ∘ meridianPlace) x (1, 0, 0))
      (fderiv ℝ (Q ∘ meridianPlace) x (0, 1, 0)) (fderiv ℝ (Q ∘ meridianPlace) x (0, 0, 1)))
    {T : InManifold C o} (hTU : T.support ⊆ W \ A)
    (hT : T.figure = Figure.image I ψ (shapeFigure S ⊔ (lane w a (Icc 0 1)).map τ))
    (D : SimpleClass C → RibbonDiagramB C (.of a) (.of a))
    (hD : ∀ i, (D i).figure = lane w a (Icc 0 1) ⊔
      (RibbonDiagramB.id (FreeMonoidalCategory.of (i.out, true))).closure.figure.map Q) :
    ∑ i, ribbonScalarDim k θ i.out • f (boxGraph hψ hσ hσN hS hN fun _ => D i) =
      (∑ i : SimpleClass C, ribbonScalarDim k θ i.out ^ 2) • f T := by
  have hτd : Differentiable ℝ τ := hσ.differentiable ()
  have hdet : ∀ x, 0 < det3 (fderiv ℝ (τ ∘ Q) x (1, 0, 0)) (fderiv ℝ (τ ∘ Q) x (0, 1, 0))
      (fderiv ℝ (τ ∘ Q) x (0, 0, 1)) := fun x => by
    rw [fderiv_comp x (hτd _) (hQ.differentiable (by simp) x),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, det3_map]
    exact mul_pos (hσ.det_pos () _) (hQdet x)
  set β : ℝ × ℝ × ℝ → M := ψ ∘ (τ ∘ Q) with hβdef
  have hβ : IsOrientedCube o β :=
    hψ.isOrientedCube_comp ((hσ.contDiff ()).comp hQ) hdet
      ((hσ.injOn ()).comp hQinj.injOn fun p hp => (hQmem p hp).1)
      ((range_comp_subset_range _ _).trans (hσN ()))
  have hmp : ContDiff ℝ ∞ meridianPlace := by
    unfold meridianPlace
    fun_prop
  have hplace : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, meridianPlace y ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    fun y hy => interior_subset (openCube_subset_interior_cube (meridianPlace_mem hy))
  have hβ' : IsOrientedCube o (β ∘ meridianPlace) := by
    refine hψ.isOrientedCube_comp (((hσ.contDiff ()).comp hQ).comp hmp) (fun x => ?_)
      ((hσ.injOn ()).comp (hQinj.comp injective_meridianPlace).injOn
        fun p hp => (hQmem _ (hplace p hp)).1)
      ((range_comp_subset_range _ _).trans ((range_comp_subset_range _ _).trans (hσN ())))
    change 0 < det3 (fderiv ℝ (τ ∘ (Q ∘ meridianPlace)) x (1, 0, 0))
      (fderiv ℝ (τ ∘ (Q ∘ meridianPlace)) x (0, 1, 0))
      (fderiv ℝ (τ ∘ (Q ∘ meridianPlace)) x (0, 0, 1))
    rw [fderiv_comp x (hτd _) ((hQ.comp hmp).differentiable (by simp) x),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, det3_map]
    exact mul_pos (hσ.det_pos () _) (hQdet' x)
  have hdisj : Disjoint T.support (β '' Icc 0 1) :=
    disjoint_support_image hψ hσ hσN hS hN hw hQmem hT
  set K : Set (ℝ × ℝ × ℝ) := {p | p ∈ openCube ∧ p.2 ≠ (1 / 2, 9 / 16)} with hK
  have hKcube : ∀ {p}, p ∈ K → p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun hp =>
    interior_subset (openCube_subset_interior_cube hp.1)
  have hβK : β '' K ⊆ W \ A := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hW ⟨Q p, (hQmem p (hKcube hp)).1, rfl⟩, fun h =>
      hp.2 ((hQaxis p (hKcube hp)).1 ((hA _ (hQmem p (hKcube hp)).1).1 h))⟩
  have hsub : (β ∘ meridianPlace) '' Icc 0 1 ⊆ β '' Icc 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hplace y hy, rfl⟩
  obtain ⟨ε₀, hε₀, hsum⟩ := hm _ hβ'
    (by rintro _ ⟨y, hy, rfl⟩; exact hW ⟨_, (hQmem _ (hplace y hy)).1, rfl⟩)
    (fun y hy => ((hA _ (hQmem _ (hplace y hy)).1).trans (hQaxis _ (hplace y hy))).trans
      (meridianPlace_snd_eq_iff y))
    T hTU (hdisj.mono_right hsub)
  set ε := min ε₀ 1
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε₀ one_pos, min_le_right _ _⟩
  have key : ∀ i : SimpleClass C, ∃ T' : InManifold C o,
      T'.figure = T.figure ⊔ Figure.image I ((β ∘ meridianPlace) ∘ shrinkCube ε)
        (Diagram.roundAnnulus i.out true).figure ∧
      f (boxGraph hψ hσ hσN hS hN fun _ => D i) = f T' := fun i => by
    obtain ⟨D₀, D₁, h₀, h₁, hdef⟩ := exists_isDeformationWithin_meridian hε i.out
    obtain ⟨T', hT'⟩ := exists_graph_beside hβ T hdisj D₁
    refine ⟨T', ?_, hf.map_isotopic
      (isLooseIsotopic_beside_of_isDeformationWithin hβ hTU hdisj hdef (fun p hp => hp.1) hβK ?_
        hT')⟩
    · rw [hT', h₁, image_map_of_isOrientedCube hβ
        ((hmp.comp (contDiff_shrinkCube ε)).differentiable (by simp))]
      rfl
    · rw [figure_boxGraph, iSup_unique, hD, h₀, hT, Figure.map_sup, ← sup_assoc, Figure.image_sup,
        Figure.map_map (hQ.differentiable (by simp)) hτd,
        image_map_of_mdifferentiableAt _
          (fun z _ => hψ.mdifferentiableAt (hσN () ⟨Q z.1, rfl⟩))
          (fun _ _ => ((hσ.contDiff ()).comp hQ).differentiable (by simp) _)]
  choose T' hT' hfT' using key
  simp only [hfT']
  exact hsum ε ⟨hε.1, min_le_left _ _⟩ T' hT'

end LatticeConjectures.Skein
