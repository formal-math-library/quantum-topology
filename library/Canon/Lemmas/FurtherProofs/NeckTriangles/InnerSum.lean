/-
The sum in the torus along a solution of a long neck that is split.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.OuterPart

/-!
# The sum along a split solution

Where one point of a solution of a long neck is inside and the sum in the torus is near the cross,
the point inside is the sum, and the sum is holomorphic.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckCoordinate.innerPoint_eq`: the point inside.
* `FurtherProofs.NeckTriangles.isStripSolution_torusSum`: the equation.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {d : ℕ} {c₀ c : BoundaryCoordinates X 1} {B t : ℝ} {β : ℂ → ℝ}
  (hC : IsNeckCoordinate c₀ B t c β)
include hC

/-- The sum of a split tuple is the pinch of the point inside. -/
theorem IsNeckCoordinate.torusSum_eq_pinchMap {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ splitTuples c c₀ t d) :
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y =
      pinchMap c (neckFunction c₀ β (t ^ 20)) (innerPoint c c₀ t y) := by
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ (t ^ 3)) with hΦ
  have h := hC.torusSum_split (Φ.map_target hy)
  rwa [← hΦ, Φ.right_inv hy] at h

/-- **The point inside** a split tuple with sum near the cross is the sum. -/
theorem IsNeckCoordinate.innerPoint_eq {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ splitTuples c c₀ t d) {η : ℝ} (hη : η ≤ 2)
    (hn : torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ crossNbhd η) :
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ (newMap c).source ∧
      innerPoint c c₀ t y = newMap c (torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y) := by
  have hnew := hC.mem_newMap_target_of_sum hy (notMem_punctureDisc_of_mem_crossNbhd hη hn)
  have he := (newMap c).right_inv hnew
  have hs := hC.torusSum_eq_pinchMap hy
  rw [innerPoint, ← he, pinchMap_newMap c _ ((newMap c).map_target hnew)] at hs
  rw [hs]
  exact ⟨(newMap c).map_target hnew, he.symm⟩

/-- **The sum is holomorphic** along a solution on an open set where the tuples are split and the
sum is near the cross. -/
theorem isStripSolution_torusSum [Nonempty X] {K : ℝ≥0} {χ : AngleTorus → ℝ}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ℝ × ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ℝ × ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (d + 1)} {U : Set (ℝ × ℝ)}
    {T₀ T₁ : Set (SymmetricProductSpace (ModelSurface c) (d + 1))}
    (hv : IsStripSolution T₀ T₁ J' U v)
    (hJ : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, IsNeckStructure c₀ K χ t c β g' (J z) (J' z))
    (hmem : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, v z ∈ splitTuples c c₀ t d) {η : ℝ} (hη : η ≤ 2)
    (hnear : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z) ∈ crossNbhd η)
    {E₀ E₁ : Set AngleTorus}
    (h₀ : ∀ y ∈ T₀, torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ E₀)
    (h₁ : ∀ y ∈ T₁, torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ E₁) :
    IsStripSolution E₀ E₁ (fun _ x => (Complex.I • ContinuousLinearMap.id ℝ ℂ :
      TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)) U
      (fun z => torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z)) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_outerPiece c c₀ (t ^ 3)
  refine ⟨hv.isOpen, ?_, fun z hz => ?_, fun s hs => h₀ _ (hv.edge_zero s hs),
    fun s hs => h₁ _ (hv.edge_one s hs)⟩
  · refine (hC.contMDiff_pinch.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
      ((contMDiffOn_splitChart_symm _ _ _ hf hf').comp hv.contMDiffOn hmem))).congr fun z hz => ?_
    exact hC.torusSum_eq_pinchMap (hmem z hz)
  · have hz' : z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
    obtain ⟨hd, hI⟩ := (hJ z hz).sum_intertwines hC (hmem z hz')
      (notMem_punctureDisc_of_mem_crossNbhd hη (hnear z hz'))
    have hcomp := fun a => DFunLike.congr_fun (mfderiv_comp z hd (hv.mdifferentiableAt hz)) a
    refine (congrArg₂ (fun a b : ℂ => a + Complex.I * b) (hcomp _) (hcomp _)).trans ?_
    refine (congrArg _ (hI _).symm).trans ((map_add (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
      (torusSum (pinchMap c (neckFunction c₀ β (t ^ 20)))) (v z)) _ _).symm.trans ?_)
    exact (congrArg _ (hv.equation z hz)).trans (map_zero _)

end FurtherProofs.NeckTriangles

end
