/-
Analytic data on the connected sum of a diagram with a torus.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SteepDatum
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SumRegions
import Canon.Lemmas.FloerAnalysis.Stab.SplitData
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Analytic data on a connected sum

The circles of a diagram and the two new ones lie on the connected sum with a torus, formed in a
disc off the circles. When the open set of the data of the diagram contains all tuples that meet the
disc there are data on the sum for which the path with the steep step is nearly symmetric.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.sumCircles`: the circles of one kind.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_sumData`: the data.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample
  FloerTheory.StageEdges SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- The circles on a connected sum: those of the surface and one of the torus. -/
def sumCircles {S T S' : Type*} (e₁ : S → S') (e₂ : T → S') {d : ℕ} (c : Fin d → Circle → S)
    (δ : Circle → T) : Fin (d + 1) → Circle → S' :=
  Fin.snoc (fun i => e₁ ∘ c i) (e₂ ∘ δ)

/-- The circles as sets. -/
theorem range_comp_sumCircles {S T S' : Type*} (e₁ : S → S') (e₂ : T → S') {d : ℕ}
    (c : Fin d → Circle → S) (δ : Circle → T) :
    (range ∘ sumCircles e₁ e₂ c δ : Fin (d + 1) → Set S') =
      Fin.snoc (fun i => e₁ '' range (c i)) (e₂ '' range δ) := by
  funext i
  refine i.lastCases ?_ fun k => ?_ <;> simp [sumCircles, range_comp]

/-- The union of all circles of the sum. -/
theorem iUnion_sumCircles {S T S' : Type*} (e₁ : S → S') (e₂ : T → S') {d : ℕ}
    (a b : Fin d → Circle → S) (α β : Circle → T) :
    ⋃ k, (range ∘ sumCircles e₁ e₂ a α) k ∪ (range ∘ sumCircles e₁ e₂ b β) k =
      e₁ '' (⋃ k, range (a k) ∪ range (b k)) ∪ e₂ '' (range α ∪ range β) := by
  have h : ∀ (c : Fin d → Circle → S) (δ : Circle → T), ⋃ k, (range ∘ sumCircles e₁ e₂ c δ) k =
      e₁ '' (⋃ k, range (c k)) ∪ e₂ '' range δ := fun c δ => by
    rw [range_comp_sumCircles, ← sUnion_range, Fin.range_snoc, sUnion_insert, sUnion_range,
      image_iUnion, union_comm]
  rw [iUnion_union_distrib, h, h, iUnion_union_distrib, image_union, image_union,
    union_union_union_comm]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
  [CompactSpace D.Surface] {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] [CompactSpace S'] {z : OpenPartialHomeomorph D.Surface ℂ}
  {ε : ℝ} {e₁ : OpenPartialHomeomorph D.Surface S'} {e₂ : OpenPartialHomeomorph AngleTorus S'}

/-- **Analytic data on a connected sum** for which the path with the steep step is nearly
symmetric. -/
theorem exists_sumData (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
    (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h16 : ε ≤ 1 / 16) (h : IsPlumbing z torusCoordinate ε e₁ e₂) :
    ∃ (B : Set S') (V : Set (SymmetricProductSpace S' (D.genus + 1 - 1 + 1)))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ F, IsNearlySymmetric (range ∘ sumCircles e₁ e₂ D.lower newLower)
        (range ∘ sumCircles e₁ e₂ D.upper newUpper) B V g F) ∧
      MeetsEveryRegion (range ∘ sumCircles e₁ e₂ D.lower newLower)
        (range ∘ sumCircles e₁ e₂ D.upper newUpper) B ∧
      e₁ D.basepoint ∈ B ∧
      Disjoint (closure V) (torus (range ∘ sumCircles e₁ e₂ D.lower newLower) ∪
        torus (range ∘ sumCircles e₁ e₂ D.upper newUpper)) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
        (steepPath hz closedBall_subset_target hε h J) := by
  obtain ⟨J₀, ⟨hBf, hBoff, hVo, hVd, hVB, -, hg⟩, -⟩ := D.exists_isNearlySymmetric
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  set A := ⋃ k, range (D.lower k) ∪ range (D.upper k) with hA
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (ha.continuous k)).isClosed.union (isCompact_range (hb.continuous k)).isClosed
  have hAz : Disjoint (z.symm '' closedBall 0 1) A := hdisj.mono_right (by
    rw [hA, iUnion_union_distrib]
    exact subset_union_left)
  obtain ⟨B, hB, hBd, hBK, hBi, hBr⟩ := exists_marked_sum hzm hz ⟨hε.1, h16⟩ h hAc hAz hBf hBoff
    D.meetsEveryRegion
  have hwm : torusCoordinate ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus :=
    IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)
  have hf := contMDiffOn_outerPart hz hε h
  have hK₀ := isCompact_compl_ball hz hε h
  have hK₁ := isCompact_cutoffSupport closedBall_subset_target hε h
  have hVK : ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      (∃ a ∈ points x, a ∉ (z.symm '' ball 0 1)ᶜ) → x ∈ D.nearDiagonal := fun x ⟨a, ha, hn⟩ => by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hnear p ⟨k, image_mono ball_subset_closedBall (not_not.1 hn)⟩
  obtain ⟨g, hg', hgf⟩ := Stab.exists_hermitianMetric_agreeing (outerPart e₁ hz hε) hf.1 hf.2
    D.metric hg hK₀.1 hK₀.2
  -- the new circles lie inside the second core
  have hint : ∀ T ⊆ range newLower ∪ range newUpper,
      e₂ '' T ⊆ interior (cutoffSupport torusCoordinate e₂) := fun T hT => by
    have hO : IsOpen (torusCoordinate.symm '' closedBall 0 (1 / 2))ᶜ :=
      isOpen_compl_disc closedBall_subset_target (by norm_num)
    refine Subset.trans (image_mono fun y hy hm => disjoint_left.1 disjoint_disc_circles
      (image_mono (closedBall_subset_closedBall (by norm_num)) hm) (hT hy))
      (interior_maximal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
        (e₂.isOpen_image_of_subset_source hO ?_))
    rw [h.2.1]
    exact compl_subset_compl.2 (image_mono (closedBall_subset_closedBall (by linarith)))
  have hχ := contMDiff_steepCutoff closedBall_subset_target hε h hwm
  have hχI : ∀ q, steepCutoff torusCoordinate e₂ q ∈ Icc (0 : ℝ) 1 := fun q => by
    by_cases ht : q ∈ e₂.target
    · rw [steepCutoff, indicator_of_mem ht]
      exact radiusStep_mem_Icc _
    · rw [steepCutoff, indicator_of_notMem ht]
      exact left_mem_Icc.2 zero_le_one
  have hχ0 : ∀ q ∉ cutoffSupport torusCoordinate e₂, steepCutoff torusCoordinate e₂ q = 0 :=
    fun q hq => steepCutoff_eq_zero closedBall_subset_target hq
  have hpath := Stab.isNearlySymmetricPathFor_splitPath _ (isOpen_torusSide
    closedBall_subset_target hε h) (disjoint_outerPart_torusSide hz hε h) hf.1 hf.2 hK₀.1 hK₀.2
    hK₁.1 hK₁.2 hVd hVK hg hJ hχ hχI hχ0 hg' hgf
  obtain ⟨hns, hcl⟩ := Stab.isNearlySymmetric_splitPath _ (isOpen_torusSide
    closedBall_subset_target hε h) (disjoint_outerPart_torusSide hz hε h) hK₀.2 hK₁.2 hVd hVK
    hf.1 hf.2 hK₀.1 hK₁.1 hVo hg hg' hgf hJ hχ hχI hχ0 (a := range ∘ D.lower)
    (b := range ∘ D.upper) (hint _ subset_union_left) (hint _ subset_union_right)
    D.disjoint_closure hB (B' := B) (by
      have := hBd
      rw [← iUnion_sumCircles, range_comp_sumCircles, range_comp_sumCircles] at this
      exact this) hBK (fun x hx ⟨p, hp, hpB⟩ => by
      obtain ⟨q, rfl⟩ := mk_surjective x
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
      exact hVB ⟨q, ⟨k, (hBi _ (hx _ hp)).1 hpB⟩, rfl⟩) (s := 0) ⟨le_rfl, zero_le_one⟩
  refine ⟨B, _, g, ⟨steepPath hz closedBall_subset_target hε h J 0, ?_⟩, ?_,
    (hBi _ fun hm => ?_).2 D.basepoint_mem_marked, ?_, hpath⟩
  · rw [range_comp_sumCircles, range_comp_sumCircles]
    exact hns
  · intro p hp
    rw [iUnion_sumCircles] at hp ⊢
    exact hBr p hp
  · exact disjoint_left.1 hdisj (image_mono ball_subset_closedBall hm) (Or.inr rfl)
  · rw [range_comp_sumCircles, range_comp_sumCircles]
    exact hcl

end FurtherTheory.FloerNaturality.Placement

end
