/-
A solution of a long neck on a region whose frontier takes outer tuples.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.PlaneRegions
import Canon.Lemmas.FurtherProofs.NeckTriangles.SplitSum

/-!
# Away from the crossings

Let a map of a compact region of the plane solve the equations of structures of a long neck in the
interior, with outer tuples on the frontier: split, with the sum near the cross and no point in the
band `t ^ 4 < ‖ζ‖ < r`.  If it misses one point of the band, then it misses the band, one point is
inside `‖ζ‖ < t ^ 3` at all times, and the sum, of little area, stays near the cross.

## Main definitions

* `FurtherProofs.NeckTriangles.IsOuterNeckTuple`: split, sum near the cross, no point in a band.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckCoordinate.notMem_band_outside`: the band is missed.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.split_and_near_outside`: the statement.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ}

/-- A tuple that is split at `t ^ 3`, with sum within one half of the cross and no point in the
band `t ^ 4 < ‖ζ‖ < r`. -/
structure IsOuterNeckTuple (c c₀ : BoundaryCoordinates X 1) (β : ℂ → ℝ) (t r : ℝ)
    (y : SymmetricProductSpace (ModelSurface c) (d + 1)) : Prop where
  /-- It is split. -/
  split : y ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ _)).target
  /-- The sum is near the cross. -/
  near : torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ crossNbhd (1 / 2)
  /-- No point is in the band. -/
  notMem : ∀ a ∈ points y, a ∉ neckBand c c₀ (t ^ 4) r

variable [CompactSpace X] {c₀ c : BoundaryCoordinates X 1} {B t : ℝ} {β : ℂ → ℝ} {K : ℝ≥0}
  {χ : AngleTorus → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℂ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℂ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
  {v : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1)} {Q : Set ℂ}
  (hC : IsNeckCoordinate c₀ B t c β) (hQ : IsCompact Q)
  (hJ : ∀ z ∈ interior Q, IsNeckStructure c₀ K χ t c β g (J z) (J' z))
  (hvc : ContinuousOn v Q) (hv : ∀ z ∈ interior Q, SolvesAt (J' z) v z)
include hC hQ hJ hvc hv

/-- **The band is missed** when one of its points is. -/
theorem IsNeckCoordinate.notMem_band_outside {r : ℝ} (hr : r ≤ 2)
    (hbd : ∀ z ∈ Q, z ∉ interior Q → IsOuterNeckTuple c c₀ β t r (v z))
    {q : ModelSurface c} (hq : q ∈ neckBand c c₀ (t ^ 4) r) (hnone : ∀ z ∈ Q, q ∉ points (v z))
    {z : ℂ} (hz : z ∈ Q) {a : ModelSurface c} (ha : a ∈ points (v z)) :
    a ∉ neckBand c c₀ (t ^ 4) r := by
  intro hab
  have := compactSpace_modelSurface c hC.shrunk.target
  have hl : t ^ 20 ≤ t ^ 4 := by
    linarith [hC.radii.1, hC.radii.2.1, hC.radii.2.2.1, pow_pos hC.pos 5, pow_pos hC.pos 20]
  have hband2 : neckBand c c₀ (t ^ 4) r ⊆ neckBand c c₀ (t ^ 4) 2 := by
    rintro _ ⟨b, ⟨hb, hb₀, h1, h2⟩, rfl⟩
    exact (oldMap_mem_neckBand_iff hb).2 ⟨hb₀, h1, h2.trans_le hr⟩
  obtain ⟨w, hw, hqw⟩ := forall_exists_mem_points_of_frontier hQ hvc hv (isOpen_neckBand _ _)
    hband2 (hC.shrunk.isPreconnected_neckBand hl (hr.trans (by norm_num)))
    (fun w hw y ⟨b, hb, hbb⟩ ξ => (hJ w hw).eq_I_band y ⟨b, hb, Or.inr hbb⟩ ξ)
    (fun w hw hwi p hp hpw => (hbd w hw hwi).notMem p hpw hp) hab hz ha q hq
  exact hnone w (interior_subset hw) hqw

open Classical in
/-- **Away from the crossings** the tuples are split and their sums stay near the cross. -/
theorem IsNeckCoordinate.split_and_near_outside {r : ℝ} (hr₃ : t ^ 3 < r) (hr : r ≤ 2)
    (hbd : ∀ z ∈ Q, z ∉ interior Q → IsOuterNeckTuple c c₀ β t r (v z))
    {q : ModelSurface c} (hq : q ∈ neckBand c c₀ (t ^ 4) r) (hnone : ∀ z ∈ Q, q ∉ points (v z))
    {F : ℂ → ℂ} (hFc : ContinuousOn F Q) (hF : ∀ z ∈ Q, AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z))
    (harea : ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ F w).det| <
      ENNReal.ofReal (Real.pi / 4))
    {z : ℂ} (hz : z ∈ Q) :
    v z ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
      (disjoint_outerPiece_innerSide c c₀ _)).target ∧
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z) ∈ crossNbhd (7 / 8) := by
  have hno := fun w hw (a : ModelSurface c) => hC.notMem_band_outside hQ hJ hvc hv hr hbd hq
    hnone (z := w) hw (a := a)
  obtain ⟨-, -, h3, h4, h5⟩ := hC.radii
  have hρ3 := hC.four_mul_le_cube
  -- the tuples are split
  have hsplit : ∀ w ∈ Q, v w ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3))
      (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)).target := by
    intro w hw
    refine (mem_splitChart_target_iff _ _ _).2 ⟨fun a ha => ?_, ?_⟩
    · rcases hC.shrunk.cases_innerSide hρ3 a with h | ⟨b, hb, rfl, hbout⟩
      · exact Or.inr h
      · refine Or.inl ((outerPiece c c₀ (t ^ 3)).map_source
          ((hC.shrunk.mem_outerPiece_source hρ3 (h5.trans_le (by norm_num))).2 fun h => ?_))
        rcases h.2.lt_or_eq with hlt | heq
        · exact hbout ⟨h.1, hlt⟩
        · exact hno w hw _ ha
            ((oldMap_mem_neckBand_iff hb).2 ⟨h.1, by rw [heq]; exact h4, by rw [heq]; exact hr₃⟩)
    · obtain ⟨L, hLQ, hL, hwL, w₀, hw₀, hw₀'⟩ := exists_isPreconnected_reaching_frontier hQ hw
      rw [countP_eq_of_isPreconnected hL (hvc.mono hLQ) (isOpen_innerSide c c₀ _)
        (fun w' hw' a ha hfr => by
          obtain ⟨b, ⟨hb, hb₀, hbs⟩, rfl⟩ := hC.shrunk.frontier_innerSide hρ3
              (h5.trans_le (by norm_num)) hfr
          have hbn : ‖c₀.coord 0 b‖ = t ^ 3 := mem_sphere_zero_iff_norm.1 hbs
          exact hno w' (hLQ hw') _ ha
            ((oldMap_mem_neckBand_iff hb).2 ⟨hb₀, hbn ▸ h4, hbn ▸ hr₃⟩))
        hwL hw₀]
      exact ((mem_splitChart_target_iff _ _ _).1 (hbd w₀ (hLQ hw₀) hw₀').split).2
  refine ⟨hsplit z hz, ?_⟩
  rw [← hF z hz]
  refine proj_mem_crossNbhd_of_isCompact hQ hFc (fun w hw hwi => ?_) (fun w hw ⟨m, n, hcell⟩ => ?_)
    harea hz
  · rw [hF w hw]
    exact crossNbhd_mono (by norm_num) (hbd w hw hwi).near
  have hopen : IsOpen (interior Q ∩ F ⁻¹' frameCell m n) :=
    (hFc.mono interior_subset).isOpen_inter_preimage isOpen_interior (isOpen_frameCell m n)
  filter_upwards [hopen.mem_nhds (show w ∈ interior Q ∩ F ⁻¹' frameCell m n from ⟨hw, hcell⟩)]
    with w' hw'
  have hwQ := interior_subset hw'.1
  obtain ⟨hd, hI⟩ := (hJ w' hw'.1).sum_intertwines hC (hsplit w' hwQ) (by
    rw [← hF w' hwQ]
    exact proj_notMem_punctureDisc hw'.2)
  have hQn : Q ∈ 𝓝 w' := mem_interior_iff_mem_nhds.1 hw'.1
  exact (hv w' hw'.1).differentiableAt_lift (hFc.continuousAt hQn) (eventually_of_mem hQn hF) hd hI

end FurtherProofs.NeckTriangles

end
