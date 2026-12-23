/-
The weight of the disc of a cell.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.CornerEnergy
import Canon.Lemmas.FurtherProofs.BorderedCells.CornerWeight

/-!
# The weight of a cell

For every path of structures the disc of a cell has a weight that tends to zero exactly at the
corners, against which the energy of the map of every curve with this domain is finite.

## Main results

* `FurtherProofs.BorderedCells.exists_isWeight`: the weight.
* `FurtherProofs.BorderedCells.exists_isWeight_integrableOn`: the finite energy.
-/

open Set Filter Metric MeasureTheory HeegaardFloer BorderedFloer BorderedFloer.Strips
  FloerTheory.BorderedNice
open scoped Topology Manifold

noncomputable section

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {Φ : ℂ → H.Surface} {J : H.StructureFamily} {V : Set H.Surface}

/-- **The weight of a cell.**  Its square is at most a multiple of the distance from each corner in
a flat chart. -/
theorem exists_isWeight (hΦ : C.IsDiscParam Φ) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ w, IsWeight (discStructure Φ J) (C.cornerSet Φ) w ∧ ∀ c ∈ C.cornerSet Φ,
      ∃ (b : OpenPartialHomeomorph H.Surface ℂ) (A : ℝ), IsFlatChart H b ∧ Φ c ∈ b.source ∧
        ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ b.source → w z ^ 2 ≤ A * ‖b (Φ z)‖ := by
  suffices h : ∀ S ⊆ C.cornerSet Φ, S.Finite → ∀ O : Set ℂ, (∀ c ∈ S, O ∈ 𝓝 c) →
      ∃ w, IsWeight (discStructure Φ J) S w ∧ (∀ z ∈ ball (0 : ℂ) 1, z ∉ O → w z = 1) ∧ ∀ c ∈ S,
        ∃ (b : OpenPartialHomeomorph H.Surface ℂ) (A : ℝ), IsFlatChart H b ∧ Φ c ∈ b.source ∧
          ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ b.source → w z ^ 2 ≤ A * ‖b (Φ z)‖ by
    obtain ⟨w, hw, -, hb⟩ := h _ subset_rfl hΦ.finite_cornerSet univ fun _ _ => univ_mem
    exact ⟨w, hw, hb⟩
  intro S hS hfin
  induction S, hfin using Set.Finite.induction_on with
  | empty => exact fun O _ => ⟨fun _ => 1, isWeight_one, fun _ _ _ => rfl, by simp⟩
  | @insert c S hcS hfin ih =>
    intro O hO
    obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl c hcS
    -- disjoint closed neighbourhoods
    obtain ⟨w₁, hw₁, hw₁O, b, A, hb, hcb, hA⟩ := exists_isWeight_corner hΦ hn hJ
      (hS (mem_insert c S))
      (inter_mem (hO c (mem_insert c S)) (closedBall_mem_nhds c (half_pos hε)))
    obtain ⟨w₂, hw₂, hw₂O, hw₂b⟩ := ih ((subset_insert c S).trans hS)
      (O ∩ (closedBall c (2 * ε / 3))ᶜ) fun s hs =>
        inter_mem (hO s (mem_insert_of_mem c hs)) (isClosed_closedBall.isOpen_compl.mem_nhds
          fun h => hεS (mem_ball.2 ((mem_closedBall.1 h).trans_lt (by linarith))) hs)
    have h12 : ∀ z ∈ ball (0 : ℂ) 1, w₁ =ᶠ[𝓝 z] (fun _ => 1) ∨ w₂ =ᶠ[𝓝 z] fun _ => 1 := by
      intro z hz
      rcases lt_or_ge (dist z c) (2 * ε / 3) with h | h
      · refine .inr ?_
        filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ball.mem_nhds (mem_ball.2 h)] with y hy hyc
        exact hw₂O y hy fun hO => hO.2 (ball_subset_closedBall hyc)
      · refine .inl ?_
        filter_upwards [isOpen_ball.mem_nhds hz, isClosed_closedBall.isOpen_compl.mem_nhds
          (show z ∈ (closedBall c (ε / 2))ᶜ from fun hc => by
            linarith [mem_closedBall.1 hc])] with y hy hyc
        exact hw₁O y hy fun hO => hyc hO.2
    refine ⟨fun z => w₁ z * w₂ z, singleton_union (a := c) (s := S) ▸ hw₁.mul hw₂ h12,
      fun z hz hzO => ?_, fun s hs => ?_⟩
    · show w₁ z * w₂ z = 1
      rw [hw₁O z hz fun h => hzO h.1, hw₂O z hz fun h => hzO h.1, one_mul]
    · have hle : ∀ z ∈ ball (0 : ℂ) 1, (w₁ z * w₂ z) ^ 2 ≤ w₁ z ^ 2 ∧
          (w₁ z * w₂ z) ^ 2 ≤ w₂ z ^ 2 := fun z hz => by
        obtain ⟨h1, h1'⟩ := hw₁.mem_Ioc z hz
        obtain ⟨h2, h2'⟩ := hw₂.mem_Ioc z hz
        rw [mul_pow]
        exact ⟨mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h2.le h2'),
          mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h1.le h1')⟩
      rcases hs with rfl | hs
      · exact ⟨b, A, hb, hcb, fun z hz hzb => (hle z hz).1.trans (hA z hz hzb)⟩
      · obtain ⟨b', A', hb', hsb, hA'⟩ := hw₂b s hs
        exact ⟨b', A', hb', hsb, fun z hz hzb => (hle z hz).2.trans (hA' z hz hzb)⟩

/-- **The weight and the energy.**  Against the weight the energy of the map of every curve with the
domain of the cell is finite. -/
theorem exists_isWeight_integrableOn (hΦ : C.IsDiscParam Φ) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ w, IsWeight (discStructure Φ J) (C.cornerSet Φ) w ∧ ∀ (X : Type) [TopologicalSpace X]
      [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [BorderedRiemannSurface X]
      (K : H.StructureFamily) (V' : Set H.Surface) (Pm Pp E : Set X) (u : X → H.Surface)
      (v : X → ℂ) (f : H.Surface → ℂ),
      (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V' →
      H.IsEmbeddedCurve K x y ρs Pm Pp E u v → H.IsDomain u n → IsCellMap C K f →
      (∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q) →
      IntegrableOn (fun z => w z * ‖fderiv ℝ (fun z => (f (Φ z)).re) z‖ ^ 2) (ball 0 1) := by
  obtain ⟨w, hw, hb⟩ := exists_isWeight hΦ hn hJ
  refine ⟨w, hw, fun X _ _ _ _ K V' Pm Pp E u v f hK h hdom hf hfv => ?_⟩
  have hcor : ∀ a ∈ x.1 \ y.1 ∪ y.1 \ x.1, ∃ (b : OpenPartialHomeomorph H.Surface ℂ) (A : ℝ),
      IsFlatChart H b ∧ a ∈ b.source ∧
        ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ b.source → w z ^ 2 ≤ A * ‖b (Φ z)‖ := fun a ha => by
    obtain ⟨c, hc, rfl⟩ := hΦ.exists_mem_sphere (.inl (C.corners_subset_edges ha).1)
    exact hb c ⟨hc, ha⟩
  have : Nonempty (OpenPartialHomeomorph H.Surface ℂ) := ⟨chartAt ℂ H.puncture⟩
  choose! b A hbf hab hA using hcor
  have hfin : (x.1 \ y.1 ∪ y.1 \ x.1).Finite := by
    rw [← C.bot_eq, ← C.top_eq]
    exact ((finite_Iio _).image _).union ((finite_Iio _).image _)
  obtain ⟨B, hB⟩ := (hfin.image A).bddAbove
  refine integrableOn_weight_mul hK h hdom hf hfv hΦ (fun a ha => ⟨hbf a ha, hab a ha⟩)
    hw.contDiffOn.continuousOn (fun z hz => Ioc_subset_Icc_self (hw.mem_Ioc z hz)) (A := B)
    fun z hz a ha hza => (hA a ha z hz hza).trans (mul_le_mul_of_nonneg_right
      (hB (mem_image_of_mem A ha)) (norm_nonneg _))

end FurtherProofs.BorderedCells
