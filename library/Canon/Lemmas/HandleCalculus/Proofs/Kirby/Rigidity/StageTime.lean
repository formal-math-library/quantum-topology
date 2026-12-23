/-
The new time below an upper cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.ThroughDefs
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Times below an upper cut

A map through handles sends an orbit through an upper cut to an orbit through the upper cut of the
target.  A negative time, smooth in the point of the cut, can be chosen at which the image orbit is
still above the lower cut and which comes before the image of the point.

## Main definitions

* `HandleCalculus.IsStagePair`: upper cuts related by a map through handles.

## Main results

* `HandleCalculus.IsStagePair.exists_lowTime`: the time.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h b : M → ℝ} {D : Set M}
  {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {h' b' : M' → ℝ} {D' : Set M'}
  {F G : M → M'}

/-- The cuts `b` and `b'` lie above `h` and `h'`, below them lies nothing that is not reached
through the handles, and the map through handles matches the orbits which cross them. -/
structure IsStagePair (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (h b : M → ℝ)
    (D : Set M) (X' : M' → EuclideanSpace ℝ (Fin 4)) (φ' : ℝ → M' → M') (h' b' : M' → ℝ)
    (D' : Set M') (F G : M → M') : Prop where
  /-- The flow is that of the field. -/
  isFlow : IsFlowOf φ X
  /-- The lower cut. -/
  isFlowCut : IsFlowCut X h
  /-- The upper cut. -/
  isFlowCut_top : IsFlowCut X b
  /-- The flow of the target is that of the field. -/
  isFlow' : IsFlowOf φ' X'
  /-- The lower cut of the target. -/
  isFlowCut' : IsFlowCut X' h'
  /-- The upper cut of the target. -/
  isFlowCut_top' : IsFlowCut X' b'
  /-- The given map is a product. -/
  isProductMap : IsProductMap φ h φ' h' F
  /-- The map through the handles. -/
  isThroughMap : IsThroughMap φ h D φ' h' D' F G
  /-- The lower cut is below the upper one. -/
  below : ∀ x, h x ≤ 0 → b x < 0
  /-- The lower cut of the target is below the upper one. -/
  below' : ∀ x, h' x ≤ 0 → b' x < 0
  /-- Everything below the upper cut is reached. -/
  subset : ∀ x, b x ≤ 0 → x ∈ D
  /-- Everything below the upper cut of the target is reached. -/
  subset' : ∀ x, b' x ≤ 0 → x ∈ D'
  /-- What is reached and does not cross is below. -/
  neg_of_notMem : ∀ x ∈ D, 0 < h x → x ∉ IsFlowCut.crossed φ b → b x < 0
  /-- What is reached in the target and does not cross is below. -/
  neg_of_notMem' : ∀ x ∈ D', 0 < h' x → x ∉ IsFlowCut.crossed φ' b' → b' x < 0
  /-- The crossing orbits correspond. -/
  crossed_iff : ∀ x ∈ D, 0 < h x →
    (G x ∈ IsFlowCut.crossed φ' b' ↔ x ∈ IsFlowCut.crossed φ b)

namespace IsStagePair

variable (S : IsStagePair X φ h b D X' φ' h' b' D' F G)
include S

/-- The points of the upper level are above the lower cut. -/
theorem pos_of_eq {y : M} (hy : b y = 0) : 0 < h y :=
  not_le.1 fun hle => (S.below y hle).ne hy

/-- An orbit above the lower cut which crosses the upper one is reached. -/
theorem mem_of_crossed {x : M} (h0 : 0 < h x) (hx : x ∈ IsFlowCut.crossed φ b) :
    x ∈ D ∧ G x ∈ IsFlowCut.crossed φ' b' ∧
      crossPoint φ' b' (G x) = crossPoint φ' b' (G (crossPoint φ b x)) := by
  set y := crossPoint φ b x
  have hy : b y = 0 := apply_crossPoint hx
  obtain ⟨θ, -, hθ⟩ := S.isThroughMap.exists_time y (S.subset y hy.le) (S.pos_of_eq hy)
  have ex : φ (IsFlowCut.crossTime φ b x) y = x := S.isFlow.apply_neg _ x
  obtain ⟨hxD, e, -⟩ := hθ _ (ex.symm ▸ h0)
  rw [ex] at hxD e
  have hGy : G y ∈ IsFlowCut.crossed φ' b' :=
    (S.crossed_iff y (S.subset y hy.le) (S.pos_of_eq hy)).2 ⟨0, by rw [S.isFlow.map_zero, hy]⟩
  rw [e]
  exact ⟨hxD, (S.isFlowCut_top'.crossTime_flow S.isFlow' hGy _).1,
    crossPoint_flow S.isFlowCut_top' S.isFlow' hGy _⟩

variable [T2Space M] [CompactSpace M]

/-- A smooth choice, on the upper level, of a negative time at which the image orbit is above the
lower cut and which comes before the image of the point. -/
theorem exists_lowTime : ∃ a : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a ∧ ∀ y, b y = 0 →
    a y < 0 ∧ a y < IsFlowCut.crossTime φ' b' (G y) ∧
      0 < h' (φ' (a y) (crossPoint φ' b' (G y))) := by
  set t : M → Set ℝ := fun y => ⋂ (_ : b y = 0),
    {r | r < 0 ∧ r < IsFlowCut.crossTime φ' b' (G y) ∧
      0 < h' (φ' r (crossPoint φ' b' (G y)))}
  have hconv : ∀ y, Convex ℝ (t y) := fun y => convex_iInter fun _ => by
    refine ((convex_Iio (0 : ℝ)).inter ((convex_Iio _).inter
      (isOpen_ordConnected_pos S.isFlowCut' S.isFlow' _).2.convex))
  suffices hloc : ∀ y₀, ∃ r, ∀ᶠ y in 𝓝 y₀, r ∈ t y by
    obtain ⟨a, ha⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 4)
      (n := (⊤ : ℕ∞)) hconv hloc
    exact ⟨a, a.contMDiff, fun y hy => mem_iInter.1 (ha y) hy⟩
  intro y₀
  by_cases hy₀ : b y₀ = 0
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [(S.isFlowCut_top.contMDiff.continuous.tendsto y₀).eventually
      (eventually_ne_nhds hy₀)] with y hy
    exact mem_iInter.2 fun e => absurd e hy
  obtain ⟨hD, hG, -⟩ := S.mem_of_crossed (S.pos_of_eq hy₀) ⟨0, by rw [S.isFlow.map_zero, hy₀]⟩
  have hpos := S.pos_of_eq hy₀
  set w := crossPoint φ' b' (G y₀)
  set τ := IsFlowCut.crossTime φ' b' (G y₀)
  have hw : 0 < h' w := not_le.1 fun hle => (S.below' w hle).ne (apply_crossPoint hG)
  have hm : 0 < h' (φ' (min 0 τ) w) := by
    rcases min_choice 0 τ with e | e <;> rw [e]
    · rwa [S.isFlow'.map_zero]
    · rw [show φ' τ w = G y₀ from S.isFlow'.apply_neg τ (G y₀)]
      exact (S.isThroughMap.mapsTo y₀ hD hpos).1
  obtain ⟨r, hr, hrh⟩ : ∃ r, r < min 0 τ ∧ 0 < h' (φ' r w) :=
    (eventually_nhdsWithin_of_eventually_nhds (s := Iio (min 0 τ))
      ((isOpen_ordConnected_pos S.isFlowCut' S.isFlow' w).1.eventually_mem hm)).and
      self_mem_nhdsWithin |>.exists.imp fun r h => ⟨h.2, h.1⟩
  refine ⟨r, ?_⟩
  have hGc : ContinuousAt G y₀ :=
    (S.isThroughMap.isLocalDiffeomorphAt y₀ hD).contMDiffAt.continuousAt
  have hτc : ContinuousAt (fun y => IsFlowCut.crossTime φ' b' (G y)) y₀ :=
    (S.isFlowCut_top'.contMDiffAt_crossTime S.isFlow' hG).2.continuousAt.comp hGc
  have hwc : ContinuousAt (fun y => h' (φ' r (crossPoint φ' b' (G y)))) y₀ :=
    (S.isFlowCut'.contMDiff.continuous.comp
      (S.isFlow'.contMDiff_time r).continuous).continuousAt.comp
      ((contMDiffAt_crossPoint S.isFlowCut_top' S.isFlow' hG).continuousAt.comp hGc)
  filter_upwards [hτc.eventually (eventually_gt_nhds (hr.trans_le (min_le_right _ _))),
    hwc.eventually (eventually_gt_nhds hrh)] with y h1 h2
  exact mem_iInter.2 fun _ => ⟨hr.trans_le (min_le_left _ _), h1, h2⟩

end IsStagePair

end HandleCalculus

end
