/-
The value of a cocycle on a closed surface is the sum of its values on discs round its support.
-/
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.Manifold.SupportedCocycle
import Canon.Lemmas.FurtherNotions.TransverseCount.PlaneMaps
import Canon.Lemmas.FurtherNotions.TransverseCount.Triangle

/-!
# Discs of a surface

A positive embedded disc of an oriented surface is a chain that represents the orientation inside
the disc.  So the value of a cocycle on a closed oriented surface is the sum of its values on
disjoint discs that cover its support.

## Main definition and result

* `TransverseCount.discSquare`: the square that covers the disc of radius `r` in the plane.
* `TransverseCount.linearCombination_eq_sum_discs`
-/

open AlgebraicTopology FloerTheory.NegativeDefinite.TraceSquare Function Metric Module Set
open Manifold.FlatTorus (cubeCentre)
open scoped Manifold ContDiff Topology

noncomputable section

namespace TransverseCount

variable {r : ℝ}

/-- The square, collapsed onto the disc of radius `r`. -/
def discSquare (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(Plane, Plane) :=
  ⟨fun w => clip r (backSquare w),
    (continuous_clip (by linarith [hr.1])).comp continuous_backSquare⟩

variable {G : Type} [TopologicalSpace G]

/-- The boundary of a disc. -/
theorem singularChainBoundary_push_discSquare_mem (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (d : C(Plane, G)) :
    singularChainBoundary G 2 (singularChainPush 2 (d.comp (discSquare hr)) squareChain) ∈
      singularChainsIn G (d '' {v | ‖v‖ = r}) 1 := by
  rw [singularChainBoundary_singularChainPush]
  refine singularChainPush_mem_singularChainsIn 1 _ (fun w hw => ?_)
    singularChainBoundary_squareChain_mem
  refine ⟨_, norm_clip_of_ge (by linarith [hr.1]) (hr.2.le.trans (norm_backSquare_of_side ?_)), rfl⟩
  obtain ⟨j, hj⟩ := hw
  fin_cases j
  · exact hj.elim Or.inl fun h => Or.inr (Or.inl h)
  · exact Or.inr (Or.inr hj)

variable [T2Space G] [ChartedSpace Plane G] [IsManifold (𝓡 2) ∞ G]
  {oG : Manifold.Orientation (𝓡 2) G} {d : C(Plane, G)}

/-- A positive disc represents the orientation inside. -/
theorem isLocalCycleAt_push_discSquare (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hdi : Injective d)
    (hdo : (Manifold.Orientation.euclidean 2).Preserves oG d) {v : Plane} (hv : ‖v‖ < r) :
    Manifold.IsLocalCycleAt oG
      (singularChainPush 2 (d.comp (discSquare hr)) squareChain) (d v) := by
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hc : backSquare (cubeCentre 2) = !₂[(1 / 3 : ℝ), -(1 / 3)] := by
    ext i
    fin_cases i <;> simp [backSquare, Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
  have hcr : ‖backSquare (cubeCentre 2)‖ < r := by
    rw [hc, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine lt_trans ((Real.sqrt_lt' (by norm_num)).2 ?_) hr.1
    simp
    norm_num
  have hD : IsOpen {w : Plane | ‖backSquare w‖ < r} :=
    isOpen_lt continuous_backSquare.norm continuous_const
  have hdD : ∀ w, ‖backSquare w‖ < r → d.comp (discSquare hr) w = d (backSquare w) := fun w hw =>
    congrArg d (clip_of_le hr0 hw.le)
  have huniq : ∀ v w, ‖backSquare w‖ < r → d.comp (discSquare hr) v = d.comp (discSquare hr) w →
      v = w := fun v w hw e =>
    backSquare_injective (eq_of_clip_eq hr0 (hdi (e.trans (hdD w hw))) hw)
  have hs : oG.HasLocalSign (d.comp (discSquare hr)) (cubeCentre 2) 1 := by
    have h1 : oG.HasLocalSign d (backSquare (cubeCentre 2)) 1 :=
      Manifold.Orientation.hasLocalSign_of_preservesAt (hdo _) ((hd _).mdifferentiableAt (by simp))
        (Filter.Eventually.of_forall fun _ => d.continuous.continuousAt)
    refine h1.comp_backSquare.congr ?_
    filter_upwards [hD.mem_nhds hcr] with w hw
    exact (hdD w hw).symm
  have h : Manifold.IsLocalCycleAt oG (singularChainPush 2 (d.comp (discSquare hr)) squareChain)
      (d (backSquare (cubeCentre 2))) := by
    have := hs.isLocalCycleAt_push hD hcr (fun v _ w hw => huniq v w hw) (fun v => huniq v _ hcr)
      isLocalCycleAt_squareChain
    rwa [one_smul, hdD _ hcr] at this
  have hΩ : IsOpen (d '' ball 0 r) := hd.isOpenMap _ isOpen_ball
  have hΩc : IsPreconnected (d '' ball 0 r) :=
    (convex_ball _ _).isPreconnected.image _ d.continuous.continuousOn
  have hbd : singularChainBoundary G 2 (singularChainPush 2 (d.comp (discSquare hr)) squareChain) ∈
      singularChainsIn G (d '' ball 0 r)ᶜ 1 := by
    refine singularChainsIn_mono ?_ _ (singularChainBoundary_push_discSquare_mem hr d)
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    obtain rfl := hdi hwv
    exact (mem_ball_zero_iff.1 hw).ne hv
  have hi : ∀ y ∈ d '' ball 0 r, (𝓡 2).IsInteriorPoint y := fun _ _ =>
    BoundarylessManifold.isInteriorPoint
  exact h.of_isPreconnected finrank_euclideanSpace_fin hΩ hΩc hi hbd
    ⟨_, mem_ball_zero_iff.2 hcr, rfl⟩ ⟨_, mem_ball_zero_iff.2 hv, rfl⟩

/-- **The value of a cocycle on a closed surface** is the sum of its values on disjoint discs that
cover its support. -/
theorem linearCombination_eq_sum_discs (hr : r ∈ Ioo (3 / 4 : ℝ) 1) {b : singularChain G 2}
    (hb : Manifold.IsFundamentalCycle oG b) {ι : Type*} [Fintype ι] {d : ι → C(Plane, G)}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hdi : ∀ i, Injective (d i))
    (hdo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves oG (d i))
    (hdd : Pairwise fun i j => Disjoint (d i '' closedBall 0 1) (d j '' closedBall 0 1)) {K : Set G}
    (hK : IsCompact K) (hKd : ∀ y ∈ K, ∃ i, y ∈ d i '' ball 0 r) {φ : singularCochain G ℤ 2}
    (hφ : φ ∈ relativeCocycles ℤ G ℤ Kᶜ 2) :
    Finsupp.linearCombination ℤ φ b = ∑ i, Finsupp.linearCombination ℤ φ
      (singularChainPush 2 ((d i).comp (discSquare hr)) squareChain) := by
  classical
  let κ : ι → singularChain G 2 := fun i =>
    singularChainPush 2 ((d i).comp (discSquare hr)) squareChain
  have hi : ∀ y ∈ K, (𝓡 2).IsInteriorPoint y := fun _ _ => BoundarylessManifold.isInteriorPoint
  -- a point inside one of the discs does not lie in another one
  have hne : ∀ {i j : ι} {v w : Plane}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → d i v = d j w → i = j := by
    intro i j v w hv hw h
    by_contra hij
    exact disjoint_left.1 (hdd hij) ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
      ⟨w, mem_closedBall_zero_iff.2 hw, h.symm⟩
  have hbd : singularChainBoundary G 2 b ∈ singularChainsIn G Kᶜ (2 - 1) :=
    singularChainsIn_mono (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; simp) _ hb.2.1
  have hκ : singularChainBoundary G 2 (∑ i, κ i) ∈ singularChainsIn G Kᶜ (2 - 1) := by
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => singularChainsIn_mono ?_ _
      (singularChainBoundary_push_discSquare_mem hr (d i))
    rintro _ ⟨v, hv, rfl⟩ hvK
    obtain ⟨j, w, hw, hwv⟩ := hKd _ hvK
    rw [mem_ball_zero_iff] at hw
    obtain rfl := hne (hw.le.trans hr.2.le) (le_of_eq_of_le hv hr.2.le) hwv
    obtain rfl := hdi _ hwv
    exact hw.ne hv
  have hloc : ∀ y ∈ K, Manifold.IsLocalCycleAt oG (∑ i, κ i) y := fun y hy => by
    obtain ⟨i, v, hv, rfl⟩ := hKd y hy
    rw [mem_ball_zero_iff] at hv
    refine (isLocalCycleAt_push_discSquare hr (hd i) (hdi i) (hdo i) hv).of_homologousRel
      ⟨0, ∑ j ∈ Finset.univ.erase i, κ j, Submodule.sum_mem _ fun j hj => ?_, ?_⟩
    · refine singularChainPush_mem_singularChainsIn_of_forall _ _ (fun w hw => ?_) _
      exact (Finset.ne_of_mem_erase hj) (hne ((norm_clip_le (by linarith [hr.1]) _).trans hr.2.le)
        (hv.le.trans hr.2.le) hw)
    · rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact (sub_eq_zero.2 (add_sub_cancel_left _ _)).symm
  rw [← map_sum]
  exact Manifold.linearCombination_eq_of_forall_isLocalCycleAt (R := ℤ) (o := oG)
    finrank_euclideanSpace_fin hK hi hbd hκ (fun y hy => hb.2.2 y (hi y hy)) hloc
    (mem_singularCocycles.1 hφ.2) (mem_relativeCochains_iff_isVanishingOn.1 hφ.1)

end TransverseCount
