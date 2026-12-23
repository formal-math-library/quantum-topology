/-
The maps of two cobordisms of the empty web that do not compose.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Homology
import Canon.Lemmas.GaugeAnalysis.WebDoors.Cobordism
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver

/-!
# Maps that do not compose

The bifold of the empty web with the round metric is marked on the ball at infinity and on a room
with a wall apart from it.  The homology is one-dimensional as before.  A product cobordism with one
door in the wall induces the identity.  Its composite with itself has two doors and induces zero.

## Main results

* `GaugeAnalysis.WebDoors.nontrivial_homology`: the homology is not zero.
* `GaugeAnalysis.WebDoors.exists_not_comp`: the maps do not compose.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis.BifoldConnection GaugeAnalysis.EmptyWebFlat GaugeAnalysis.EmptyWebValue
open GaugeAnalysis.Marking GaugeAnalysis.WebAtlas FurtherProofs.Orbifold.Official
open GaugeAnalysis.WebProductCylinder (noPerturbation)

noncomputable section

namespace GaugeAnalysis.WebDoors

variable {r : ℝ} (hr : 0 < r)

/-- The origin of space is apart from the ball at infinity and the Hopf link. -/
theorem toSphere_zero_notMem : toSphere 0 ∉ range fromInfinity := by
  rintro ⟨y, hy⟩
  have h : (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) = -1 := by
    simpa [fromInfinity, toSphere] using
      congrArg (fun p : ThreeSphere => (p : EuclideanSpace ℝ (Fin 4)) 3) hy
  rw [div_eq_iff (by positivity)] at h
  linarith

/-- A room with a wall about the origin of space. -/
theorem exists_wall : Nonempty (Wall (flatAtlas hr) (markedBall r)) := by
  refine nonempty_wall (m := toSphere 0) ?_ ?_
  · rintro (h | ⟨y, -, h⟩)
    · simp [Web.empty] at h
    · exact toSphere_zero_notMem ⟨y, h⟩
  · have hc : IsClosed (fromInfinity '' Metric.closedBall 0 r) :=
      ((isCompact_closedBall _ _).image continuous_fromInfinity).isClosed
    refine Filter.mem_of_superset (hc.isOpen_compl.mem_nhds fun ⟨y, _, h⟩ =>
      toSphere_zero_notMem ⟨y, h⟩) (compl_subset_compl.2 (image_mono Metric.ball_subset_closedBall))

variable {hr} (W : Wall (flatAtlas hr) (markedBall r))

/-- The restriction to the ball at infinity of a connection marked on the region. -/
theorem exists_restriction (c : MarkedConnection (flatAtlas hr) W.region (hopfArc r)) :
    ∃ (L : SpinLift c.bundle (markedBall r \ (sharpSet Web.empty r ∪ hopfArc r)))
      (_ : L.IsMarking (markedBall r) (hopfArc r)), c.spin.IsCompatible L
        (markedBall r \ (sharpSet Web.empty r ∪ hopfArc r)) fun _ _ => 1 :=
  have ⟨L, hL, _, _, h⟩ := exists_innerMarking c.isMarking (isOpen_markedBall r) subset_union_left
  ⟨L, hL, h⟩

private theorem isOriented_flatAtlas (hr : 0 < r) : (flatAtlas hr).IsOriented :=
  isOriented_of_isPositiveAtlas (isPositiveAtlas_flatAtlas hr)

private theorem connectedSpace_threeSphere : ConnectedSpace ThreeSphere :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)

/-- The round metric is good without perturbation. -/
theorem isGoodUpTo_roundMetric :
    IsGoodUpTo (roundMetric hr) (noPerturbation (flatAtlas hr) W.region (hopfArc r)) 2 :=
  have := connectedSpace_threeSphere
  isGoodUpTo_of_hasPositiveTerm (roundMetric hr) (isOriented_flatAtlas hr) convex_band
    (hasPositiveTerm_roundMetric (isOriented_flatAtlas hr)) (by norm_num) (fun c hm _ hγ h =>
      have ⟨_, hL, _⟩ := exists_restriction W c
      EmptyWebValue.eq_zero_of_covDeriv_eq_zero (remarked c hL)
        ((mem_criticalSet_nil_iff _ _).1 hm).2 hγ h) 2

/-- The data marked on the region. -/
abbrev doorData : FloerData (𝓡 3) (sharpSet Web.empty r) W.region (hopfArc r) :=
  W.data ⟨isOriented_flatAtlas hr, convex_band⟩ (roundMetric hr) (isGoodUpTo_roundMetric W)

/-- **No trajectory has index one.** -/
theorem isEmpty_trajectory (x y : (doorData W).CriticalClass) :
    IsEmpty ((doorData W).Trajectory x y) := by
  refine ⟨fun ⟨⟨m, C⟩, hm, β, hβ, h, h1, _⟩ => ?_⟩
  obtain ⟨v, s, hv⟩ := exists_isContactForm_roundMetric (isOriented_flatAtlas hr)
  have := connectedSpace_threeSphere
  have h2 := even_of_hasIndex (roundMetric hr) (isOriented_flatAtlas hr) convex_band hv
    (fun B hB => (Supplements.isGoodOver (doorData W).isGood
      ⟨m.bundle, B, hB.1, m.spin, m.isMarking⟩ hB).1)
    hm.1 hβ.1 h h1
  exact absurd h2 (by decide)

/-- The arc lies in the ball. -/
theorem hopfArc_subset (hr : 0 < r) : hopfArc r ⊆ markedBall r := by
  refine image_mono fun x ⟨h1, h2, h3, h4⟩ => ?_
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- **There is one class of flat marked connections.** -/
theorem nonempty_unique : Nonempty (Unique (doorData W).CriticalClass) := by
  obtain ⟨L, hL⟩ := W.exists_isMarking (hopfArc_subset hr) (isMarking_arcLift hr)
  let c : (doorData W).CriticalPoint :=
    ⟨⟨flatBundle hr, 0, isConnection_zero hr, L, hL⟩, mem_criticalSet_zero hr (roundMetric hr) _⟩
  refine ⟨⟨⟨Quot.mk _ c⟩, fun x => Quot.inductionOn x fun c' => Quot.sound ?_⟩⟩
  obtain ⟨L₁, h1, h2⟩ := exists_restriction W c'.1
  obtain ⟨L₂, h1', h2'⟩ := exists_restriction W c.1
  obtain ⟨τ, h3, h4, h5⟩ := exists_isIso (remarked c'.1 h1) (remarked c.1 h1')
    ((mem_criticalSet_nil_iff _ _).1 c'.2).2 ((mem_criticalSet_nil_iff _ _).1 c.2).2
  exact ⟨τ, h3, h4, W.isCompatible (hopfArc_subset hr) h3 (isOpen_offArc hr)
    (isCompatible_congr (isCompatible_trans (isBundleIso_refl _) subset_rfl
      (isCompatible_trans h3 subset_rfl h2 h5) (isCompatible_one_symm h2')) fun i x _ => by simp)⟩

/-- **The homology is not zero.** -/
theorem nontrivial_homology : Nontrivial (doorData W).homology := by
  obtain ⟨h⟩ := nonempty_unique W
  obtain ⟨e⟩ := nonempty_homology_equiv_of_unique _ (isEmpty_trajectory W)
  exact e.symm.injective.nontrivial

/-- The times of the doors of the composite of a cobordism with itself. -/
theorem mem_doors_iff (t : ℝ) : t ∈ Ioo (1 / 8 : ℝ) (3 / 8) ∪ Ioo (5 / 8) (7 / 8) ↔
    (if t < 1 / 2 then 2 * t else 2 * t - 1) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  simp only [mem_union, mem_Ioo]
  split_ifs with h
  · exact ⟨fun h' => by rcases h' with h' | h' <;> constructor <;> linarith,
      fun h' => Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨fun h' => by rcases h' with h' | h' <;> constructor <;> linarith,
      fun h' => Or.inr ⟨by linarith, by linarith⟩⟩

/-- **Maps that do not compose.**  A product cobordism of the bifold of the empty web induces the
identity of a homology that is not zero, and its composite with itself induces zero. -/
theorem exists_not_comp (hr : 0 < r) :
    ∃ (U : Set ThreeSphere) (a : FloerData (𝓡 3) (sharpSet Web.empty r) U (hopfArc r))
      (V V' : Set (ℝ × ThreeSphere)) (hV : ∀ t ∉ Icc (0 : ℝ) 1, {p | (t, p) ∈ V} = U)
      (hV' : ∀ t ∉ Icc (0 : ℝ) 1, {p | (t, p) ∈ V'} = U),
      V' = {q | (if q.1 < 1 / 2 then 2 * q.1 else 2 * q.1 - 1, q.2) ∈ V} ∧
        Nontrivial a.homology ∧ (regionCylinder a hV).InducesMap LinearMap.id ∧
          (regionCylinder a hV').InducesMap 0 := by
  obtain ⟨W⟩ := exists_wall hr
  have hd : ∀ {a b : ℝ}, a < b → IsDoor (Ioo a b) := fun h =>
    ⟨isOpen_Ioo, convex_Ioo _ _, nonempty_Ioo.2 h⟩
  have h1 : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Icc 0 1 := fun t ht => by
    constructor <;> linarith [ht.1, ht.2]
  have h2 : Ioo (1 / 8 : ℝ) (3 / 8) ∪ Ioo (5 / 8) (7 / 8) ⊆ Icc 0 1 := by
    rintro t (ht | ht) <;> constructor <;> linarith [ht.1, ht.2]
  have h3 := Wall.inducesMap_of_door (W := W) (hJ := h1) (hopfArc_subset hr) (isOpen_markedBall r)
    (isOpen_offArc hr) (hd (by norm_num)) (hg := isGoodUpTo_roundMetric W)
    (hA := ⟨isOriented_flatAtlas hr, convex_band⟩)
  have h4 := Wall.inducesMap_of_doors (W := W) (hJ := h2) (hopfArc_subset hr) (isOpen_markedBall r)
    (isOpen_offArc hr) (hd (by norm_num)) (hd (by norm_num)) (disjoint_left.2
      fun t ht ht' => by linarith [ht.2, ht'.1]) (hg := isGoodUpTo_roundMetric W)
    (hA := ⟨isOriented_flatAtlas hr, convex_band⟩)
  refine ⟨W.region, doorData W, _, _, W.slice_doorRegion h1, W.slice_doorRegion h2, ?_,
    nontrivial_homology W, h3, h4⟩
  ext q
  exact or_congr_right (and_congr_left' (mem_doors_iff q.1))

end GaugeAnalysis.WebDoors

end
