/-
The instantons of a product cylinder without perturbation are the trajectories of the bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebFloer.Velocity
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Isomorphism
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Flow
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Frame
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Lifts
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Near
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Transfer
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver

/-!
# Instantons of the product cylinder as trajectories

Without perturbation an instanton of the product cylinder over a compact bifold is, in a temporal
frame, a trajectory on the bundle of its first limit, between two connections isomorphic to its
limits.  So the product cylinder is as good as the bifold, and an instanton of index zero is
constant in time: its limits are isomorphic.

## Main definitions

* `GaugeAnalysis.WebTemporalGauge.TrajectoryFrame`: a temporal frame with its limits.

## Main results

* `GaugeAnalysis.WebTemporalGauge.exists_trajectoryFrame`: instantons are trajectories.
* `GaugeAnalysis.WebTemporalGauge.isGoodUpTo_cobordism`: regularity.
* `GaugeAnalysis.WebTemporalGauge.isIso_of_hasIndex_zero`: instantons of index zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}

/-- The marked connection `c` in the frames of an isomorphism `ε` from a marked bundle. -/
def inFrame (c : MarkedConnection A U w) {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w)
    {ε : FrameZeroForm A} (hε : P.IsBundleIso c.bundle ε) : MarkedConnection A U w where
  bundle := P
  form := Marking.carriedForm (fun i x => star (ε i x)) c.form
  isConnection := Marking.isConnection_carriedForm (isBundleIso_star hε) c.isConnection
  spin := L
  isMarking := hL

/-- It is isomorphic to the connection if the isomorphism lifts. -/
theorem isIso_inFrame {c : MarkedConnection A U w} {L : SpinLift P (U \ (S ∪ w))}
    (hL : L.IsMarking U w) {ε : FrameZeroForm A} (hε : P.IsBundleIso c.bundle ε)
    (h : L.IsCompatible c.spin (U \ (S ∪ w)) ε) :
    c.IsIso (inFrame c hL hε) fun i x => star (ε i x) :=
  ⟨isBundleIso_star hε, Marking.carries_carriedForm (isBundleIso_star hε), isCompatible_symm hε h⟩

variable (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)} {g : BifoldMetric A}

/-- A temporal frame in which a triple on the product cylinder is a trajectory on the bundle of its
first limit. -/
structure TrajectoryFrame (T : (cobordism hA hD g (noPerturbation A U w)).Triple) where
  /-- The frame. -/
  frame : FrameZeroForm (atlas A)
  /-- It is temporal. -/
  isTemporalFrame : IsTemporalFrame T.2.1.bundle T.1.bundle T.1.form frame
  /-- It lifts to the markings. -/
  isCompatible : (spin T.2.1.spin).IsCompatible T.1.spin
    ((univ ×ˢ U) \ (univ ×ˢ S ∪ univ ×ˢ w)) frame
  /-- Its limits at the two ends. -/
  limit : Bool → FrameZeroForm A
  /-- The frame tends to them. -/
  hasEndLimit : ∀ e, HasEndLimit e frame (limit e)
  /-- The first is an automorphism of the bundle of the first limit. -/
  isBundleIso_left : T.2.1.bundle.IsBundleIso T.2.1.bundle (limit false)
  /-- The second is an isomorphism to the bundle of the second limit. -/
  isBundleIso_right : T.2.1.bundle.IsBundleIso T.2.2.bundle (limit true)
  /-- The first lifts to the markings. -/
  isCompatible_left : T.2.1.spin.IsCompatible T.2.1.spin (U \ (S ∪ w)) (limit false)
  /-- The second lifts to the markings. -/
  isCompatible_right : T.2.1.spin.IsCompatible T.2.2.spin (U \ (S ∪ w)) (limit true)
  /-- The connection is a trajectory between its limits in these frames. -/
  isFlowLine : IsFlowLine g (noPerturbation A U w) T.2.1.spin
    (inFrame T.2.1 T.2.1.isMarking isBundleIso_left).form
      (inFrame T.2.2 T.2.1.isMarking isBundleIso_right).form (gaugePath frame T.1.form)

/-- **Instantons are trajectories**, on a compact bifold without perturbation. -/
theorem exists_trajectoryFrame [CompactSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {T : (cobordism hA hD g (noPerturbation A U w)).Triple}
    (hT : (cobordism hA hD g (noPerturbation A U w)).IsInstanton T) :
    Nonempty (TrajectoryFrame hA T) := by
  obtain ⟨hα, hβ, hl, hr, -, -, -⟩ := id hT
  obtain ⟨K, hK, hK1⟩ := exists_temporalFrame T.1.isConnection hl.1
  have hcl : IsProductLift false T.2.1.spin T.1.spin := ⟨hl.2.1, hl.2.2.1⟩
  have hcr : IsProductLift true T.2.2.spin T.1.spin := ⟨hr.2.1, hr.2.2.1⟩
  have hcomp := isCompatible_temporalFrame hK.isBundleIso hK1 hcl
  obtain ⟨ε₀, h1, h2, h3⟩ := exists_endLimit false g hK T.1.isConnection hl.1
    T.2.1.isConnection hl.2.2.2
  obtain ⟨ε₁, k1, k2, k3⟩ := exists_endLimit true g hK T.1.isConnection hr.1
    T.2.2.isConnection hr.2.2.2
  obtain ⟨s, hs, hsn⟩ := h2.exists_near hK.isBundleIso hl.1 h1 one_pos
  obtain ⟨t, ht, htn⟩ := k2.exists_near hK.isBundleIso hr.1 k1 one_pos
  have hsmooth : ∀ B : FrameOneForm A, (∀ i μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i)) →
      IsSmoothPath univ fun t => ((0 : FrameZeroForm A), gaugePath K T.1.form t - B) :=
    fun B hB i => ⟨contDiffOn_const, fun μ =>
      (hK.contDiffOn_gaugePath T.1.isConnection i μ).sub
        ((hB i μ).comp contDiff_snd.contDiffOn fun p hp => hp.2)⟩
  exact ⟨{
    frame := K
    isTemporalFrame := hK
    isCompatible := hcomp
    limit := fun e => if e then ε₁ else ε₀
    hasEndLimit := fun e => by cases e; exacts [h2, k2]
    isBundleIso_left := h1
    isBundleIso_right := k1
    isCompatible_left := isCompatible_of_near false hK.isBundleIso hl.1 hcl hcomp h1 hs hsn
    isCompatible_right := isCompatible_of_near true hK.isBundleIso hr.1 hcr hcomp k1 ht htn
    isFlowLine := ⟨hK.isConnection_gaugePath T.1.isConnection,
      hK.contDiffOn_gaugePath T.1.isConnection,
      fun t i μ x hx => flow_gaugePath hA hT hK T.2.1.spin t i μ hx,
      (isExpSmall_half (hsmooth _ (Marking.isConnection_carriedForm (isBundleIso_star h1)
        T.2.1.isConnection).1)).1 h3,
      (isExpSmall_half (hsmooth _ (Marking.isConnection_carriedForm (isBundleIso_star k1)
        T.2.2.isConnection).1)).2 k3⟩ }⟩

variable {hA} {T : (cobordism hA hD g (noPerturbation A U w)).Triple}

namespace TrajectoryFrame

/-- The limits of an instanton in the frames of a trajectory are critical. -/
theorem mem_criticalSet [T2Space M] [IsManifold I ∞ M] (F : TrajectoryFrame hA T)
    (hT : (cobordism hA hD g (noPerturbation A U w)).IsInstanton T) :
    (inFrame T.2.1 T.2.1.isMarking F.isBundleIso_left).form ∈
        criticalForms g (noPerturbation A U w) T.2.1.spin ∧
      (inFrame T.2.2 T.2.1.isMarking F.isBundleIso_right).form ∈
        criticalForms g (noPerturbation A U w) T.2.1.spin :=
  ⟨mem_criticalSet_of_isIso g _
      (isIso_inFrame T.2.1.isMarking F.isBundleIso_left F.isCompatible_left) hT.1,
    mem_criticalSet_of_isIso g _
      (isIso_inFrame T.2.1.isMarking F.isBundleIso_right F.isCompatible_right) hT.2.1⟩

/-- The limits of the frame are smooth. -/
theorem contDiffOn_limit (F : TrajectoryFrame hA T) (e : Bool) (i : A.Index) :
    ContDiffOn ℝ ∞ (F.limit e i) (A.domain i) := by
  cases e
  exacts [F.isBundleIso_left.1 i, F.isBundleIso_right.1 i]

/-- The trajectory has the index of the instanton. -/
theorem hasIndex [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] (F : TrajectoryFrame hA T)
    {d : ℤ} (h : (cobordism hA hD g (noPerturbation A U w)).HasIndex T d) :
    HasIndex g (noPerturbation A U w) T.2.1.spin (gaugePath F.frame T.1.form) d :=
  ((hasIndex_iff_gaugePath hA F.isTemporalFrame F.hasEndLimit F.contDiffOn_limit _).1 h).2

end TrajectoryFrame

/-- **The product cylinder is as good as the bifold**, without perturbation. -/
theorem isGoodUpTo_cobordism [CompactSpace M] [T2Space M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] {k : ℤ} (h : IsGoodUpTo g (noPerturbation A U w) k) :
    (cobordism hA hD g (noPerturbation A U w)).IsGoodUpTo k := by
  intro T hT d hd hi
  obtain ⟨F⟩ := exists_trajectoryFrame hA hT
  obtain ⟨h1, h2⟩ := F.mem_criticalSet hT
  exact (isRegular_iff_gaugePath hA F.isTemporalFrame F.hasEndLimit F.contDiffOn_limit
    T.2.1.spin).2 ((Supplements.isGoodOver h (inFrame T.2.1 T.2.1.isMarking F.isBundleIso_left)
      h1).2 _ h2 _ F.isFlowLine d hd (F.hasIndex hi))

/-- **An instanton of index zero is constant in time:** its limits are isomorphic, and it is
isomorphic to the first of them. -/
theorem isIso_of_hasIndex_zero [CompactSpace M] [T2Space M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] (h : IsGoodUpTo g (noPerturbation A U w) 0)
    (hT : (cobordism hA hD g (noPerturbation A U w)).IsInstanton T)
    (hi : (cobordism hA hD g (noPerturbation A U w)).HasIndex T 0) :
    (∃ τ, T.2.1.IsIso T.2.2 τ) ∧ ∃ τ, (marked T.2.1).IsIso T.1 τ := by
  obtain ⟨F⟩ := exists_trajectoryFrame hA hT
  obtain ⟨h1, h2⟩ := F.mem_criticalSet hT
  set c₀ := inFrame T.2.1 T.2.1.isMarking F.isBundleIso_left with hc₀
  set c₁ := inFrame T.2.2 T.2.1.isMarking F.isBundleIso_right with hc₁
  have hidx := F.hasIndex hi
  obtain ⟨e1, e2⟩ := eq_const_of_isRegular_index_zero (g := g) h1.1 h2.1 F.isFlowLine
    ((Supplements.isGoodOver h c₀ h1).2 _ h2 _ F.isFlowLine 0 le_rfl hidx) hidx
  have i0 : T.2.1.IsIso c₀ fun i x => star (F.limit false i x) :=
    isIso_inFrame T.2.1.isMarking F.isBundleIso_left F.isCompatible_left
  have i1 : T.2.2.IsIso c₁ fun i x => star (F.limit true i x) :=
    isIso_inFrame T.2.1.isMarking F.isBundleIso_right F.isCompatible_right
  have ec : c₀ = c₁ := by
    simp only [hc₀, hc₁, inFrame] at e2 ⊢
    congr 1
  refine ⟨⟨_, isIso_trans i0 (ec ▸ isIso_symm i1)⟩, _, isIso_trans (isIso_marked i0)
    (τ' := F.frame) ⟨F.isTemporalFrame.isBundleIso, fun q z hz μ => ?_, F.isCompatible⟩⟩
  have hf : (marked c₀).form q z μ = gaugeForm F.frame T.1.form q z μ := by
    change form c₀.form q z μ = _
    cases μ using Fin.cases with
    | zero => rw [F.isTemporalFrame.gaugeForm_zero T.1.isConnection, (form_apply _ hz.1).1]
    | succ k => rw [F.isTemporalFrame.gaugeForm_succ T.1.isConnection hz, (form_apply _ hz.1).2, e1]
  have hs := isBundleIso_star F.isTemporalFrame.isBundleIso
  have h3 := carries_symm hs.1 hs.2.1 (Marking.carries_carriedForm (B := T.1.form) hs) q z hz μ
  simp only [star_star] at h3
  rw [hf]
  exact h3

end GaugeAnalysis.WebTemporalGauge

end
