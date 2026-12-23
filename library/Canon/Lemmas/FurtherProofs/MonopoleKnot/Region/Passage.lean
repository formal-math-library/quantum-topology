/-
The trajectories near a curve are singled out by a region.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LimitPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Clock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Number

/-!
# Passages of trajectories

The trajectories from one class to another one follow given curves, and one of the curves passes a
hyperplane in a region where nothing else comes near.  Then the trajectories which follow this curve
are those which have a translate in the region and in the hyperplane, and they have only one.

## Main results

* `FurtherProofs.MonopoleKnot.IsPassage.isLocalCut`: one translate of each trajectory.
* `FurtherProofs.MonopoleKnot.SliceDatum.rigidTrajectories_eq_iUnion`: the trajectories of index
  one fall into groups.
* `FurtherProofs.MonopoleKnot.pairwise_disjoint_cutOrbits`: the groups are disjoint.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SliceDatum

variable {D : SliceDatum} {κ Q : Type*} {δ : κ → κ} {T : (ℝ × D.Slice → PairSpace) → κ → ℝ}
  {E : Set (κ → ℝ)} {c : Q → ℝ → κ → ℝ} {R : Set Q} {V : Set ((κ → ℝ) × (κ → ℝ))}
  {s t : D.CriticalClass} {x y : MonopoleFloer.Field D.Slice} {w : ℝ → MonopoleFloer.Field D.Slice}

namespace IsPassage

variable {q : Q} {k : κ} {h : ℝ} {b : (κ → ℝ) → ℝ} (hp : IsPassage δ E c V q k h b)
  (hs : D.IsFollowed T s t c R V)
include hp hs

/-- Trajectories at the passage follow `c q`. -/
theorem follows (hx : s.IsRepresentedBy x) (hy : t.IsRepresentedBy y)
    (hw : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w) (hxy : D.flow x y ≤ 2)
    (h0 : T (D.pathEquiv (0, w)) k = h) (hb : b (T (D.pathEquiv (0, w))) ≤ 0) :
    q ∈ R ∧ b (T (D.pathEquiv (0, w))) < 0 ∧ 0 < T (D.pathEquiv (0, w)) (δ k) * c q 0 (δ k) ∧
      ∃ σ, ∀ τ, (c q τ, T (D.pathEquiv (0, fun θ => w (θ + σ + τ)))) ∈ V := by
  obtain ⟨q', hq, σ, h1⟩ := hs hx hy hw hxy
  have h2 := h1 (-σ)
  simp only [add_neg_cancel_right] at h2
  obtain ⟨rfl, h3, h4⟩ := hp.eq_and_neg h0 hb h2
  exact ⟨hq, h3, h4, σ, h1⟩

variable (hT : D.IsObservable δ T)
include hT

/-- **The passage singles out one translate** of each trajectory which follows `c q`. -/
theorem isLocalCut : D.IsLocalCut s t (fun v => T v k - h) (fun v => b (T v))
    (if 0 < c q 0 (δ k) then -1 else 1) := by
  have key {w} (hw : D.IsCutAt s t (fun v => T v k - h) (fun v => b (T v)) w) :=
    let ⟨x, y, hx, hy, hxy, h1⟩ := hw.exists_isFlowLine
    hp.follows hs hx hy hxy (h1.trans one_le_two) (sub_eq_zero.1 hw.eq_zero) hw.nonpos
  refine ⟨fun hw => (key hw).2.1, fun {w τ} hw hw' => ?_, fun {w} hw => ?_⟩
  · obtain ⟨-, -, -, σ, h1⟩ := key hw
    obtain ⟨x, y, hx, hy, hxy, -⟩ := hw.exists_isFlowLine
    have h2 := (hp.existsUnique (f := fun τ => T (D.pathEquiv (0, fun θ => w (θ + σ + τ))))
      (fun τ => by
        simpa only [add_right_comm _ σ] using
          hT.hasDerivAt (isSmoothFamily_shift hxy.smooth σ) k τ)
      h1).unique (y₁ := -σ) (y₂ := τ - σ)
        (by simpa only [add_neg_cancel_right] using ⟨sub_eq_zero.1 hw.eq_zero, hw.nonpos⟩)
        (by simpa only [add_assoc, add_sub_cancel] using
          ⟨sub_eq_zero.1 hw'.eq_zero, hw'.nonpos⟩)
    linarith
  · obtain ⟨-, -, h2, -⟩ := key hw
    obtain ⟨x, y, -, -, hxy, -⟩ := hw.exists_isFlowLine
    refine ⟨_, ?_, (hT.hasDerivAt_add hxy.smooth k).sub_const _⟩
    split_ifs with h3
    · rw [sign_pos (pos_of_mul_pos_left h2 h3.le)]
      rfl
    · rw [sign_neg (neg_of_mul_pos_left h2 (not_lt.1 h3))]
      rfl

end IsPassage

/-- **The trajectories of index one** which are counted in the complex. -/
theorem SliceDatum.IsRegular.mem_rigidTrajectories_iff (hD : D.IsRegular)
    {O : Set (ℝ → BlownUp D.Slice)} :
    O ∈ rigidTrajectories D.isLocalFrameOn D.field D.perturbation s t ↔
      ∃ x y w, s.IsRepresentedBy x ∧ t.IsRepresentedBy y ∧
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w ∧ D.flow x y = 1 ∧
          O = unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
            fun τ => blowUp D.frame (w τ) := by
  constructor
  · rintro ⟨γ, hγ, -, hγ1, rfl⟩
    obtain ⟨x, y, w, hx, hy, hw, rfl⟩ := isTrajectory_iff.1 hγ
    exact ⟨x, y, w, hx, hy, hw, ((hD.hasDimension_iff hx.isGenerator hy.isGenerator hw).1
      hγ1).symm, rfl⟩
  · rintro ⟨x, y, w, hx, hy, hw, h, rfl⟩
    refine ⟨_, isTrajectory_iff.2 ⟨x, y, w, hx, hy, hw, rfl⟩, fun hc => ?_,
      (hD.hasDimension_iff hx.isGenerator hy.isGenerator hw).2 h.symm, rfl⟩
    have h1 := (isConstantModuloGauge_blowUp_iff D.contMDiff_field D.field_ne_zero D.isTame hw
      hx.isMonopole.spinor_ne_zero).1 hc
    have h2 : (fun t => w (-t)) = w := funext fun t => (h1 _).trans (h1 t).symm
    obtain rfl := TendsToField.eq (h2 ▸ hw.tendsto_atBot.comp tendsto_neg_atTop_atBot)
      hw.tendsto_atTop
    exact zero_ne_one ((flow_self hx.isMonopole.smooth).symm.trans h)

variable {k : Q → κ} {h : Q → ℝ} {b : Q → (κ → ℝ) → ℝ}
  (hp : ∀ q, IsPassage δ E c V q (k q) (h q) (b q)) (hs : D.IsFollowed T s t c R V)
  (hT : D.IsObservable δ T) (hD : D.IsRegular)
include hp hs hT hD

/-- **The groups of trajectories** near different curves are disjoint. -/
theorem pairwise_disjoint_cutOrbits : Pairwise fun q q' => Disjoint
    (D.cutOrbits s t (fun v => T v (k q) - h q) fun v => b q (T v))
    (D.cutOrbits s t (fun v => T v (k q') - h q') fun v => b q' (T v)) := by
  refine fun q q' hq => disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨x, y, hx, hy, hxy, h0⟩ := hw.exists_isFlowLine
  obtain ⟨x', y', hx', hy', hxy', -⟩ := hw'.exists_isFlowLine
  obtain ⟨-, -, -, σ, h1⟩ := (hp q).follows hs hx hy hxy (h0.trans one_le_two)
    (sub_eq_zero.1 hw.eq_zero) hw.nonpos
  obtain ⟨a, g, hg, h2⟩ := (unparametrisedOrbit_blowUp_eq_iff D.contMDiff_field D.field_ne_zero
    D.isTame hxy hx.isMonopole.spinor_ne_zero hxy' hx'.isMonopole.spinor_ne_zero).1 he
  have h3 : T (D.pathEquiv (0, w')) = T (D.pathEquiv (0, fun θ => w (θ + a))) := by
    funext j
    refine ((hT.isCondition j).eq_of_isGaugeEquivalent () (hD.mem_between (Λ := Unit)
      (C := fun _ _ => ()) (l := ()) hx hy (hxy.shift hx.isMonopole.smooth
        hy.isMonopole.smooth a)).1 (D.isGaugeEquivalent_pathEquiv_iff.2 ⟨g, hg, fun t => ?_⟩)).symm
    rw [h2]
  have h4 := h1 (a - σ)
  simp only [add_assoc, add_sub_cancel] at h4
  rw [← h3] at h4
  exact hq ((hp q').eq_and_neg (sub_eq_zero.1 hw'.eq_zero) hw'.nonpos h4).1

/-- **The trajectories of index one** fall into groups, one for each curve. -/
theorem rigidTrajectories_eq_iUnion :
    rigidTrajectories D.isLocalFrameOn D.field D.perturbation s t =
      ⋃ q, D.cutOrbits s t (fun v => T v (k q) - h q) fun v => b q (T v) := by
  ext O
  rw [hD.mem_rigidTrajectories_iff, mem_iUnion]
  constructor
  · rintro ⟨x, y, w, hx, hy, hxy, h0, rfl⟩
    obtain ⟨q, -, σ, h1⟩ := hs hx hy hxy (h0.trans_le one_le_two)
    obtain ⟨τ, ⟨h2, h3⟩, -⟩ := (hp q).existsUnique (fun τ => by
      simpa only [add_right_comm _ σ] using
        hT.hasDerivAt (isSmoothFamily_shift hxy.smooth σ) (k q) τ) h1
    have h4 := (hxy.shift hx.isMonopole.smooth hy.isMonopole.smooth σ).shift hx.isMonopole.smooth
      hy.isMonopole.smooth τ
    simp only [add_right_comm _ τ σ] at h4
    refine ⟨q, _, ⟨⟨x, y, hx, hy, h4, h0.le⟩, sub_eq_zero.2 h2, h3⟩, ?_⟩
    exact (unparametrisedOrbit_blowUp_eq_iff D.contMDiff_field D.field_ne_zero D.isTame hxy
      hx.isMonopole.spinor_ne_zero h4 hx.isMonopole.spinor_ne_zero).2 ⟨σ + τ, fun _ => 1,
        ⟨contMDiff_const, fun _ => norm_one⟩, fun t => by rw [gaugeField_one, add_assoc]⟩
  · rintro ⟨q, w, hw, rfl⟩
    obtain ⟨x, y, hx, hy, hxy, h0⟩ := hw.exists_isFlowLine
    refine ⟨x, y, w, hx, hy, hxy, h0.antisymm (hD.flow_pos hx.isGenerator hy.isGenerator hxy ?_),
      rfl⟩
    by_contra! h1
    have h2 : (fun θ => w (θ + 1)) = w := funext fun θ => (h1 _).trans (h1 θ).symm
    exact one_ne_zero (((hp q).isLocalCut hs hT).eq_zero hw (h2.symm ▸ hw))

end FurtherProofs.MonopoleKnot
