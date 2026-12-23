/-
A lift of a bundle over an open subset of a three-manifold has a frame.
-/
import Canon.Lemmas.GaugeAnalysis.WebSpinFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LiftFrame
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Frames of a lift exist

The lift of a bundle to unit quaternions is a quaternionic line over a three-manifold, so its
general section has no zeros.  Sections are sums of multiples of local ones, with a quaternion for
each member of a locally finite cover by balls, and by Baire's theorem the sums without zeros are
dense.

## Main definitions

* `FurtherProofs.InstantonKnot.LiftBall L`: balls in the pieces of the lift `L`.
* `FurtherProofs.InstantonKnot.LiftBall.unit`: the section of the lift that is a positive multiple
  of the frame of the piece on the ball, and zero outside.

## Main result

* `FurtherProofs.InstantonKnot.nonempty_liftFrame`: every lift over an open subset has a frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb Module

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {R : Set M}

/-- A ball in a piece of the lift `L`; the chart has an inverse on the ball of twice the radius. -/
structure LiftBall (L : SpinLift P R) where
  /-- The piece. -/
  piece : A.Index × Set (Coord 3)
  piece_mem : piece ∈ L.pieces
  /-- The centre. -/
  center : Coord 3
  /-- The radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset : Metric.ball center (2 * radius) ⊆ piece.2
  /-- The inverse of the chart. -/
  inverse : M → Coord 3
  inverse_chart : ∀ x ∈ Metric.ball center (2 * radius), inverse (A.chart piece.1 x) = x

namespace LiftBall

variable {L : SpinLift P R} (b : LiftBall L) {q q' : A.Index × Set (Coord 3)} {x y y' : Coord 3}

/-- The image of the ball in the manifold. -/
def image : Set M := A.chart b.piece.1 '' Metric.ball b.center b.radius

/-- The bump function whose support is the ball. -/
def bump : ContDiffBump b.center :=
  ⟨b.radius / 2, b.radius, half_pos b.radius_pos, half_lt_self b.radius_pos⟩

open Classical in
/-- The section of the lift over the ball, read in the piece `q`. -/
def unit (q : A.Index × Set (Coord 3)) (y : Coord 3) : ℍ[ℝ] :=
  if A.chart q.1 y ∈ b.image then b.bump (b.inverse (A.chart q.1 y)) •
    L.lift b.piece q (b.inverse (A.chart q.1 y)) y else 0

theorem mem_piece (hx : x ∈ Metric.closedBall b.center b.radius) : x ∈ b.piece.2 :=
  b.ball_subset (Metric.closedBall_subset_ball (by linarith [b.radius_pos]) hx)

/-- The section over a point of the ball. -/
theorem unit_eq (hx : x ∈ Metric.ball b.center b.radius) (h : A.chart q.1 y = A.chart b.piece.1 x) :
    b.unit q y = b.bump x • L.lift b.piece q x y := by
  have hx' := b.inverse_chart x (Metric.ball_subset_ball (by linarith [b.radius_pos]) hx)
  rw [unit, if_pos ⟨x, hx, h.symm⟩, h, hx']

/-- The section outside the ball. -/
theorem unit_eq_zero (h : A.chart q.1 y ∉ b.image) : b.unit q y = 0 := if_neg h

/-- The section is one. -/
theorem lift_mul_unit (hq : q ∈ L.pieces) (hq' : q' ∈ L.pieces) (hy : y ∈ q.2) (hy' : y' ∈ q'.2)
    (h : A.chart q.1 y = A.chart q'.1 y') : L.lift q q' y y' * b.unit q y = b.unit q' y' := by
  by_cases hy0 : A.chart q.1 y ∈ b.image
  · obtain ⟨x, hx, hxy⟩ := hy0
    rw [b.unit_eq hx hxy.symm, b.unit_eq hx (h.symm.trans hxy.symm), mul_smul_comm,
      L.lift_comp _ b.piece_mem _ hq _ hq' x (b.mem_piece (Metric.ball_subset_closedBall hx)) y hy
        y' hy' hxy h]
  · rw [b.unit_eq_zero hy0, b.unit_eq_zero (h ▸ hy0), mul_zero]

/-- The section is smooth. -/
theorem contDiffAt_unit [IsManifold (𝓡 3) ∞ M] [T2Space M] (hq : q ∈ L.pieces) (hy : y ∈ q.2) :
    ContDiffAt ℝ ∞ (b.unit q) y := by
  have hqo := L.isOpen_piece q hq
  have hqd : ∀ z ∈ q.2, z ∈ A.domain q.1 := fun z hz => (hqo.2 z hz).1.1
  by_cases h : A.chart q.1 y ∈ A.chart b.piece.1 '' Metric.closedBall b.center b.radius
  · obtain ⟨x, hx, hxy⟩ := h
    obtain ⟨ψ, -, hψ, -, hψy, hψq, -⟩ := GaugeAnalysis.exists_change_lift L hq b.piece_mem hy
      (b.mem_piece hx) hxy.symm
    have h1 : ContDiffAt ℝ ∞ (fun z => L.lift b.piece q (ψ z) z) y :=
      GaugeAnalysis.FrameSystem.contDiffAt_trans (F := GaugeAnalysis.spinFrames L)
        (i := ⟨b.piece, b.piece_mem⟩) (j := ⟨q, hq⟩) hψ contDiffAt_id
        (by filter_upwards [hψq, hqo.1.mem_nhds hy] with z hz hzq using ⟨hz.1, hzq, hz.2⟩)
    refine ((b.bump.contDiff.contDiffAt.comp y hψ).smul h1).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ z in 𝓝 y, ψ z ∈ Metric.ball b.center (2 * b.radius) :=
      hψ.continuousAt (Metric.isOpen_ball.mem_nhds (hψy ▸ Metric.closedBall_subset_ball
        (by linarith [b.radius_pos]) hx))
    filter_upwards [hψq, h2] with z hz hz2
    by_cases h3 : ψ z ∈ Metric.ball b.center b.radius
    · exact b.unit_eq h3 hz.2.symm
    · have h4 : A.chart q.1 z ∉ b.image := fun ⟨x', hx', hx'z⟩ => h3 (by
        rwa [← b.inverse_chart _ hz2, hz.2, ← hx'z, b.inverse_chart _
          (Metric.ball_subset_ball (by linarith [b.radius_pos]) hx')])
      simp only [b.unit_eq_zero h4, Pi.smul_apply', Function.comp_apply,
        b.bump.zero_of_le_dist (not_lt.1 h3), zero_smul]
  · have hK : IsClosed (A.chart b.piece.1 '' Metric.closedBall b.center b.radius) :=
      ((isCompact_closedBall _ _).image_of_continuousOn ((A.continuousOn_chart _).mono fun x hx =>
        ((L.isOpen_piece _ b.piece_mem).2 x (b.mem_piece hx)).1.1)).isClosed
    refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [((A.continuousOn_chart q.1).continuousAt ((A.isOpen_domain q.1).mem_nhds
      (hqd y hy))).preimage_mem_nhds (hK.isOpen_compl.mem_nhds h)] with z hz
    exact b.unit_eq_zero fun hz' => hz (image_mono Metric.ball_subset_closedBall hz')

end LiftBall

variable {L : SpinLift P R} {α : Type*} (b : α → LiftBall L) (c c' : α → ℍ[ℝ])
  {q q' : A.Index × Set (Coord 3)} {y y' : Coord 3}

/-- The sum of multiples of the sections over balls. -/
def ballSum (q : A.Index × Set (Coord 3)) (y : Coord 3) : ℍ[ℝ] := ∑ᶠ a, (b a).unit q y * c a

variable {b} {c c'}

/-- The balls are locally finite. -/
def IsLocallyFiniteAt (b : α → LiftBall L) (m : M) : Prop :=
  ∃ N ∈ 𝓝 m, {a | ((b a).image ∩ N).Nonempty}.Finite

theorem IsLocallyFiniteAt.exists_finset (hq : q ∈ L.pieces) (hy : y ∈ q.2)
    (h : IsLocallyFiniteAt b (A.chart q.1 y)) :
    ∃ T : Finset α, ∀ᶠ z in 𝓝 y, ∀ a ∉ T, (b a).unit q z = 0 := by
  obtain ⟨N, hN, hf⟩ := h
  have hyd := ((L.isOpen_piece q hq).2 y hy).1.1
  refine ⟨hf.toFinset, ?_⟩
  filter_upwards [((A.continuousOn_chart q.1).continuousAt
    ((A.isOpen_domain q.1).mem_nhds hyd)).preimage_mem_nhds hN] with z hz a ha
  exact (b a).unit_eq_zero fun h => ha (hf.mem_toFinset.2 ⟨_, h, hz⟩)

theorem ballSum_eq_sum {T : Finset α} (hT : ∀ a ∉ T, (b a).unit q y = 0) :
    ballSum b c q y = ∑ a ∈ T, (b a).unit q y * c a :=
  finsum_eq_sum_of_support_subset _ fun a ha => by
    by_contra h
    exact ha (show (b a).unit q y * c a = 0 by rw [hT a h, zero_mul])

/-- The sum is a section. -/
theorem lift_mul_ballSum (hq : q ∈ L.pieces) (hq' : q' ∈ L.pieces) (hy : y ∈ q.2) (hy' : y' ∈ q'.2)
    (h : A.chart q.1 y = A.chart q'.1 y') (hb : IsLocallyFiniteAt b (A.chart q.1 y)) :
    L.lift q q' y y' * ballSum b c q y = ballSum b c q' y' := by
  obtain ⟨T, hT⟩ := hb.exists_finset hq hy
  have h1 := hT.self_of_nhds
  have h2 : ∀ a, L.lift q q' y y' * (b a).unit q y = (b a).unit q' y' := fun a =>
    (b a).lift_mul_unit hq hq' hy hy' h
  rw [ballSum_eq_sum h1, ballSum_eq_sum (T := T) fun a ha => by rw [← h2, h1 a ha, mul_zero],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, h2]

/-- Changing one coefficient. -/
theorem ballSum_add_single [DecidableEq α] (hq : q ∈ L.pieces) (hy : y ∈ q.2)
    (hb : IsLocallyFiniteAt b (A.chart q.1 y)) (a : α) (e : ℍ[ℝ]) :
    ballSum b (c + Pi.single a e) q y = ballSum b c q y + (b a).unit q y * e := by
  obtain ⟨T, hT⟩ := hb.exists_finset hq hy
  have h1 : ∀ i ∉ insert a T, (b i).unit q y = 0 := fun i hi =>
    hT.self_of_nhds i fun h => hi (Finset.mem_insert_of_mem h)
  rw [ballSum_eq_sum h1, ballSum_eq_sum h1]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_insert_self a T) fun i _ hi => by
    rw [Pi.single_eq_of_ne hi, mul_zero], Pi.single_eq_same]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The sum is smooth. -/
theorem contDiffAt_ballSum (hq : q ∈ L.pieces) (hy : y ∈ q.2)
    (hb : IsLocallyFiniteAt b (A.chart q.1 y)) : ContDiffAt ℝ ∞ (ballSum b c q) y := by
  obtain ⟨T, hT⟩ := hb.exists_finset hq hy
  exact (ContDiffAt.sum (s := T) fun a _ => ((b a).contDiffAt_unit hq hy).mul
    (contDiffAt_const (c := c a))).congr_of_eventuallyEq (hT.mono fun z hz => ballSum_eq_sum hz)

/-- The sum is continuous in the coefficients and the point. -/
theorem continuousAt_ballSum (hq : q ∈ L.pieces) (hy : y ∈ q.2)
    (hb : IsLocallyFiniteAt b (A.chart q.1 y)) :
    ContinuousAt (fun z : (α → ℍ[ℝ]) × Coord 3 => ballSum b z.1 q z.2) (c, y) := by
  obtain ⟨T, hT⟩ := hb.exists_finset hq hy
  have h : ContinuousAt (fun z : (α → ℍ[ℝ]) × Coord 3 => ∑ a ∈ T, (b a).unit q z.2 * z.1 a)
      (c, y) := tendsto_finsetSum _ fun a _ =>
    (((b a).contDiffAt_unit hq hy).continuousAt.comp_of_eq continuousAt_snd rfl).mul
      ((continuous_apply a).continuousAt.comp continuousAt_fst)
  exact h.congr ((continuousAt_snd.eventually hT).mono fun z hz => (ballSum_eq_sum hz).symm)

/-- **General coefficients** give a section without zeros over the balls. -/
theorem exists_ballSum_ne_zero [Countable α] (hb : ∀ m ∈ R, IsLocallyFiniteAt b m) :
    ∃ c : α → ℍ[ℝ], ∀ a, ∀ x ∈ Metric.ball (b a).center (b a).radius,
      ballSum b c (b a).piece x ≠ 0 := by
  classical
  have hx : ∀ a, ∀ x ∈ Metric.closedBall (b a).center (b a).radius, x ∈ (b a).piece.2 ∧
      IsLocallyFiniteAt b (A.chart (b a).piece.1 x) := fun a x hx =>
    ⟨(b a).mem_piece hx, hb _ ((L.isOpen_piece _ (b a).piece_mem).2 x ((b a).mem_piece hx)).2⟩
  let K (p : α × ℕ) : Set (Coord 3) :=
    Metric.closedBall (b p.1).center ((b p.1).radius - 1 / ((p.2 : ℝ) + 1))
  have hK : ∀ p, K p ⊆ Metric.ball (b p.1).center (b p.1).radius := fun p =>
    Metric.closedBall_subset_ball (sub_lt_self _ Nat.one_div_pos_of_nat)
  let G (p : α × ℕ) : Set (α → ℍ[ℝ]) := {c | ∀ x ∈ K p, ballSum b c (b p.1).piece x ≠ 0}
  have hG : ∀ p, IsOpen (G p) := fun p => isOpen_iff_mem_nhds.2 fun c hc =>
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x hxK =>
      have h := hx p.1 x (Metric.ball_subset_closedBall (hK p hxK))
      (continuousAt_ballSum (b p.1).piece_mem h.1 h.2).eventually_ne (hc x hxK)
  have hD : ∀ p, Dense (G p) := fun p c => by
    obtain ⟨a, m⟩ := p
    set B := b a
    have h1 : ∀ x ∈ Metric.ball B.center B.radius, 0 < B.bump x := fun x hx =>
      B.bump.pos_of_mem_ball hx
    have h2 : ContDiffOn ℝ 1 (fun x => -((B.bump x)⁻¹ • ballSum b c B.piece x))
        (Metric.ball B.center B.radius) := fun x hxB =>
      have h := hx a x (Metric.ball_subset_closedBall hxB)
      (((B.bump.contDiff.contDiffAt.inv (h1 x hxB).ne').smul
        ((contDiffAt_ballSum B.piece_mem h.1 h.2).of_le (by simp))).neg).contDiffWithinAt
    have h3 := h2.dense_compl_image_of_dimH_lt_finrank (convex_ball _ _) (hK (a, m))
      ((dimH_mono (subset_univ _)).trans_lt (by
        rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, Quaternion.finrank_eq_four]
        norm_num))
    have h4 : Tendsto (fun e : ℍ[ℝ] => c + Pi.single a e) (𝓝 0) (𝓝 c) := by
      have h : Continuous fun e : ℍ[ℝ] => c + Pi.single a e :=
        continuous_const.add (continuous_const.update a continuous_id)
      simpa using h.tendsto 0
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨e, heN, he⟩ := mem_closure_iff_nhds.1 (h3 0) _ (h4 hN)
    refine ⟨_, heN, fun x hxK h0 => he ⟨x, hxK, ?_⟩⟩
    have hxB := hK (a, m) hxK
    have h := hx a x (Metric.ball_subset_closedBall hxB)
    rw [ballSum_add_single B.piece_mem h.1 h.2, B.unit_eq hxB rfl,
      show L.lift B.piece B.piece x x = 1 from GaugeAnalysis.FrameSystem.trans_self
        (F := GaugeAnalysis.spinFrames L) (i := ⟨B.piece, B.piece_mem⟩) h.1, smul_mul_assoc, one_mul,
      add_eq_zero_iff_neg_eq] at h0
    rw [show _ = e ↔ -((B.bump x)⁻¹ • ballSum b c B.piece x) = e from Iff.rfl, ← smul_neg, h0,
      inv_smul_smul₀ (h1 x hxB).ne']
  obtain ⟨c, hc⟩ := (dense_iInter_of_isOpen hG hD).nonempty
  refine ⟨c, fun a x hxB => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (Metric.mem_ball.1 hxB))
  exact mem_iInter.1 hc (a, m) x (Metric.mem_closedBall.2 (by linarith))

/-- **An open subset has a locally finite cover by balls.** -/
theorem exists_liftBalls [CompactSpace M] {U : Opens M} (L : SpinLift P U) :
    ∃ (α : Type u) (b : α → LiftBall L), Countable α ∧ (∀ m ∈ U, ∃ a, m ∈ (b a).image) ∧
      ∀ m ∈ U, IsLocallyFiniteAt b m := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have := U.isOpen.locallyCompactSpace
  have h0 : ∀ u : U, ∃ b : LiftBall L, A.chart b.piece.1 b.center = u := fun u => by
    obtain ⟨p, hp, x, hx, hxu⟩ := L.exists_piece u u.2
    obtain ⟨V, τ, hV, hxV, hVp, -, hτ, -⟩ :=
      (GaugeAnalysis.spinFrames L).exists_inverse ⟨p, hp⟩ x hx
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hxV
    have h2 : 2 * (r / 2) = r := by ring
    have h3 : Metric.ball x (2 * (r / 2)) ⊆ V := (Metric.ball_subset_ball h2.le).trans hrV
    exact ⟨⟨p, hp, x, r / 2, half_pos hr, h3.trans hVp, τ, fun y hy => hτ y (h3 hy)⟩, hxu⟩
  choose b hb using h0
  have hd : ∀ u, ∀ x ∈ Metric.ball (b u).center (b u).radius, x ∈ A.domain (b u).piece.1 :=
    fun u x hx => ((L.isOpen_piece _ (b u).piece_mem).2 x
      ((b u).mem_piece (Metric.ball_subset_closedBall hx))).1.1
  have hB : ∀ u : U, (𝓝 u).HasBasis (fun r => 0 < r ∧ r ≤ (b u).radius) fun r =>
      ((↑) : U → M) ⁻¹' (A.chart (b u).piece.1 '' Metric.ball (b u).center r) := fun u => by
    have hc := hd u _ (Metric.mem_ball_self (b u).radius_pos)
    refine ⟨fun t => ⟨fun ht => ?_, fun ⟨r, hr, hrt⟩ => mem_of_superset ?_ hrt⟩⟩
    · obtain ⟨N, hN, hNt⟩ := mem_nhds_subtype _ _ _ |>.1 ht
      obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (((A.continuousOn_chart _).continuousAt
        ((A.isOpen_domain _).mem_nhds hc)).preimage_mem_nhds ((hb u).symm ▸ hN))
      refine ⟨min r (b u).radius, ⟨lt_min hr (b u).radius_pos, min_le_right _ _⟩, fun v hv => ?_⟩
      obtain ⟨x, hx, hxv⟩ := hv
      exact hNt (show (v : M) ∈ N from hxv ▸ hrN (Metric.ball_subset_ball (min_le_left _ _) hx))
    · exact (A.isOpen_image _ _ Metric.isOpen_ball fun x hx => hd u x
        (Metric.ball_subset_ball hr.2 hx)).preimage continuous_subtype_val |>.mem_nhds
          ⟨_, Metric.mem_ball_self hr.1, hb u⟩
  obtain ⟨α, c, r, hr, hcov, hfin⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hB
  refine ⟨α, fun a => { b (c a) with
    radius := r a
    radius_pos := (hr a).1
    ball_subset := (Metric.ball_subset_ball (by linarith [(hr a).2])).trans (b (c a)).ball_subset
    inverse_chart := fun x hx => (b (c a)).inverse_chart x
      (Metric.ball_subset_ball (by linarith [(hr a).2]) hx) }, ?_, fun m hm => ?_, fun m hm => ?_⟩
  · exact countable_univ_iff.1 (hfin.countable_univ fun a =>
      ⟨c a, _, Metric.mem_ball_self (hr a).1, hb (c a)⟩)
  · exact iUnion_eq_univ_iff.1 hcov ⟨m, hm⟩
  · obtain ⟨N, hN, hNf⟩ := hfin ⟨m, hm⟩
    refine ⟨(↑) '' N, U.isOpen.isOpenMap_subtype_val.image_mem_nhds hN, hNf.subset ?_⟩
    rintro a ⟨-, h, v, hv, rfl⟩
    exact ⟨v, h, hv⟩

/-- **An `SU(2)` bundle over an open subset of a closed three-manifold has a frame.** -/
theorem nonempty_liftFrame [CompactSpace M] {U : Opens M} (L : SpinLift P U) :
    Nonempty (LiftFrame L) := by
  obtain ⟨α, b, _, hcov, hfin⟩ := exists_liftBalls L
  obtain ⟨c, hc⟩ := exists_ballSum_ne_zero hfin
  have h1 : ∀ p ∈ L.pieces, ∀ x ∈ p.2, IsLocallyFiniteAt b (A.chart p.1 x) := fun p hp x hx =>
    hfin _ ((L.isOpen_piece p hp).2 x hx).2
  have h2 : ∀ p ∈ L.pieces, ∀ x ∈ p.2, ballSum b c p x ≠ 0 := fun p hp x hx => by
    obtain ⟨a, y, hy, hyx⟩ := hcov _ ((L.isOpen_piece p hp).2 x hx).2
    have hy' := (b a).mem_piece (Metric.ball_subset_closedBall hy)
    rw [← lift_mul_ballSum (b a).piece_mem hp hy' hx hyx (h1 _ (b a).piece_mem y hy')]
    refine mul_ne_zero (norm_ne_zero_iff.1 ?_) (hc a y hy)
    rw [(L.liftsRotation _ (b a).piece_mem _ hp y hy' x hx hyx).1]
    exact one_ne_zero
  refine ⟨⟨fun p x => ‖ballSum b c p x‖⁻¹ • ballSum b c p x, fun p hp x hx => ?_,
    fun p hp x hx => ?_, fun p hp q hq x hx y hy h => ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h2 p hp x hx))]
  · have h := contDiffAt_ballSum (c := c) hp hx (h1 p hp x hx)
    exact (((h.norm ℝ (h2 p hp x hx)).inv (norm_ne_zero_iff.2 (h2 p hp x hx))).smul
      h).contDiffWithinAt
  · rw [mul_smul_comm, ← lift_mul_ballSum hp hq hx hy h (h1 p hp x hx), norm_mul,
      (L.liftsRotation p hp q hq x hx y hy h).1, one_mul]

end FurtherProofs.InstantonKnot
