/-
The four-torus with the flat bundle of Klein holonomy, marked along a two-torus.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorus
import Canon.Lemmas.GaugeAnalysis.HalfTurnLifts
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo

/-!
# The twisted flat bundle on the four-torus

On the four-torus the flat bundle whose holonomies along the first two circles are two commuting
half turns has no lift to `SU(2)`; the two quaternions over the half turns anticommute.  Off the
two-torus over the lattice points of the first two coordinates it has an explicit lift, with
monodromy minus one around that two-torus, so the product connection of this bundle is a marked
connection.

## Main definitions

* `GaugeAnalysis.Excision.TwistedTorus.dualTorus`: the two-torus.
* `GaugeAnalysis.Excision.TwistedTorus.twistedConnection`: the marked connection.

## Main results

* `GaugeAnalysis.Excision.TwistedTorus.isMarking_twistedLift`: the monodromy around the two-torus.
-/

noncomputable section

namespace GaugeAnalysis.Excision.TwistedTorus

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.FourTorus
open _root_.Manifold.FlatTorus (proj)
open FarTopology.Excision.ParallelFrame (lifts_mul)

/-- The half turns of a point: the parities of the integer parts of its first two coordinates. -/
def frameTurn (z : Coord 4) : End3 := turn ⌊z 0⌋ ⌊z 1⌋

/-- Off the integers the integer part is locally constant. -/
theorem eventually_floor_eq {k : Fin 4} {z : Coord 4} (h : ∀ m : ℤ, z k ≠ m) :
    ∀ᶠ y in 𝓝 z, ⌊y k⌋ = ⌊z k⌋ := by
  have h1 : (⌊z k⌋ : ℝ) < z k := lt_of_le_of_ne (Int.floor_le _) (h _).symm
  have hc : Continuous fun y : Coord 4 => y k := PiLp.continuous_apply 2 _ k
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1 (Int.lt_floor_add_one (z k)))]
    with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- A change of charts is a translation by whole periods near each point. -/
theorem eventually_translation {i j : torusAtlas.Index} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    ∃ n : Fin 4 → ℤ, ∀ᶠ q in 𝓝 r, ∀ k, ψ q k = q k + n k := by
  choose n hn using exists_periods hl hr
  have hc : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr)
  have hd : ∀ᶠ q in 𝓝 r, dist (ψ q) (q + (ψ r - r)) < 1 / 2 :=
    (hc.dist (continuousAt_id.add continuousAt_const)).eventually_lt continuousAt_const (by simp)
  refine ⟨n, ?_⟩
  filter_upwards [hl.1.mem_nhds hr, hd] with q hq hq' k
  have e : ψ q = q + (ψ r - r) := eq_of_proj_eq (by
    rw [Manifold.FlatTorus.exists_translation (hl.2.2.2.2 r hr).symm q]
    exact hl.2.2.2.2 q hq) hq'
  rw [e]
  simp [hn k]

/-! ### The bundle -/

/-- The flat bundle with the half turns as holonomies along the first two circles. -/
def twistedBundle : BifoldBundle torusAtlas where
  transition _ _ x y := frameTurn y * frameTurn x
  isRotation _ _ x y _ _ _ := by
    rw [frameTurn, frameTurn, turn_mul]
    exact isRotation_turn _ _
  transition_self _ x _ := turn_mul_self _ _
  transition_comp _ _ _ x y z _ _ _ _ _ := by
    rw [mul_assoc, ← mul_assoc (frameTurn y), frameTurn, frameTurn, frameTurn, turn_mul_self,
      one_mul]
  exists_extension i j U ψ hl := by
    refine ⟨fun r => frameTurn (ψ r) * frameTurn r, fun r hr => ?_, fun r _ _ => rfl⟩
    obtain ⟨n, hn⟩ := eventually_translation hl hr
    refine (ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := turn (n 0) (n 1))) ?_)
      |>.contDiffWithinAt
    filter_upwards [hn] with q hq
    rw [frameTurn, frameTurn, hq 0, hq 1, Int.floor_add_intCast, Int.floor_add_intCast, turn_mul,
      show ⌊q 0⌋ + n 0 + ⌊q 0⌋ = n 0 + (⌊q 0⌋ + ⌊q 0⌋) by ring,
      show ⌊q 1⌋ + n 1 + ⌊q 1⌋ = n 1 + (⌊q 1⌋ + ⌊q 1⌋) by ring, ← turn_mul, ← turn_mul,
      turn_mul_self, mul_one]
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- Along a change of charts the transition is locally the turn of the periods. -/
theorem eventually_transition {i j : torusAtlas.Index} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    ∃ n : Fin 4 → ℤ, (∀ k, ψ r k = r k + n k) ∧
      ∀ᶠ q in 𝓝 r, twistedBundle.transition i j q (ψ q) = turn (n 0) (n 1) := by
  obtain ⟨n, hn⟩ := eventually_translation hl hr
  refine ⟨n, hn.self_of_nhds, ?_⟩
  filter_upwards [hn] with q hq
  show frameTurn (ψ q) * frameTurn q = _
  rw [frameTurn, frameTurn, hq 0, hq 1, Int.floor_add_intCast, Int.floor_add_intCast, turn_mul,
    show ⌊q 0⌋ + n 0 + ⌊q 0⌋ = n 0 + (⌊q 0⌋ + ⌊q 0⌋) by ring,
    show ⌊q 1⌋ + n 1 + ⌊q 1⌋ = n 1 + (⌊q 1⌋ + ⌊q 1⌋) by ring, ← turn_mul, ← turn_mul,
    turn_mul_self, mul_one]

/-! ### The lift and its monodromy -/

/-- The points with second coordinate no integer. -/
def offSecond : Set (Coord 4) := {x | ∀ m : ℤ, x 1 ≠ m}

/-- The points with first coordinate no integer. -/
def offFirst : Set (Coord 4) := {x | ∀ m : ℤ, x 0 ≠ m}

/-- The two-torus over the integers of the first two coordinates. -/
def dualTorus : Set Torus := proj '' {x | x ∉ offFirst ∧ x ∉ offSecond}

/-- Off the integers in one coordinate is open. -/
theorem isOpen_off (k : Fin 4) : IsOpen {x : Coord 4 | ∀ m : ℤ, x k ≠ m} := by
  have h : {x : Coord 4 | ∀ m : ℤ, x k ≠ m} =
      (fun x : Coord 4 => x k) ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ := by
    ext x
    simp [eq_comm]
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage
    (PiLp.continuous_apply 2 _ k)

/-- A point over the two-torus has two integer coordinates. -/
theorem notMem_off_of_proj_mem {x : Coord 4} (h : proj x ∈ dualTorus) :
    x ∉ offFirst ∧ x ∉ offSecond := by
  obtain ⟨y, ⟨h0, h1⟩, e⟩ := h
  simp only [offFirst, offSecond, mem_ofPred_eq, not_forall, not_not] at h0 h1 ⊢
  obtain ⟨m0, h0⟩ := h0
  obtain ⟨m1, h1⟩ := h1
  obtain ⟨n0, hn0⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 e 0
  obtain ⟨n1, hn1⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 e 1
  exact ⟨⟨m0 + n0, by push_cast; linarith⟩, ⟨m1 + n1, by push_cast; linarith⟩⟩

open Classical in
/-- The frame of a piece: powers of `j` first on the pieces off the integers of the second
coordinate, powers of `i` first on the others. -/
def pieceFrame (s : Set (Coord 4)) (x : Coord 4) : ℍ[ℝ] :=
  if s ⊆ offSecond then powJ ⌊x 1⌋ * powI ⌊x 0⌋ else powI ⌊x 0⌋ * powJ ⌊x 1⌋

/-- The frames lie over the half turns of the point. -/
theorem liftsRotation_pieceFrame (s : Set (Coord 4)) (x : Coord 4) :
    LiftsRotation (pieceFrame s x) (frameTurn x) := by
  unfold pieceFrame
  split_ifs
  · rw [show frameTurn x = turn 0 ⌊x 1⌋ * turn ⌊x 0⌋ 0 by simp [frameTurn, turn_mul]]
    exact lifts_mul (liftsRotation_pow _).2 (liftsRotation_pow _).1
  · rw [show frameTurn x = turn ⌊x 0⌋ 0 * turn 0 ⌊x 1⌋ by simp [frameTurn, turn_mul]]
    exact lifts_mul (liftsRotation_pow _).1 (liftsRotation_pow _).2

/-- The frames are not zero. -/
theorem pieceFrame_ne_zero (s : Set (Coord 4)) (x : Coord 4) : pieceFrame s x ≠ 0 := fun h => by
  simpa [h] using (liftsRotation_pieceFrame s x).1

/-- The pieces: in each chart the part off the integers of one of the two coordinates. -/
def twistedPieces : Set (torusAtlas.Index × Set (Coord 4)) :=
  range (fun c : Coord 4 => ((c : torusAtlas.Index), Metric.ball c (1 / 4) ∩ offSecond)) ∪
    range fun c : Coord 4 => ((c : torusAtlas.Index), Metric.ball c (1 / 4) ∩ offFirst)

/-- A piece of the second kind avoids the integers of the first coordinate. -/
theorem subset_of_mem_pieces {p : torusAtlas.Index × Set (Coord 4)} (hp : p ∈ twistedPieces) :
    p.2 ⊆ offSecond ∨ p.2 ⊆ offFirst := by
  rcases hp with ⟨c, rfl⟩ | ⟨c, rfl⟩
  exacts [Or.inl inter_subset_right, Or.inr inter_subset_right]

/-- The lift of the bundle off the two-torus. -/
def twistedLift : SpinLift twistedBundle (univ \ (∅ ∪ dualTorus)) where
  pieces := twistedPieces
  isOpen_piece := by
    rintro p (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨Metric.isOpen_ball.inter (isOpen_off 1), fun x hx => ⟨⟨hx.1, isFree_empty x⟩,
        trivial, fun h => h.elim (notMem_empty _) fun h => (notMem_off_of_proj_mem h).2 hx.2⟩⟩
    · exact ⟨Metric.isOpen_ball.inter (isOpen_off 0), fun x hx => ⟨⟨hx.1, isFree_empty x⟩,
        trivial, fun h => h.elim (notMem_empty _) fun h => (notMem_off_of_proj_mem h).1 hx.2⟩⟩
  exists_piece m hm := by
    obtain ⟨c, x, hx, rfl⟩ := torusAtlas.exists_chart m
    by_cases h : x ∈ offSecond
    · exact ⟨_, Or.inl ⟨c, rfl⟩, x, ⟨hx, h⟩, rfl⟩
    · by_cases h' : x ∈ offFirst
      · exact ⟨_, Or.inr ⟨c, rfl⟩, x, ⟨hx, h'⟩, rfl⟩
      · exact absurd (Or.inr ⟨x, ⟨h', h⟩, rfl⟩) hm.2
  lift p q x y := pieceFrame q.2 y * (pieceFrame p.2 x)⁻¹
  liftsRotation p _ q _ x _ y _ _ :=
    lifts_mul (liftsRotation_pieceFrame q.2 y)
      (liftsRotation_inv (liftsRotation_pieceFrame p.2 x) (turn_mul_self _ _))
  lift_comp p _ q _ o _ x _ y _ z _ _ _ := by
    rw [mul_assoc, inv_mul_cancel_left₀ (pieceFrame_ne_zero _ _)]
  continuousOn_lift p hp q hq U ψ hl := by
    intro r hr
    obtain ⟨n, hn⟩ := eventually_translation hl hr.1.1
    obtain ⟨hi, hj⟩ := units_ne_zero
    have hk := hn.self_of_nhds
    have key : ∀ᶠ y in 𝓝 r, pieceFrame q.2 (ψ y) * (pieceFrame p.2 y)⁻¹ =
        pieceFrame q.2 (ψ r) * (pieceFrame p.2 r)⁻¹ := by
      have second : p.2 ⊆ offSecond ∨ q.2 ⊆ offSecond → ∀ m : ℤ, r 1 ≠ m := by
        rintro (h | h) m e
        · exact h hr.1.2 m e
        · exact h hr.2 (m + n 1) (by rw [hk 1, e]; push_cast; ring)
      have first : ¬ p.2 ⊆ offSecond ∨ ¬ q.2 ⊆ offSecond → ∀ m : ℤ, r 0 ≠ m := by
        rintro (h | h) m e
        · exact ((subset_of_mem_pieces hp).resolve_left h) hr.1.2 m e
        · exact ((subset_of_mem_pieces hq).resolve_left h) hr.2 (m + n 0)
            (by rw [hk 0, e]; push_cast; ring)
      unfold pieceFrame
      by_cases hpA : p.2 ⊆ offSecond <;> by_cases hqA : q.2 ⊆ offSecond
      · filter_upwards [hn, eventually_floor_eq (second (Or.inl hpA))] with y hy h1
        simp only [if_pos hpA, if_pos hqA, hy, hk, Int.floor_add_intCast, h1, powI, powJ,
          mul_inv_rev, add_comm ⌊y 0⌋ (n 0), add_comm ⌊r 0⌋ (n 0), zpow_add₀ hi]
        simp only [mul_assoc, mul_inv_cancel_left₀ (zpow_ne_zero _ hi)]
      · filter_upwards [hn, eventually_floor_eq (second (Or.inl hpA)),
          eventually_floor_eq (first (Or.inr hqA))] with y hy h1 h0
        simp only [if_pos hpA, if_neg hqA, hy, hk, Int.floor_add_intCast, h1, h0]
      · filter_upwards [hn, eventually_floor_eq (second (Or.inr hqA)),
          eventually_floor_eq (first (Or.inl hpA))] with y hy h1 h0
        simp only [if_neg hpA, if_pos hqA, hy, hk, Int.floor_add_intCast, h1, h0]
      · filter_upwards [hn, eventually_floor_eq (first (Or.inl hpA))] with y hy h0
        simp only [if_neg hpA, if_neg hqA, hy, hk, Int.floor_add_intCast, h0, powI, powJ,
          mul_inv_rev, add_comm ⌊y 1⌋ (n 1), add_comm ⌊r 1⌋ (n 1), zpow_add₀ hj]
        simp only [mul_assoc, mul_inv_cancel_left₀ (zpow_ne_zero _ hj)]
    exact (continuousAt_const.congr (key.mono fun y hy => hy.symm)).continuousWithinAt

/-- Only `1` and `-1` lie over the identity. -/
theorem re_eq_of_liftsRotation_one {q : ℍ[ℝ]} (h : LiftsRotation q 1) :
    q = (q.re : ℍ[ℝ]) ∧ (q.re = 1 ∨ q.re = -1) := by
  have hn : Quaternion.normSq q = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, h.1, one_mul]
  have hs : star q * q = 1 := by rw [Quaternion.star_mul_self, hn]; simp
  have comm : ∀ v, q * imQuaternion v = imQuaternion v * q := fun v => by
    have := congrArg (fun a : ℍ[ℝ] => a * q) (h.2 v)
    simp only [mul_assoc, hs, mul_one] at this
    exact this.symm
  have e1 := comm (EuclideanSpace.single 0 1)
  have e2 := comm (EuclideanSpace.single 1 1)
  have a1 := congrArg (fun a : ℍ[ℝ] => a.imJ) e1
  have a2 := congrArg (fun a : ℍ[ℝ] => a.imK) e1
  have a3 := congrArg (fun a : ℍ[ℝ] => a.imK) e2
  simp [Quaternion.imJ_mul, Quaternion.imK_mul, im_re, im_imI, im_imJ, im_imK] at a1 a2 a3
  have hI : q.imI = 0 := by linarith
  have hJ : q.imJ = 0 := by linarith
  have hK : q.imK = 0 := by linarith
  refine ⟨by ext <;> simp [hI, hJ, hK], sq_eq_one_iff.1 ?_⟩
  rw [Quaternion.normSq_def'] at hn
  simpa [hI, hJ, hK] using hn

/-- Near a point over it the two-torus is given by two coordinates. -/
theorem _root_.Supplements.Excision.proj_mem_dualTorus_iff {y z : Coord 4}
    (hz : proj z ∈ dualTorus) (hy : y ∈ Metric.ball z 1) :
    proj y ∈ dualTorus ↔ y 0 = z 0 ∧ y 1 = z 1 := by
  have hint : ∀ {x : Coord 4}, x ∉ offFirst ∧ x ∉ offSecond ↔
      (∃ a : ℤ, x 0 = a) ∧ ∃ b : ℤ, x 1 = b := by
    simp [offFirst, offSecond]
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hint.1 (notMem_off_of_proj_mem hz)
  have hk : ∀ {k : Fin 4} {c d : ℤ}, z k = c → y k = d → y k = z k := fun {k c d} hc hd => by
    have h : |y k - z k| < 1 :=
      lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (y - z) k) (mem_ball_iff_norm.1 hy)
    have h' : |d - c| < 1 := (Int.cast_lt (R := ℝ)).1 (by simpa [hc, hd] using h)
    rw [hc, hd, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')]
  refine ⟨fun h => ?_, fun h => ⟨y, hint.2 ⟨⟨a, h.1.trans ha⟩, b, h.2.trans hb⟩, rfl⟩⟩
  obtain ⟨⟨c, hc⟩, d, hd⟩ := hint.1 (notMem_off_of_proj_mem h)
  exact ⟨hk ha hc, hk hb hd⟩

/-- The two-torus is a submanifold of codimension two. -/
theorem isCodimTwoAt_dualTorus {m : Torus} (hm : m ∈ dualTorus) :
    IsCodimTwoAt 4 (univ \ ∅) dualTorus m := by
  obtain ⟨z, -, rfl⟩ := id hm
  exact Marking.isCodimTwoAt_chart (A := torusAtlas) (i := z)
    ⟨Metric.mem_ball_self (by norm_num), FlatModel.isFree_empty z⟩ (a := 0) (b := 1) (by decide)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z one_pos) fun y =>
      Supplements.Excision.proj_mem_dualTorus_iff hm)
    (by simp)

/-- Near each point of the two-torus the lift is no restriction of a lift across it: around the
four quadrants the frames of the two kinds of pieces differ by signs whose product is minus one. -/
theorem isMarking_twistedLift : twistedLift.IsMarking univ dualTorus := by
  refine ⟨rfl, fun m hm => ⟨isCodimTwoAt_dualTorus hm.1.1, fun N _ hmN _ L' hc => ?_⟩⟩
  obtain ⟨q, hq, z, hz, rfl⟩ := L'.exists_piece m hmN
  obtain ⟨hzo, hzN⟩ := L'.isOpen_piece q hq
  obtain ⟨z0, hz0⟩ : ∃ a : ℤ, z 0 = a := by
    simpa [offFirst] using (notMem_off_of_proj_mem hm.1.1).1
  obtain ⟨z1, hz1⟩ : ∃ a : ℤ, z 1 = a := by
    simpa [offSecond] using (notMem_off_of_proj_mem hm.1.1).2
  have hzc : z ∈ torusAtlas.domain q.1 := (hzN z hz).1.1
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (hzo.inter (torusAtlas.isOpen_domain q.1)) z ⟨hz, hzc⟩
  obtain ⟨u, hu, hcomp, hcont⟩ := hc
  set c : Coord 4 := q.1
  let pA : torusAtlas.Index × Set (Coord 4) := (c, Metric.ball c (1 / 4) ∩ offSecond)
  let pB : torusAtlas.Index × Set (Coord 4) := (c, Metric.ball c (1 / 4) ∩ offFirst)
  have hA : pA ∈ twistedLift.pieces := Or.inl ⟨c, rfl⟩
  have hB : pB ∈ twistedLift.pieces := Or.inr ⟨c, rfl⟩
  have hid : torusAtlas.IsLift c q.1 (Metric.ball z ε) id :=
    ⟨Metric.isOpen_ball, fun r hr => (hball hr).2, fun r hr => (hball hr).2, contDiffOn_id,
      fun _ _ => rfl⟩
  -- the two comparisons are signs, constant on convex sets
  have sign : ∀ p ∈ twistedLift.pieces, p.1 = c → ∀ s : Set (Coord 4), Convex ℝ s →
      s ⊆ Metric.ball z ε → s ⊆ p.2 → ∀ a ∈ s, ∀ b ∈ s,
        u p q a a = ((u p q b b).re : ℍ[ℝ]) ∧ ((u p q a a).re = 1 ∨ (u p q a a).re = -1) := by
    intro p hp hpc s hs hsε hsp a ha b hb
    have dom : ∀ r ∈ s, r ∈ q.2 ∧ torusAtlas.chart p.1 r ∈ N \ dualTorus := fun r hr =>
      ⟨(hball (hsε hr)).1, (hzN r (hball (hsε hr)).1).2, fun hw =>
        ((twistedLift.isOpen_piece p hp).2 r (hsp hr)).2.2 (Or.inr hw)⟩
    have val : ∀ r ∈ s, u p q r r = ((u p q r r).re : ℍ[ℝ]) ∧
        ((u p q r r).re = 1 ∨ (u p q r r).re = -1) := fun r hr => by
      refine re_eq_of_liftsRotation_one ?_
      have h := hu p hp q hq r (hsp hr) r (dom r hr).1 rfl (dom r hr).2
      rwa [show twistedBundle.transition p.1 q.1 r r = 1 from turn_mul_self _ _, one_mul] at h
    have hco : ContinuousOn (fun r => (u p q r r).re) s :=
      Quaternion.continuous_re.comp_continuousOn
        ((hcont p hp q hq _ id (hpc ▸ hid)).mono fun r hr => ⟨⟨hsε hr, hsp hr⟩, dom r hr⟩)
    have hconst := hs.isPreconnected.constant_of_mapsTo (T := ({1, -1} : Set ℝ))
      (Set.toFinite _).isDiscrete hco (fun r hr => (val r hr).2) ha hb
    exact ⟨by rw [(val a ha).1, hconst], (val a ha).2⟩
  -- the relation between them at a point off both kinds of integers
  have rel : ∀ r ∈ Metric.ball z ε, r ∈ offFirst → r ∈ offSecond →
      u pB q r r * twistedLift.lift pA pB r r = u pA q r r := fun r hr h0 h1 => by
    have hrq := (hball hr).1
    have h := hcomp pA hA pB hB q hq q hq r ⟨(hball hr).2, h1⟩ r ⟨(hball hr).2, h0⟩ r hrq r hrq
      rfl rfl rfl ⟨(hzN r hrq).2, fun hw => (notMem_off_of_proj_mem hw).1 h0⟩
    have hl := L'.lift_comp q hq q hq q hq r hrq r hrq r hrq rfl rfl
    have hne : L'.lift q q r r ≠ 0 := fun e => by
      simpa [e] using (L'.liftsRotation q hq q hq r hrq r hrq rfl).1
    rw [show L'.lift q q r r = 1 from mul_left_cancel₀ hne (hl.trans (mul_one _).symm),
      one_mul] at h
    exact h
  -- four points in the four quadrants
  set d : ℝ := min (ε / 4) (1 / 2) with hd'
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d ≤ ε / 4 := min_le_left _ _
  have hd2 : d ≤ 1 / 2 := min_le_right _ _
  let P : ℝ → ℝ → Coord 4 := fun s t =>
    z + s • EuclideanSpace.single (0 : Fin 4) d + t • EuclideanSpace.single (1 : Fin 4) d
  have P0 : ∀ s t, P s t 0 = z 0 + s * d := fun s t => by simp [P]
  have P1 : ∀ s t, P s t 1 = z 1 + t * d := fun s t => by simp [P]
  have Pball : ∀ s t, |s| ≤ 1 → |t| ≤ 1 → P s t ∈ Metric.ball z ε := fun s t hs ht => by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : P s t - z = s • EuclideanSpace.single (0 : Fin 4) d +
        t • EuclideanSpace.single (1 : Fin 4) d := by simp [P]; abel
    rw [e]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    simp [norm_smul, abs_of_pos hd]
    nlinarith [abs_nonneg s, abs_nonneg t]
  have Podd : ∀ x : ℝ, ∀ a : ℤ, |x - a| = d → ∀ m : ℤ, x ≠ m := fun x a h m e => by
    subst e
    rw [← Int.cast_sub, ← Int.cast_abs] at h
    have h1 : (0 : ℤ) < |m - a| := by exact_mod_cast h ▸ hd
    have h2 : (1 : ℝ) ≤ ((|m - a| : ℤ) : ℝ) := by exact_mod_cast h1
    linarith
  have Poff : ∀ s t, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      P s t ∈ offFirst ∧ P s t ∈ offSecond := fun s t hs ht =>
    ⟨Podd _ z0 (by rw [P0, hz0]; rcases hs with rfl | rfl <;> simp [abs_of_pos hd]),
      Podd _ z1 (by rw [P1, hz1]; rcases ht with rfl | rfl <;> simp [abs_of_pos hd])⟩
  -- the halves on which the two signs are constant
  have side : ∀ k : Fin 4, ∀ σ : ℝ, Convex ℝ (Metric.ball z ε ∩ Metric.ball c (1 / 4) ∩
      {x | 0 < σ * (x k - z k) ∧ σ * (x k - z k) < 1}) := fun k σ => by
    refine ((convex_ball z ε).inter (convex_ball c _)).inter ?_
    have hk : IsLinearMap ℝ fun x : Coord 4 => σ * x k :=
      ⟨fun x y => by simp [mul_add], fun r x => by simp; ring⟩
    have := (convex_halfSpace_gt hk (σ * z k)).inter (convex_halfSpace_lt hk (σ * z k + 1))
    convert this using 1
    ext x
    simp [mul_sub, sub_lt_iff_lt_add']
  have avoid : ∀ k : Fin 4, ∀ a : ℤ, z k = a → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ x : Coord 4, 0 < σ * (x k - z k) ∧ σ * (x k - z k) < 1 → ∀ m : ℤ, x k ≠ m := by
    rintro k a ha σ hσ x ⟨h1, h2⟩ m e
    rw [e, ha] at h1 h2
    rcases hσ with rfl | rfl
    · simp only [one_mul, sub_pos, sub_lt_iff_lt_add'] at h1 h2
      have h3 : a < m := by exact_mod_cast h1
      have h4 : m < a + 1 := by exact_mod_cast h2
      omega
    · simp only [neg_one_mul, neg_sub, sub_pos, sub_lt_iff_lt_add'] at h1 h2
      have h3 : m < a := by exact_mod_cast h1
      have h4 : a < m + 1 := by exact_mod_cast h2
      omega
  have Pdom : ∀ s t, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      P s t ∈ Metric.ball z ε ∩ Metric.ball c (1 / 4) := fun s t hs ht => by
    have h := Pball s t (by rcases hs with rfl | rfl <;> simp)
      (by rcases ht with rfl | rfl <;> simp)
    exact ⟨h, (hball h).2⟩
  have hAc : ∀ t, (t = 1 ∨ t = -1) → ∀ s s', (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) →
      u pA q (P s t) (P s t) = u pA q (P s' t) (P s' t) ∧
        u pA q (P s t) (P s t) * u pA q (P s t) (P s t) = 1 := fun t ht s s' hs hs' => by
    have hm : ∀ s, (s = 1 ∨ s = -1) → P s t ∈ Metric.ball z ε ∩ Metric.ball c (1 / 4) ∩
        {x | 0 < t * (x 1 - z 1) ∧ t * (x 1 - z 1) < 1} := fun s hs =>
      ⟨Pdom s t hs ht, by rw [mem_ofPred_eq, P1]; rcases ht with rfl | rfl <;> constructor <;>
        ring_nf <;> linarith⟩
    have h := fun a ha b hb => sign pA hA rfl _ (side 1 t) (fun x hx => hx.1.1)
      (fun x hx => ⟨hx.1.2, avoid 1 z1 hz1 t ht x hx.2⟩) a ha b hb
    obtain ⟨e1, e2⟩ := h _ (hm s hs) _ (hm s' hs')
    refine ⟨e1.trans (h _ (hm s' hs') _ (hm s' hs')).1.symm, ?_⟩
    rw [(h _ (hm s hs) _ (hm s hs)).1, ← Quaternion.coe_mul]
    rcases e2 with e | e <;> simp [e]
  have hBc : ∀ s, (s = 1 ∨ s = -1) → ∀ t t', (t = 1 ∨ t = -1) → (t' = 1 ∨ t' = -1) →
      u pB q (P s t) (P s t) = u pB q (P s t') (P s t') ∧
        u pB q (P s t) (P s t) * u pB q (P s t) (P s t) = 1 := fun s hs t t' ht ht' => by
    have hm : ∀ t, (t = 1 ∨ t = -1) → P s t ∈ Metric.ball z ε ∩ Metric.ball c (1 / 4) ∩
        {x | 0 < s * (x 0 - z 0) ∧ s * (x 0 - z 0) < 1} := fun t ht =>
      ⟨Pdom s t hs ht, by rw [mem_ofPred_eq, P0]; rcases hs with rfl | rfl <;> constructor <;>
        ring_nf <;> linarith⟩
    have h := fun a ha b hb => sign pB hB rfl _ (side 0 s) (fun x hx => hx.1.1)
      (fun x hx => ⟨hx.1.2, avoid 0 z0 hz0 s hs x hx.2⟩) a ha b hb
    obtain ⟨e1, e2⟩ := h _ (hm t ht) _ (hm t' ht')
    refine ⟨e1.trans (h _ (hm t' ht') _ (hm t' ht')).1.symm, ?_⟩
    rw [(h _ (hm t ht) _ (hm t ht)).1, ← Quaternion.coe_mul]
    rcases e2 with e | e <;> simp [e]
  -- the sign between the pieces in each quadrant
  have hnA : ¬ pB.2 ⊆ offSecond := fun h => by
    have hm : P 1 0 ∈ Metric.ball z ε := Pball 1 0 (by simp) (by simp)
    exact h ⟨(hball hm).2, Podd _ z0 (by rw [P0, hz0]; simp [abs_of_pos hd])⟩ z1
      (by rw [P1, hz1]; simp)
  have hl : ∀ r, twistedLift.lift pA pB r r = if Odd ⌊r 0⌋ ∧ Odd ⌊r 1⌋ then -1 else 1 := fun r => by
    show pieceFrame pB.2 r * (pieceFrame pA.2 r)⁻¹ = _
    rw [show pieceFrame pA.2 r = powJ ⌊r 1⌋ * powI ⌊r 0⌋ from if_pos inter_subset_right,
      show pieceFrame pB.2 r = powI ⌊r 0⌋ * powJ ⌊r 1⌋ from if_neg hnA, powI_mul_powJ, mul_assoc,
      mul_inv_cancel₀, mul_one]
    exact mul_ne_zero (zpow_ne_zero _ units_ne_zero.2) (zpow_ne_zero _ units_ne_zero.1)
  have fl : ∀ x : ℝ, ∀ a : ℤ, x = a → ⌊x + 1 * d⌋ = a ∧ ⌊x + -1 * d⌋ = a - 1 := fun x a h =>
    ⟨Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩,
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  have one : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have neg : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have q1 := rel _ (Pdom 1 1 one one).1 (Poff 1 1 one one).1 (Poff 1 1 one one).2
  have q2 := rel _ (Pdom 1 (-1) one neg).1 (Poff 1 (-1) one neg).1 (Poff 1 (-1) one neg).2
  have q3 := rel _ (Pdom (-1) 1 neg one).1 (Poff (-1) 1 neg one).1 (Poff (-1) 1 neg one).2
  have q4 := rel _ (Pdom (-1) (-1) neg neg).1 (Poff (-1) (-1) neg neg).1
    (Poff (-1) (-1) neg neg).2
  simp only [hl, P0, P1, (fl _ z0 hz0).1, (fl _ z0 hz0).2, (fl _ z1 hz1).1, (fl _ z1 hz1).2]
    at q1 q2 q3 q4
  rw [(hBc 1 one (-1) 1 neg one).1] at q2
  rw [(hBc (-1) neg (-1) 1 neg one).1] at q4
  rw [(hAc 1 one (-1) 1 neg one).1] at q3
  rw [(hAc (-1) neg (-1) 1 neg one).1] at q4
  have sa := (hBc 1 one 1 1 one one).2
  have flip : ∀ q : ℍ[ℝ], q * q = 1 → q ≠ -q := fun q h e => by
    have e0 : q = 0 := by
      have h2 : (2 : ℝ) • q = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 e
      simpa using h2
    simp [e0] at h
  rcases Int.even_or_odd z0 with h0 | h0 <;> rcases Int.even_or_odd z1 with h1 | h1 <;>
    simp [h0, h1, Int.not_odd_iff_even.2] at q1 q2 q3 q4 <;>
    exact flip _ sa (by grind)

/-- The product connection of the twisted bundle, marked along the two-torus. -/
def twistedConnection : MarkedConnection torusAtlas univ dualTorus where
  bundle := twistedBundle
  form := 0
  isConnection := by
    refine ⟨fun i μ => contDiffOn_const, fun i x _ => rfl,
      fun i x μ => star_zero_end.trans neg_zero.symm, fun i j U ψ hl r hr _ μ => ?_⟩
    obtain ⟨n, -, hn⟩ := eventually_transition hl hr
    have e : pderiv μ (fun t => twistedBundle.transition i j t (ψ t)) r = 0 := by
      rw [pderiv, Filter.EventuallyEq.fderiv_eq hn]
      simp
    simp [e, smul_zero_end]
  spin := twistedLift
  isMarking := isMarking_twistedLift

end GaugeAnalysis.Excision.TwistedTorus

end
