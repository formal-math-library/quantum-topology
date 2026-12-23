/-
The twisted three-torus marked along the circle dual to its bundle.
-/
import Canon.Lemmas.GaugeAnalysis.HalfTurnLifts
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Jump
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.TwistedTorus

/-!
# The twisted three-torus as a marked connection

The circle over the points with two integral first coordinates is dual to the twisted bundle of the
three-torus.  Off it the bundle lifts: on the points where the second coordinate is no integer by
`jᵇ iᵃ` for the integral parts `a`, `b`, elsewhere by the same quaternions with signs.  Round the
circle the lift has monodromy `-1`, so with the whole torus as marked region the flat connection is
a marked connection, critical and non-degenerate without perturbation.

## Main results

* `GaugeAnalysis.TwistedTorus.isMarking_circleLift`: the monodromy round the circle is `-1`.
* `GaugeAnalysis.TwistedTorus.circleConnection_nondegenerate`: the marked connection is critical and
  non-degenerate.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible.TorusModel
open GaugeAnalysis.Excision.TwistedTorus (turn turn_mul turn_mul_self powI powJ
  liftsRotation_inv liftsRotation_pow powI_mul_powJ units_ne_zero)
open Manifold.FlatTorus (proj proj_eq_proj_iff)
open FarTopology.Excision.ParallelFrame (lifts_mul)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-! ### Pieces -/

/-- The points whose coordinate `k` is no integer. -/
def offInteger (k : Fin 3) : Set (Coord 3) := {x | ∀ m : ℤ, x k ≠ m}

/-- The circle over the points whose first two coordinates are integers. -/
def dualCircle : Set Torus := proj '' {x | x ∉ offInteger 0 ∧ x ∉ offInteger 1}

/-- The ball round `z` slit along the half plane `x 1 = z 1`, `x 0 ≤ z 0`. -/
def slitBall (z : Coord 3) : Set (Coord 3) :=
  Metric.ball z (1 / 2) ∩ {x | x 1 ≠ z 1 ∨ z 0 < x 0}

/-- The pieces: in each chart the parts off the integers of one of the two coordinates, and the
slit balls round the lines over the circle. -/
def circlePieces : Set (atlas.Index × Set (Coord 3)) :=
  range (fun c : Coord 3 => ((c : atlas.Index), Metric.ball c (1 / 2) ∩ offInteger 1)) ∪
    range (fun c : Coord 3 => ((c : atlas.Index), Metric.ball c (1 / 2) ∩ offInteger 0)) ∪
    (fun z : Coord 3 => ((z : atlas.Index), slitBall z)) ''
      {x | x ∉ offInteger 0 ∧ x ∉ offInteger 1}

/-- Off the integers in a coordinate is open. -/
theorem isOpen_offInteger (k : Fin 3) : IsOpen (offInteger k) := by
  have h : offInteger k = (fun x : Coord 3 => x k) ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ := by
    ext x
    simp [offInteger, eq_comm]
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage
    (PiLp.continuous_apply 2 _ k)

/-- A point off the integers has integral part locally constant. -/
theorem eventually_floor_eq {k : Fin 3} {x : Coord 3} (h : x ∈ offInteger k) :
    ∀ᶠ y in 𝓝 x, ⌊y k⌋ = ⌊x k⌋ := by
  have h1 : (⌊x k⌋ : ℝ) < x k := lt_of_le_of_ne (Int.floor_le _) (h _).symm
  filter_upwards [(PiLp.continuous_apply 2 _ k).continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds h1 (Int.lt_floor_add_one (x k)))] with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- Translation by a period preserves being off the integers. -/
theorem offInteger_add {x v : Coord 3} (hv : ∀ k, ∃ n : ℤ, v k = n) (k : Fin 3) :
    x + v ∈ offInteger k ↔ x ∈ offInteger k := by
  obtain ⟨n, hn⟩ := hv k
  constructor
  · intro h m e
    exact h (m + n) (by simp [e, hn])
  · intro h m e
    exact h (m - n) (by push_cast; simp [hn] at e; linarith)

/-- A point over the circle has two integral coordinates. -/
theorem notMem_offInteger_of_proj_mem {x : Coord 3} (h : proj x ∈ dualCircle) :
    x ∉ offInteger 0 ∧ x ∉ offInteger 1 := by
  obtain ⟨y, hy, e⟩ := h
  have hv : ∀ k, ∃ n : ℤ, (x - y) k = n := fun k => by simpa using proj_eq_proj_iff.1 e k
  rwa [← add_sub_cancel y x, offInteger_add hv, offInteger_add hv]

/-- An integer within one half of an integer is that integer. -/
theorem eq_of_mem_ball {x z : Coord 3} (hx : x ∈ Metric.ball z (1 / 2)) {k : Fin 3} {m n : ℤ}
    (hm : z k = m) (hn : x k = n) : n = m := by
  have h : |x k - z k| < 1 / 2 :=
    lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (x - z) k) (mem_ball_iff_norm.1 hx)
  rw [hm, hn, ← Int.cast_sub, ← Int.cast_abs] at h
  have h' : ((|n - m| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    rw [Int.cast_one]
    linarith
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (Int.cast_lt.1 h'))

/-- A point of a slit ball is not over the circle, and where its second coordinate is an integer
its first has the integral part of the centre. -/
theorem slitBall_spec {z x : Coord 3} (hz : z ∉ offInteger 0 ∧ z ∉ offInteger 1)
    (hx : x ∈ slitBall z) (h1 : x ∉ offInteger 1) : x ∈ offInteger 0 ∧ ⌊x 0⌋ = ⌊z 0⌋ := by
  simp only [offInteger, mem_ofPred_eq, not_forall, not_not] at hz h1
  obtain ⟨⟨m₀, hm₀⟩, m₁, hm₁⟩ := hz
  obtain ⟨n, hn⟩ := h1
  obtain rfl := eq_of_mem_ball hx.1 hm₁ hn
  have hlt : z 0 < x 0 := hx.2.resolve_left fun h => h (hn.trans hm₁.symm)
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk' := eq_of_mem_ball hx.1 hm₀ hk
    subst hk'
    exact hlt.ne (hm₀.trans hk.symm)
  · have h : |x 0 - z 0| < 1 / 2 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (x - z) 0)
      (mem_ball_iff_norm.1 hx.1)
    rw [hm₀, Int.floor_intCast]
    exact Int.floor_eq_iff.2 ⟨by linarith, by linarith [(abs_lt.1 h).2]⟩

/-! ### Frames -/

/-- The half turns of a point: the parities of the integral parts of its first two coordinates. -/
def pointTurn (x : Coord 3) : End3 := turn ⌊x 0⌋ ⌊x 1⌋

/-- The change of frames between two points over one point. -/
theorem twist_eq {x y : Coord 3} (h : ∀ k, ∃ n : ℤ, (y - x) k = n) :
    twist (y - x) = pointTurn y * pointTurn x := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  have e : ∀ k (n : ℤ), (y - x) k = n → ⌊y k⌋ + ⌊x k⌋ = n + (⌊x k⌋ + ⌊x k⌋) := fun k n hn => by
    rw [show y k = x k + n by simp at hn; linarith, Int.floor_add_intCast]
    ring
  rw [pointTurn, pointTurn, turn_mul, e 0 a ha, e 1 b hb, ← turn_mul, ← turn_mul, turn_mul_self,
    mul_one, twist, diag, turn, signs, ha, hb, parity_intCast, parity_intCast,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

/-- The quaternion `jᵇ iᵃ` of a point, for the integral parts `a`, `b` of its coordinates. -/
def frameJI (x : Coord 3) : ℍ[ℝ] := powJ ⌊x 1⌋ * powI ⌊x 0⌋

/-- The quaternion `iᵃ jᵇ` of a point. -/
def frameIJ (x : Coord 3) : ℍ[ℝ] := powI ⌊x 0⌋ * powJ ⌊x 1⌋

/-- The sign between the two quaternions of a point. -/
def cornerSign (x : Coord 3) : ℝ := (-1 : ℝ) ^ (⌊x 0⌋ * ⌊x 1⌋)

/-- A power of `-1` squares to one. -/
theorem neg_one_zpow_sq (n : ℤ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_zpow]
  simp

/-- The sign carries `iᵃ jᵇ` to `jᵇ iᵃ`. -/
theorem cornerSign_smul (x : Coord 3) : cornerSign x • frameIJ x = frameJI x := by
  rw [cornerSign, frameIJ, frameJI, powI_mul_powJ]
  split_ifs with h
  · rw [(Int.odd_mul.2 h).neg_one_zpow]
    simp
  · have he : Even (⌊x 0⌋ * ⌊x 1⌋) := by
      rw [← Int.not_odd_iff_even]
      exact fun e => h (Int.odd_mul.1 e)
    rw [he.neg_one_zpow]
    simp

/-- The quaternion of a point is not zero. -/
theorem frameJI_ne_zero (x : Coord 3) : frameJI x ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ units_ne_zero.2) (zpow_ne_zero _ units_ne_zero.1)

open Classical in
/-- The sign by which the frame of a piece differs from `jᵇ iᵃ`. -/
def pieceSign (p : atlas.Index × Set (Coord 3)) (x : Coord 3) : ℝ :=
  if p.2 ⊆ offInteger 1 then 1 else if p.2 ⊆ offInteger 0 then cornerSign x
  else (-1 : ℝ) ^ (⌊(show Coord 3 from p.1) 0⌋ * ⌊x 1⌋)

/-- The sign of a piece squares to one. -/
theorem pieceSign_sq (p : atlas.Index × Set (Coord 3)) (x : Coord 3) :
    pieceSign p x * pieceSign p x = 1 := by
  unfold pieceSign cornerSign
  split_ifs <;> simp [neg_one_zpow_sq]

/-- A piece that lies in neither set off the integers is a slit ball. -/
theorem exists_slit {p : atlas.Index × Set (Coord 3)} (hp : p ∈ circlePieces)
    (h1 : ¬ p.2 ⊆ offInteger 1) (h0 : ¬ p.2 ⊆ offInteger 0) :
    ∃ z : Coord 3, (z ∉ offInteger 0 ∧ z ∉ offInteger 1) ∧ p = ((z : atlas.Index), slitBall z) := by
  rcases hp with (⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨z, hz, rfl⟩
  · exact absurd inter_subset_right h1
  · exact absurd inter_subset_right h0
  · exact ⟨z, hz, rfl⟩

/-- Where the second coordinate is no integer the sign of a piece is locally constant. -/
theorem eventually_pieceSign_eq {p : atlas.Index × Set (Coord 3)} {x : Coord 3} (hx : x ∈ p.2)
    (h : x ∈ offInteger 1) : ∀ᶠ y in 𝓝 x, pieceSign p y = pieceSign p x := by
  unfold pieceSign cornerSign
  by_cases h1 : p.2 ⊆ offInteger 1
  · simp [h1]
  by_cases h0 : p.2 ⊆ offInteger 0
  · filter_upwards [eventually_floor_eq h, eventually_floor_eq (h0 hx)] with y hy hy'
    simp only [if_neg h1, if_pos h0, hy, hy']
  · filter_upwards [eventually_floor_eq h] with y hy
    simp only [if_neg h1, if_neg h0, hy]

/-- Where the second coordinate is an integer the first is none and the sign of a piece is there
that of `iᵃ jᵇ`. -/
theorem eventually_pieceSign_cornerSign {p : atlas.Index × Set (Coord 3)} (hp : p ∈ circlePieces)
    {x : Coord 3} (hx : x ∈ p.2) (h : x ∉ offInteger 1) :
    x ∈ offInteger 0 ∧ ∀ᶠ y in 𝓝 x, pieceSign p y * cornerSign y = 1 := by
  have h1 : ¬ p.2 ⊆ offInteger 1 := fun e => h (e hx)
  unfold pieceSign
  by_cases h0 : p.2 ⊆ offInteger 0
  · refine ⟨h0 hx, Eventually.of_forall fun y => ?_⟩
    rw [if_neg h1, if_pos h0, cornerSign, neg_one_zpow_sq]
  obtain ⟨z, hz, rfl⟩ := exists_slit hp h1 h0
  obtain ⟨hx0, hfl⟩ := slitBall_spec hz hx h
  refine ⟨hx0, ?_⟩
  filter_upwards [eventually_floor_eq hx0] with y hy
  rw [if_neg h1, if_neg h0, cornerSign, hy, hfl, neg_one_zpow_sq]

/-- The quaternion frame of a piece. -/
def circleFrame (p : atlas.Index × Set (Coord 3)) (x : Coord 3) : ℍ[ℝ] :=
  pieceSign p x • frameJI x

/-- The frame of a piece is not zero. -/
theorem circleFrame_ne_zero (p : atlas.Index × Set (Coord 3)) (x : Coord 3) :
    circleFrame p x ≠ 0 :=
  smul_ne_zero (fun h => by simpa [h] using pieceSign_sq p x) (frameJI_ne_zero x)

/-- The frame of a piece lies over the half turns of the point. -/
theorem liftsRotation_circleFrame (p : atlas.Index × Set (Coord 3)) (x : Coord 3) :
    LiftsRotation (circleFrame p x) (pointTurn x) := by
  have h : LiftsRotation (frameJI x) (pointTurn x) := by
    rw [frameJI, pointTurn, show turn ⌊x 0⌋ ⌊x 1⌋ = turn 0 ⌊x 1⌋ * turn ⌊x 0⌋ 0 by simp [turn_mul]]
    exact lifts_mul (liftsRotation_pow _).2 (liftsRotation_pow _).1
  rcases mul_self_eq_one_iff.1 (pieceSign_sq p x) with e | e
  · simpa [circleFrame, e] using h
  · exact ⟨by simp [circleFrame, e, h.1], fun v => by simpa [circleFrame, e] using h.2 v⟩

/-- The ratio of two scaled quaternions. -/
theorem ratio_smul (s t : ℝ) (f g : ℍ[ℝ]) : (s • f) * (t • g)⁻¹ = (s * t⁻¹) • (f * g⁻¹) := by
  rw [smul_inv₀, smul_mul_smul_comm]

/-- Along a translation by periods the ratio of the frames of two pieces is locally constant. -/
theorem eventually_ratio {p q : atlas.Index × Set (Coord 3)} (hp : p ∈ circlePieces)
    (hq : q ∈ circlePieces) {x v : Coord 3} (hv : ∀ k, ∃ n : ℤ, v k = n) (hx : x ∈ p.2)
    (hxv : x + v ∈ q.2) : ∀ᶠ y in 𝓝 x,
      circleFrame q (y + v) * (circleFrame p y)⁻¹ =
        circleFrame q (x + v) * (circleFrame p x)⁻¹ := by
  obtain ⟨hi, hj⟩ := units_ne_zero
  have hcont : Tendsto (fun y => y + v) (𝓝 x) (𝓝 (x + v)) :=
    (continuous_id.add continuous_const).tendsto x
  obtain ⟨l, hl⟩ := hv 0
  obtain ⟨m, hm⟩ := hv 1
  have e0 : ∀ y : Coord 3, ⌊(y + v) 0⌋ = l + ⌊y 0⌋ := fun y => by
    simp [hl, add_comm]
  have e1 : ∀ y : Coord 3, ⌊(y + v) 1⌋ = m + ⌊y 1⌋ := fun y => by
    simp [hm, add_comm]
  by_cases h : x ∈ offInteger 1
  · filter_upwards [eventually_pieceSign_eq hx h,
      hcont.eventually (eventually_pieceSign_eq hxv ((offInteger_add hv 1).2 h)),
      eventually_floor_eq h] with y hp' hq' hy
    simp only [circleFrame, ratio_smul, hp', hq', frameJI, powI, powJ, e0, e1, hy,
      zpow_add₀ hi, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ (zpow_ne_zero _ hi)]
  · obtain ⟨h0, hp'⟩ := eventually_pieceSign_cornerSign hp hx h
    obtain ⟨-, hq'⟩ := eventually_pieceSign_cornerSign hq hxv
      fun e => h ((offInteger_add hv 1).1 e)
    have key : ∀ y, pieceSign p y * cornerSign y = 1 →
        pieceSign q (y + v) * cornerSign (y + v) = 1 →
        circleFrame q (y + v) * (circleFrame p y)⁻¹ = frameIJ (y + v) * (frameIJ y)⁻¹ := by
      intro y hy hy'
      simp only [circleFrame, ← cornerSign_smul, smul_smul, hy, hy', one_smul]
    filter_upwards [hp', hcont.eventually hq', eventually_floor_eq h0] with y hy hy' hfl
    rw [key y hy hy', key x hp'.self_of_nhds hq'.self_of_nhds]
    simp only [frameIJ, powI, powJ, e0, e1, hfl, zpow_add₀ hj, mul_inv_rev, mul_assoc,
      mul_inv_cancel_left₀ (zpow_ne_zero _ hj)]

/-! ### The marking -/

/-- The lift of the bundle off the circle. -/
def circleLift : SpinLift bundle (univ \ (∅ ∪ dualCircle)) where
  pieces := circlePieces
  isOpen_piece p hp := by
    have hopen : IsOpen p.2 ∧ p.2 ⊆ atlas.domain p.1 ∧
        ∀ x ∈ p.2, x ∈ offInteger 1 ∨ x ∈ offInteger 0 := by
      rcases hp with (⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨z, hz, rfl⟩
      · exact ⟨Metric.isOpen_ball.inter (isOpen_offInteger 1), inter_subset_left,
          fun x hx => Or.inl hx.2⟩
      · exact ⟨Metric.isOpen_ball.inter (isOpen_offInteger 0), inter_subset_left,
          fun x hx => Or.inr hx.2⟩
      · refine ⟨Metric.isOpen_ball.inter ((isOpen_ne_fun (PiLp.continuous_apply 2 _ 1)
          continuous_const).union (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))),
          inter_subset_left, fun x hx => ?_⟩
        by_cases h1 : x ∈ offInteger 1
        · exact Or.inl h1
        · exact Or.inr (slitBall_spec hz hx h1).1
    refine ⟨hopen.1, fun x hx => ⟨⟨hopen.2.1 hx, isFree_empty x⟩, trivial, ?_⟩⟩
    rintro (h | h)
    · exact h
    · exact (hopen.2.2 x hx).elim (notMem_offInteger_of_proj_mem h).2
        (notMem_offInteger_of_proj_mem h).1
  exists_piece m hm := by
    obtain ⟨c, x, hx, rfl⟩ := atlas.exists_chart m
    by_cases h1 : x ∈ offInteger 1
    · exact ⟨_, Or.inl (Or.inl ⟨c, rfl⟩), x, ⟨hx, h1⟩, rfl⟩
    · by_cases h0 : x ∈ offInteger 0
      · exact ⟨_, Or.inl (Or.inr ⟨c, rfl⟩), x, ⟨hx, h0⟩, rfl⟩
      · exact absurd (Or.inr ⟨x, ⟨h0, h1⟩, rfl⟩) hm.2
  lift p q x y := circleFrame q y * (circleFrame p x)⁻¹
  liftsRotation p _ q _ x _ y _ e := by
    show LiftsRotation _ (twist (y - x))
    rw [twist_eq (int_sub e)]
    exact lifts_mul (liftsRotation_circleFrame q y)
      (liftsRotation_inv (liftsRotation_circleFrame p x) (turn_mul_self _ _))
  lift_comp p _ q _ o _ x _ y _ z _ _ _ := by
    rw [mul_assoc, inv_mul_cancel_left₀ (circleFrame_ne_zero _ _)]
  continuousOn_lift p hp q hq U ψ hl r hr := by
    have hv : ∀ k, ∃ n : ℤ, (ψ r - r) k = n :=
      fun k => int_sub (i := p.1) (j := q.1) (hl.2.2.2.2 r hr.1.1).symm k
    have hr2 : r + (ψ r - r) ∈ q.2 := by rw [add_sub_cancel]; exact hr.2
    refine ((continuousAt_const (y := circleFrame q (ψ r) * (circleFrame p r)⁻¹)).congr
      ?_).continuousWithinAt
    filter_upwards [eventually_ratio hp hq hv hr.1.2 hr2, lift_eventuallyEq hl hr.1.1] with y hy hψ
    calc circleFrame q (ψ r) * (circleFrame p r)⁻¹
        = circleFrame q (r + (ψ r - r)) * (circleFrame p r)⁻¹ := by rw [add_sub_cancel]
      _ = circleFrame q (y + (ψ r - r)) * (circleFrame p y)⁻¹ := hy.symm
      _ = circleFrame q (ψ y) * (circleFrame p y)⁻¹ := by rw [← hψ, add_sub_cancel]

/-- Round the circle the lift has monodromy `-1`. -/
theorem isMarking_circleLift : circleLift.IsMarking univ dualCircle := by
  have hint : ∀ {x : Coord 3} {k : Fin 3}, x ∉ offInteger k → ∃ a : ℤ, x k = a := fun h => by
    simpa [offInteger] using h
  refine GaugeAnalysis.MarkedExamples.isMarking_of_jump _ ?_ ?_ <;> rintro m ⟨⟨⟨z, hz, rfl⟩, -⟩, -⟩ <;>
    obtain ⟨⟨z₀, hz₀⟩, z₁, hz₁⟩ := And.intro (hint hz.1) (hint hz.2)
  · refine Marking.isCodimTwoAt_chart (A := atlas) (i := z) ⟨self_mem_domain z, isFree_empty z⟩
      (a := 0) (b := 1) (by decide) ?_ (by simp)
    filter_upwards [(atlas.isOpen_domain z).mem_nhds (self_mem_domain z)] with y hy
    refine ⟨fun h => ?_, fun h => ⟨y, ⟨fun h0 => h0 z₀ (h.1.trans hz₀), fun h1 => h1 z₁
      (h.2.trans hz₁)⟩, rfl⟩⟩
    obtain ⟨⟨a, ha⟩, b, hb⟩ := (notMem_offInteger_of_proj_mem h).imp hint hint
    rw [ha, hb, hz₀, hz₁, eq_of_mem_ball hy hz₀ ha, eq_of_mem_ball hy hz₁ hb]
    exact ⟨rfl, rfl⟩
  refine ⟨z, z, self_mem_domain z, rfl, fun O hO hzO => ?_⟩
  obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1 hO z hzO
  obtain ⟨ε, hε, hεhalf, hεO⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ Metric.ball z ε ⊆ O :=
    ⟨min ε' (1 / 2), lt_min hε' (by norm_num), min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball'⟩
  have hhalf : Metric.ball z ε ⊆ Metric.ball z (1 / 2) := Metric.ball_subset_ball hεhalf
  have hd : 0 < ε / 3 := by linarith
  let P : ℝ → ℝ → Coord 3 := fun s t =>
    z + EuclideanSpace.single (0 : Fin 3) (s * (ε / 3)) +
      EuclideanSpace.single (1 : Fin 3) (t * (ε / 3))
  have P0 : ∀ s t, P s t 0 = z 0 + s * (ε / 3) := fun s t => by simp [P]
  have P1 : ∀ s t, P s t 1 = z 1 + t * (ε / 3) := fun s t => by simp [P]
  have Pball : ∀ s t, |s| ≤ 1 → |t| ≤ 1 → P s t ∈ Metric.ball z ε := fun s t hs ht => by
    rw [mem_ball_iff_norm, show P s t - z = EuclideanSpace.single (0 : Fin 3) (s * (ε / 3)) +
      EuclideanSpace.single (1 : Fin 3) (t * (ε / 3)) by simp [P]; abel]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    simp [abs_of_pos hε]
    nlinarith [abs_nonneg s, abs_nonneg t]
  have below : ∀ x ∈ Metric.ball z ε, x 0 < z 0 → x ∈ offInteger 0 := fun x hx h k hk => by
    obtain rfl := eq_of_mem_ball (hhalf hx) hz₀ hk
    exact h.ne (hk.trans hz₀.symm)
  have hB1 : ¬ (Metric.ball z (1 / 2) ∩ offInteger 0) ⊆ offInteger 1 := fun e =>
    e (show P (-1) 0 ∈ _ from ⟨hhalf (Pball _ _ (by simp) (by simp)),
      below _ (Pball _ _ (by simp) (by simp)) (by rw [P0]; linarith)⟩) z₁ (by rw [P1, hz₁]; ring)
  have hS1 : ¬ slitBall z ⊆ offInteger 1 := fun e =>
    e (show P 1 0 ∈ _ from ⟨hhalf (Pball _ _ (by simp) (by simp)),
      Or.inr (by rw [P0]; linarith)⟩) z₁ (by rw [P1, hz₁]; ring)
  have hS0 : ¬ slitBall z ⊆ offInteger 0 := fun e =>
    e (show P 0 1 ∈ _ from ⟨hhalf (Pball _ _ (by simp) (by simp)),
      Or.inl (by rw [P1]; linarith)⟩) z₀ (by rw [P0, hz₀]; ring)
  let upper : Set (Coord 3) := Metric.ball z ε ∩ {x | z 1 < x 1}
  let right : Set (Coord 3) := Metric.ball z ε ∩ {x | z 0 < x 0}
  let lower : Set (Coord 3) := Metric.ball z ε ∩ {x | x 1 < z 1}
  have lin : ∀ k : Fin 3, IsLinearMap ℝ fun x : Coord 3 => x k :=
    fun k => ⟨fun x y => by simp, fun r x => by simp⟩
  have hC : IsPreconnected (upper ∪ right ∪ lower) := by
    refine IsPreconnected.union (P 1 (-1)) (Or.inr ⟨Pball _ _ (by simp) (by simp), ?_⟩)
      ⟨Pball _ _ (by simp) (by simp), ?_⟩
      (IsPreconnected.union (P 1 1) ⟨Pball _ _ (by simp) (by simp), ?_⟩
        ⟨Pball _ _ (by simp) (by simp), ?_⟩ ?_ ?_) ?_
    · show z 0 < P 1 (-1) 0
      rw [P0]; linarith
    · show P 1 (-1) 1 < z 1
      rw [P1]; linarith
    · show z 1 < P 1 1 1
      rw [P1]; linarith
    · show z 0 < P 1 1 0
      rw [P0]; linarith
    · exact ((convex_ball z ε).inter (convex_halfSpace_gt (lin 1) _)).isPreconnected
    · exact ((convex_ball z ε).inter (convex_halfSpace_gt (lin 0) _)).isPreconnected
    · exact ((convex_ball z ε).inter (convex_halfSpace_lt (lin 1) _)).isPreconnected
  refine ⟨_, Or.inl (Or.inr ⟨z, rfl⟩), _, Or.inr ⟨z, hz, rfl⟩, rfl, rfl,
    Metric.ball z ε ∩ {x | x 0 < z 0}, upper ∪ right ∪ lower,
    ((convex_ball z ε).inter (convex_halfSpace_lt (lin 0) _)).isPreconnected, hC,
    fun x hx => ⟨hεO hx.1, hhalf hx.1, below x hx.1 hx.2⟩, ?_,
    P (-1) 1, ⟨⟨Pball _ _ (by simp) (by simp), ?_⟩,
      Or.inl (Or.inl ⟨Pball _ _ (by simp) (by simp), ?_⟩)⟩,
    P (-1) (-1), ⟨⟨Pball _ _ (by simp) (by simp), ?_⟩,
      Or.inr ⟨Pball _ _ (by simp) (by simp), ?_⟩⟩, ?_⟩
  · rintro x ((hx | hx) | hx)
    · exact ⟨hεO hx.1, hhalf hx.1, Or.inl hx.2.ne'⟩
    · exact ⟨hεO hx.1, hhalf hx.1, Or.inr hx.2⟩
    · exact ⟨hεO hx.1, hhalf hx.1, Or.inl hx.2.ne⟩
  · show P (-1) 1 0 < z 0
    rw [P0]; linarith
  · show z 1 < P (-1) 1 1
    rw [P1]; linarith
  · show P (-1) (-1) 0 < z 0
    rw [P0]; linarith
  · show P (-1) (-1) 1 < z 1
    rw [P1]; linarith
  have fl : ∀ x : ℝ, ∀ k : ℤ, x = k →
      ⌊x + 1 * (ε / 3)⌋ = k ∧ ⌊x + -1 * (ε / 3)⌋ = k - 1 := fun x k h =>
    ⟨Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩,
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have value : ∀ t : ℝ, circleLift.lift ((z : atlas.Index), Metric.ball z (1 / 2) ∩ offInteger 0)
      ((z : atlas.Index), slitBall z) (P (-1) t) (P (-1) t) =
        ((-1 : ℝ) ^ ⌊P (-1) t 1⌋) • (1 : ℍ[ℝ]) := fun t => by
    show circleFrame _ _ * (circleFrame _ _)⁻¹ = _
    rw [circleFrame, circleFrame, ratio_smul, mul_inv_cancel₀ (frameJI_ne_zero _)]
    congr 1
    have hfl : ⌊P (-1) t 0⌋ = z₀ - 1 := by rw [P0, (fl _ z₀ hz₀).2]
    simp only [pieceSign, if_neg hB1, if_pos (inter_subset_right :
      Metric.ball z (1 / 2) ∩ offInteger 0 ⊆ offInteger 0), if_neg hS1, if_neg hS0, cornerSign, hfl,
      hz₀, Int.floor_intCast]
    rw [← zpow_neg, ← zpow_add₀ hne]
    congr 1
    ring
  rw [value, value, P1, P1, (fl _ z₁ hz₁).1, (fl _ z₁ hz₁).2, zpow_sub_one₀ hne]
  intro e
  have h := congrArg (fun q : ℍ[ℝ] => q.re) e
  simp at h
  have h2 : (-1 : ℝ) ^ z₁ ≠ 0 := zpow_ne_zero _ hne
  exact h2 (by linarith)

/-- The flat connection of the twisted bundle, marked along the circle on the whole torus. -/
def circleConnection : MarkedConnection atlas univ dualCircle where
  bundle := bundle
  form := 0
  isConnection := isConnection_zero
  spin := circleLift
  isMarking := isMarking_circleLift

/-- It is critical and non-degenerate without perturbation. -/
theorem circleConnection_nondegenerate :
    circleConnection.form ∈
        criticalForms metric ([] : Perturbation atlas univ dualCircle) circleConnection.spin ∧
      IsNondegenerate metric ([] : Perturbation atlas univ dualCircle) circleConnection.spin
        circleConnection.form :=
  ⟨zero_mem_criticalSet _, isNondegenerate_zero _⟩

end GaugeAnalysis.TwistedTorus

end
