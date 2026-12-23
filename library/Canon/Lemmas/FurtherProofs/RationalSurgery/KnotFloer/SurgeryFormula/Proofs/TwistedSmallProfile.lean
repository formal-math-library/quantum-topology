/-
The height of the second curve of the twisted triangle over the band along the first one.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCrossings

/-!
# The strip between the two curves

In a window the two curves have a first corner just left of the height `1 / 2`, where the descent
has made its `m` turns but for the translation `c`.  From there to the height `-1 / 2` of the
neighbouring window, through the zone of the turns and the gap, the second curve is the first
translated by at most `-c`, downwards.  So over the band along the first curve it is there a
graph, negative before the corner, that tends to zero with `c` together with its slope outside
the descent.

## Main definitions

* `KnotFloer.SurgeryFormula.cornerHeight`: the height of the first corners.
* `KnotFloer.SurgeryFormula.turnLoop`, `twistLoop`: the slope functions of the two curves.
* `KnotFloer.SurgeryFormula.stripZone`: the angles from a corner to the next window.
* `KnotFloer.SurgeryFormula.stripHeight`: the graph.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.stripHeight_nonpos`: the sign and the corner.
* `KnotFloer.SurgeryFormula.exists_turnLoop_near`, `exists_deriv_turnLoop_near`: uniform bounds.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The height of the first corners. -/
def cornerHeight (m a : ℕ) (c : ℝ) : ℝ :=
  descentHeight m a (m * (2 * π) + c)

/-- The slope function of the first curve with the slots at `b`. -/
def turnLoop (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (n : ℤ) (ε b : ℝ) : ℝ → ℝ :=
  stackedLevel n a₀ δ₀ (angleStrands σ fun j θ => b + turnLevel q n ε j θ)

/-- The slope function of the second curve with the slots at `b`. -/
def twistLoop (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (n : ℤ) (m a : ℕ) (ε b : ℝ) : ℝ → ℝ :=
  stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε b))

/-- The angles from the height `-1 / 2` of the window `w - 1` to the height `θ` of the window
`w`. -/
def stripZone (a₀ δ₀ θ : ℝ) (w : ℤ) : Set ℝ :=
  Icc (a₀ + (w - 1) * (2 * π) + δ₀ / 2) (a₀ + w * (2 * π) - δ₀ * θ)

/-- The height over the first loop, in units of `ρ`, of the branch of the second one that is near
it in the zone `w`. -/
def stripHeight (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (n : ℤ) (m a : ℕ) (ε b c ρ : ℝ) (w : ℤ)
    (y : ℝ) : ℝ :=
  (twistLoop a₀ δ₀ σ q n m a ε (b + c) (q * y) + ((1 - w) * m : ℤ) * (2 * π) -
    turnLoop a₀ δ₀ σ q n ε b (q * y)) / ρ

/-- The angle along a strand is that of its level. -/
theorem angleStrands_eq_transitionAngle (σ : ℝ × ℝ → ℝ) (L : ℤ → ℝ → ℝ) (j : ℤ) (θ : ℝ) :
    angleStrands σ L j θ = transitionAngle σ (L j θ) θ :=
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- The angle of a level increases with the level. -/
theorem strictMono_transitionAngle (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) (θ : ℝ) :
    StrictMono fun s => transitionAngle σ s θ := fun s s' hs => by
  have h1 := strictMono_angle W hι (abs_clampedHeight_lt θ) hs
  obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
  simp only [transitionAngle, angleStrands] at h1 ⊢
  rcases hw0.eq_or_lt with e | e
  · rw [← e]
    linarith
  · nlinarith [mul_pos e (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 hs).le]

/-- **Close levels have close angles**, at all heights. -/
theorem exists_transitionAngle_near (W : IsTubeFrame T φT ι F a₀ δ₀ σ) {e : ℝ} (he : 0 < e) :
    ∃ c₁ > 0, ∀ d, |d| < c₁ → ∀ s θ,
      |transitionAngle σ (s + d) θ - transitionAngle σ s θ| < e := by
  have hc := W.contDiff_angle.continuous
  have hopen : ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((0 : ℝ), p),
      |σ (z.2.1 + z.1, z.2.2) - σ z.2| < e := fun p _ =>
    ((by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => |σ (z.2.1 + z.1, z.2.2) - σ z.2|)
      ).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using he))
  obtain ⟨g, hg, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun d (p : ℝ × ℝ) => |σ (p.1 + d, p.2) - σ p| < e) hopen)
  refine ⟨min g e, lt_min hg he, fun d hd s θ => ?_⟩
  obtain ⟨hdg, hde⟩ := lt_min_iff.1 hd
  set k := toIcoDiv Real.two_pi_pos 0 s
  set s₀ := toIcoMod Real.two_pi_pos 0 s
  have hs₀ := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  have hs : s = s₀ + k * (2 * π) := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  have h1 : |σ (s + d, clampedHeight θ) - σ (s, clampedHeight θ)| < e := by
    rw [hs, show s₀ + k * (2 * π) + d = s₀ + d + k * (2 * π) by ring, angle_add_int_mul W,
      angle_add_int_mul W, add_sub_add_right_eq_sub]
    exact hball (by rwa [Real.dist_eq, sub_zero]) (s₀, clampedHeight θ)
      ⟨⟨hs₀.1, by linarith [hs₀.2]⟩, abs_le.1 (abs_clampedHeight_lt θ).le⟩
  obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
  set w := heightCutoff (13 / 16) (7 / 8) θ
  set A := σ (s + d, clampedHeight θ) - σ (s, clampedHeight θ)
  have h2 : transitionAngle σ (s + d) θ - transitionAngle σ s θ = w * A + (1 - w) * d := by
    simp only [transitionAngle, angleStrands, A, w]
    ring
  rw [h2]
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨d1, d2⟩ := abs_lt.1 hde
  refine abs_lt.2 ⟨?_, ?_⟩ <;> nlinarith [mul_nonneg hw0 (sub_pos.2 a1).le,
    mul_nonneg hw0 (sub_pos.2 a2).le, mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 d1).le,
    mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 d2).le]

/-- Translated slots give a near slope function. -/
theorem exists_turnLoop_near (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (q : ℕ) (n : ℤ) (ε b : ℝ) {e : ℝ}
    (he : 0 < e) :
    ∃ c₁ > 0, ∀ d, |d| < c₁ → ∀ x,
      |turnLoop a₀ δ₀ σ q n ε (b + d) x - turnLoop a₀ δ₀ σ q n ε b x| < e := by
  obtain ⟨c₁, hc₁, h⟩ := exists_transitionAngle_near W he
  refine ⟨c₁, hc₁, fun d hd x => ?_⟩
  simp only [turnLoop, stackedLevel, angleStrands_eq_transitionAngle]
  rw [add_right_comm]
  exact h d hd _ _

/-- The derivative of the slope function of the first curve, window by window. -/
theorem deriv_turnLoop (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hq : 0 < q) (hn : IsCoprime (q : ℤ) n)
    (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hι : Injective ι) (b x : ℝ) :
    deriv (turnLoop a₀ δ₀ σ q n ε b) x =
      -(1 / δ₀) * deriv (fun θ => transitionAngle σ
          (b + turnLevel q n ε (n * windowIndex a₀ x) θ) θ)
        (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀) := by
  have hA := (isBandStrands_turnLevel (n := n) hq hn hε hεq b).isAngleStrands W hι
  set A := angleStrands σ fun j θ => b + turnLevel q n ε j θ
  set i := windowIndex a₀ x
  have hI := windowIndex_eq_iff.1 (rfl : windowIndex a₀ x = i)
  rcases hI.1.eq_or_lt with e | e
  · -- at an end the function is constant
    have hgap : ∀ᶠ z in 𝓝 x, z - a₀ - ((i - 1 : ℤ) : ℝ) * (2 * π) ∈
        Ioo (δ₀ * (7 / 8)) (2 * π - δ₀ * (7 / 8)) :=
      (by fun_prop : Continuous fun z : ℝ => z - a₀ - ((i - 1 : ℤ) : ℝ) * (2 * π)
        ).continuousAt.preimage_mem_nhds (Ioo_mem_nhds
          (by push_cast; nlinarith [W.le_one, W.pos, Real.pi_gt_three])
          (by push_cast; nlinarith [W.le_one, W.pos, Real.pi_gt_three]))
    have hev : turnLoop a₀ δ₀ σ q n ε b =ᶠ[𝓝 x] fun _ => A (n * (i - 1)) (-1) := by
      filter_upwards [hgap] with z hz
      exact hA.stackedLevel_gap W.pos hz
    have hflat : (fun θ => A (n * i) θ) =ᶠ[𝓝 (-(x - a₀ - i * (2 * π)) / δ₀)]
        fun _ => A (n * i - n) (-1) := by
      filter_upwards [Ioi_mem_nhds (show (7 / 8 : ℝ) < -(x - a₀ - i * (2 * π)) / δ₀ by
        rw [← e, neg_neg, lt_div_iff₀ W.pos]
        nlinarith [W.le_one, Real.pi_gt_three])] with z hz
      exact hA.right _ _ (le_of_lt hz)
    rw [hev.deriv_eq, deriv_const]
    rw [show (fun θ => transitionAngle σ (b + turnLevel q n ε (n * i) θ) θ) =
      fun θ => A (n * i) θ from rfl, hflat.deriv_eq, deriv_const, mul_zero]
  · have hev : turnLoop a₀ δ₀ σ q n ε b =ᶠ[𝓝 x]
        fun z => A (n * i) (-(z - a₀ - i * (2 * π)) / δ₀) := by
      filter_upwards [((continuous_id.sub continuous_const).sub continuous_const).continuousAt
        (Ioo_mem_nhds e hI.2)] with z hz
      conv_lhs => rw [show z = a₀ + i * (2 * π) + (z - a₀ - i * (2 * π)) by ring]
      exact IsAngleStrands.stackedLevel_eq (Ioo_subset_Ico_self hz)
    have hd : HasDerivAt (fun z : ℝ => -(z - a₀ - i * (2 * π)) / δ₀) (-(1 / δ₀)) x :=
      ((((hasDerivAt_id x).sub_const _).sub_const _).neg.div_const δ₀).congr_deriv (by ring)
    have hc : ContDiff ℝ ∞ fun θ => A (n * i) θ := hA.contDiff _
    have hcomp : HasDerivAt (fun z : ℝ => A (n * i) (-(z - a₀ - i * (2 * π)) / δ₀)) _ x :=
      ((hc.differentiable (by simp) _).hasDerivAt).comp x hd
    rw [hev.deriv_eq, hcomp.deriv]
    exact mul_comm _ _

/-- The angle along a strand of the first curve depends smoothly on the height and the slots. -/
theorem contDiff_transitionAngle_turnLevel (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (q : ℕ) (n : ℤ)
    (ε : ℝ) (j : ℤ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => transitionAngle σ (p.1 + turnLevel q n ε j p.2) p.2 := by
  simp only [transitionAngle, angleStrands, clampedHeight]
  exact (((contDiff_heightCutoff _ _).comp contDiff_snd).mul (W.contDiff_angle.comp
    ((contDiff_fst.add (contDiff_turnLevel.comp contDiff_snd)).prodMk
      (contDiff_snd.mul ((contDiff_heightCutoff _ _).comp contDiff_snd))))).add
    ((contDiff_const.sub ((contDiff_heightCutoff _ _).comp contDiff_snd)).mul
      (contDiff_fst.add (contDiff_turnLevel.comp contDiff_snd)))

/-- **Translated slots give a near slope.** -/
theorem exists_deriv_turnLoop_near (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hq : 0 < q)
    (hn : IsCoprime (q : ℤ) n) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hι : Injective ι) (b : ℝ)
    {e : ℝ} (he : 0 < e) :
    ∃ c₁ > 0, ∀ d, |d| < c₁ → ∀ x,
      |deriv (turnLoop a₀ δ₀ σ q n ε (b + d)) x - deriv (turnLoop a₀ δ₀ σ q n ε b) x| < e := by
  set H : ℤ → ℝ × ℝ → ℝ := fun j p => transitionAngle σ (p.1 + turnLevel q n ε j p.2) p.2
  set D : ℤ → ℝ × ℝ → ℝ := fun j p => fderiv ℝ (H j) p (0, 1)
  have hH : ∀ j, ContDiff ℝ ∞ (H j) := contDiff_transitionAngle_turnLevel W q n ε
  have hD : ∀ j, Continuous (D j) := fun j =>
    ((hH j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv : ∀ j b θ, deriv (fun θ => H j (b, θ)) θ = D j (b, θ) := fun j b θ => by
    refine HasDerivAt.deriv ?_
    exact ((hH j).differentiable (by simp) (b, θ)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ b).prodMk (hasDerivAt_id θ))
  have hout : ∀ j b θ, 7 / 8 < |θ| → D j (b, θ) = 0 := fun j b θ hθ => by
    rw [← hderiv]
    have hA := (isBandStrands_turnLevel (n := n) hq hn hε hεq b).isAngleStrands W hι
    rcases lt_abs.1 hθ with h | h
    · have : (fun θ => H j (b, θ)) =ᶠ[𝓝 θ] fun _ =>
          angleStrands σ (fun j θ => b + turnLevel q n ε j θ) (j - n) (-1) := by
        filter_upwards [Ioi_mem_nhds h] with z hz
        exact hA.right j z (le_of_lt hz)
      rw [this.deriv_eq, deriv_const]
    · have : (fun θ => H j (b, θ)) =ᶠ[𝓝 θ] fun _ =>
          angleStrands σ (fun j θ => b + turnLevel q n ε j θ) j (-1) := by
        filter_upwards [Iio_mem_nhds (show θ < -(7 / 8) by linarith)] with z hz
        exact hA.left j z (le_of_lt hz)
      rw [this.deriv_eq, deriv_const]
  have he' : 0 < e * δ₀ := mul_pos he W.pos
  have hopen : ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((0 : ℝ), θ),
      ∀ j ∈ Ico (0 : ℤ) q, |D j (b + z.1, z.2) - D j (b, z.2)| < e * δ₀ := fun θ _ =>
    (finite_Ico (0 : ℤ) q).eventually_all.2 fun j _ =>
      ((by have := hD j; fun_prop : Continuous fun z : ℝ × ℝ => |D j (b + z.1, z.2) - D j (b, z.2)|)
        ).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using he'))
  obtain ⟨g, hg, hball⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun d θ => ∀ j ∈ Ico (0 : ℤ) q, |D j (b + d, θ) - D j (b, θ)| < e * δ₀) hopen)
  refine ⟨g, hg, fun d hd x => ?_⟩
  set j := n * windowIndex a₀ x
  set θ := -(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hper : ∀ b, D j (b, θ) = D (j % q) (b, θ) := fun b => by
    rw [← hderiv, ← hderiv]
    have : (fun θ => H j (b, θ)) = fun θ => H (j % q) (b, θ) + (j / q : ℤ) * (2 * π) := by
      funext θ
      simp only [H]
      conv_lhs => rw [← Int.emod_add_mul_ediv j q, mul_comm (q : ℤ), turnLevel_add_mul hq]
      simp only [transitionAngle, angleStrands]
      rw [← add_assoc, angle_add_int_mul W]
      ring
    rw [this, deriv_add_const]
  rw [deriv_turnLoop W hq hn hε hεq hι, deriv_turnLoop W hq hn hε hεq hι, ← mul_sub, abs_mul,
    abs_neg, abs_of_pos (div_pos one_pos W.pos), div_mul_eq_mul_div, one_mul,
    div_lt_iff₀ W.pos]
  show |deriv (fun θ => H j (b + d, θ)) θ - deriv (fun θ => H j (b, θ)) θ| < e * δ₀
  rw [hderiv, hderiv]
  rcases le_or_gt |θ| 1 with h1 | h1
  · rw [hper, hper]
    exact hball (by rwa [Real.dist_eq, sub_zero]) θ (abs_le.1 h1) _
      ⟨Int.emod_nonneg _ hqz.ne', Int.emod_lt_of_pos _ hqz⟩
  · rw [hout _ _ _ (by linarith), hout _ _ _ (by linarith), sub_zero, abs_zero]
    exact he'

namespace IsTwistedSystem

variable [RiemannSurface S] (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The corners are just left of the height `1 / 2`. -/
theorem cornerHeight_spec :
    cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      twistDescent m a (cornerHeight m a c) = m * (2 * π) + c := by
  have hc := D.neg
  have hsp := D.spread
  have hεq : 0 ≤ ε * q := mul_nonneg D.width_pos.le (Nat.cast_nonneg q)
  have ha : (a : ℝ) + 1 ≤ m := by exact_mod_cast D.turns_lt
  have hv : m * (2 * π) + c ∈ Ioo 0 ((m : ℝ) * (2 * π)) :=
    ⟨by nlinarith [Real.pi_pos], by linarith⟩
  have hmid : π * (2 * a + 1) < m * (2 * π) + c := by nlinarith [Real.pi_pos]
  have he := (existsUnique_twistDescent D.turns_lt hv hmid.ne').exists
  rw [cornerHeight, descentHeight, dif_pos he]
  obtain ⟨-, h2⟩ := he.choose_spec
  exact ⟨(twistDescent_side D.turns_lt hv h2).2 hmid, h2⟩

omit [RiemannSurface S] in
/-- Right of the corner the descent lacks less than `-c` of its turns, at it exactly so much. -/
theorem descent_mem_Icc {θ : ℝ} (hθ : cornerHeight m a c ≤ θ) :
    c + m * (2 * π) - twistDescent m a θ ∈ Icc c 0 ∧
      (c + m * (2 * π) - twistDescent m a θ = 0 ↔ θ = cornerHeight m a c) := by
  obtain ⟨hθ₀, hW⟩ := D.cornerHeight_spec
  have hmono := monotone_twistDescent D.turns_lt
  have h1 : m * (2 * π) + c ≤ twistDescent m a θ := hW.symm.le.trans (hmono hθ)
  have h2 : twistDescent m a θ ≤ m * (2 * π) := by
    rcases le_total θ (1 / 2) with h | h
    · exact (hmono h).trans_eq (twistDescent_of_ge le_rfl)
    · rw [twistDescent_of_ge h]
  refine ⟨⟨by linarith, by linarith⟩, fun e => ?_, fun e => by rw [e, hW]; ring⟩
  rcases hθ.eq_or_lt with he | he
  · exact he.symm
  · exfalso
    rcases le_or_gt (1 / 2) θ with h | h
    · rw [twistDescent_of_ge h] at e
      linarith [D.neg]
    · have hs : StrictMonoOn (twistDescent m a) (Icc (1 / 4) (1 / 2)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_twistDescent.continuous.continuousOn
          fun w hw => by
            rw [interior_Icc] at hw
            exact deriv_twistDescent_pos D.turns_lt (Or.inr hw)
      have := hs (Ioo_subset_Icc_self hθ₀) ⟨by linarith [hθ₀.1], h.le⟩ he
      linarith

omit [RiemannSurface S] in
/-- In its zone the height is that of a translate of a strand of the first curve by a number in
`[c, 0]`, which is `c` off the descent and zero only at the corner. -/
theorem twistLoop_stripZone {w : ℤ} {x : ℝ}
    (hx : x ∈ stripZone a₀ δ₀ (cornerHeight m a c) w) :
    ∃ d ∈ Icc c 0, (x ≤ a₀ + w * (2 * π) - δ₀ / 2 → d = c) ∧
      (d = 0 ↔ x = a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) ∧
      twistLoop a₀ δ₀ σ q n m a ε (b + c) x + ((1 - w) * m : ℤ) * (2 * π) =
        turnLoop a₀ δ₀ σ q n ε (b + d) x := by
  have hq := D.first.strands.pos
  have hδ := D.first.frame.pos
  have hδ1 := D.first.frame.le_one
  have hπ := Real.pi_gt_three
  obtain ⟨hθ₀, -⟩ := D.cornerHeight_spec
  set θ₀ := cornerHeight m a c
  obtain ⟨hx1, hx2⟩ := hx
  have hθ₀' : δ₀ * θ₀ < δ₀ * (1 / 2) := mul_lt_mul_of_pos_left hθ₀.2 hδ
  have hθ₀0 : 0 < δ₀ * θ₀ := mul_pos hδ (by linarith [hθ₀.1])
  have hmove : ∀ (w : ℤ) (d θ : ℝ), d = c + m * (2 * π) - twistDescent m a θ →
      angleStrands σ (twistLevel q n m a ε (b + c)) ((n + q * m) * w) θ +
          ((1 - w) * m : ℤ) * (2 * π) =
        angleStrands σ (fun j θ => b + d + turnLevel q n ε j θ) (n * w) θ := fun w d θ hd => by
    have hA := D.second.strands.isAngleStrands D.second.frame D.second.injective
    rw [← hA.add_mul, angleStrands_eq_transitionAngle, angleStrands_eq_transitionAngle, twistLevel,
      show (n + q * m) * w + (1 - w) * m * q = n * w + (m : ℤ) * q by ring, turnLevel_add_mul hq]
    congr 1
    rw [hd]
    push_cast
    ring
  rcases lt_or_ge (x - a₀ - (w - 1) * (2 * π)) π with h | h
  · have hi : windowIndex a₀ x = w - 1 := windowIndex_eq_iff.2
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    set θ := -(x - a₀ - ((w - 1 : ℤ) : ℝ) * (2 * π)) / δ₀ with hθ
    have hθ' : θ ≤ -(1 / 2) := by
      rw [hθ, div_le_iff₀ hδ]
      push_cast
      linarith
    refine ⟨c, ⟨le_rfl, D.neg.le⟩, fun _ => rfl,
      iff_of_false D.neg.ne fun e => ?_, ?_⟩
    · nlinarith
    · simp only [twistLoop, turnLoop, stackedLevel, hi, ← hθ]
      have := hmove (w - 1) (c + m * (2 * π) - twistDescent m a θ) θ rfl
      rw [twistDescent_of_le hθ', sub_zero] at this
      have hA := (isBandStrands_turnLevel (n := n) hq D.first.strands.coprime D.width_pos
        D.width_le (b + c)).isAngleStrands D.first.frame D.first.injective
      have e : angleStrands σ (fun j θ => b + (c + m * (2 * π)) + turnLevel q n ε j θ)
          (n * (w - 1)) θ =
          angleStrands σ (fun j θ => b + c + turnLevel q n ε j θ) (n * (w - 1)) θ +
            (m : ℤ) * (2 * π) := by
        rw [← hA.add_mul, angleStrands_eq_transitionAngle, angleStrands_eq_transitionAngle,
          turnLevel_add_mul hq]
        congr 1
        push_cast
        ring
      rw [e] at this
      push_cast at this ⊢
      linarith
  · have hi : windowIndex a₀ x = w := windowIndex_eq_iff.2 ⟨by linarith, by linarith⟩
    set θ := -(x - a₀ - (w : ℝ) * (2 * π)) / δ₀ with hθ
    have hxθ : x = a₀ + w * (2 * π) - δ₀ * θ := by
      rw [hθ, mul_div_cancel₀ _ hδ.ne']
      ring
    have hθ₁ : θ₀ ≤ θ := le_of_mul_le_mul_left (by linarith) hδ
    obtain ⟨hd, hd0⟩ := D.descent_mem_Icc hθ₁
    refine ⟨_, hd, fun hle => ?_, hd0.trans ⟨fun e => by rw [hxθ, e], fun e => ?_⟩, ?_⟩
    · rw [twistDescent_of_ge (le_of_mul_le_mul_left (by linarith) hδ)]
      ring
    · exact mul_left_cancel₀ hδ.ne' (by linarith)
    · simp only [twistLoop, turnLoop, stackedLevel, hi, ← hθ]
      exact hmove w _ θ rfl

variable {ρ : ℝ}

omit [RiemannSurface S] in
/-- **The strip**: in its zone the height is at most zero, and zero only at the corner. -/
theorem stripHeight_nonpos (hρ : 0 < ρ) {w : ℤ} {y : ℝ}
    (hy : (q : ℝ) * y ∈ stripZone a₀ δ₀ (cornerHeight m a c) w) :
    stripHeight a₀ δ₀ σ q n m a ε b c ρ w y ≤ 0 ∧
      (stripHeight a₀ δ₀ σ q n m a ε b c ρ w y = 0 ↔
        (q : ℝ) * y = a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) := by
  obtain ⟨d, hd, -, hd0, he⟩ := D.twistLoop_stripZone hy
  simp only [stripHeight]
  rw [he, ← hd0]
  have hm := strictMono_transitionAngle D.first.frame D.first.injective
    (-((q : ℝ) * y - a₀ - windowIndex a₀ ((q : ℝ) * y) * (2 * π)) / δ₀)
  set j := n * windowIndex a₀ ((q : ℝ) * y)
  set θ := -((q : ℝ) * y - a₀ - windowIndex a₀ ((q : ℝ) * y) * (2 * π)) / δ₀
  have hle : ∀ b' : ℝ, turnLoop a₀ δ₀ σ q n ε b' ((q : ℝ) * y) =
      transitionAngle σ (b' + turnLevel q n ε j θ) θ := fun _ => rfl
  rw [hle, hle]
  refine ⟨div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hm.monotone (by linarith [hd.2]))) hρ.le, ?_⟩
  rw [div_eq_zero_iff, sub_eq_zero, or_iff_left hρ.ne', hm.injective.eq_iff]
  constructor <;> intro h <;> linarith

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
