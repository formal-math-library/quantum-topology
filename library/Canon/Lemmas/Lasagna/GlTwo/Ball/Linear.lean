/-
The product for a ball beyond a plane is that of separated links.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Move

/-!
# A plane between a link and a ball

When a plane `x₀ = c` has the link on its negative side and the ball on the other, the product for
the ball is that of separated links: for `c = 0` this is known, and sliding the link and the ball
apart keeps both products.

## Main results

* `SphereTheory.ballProd_eq_mul_plane`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

theorem coord_mem_of_mem_closedBall {o x : R3} {ρ : ℝ} (h : x ∈ closedBall o ρ) :
    x 0 ∈ Icc (o 0 - ρ) (o 0 + ρ) := by
  rw [mem_closedBall, dist_eq_norm] at h
  have h' := (PiLp.norm_apply_le (x - o) 0).trans h
  rw [Real.norm_eq_abs, PiLp.sub_apply] at h'
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  constructor <;> linarith

/-- A link before a plane and one in a ball beyond it are separated. -/
theorem IsBallSplit.isSeparated_of_plane {L K : SpaceLink} {o : R3} {ρ : ℝ}
    (hs : IsBallSplit L K o ρ) {c : ℝ} (hneg : ∀ y ∈ L.2.carrier, y 0 < c) (hc : c + ρ ≤ o 0) :
    IsSeparated L K := by
  refine ⟨c, hneg, fun y hy => ?_⟩
  have h := mem_ball.1 (hs.1 hy)
  rw [dist_eq_norm] at h
  have h' := (PiLp.norm_apply_le (y - o) 0).trans_lt h
  rw [Real.norm_eq_abs, PiLp.sub_apply] at h'
  linarith [(abs_lt.1 h').1]

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

/-- **With a plane between the link and the ball the product is that of separated links.** -/
theorem SphereTheory.ballProd_eq_mul_plane {L K : SpaceLink} {o : R3} {ρ : ℝ}
    (hs : IsBallSplit L K o ρ) {c : ℝ} (hneg : ∀ y ∈ L.2.carrier, y 0 < c) (hc : c + ρ ≤ o 0)
    (h : IsSeparated L K) {a b d : ℤ} (e : a + b = d) (x : A.space L a) (y : A.space K b) :
    B.ballProd P hs e x y = P.mul h e x y := by
  set v : R3 := EuclideanSpace.single 0 |c|
  have hv : v 0 = |c| := by simp [v]
  -- the link comes from the left, the ball from the right
  set oL : ℝ → R3 := fun u => (u - 1) • v
  set oK : ℝ → R3 := fun u => o + (1 - u) • v
  have hoL : ContDiff ℝ ∞ oL := (contDiff_id.sub contDiff_const).smul contDiff_const
  have hoK : ContDiff ℝ ∞ oK :=
    contDiff_const.add ((contDiff_const.sub contDiff_id).smul contDiff_const)
  obtain ⟨L₀, RL, mL, cL, bL⟩ := B.exists_carry_track (o := oL) (ρ := fun _ => 1) hoL
    contDiff_const (fun _ => one_pos) L
  obtain ⟨K₀, RK, mK, cK, bK⟩ := B.exists_carry_track (o := oK) (ρ := fun _ => ρ) hoK
    contDiff_const (fun _ => hs.pos) K
  have eL : ∀ u y, carryBall oL (fun _ => (1 : ℝ)) u y = y + u • v := fun u y => by
    simp [carryBall, oL]
    module
  have eK : ∀ u y, carryBall oK (fun _ => ρ) u y = y + (-u) • v := fun u y => by
    simp [carryBall, oK, div_self hs.pos.ne']
    module
  have hr : ∀ t, ramp t ∈ Icc (0 : ℝ) 1 := ramp_mem
  -- the levels stay on their sides
  have hL : ∀ p ∈ RL.carrier, p.1 0 < c := fun p hp => by
    obtain ⟨y, hy, e⟩ := (cL p.1 p.2).1 hp
    have h1 := hneg _ ((mL y).1 hy)
    simp only [eL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, one_mul] at h1
    rw [e, eL]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv]
    nlinarith [mul_nonneg (sub_nonneg.2 (hr p.2).2) (abs_nonneg c)]
  have hKball : ∀ p ∈ RK.carrier, p.1 ∈ ball (oK (ramp p.2)) ρ := fun p hp => by
    obtain ⟨y, hy, e⟩ := (cK p.1 p.2).1 hp
    rw [e, carryBall_mem_ball (fun _ => hs.pos)]
    have h1 := hs.1 ((mK y).1 hy)
    rw [show o = oK 1 by simp [oK]] at h1
    exact (carryBall_mem_ball (fun _ => hs.pos) 1 y).1 h1
  have hcK : ∀ u ∈ Icc (0 : ℝ) 1, c ≤ oK u 0 - ρ := fun u hu => by
    simp only [oK, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv]
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (abs_nonneg c)]
  have hout : ∀ x u, u ∈ Icc (0 : ℝ) 1 → x 0 < c → x ∉ closedBall (oK u) ρ := fun x u hu hx hx' => by
    linarith [(coord_mem_of_mem_closedBall hx').1, hcK u hu]
  have hK : ∀ p ∈ RK.carrier, c < p.1 0 := fun p hp => by
    have h1 := hKball p hp
    rw [mem_ball, dist_eq_norm] at h1
    have h' := (PiLp.norm_apply_le (p.1 - oK (ramp p.2)) 0).trans_lt h1
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h'
    linarith [(abs_lt.1 h').1, hcK _ (hr p.2)]
  have h₀ : IsSeparated L₀ K₀ := (isSeparated_ends hL hK).1
  obtain ⟨T, hT⟩ := exists_isUnionOf RL RK hL hK h₀ h
  have hball₀ : K₀.2.carrier ⊆ ball (oK 0) ρ := fun y hy => by
    have h1 := hKball (y, 0) ((cK y 0).2 ⟨y, hy, by rw [ramp_zero, carryBall_zero fun _ => hs.pos]⟩)
    simpa using h1
  have hneg₀ : ∀ y ∈ L₀.2.carrier, y 0 < min c 0 := fun y hy => by
    have h1 := hneg _ ((mL y).1 hy)
    simp only [eL, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, one_mul] at h1
    exact lt_min (by linarith [abs_nonneg c]) (by linarith [le_abs_self c])
  have hs₀ : IsBallSplit L₀ K₀ (oK 0) ρ := ⟨hball₀, disjoint_left.2 fun y hy =>
    hout y 0 ⟨le_rfl, zero_le_one⟩ ((hneg₀ y hy).trans_le (min_le_left _ _)), hs.pos⟩
  have hρ0 : ρ ≤ oK 0 0 := by
    simp only [oK, sub_zero, one_smul, PiLp.add_apply, hv]
    linarith [neg_abs_le c]
  have hzero : ∀ x y, B.ballProd P hs₀ e x y = P.mul h₀ e x y := fun x y =>
    B.ballProd_eq_mul P hs₀ h₀ (fun z hz => (hneg₀ z hz).trans_le (min_le_right _ _)) hρ0 e x y
  obtain ⟨x₀, rfl⟩ := (bL a).2 x
  obtain ⟨y₀, rfl⟩ := (bK b).2 y
  have n₁ := B.map_ballProd P (o := fun t => oK (ramp t)) (ρ := fun _ => ρ)
    (hoK.comp contDiff_ramp) contDiff_const hs₀ hs RL RK T
    ⟨1 / 3, by norm_num, fun t ht => ⟨by rw [ramp_of_le ht.le], rfl⟩,
      fun t ht => ⟨by rw [ramp_of_ge (by linarith)]; simp [oK], rfl⟩⟩
    (fun _ => hs.pos) (fun p hp => hout _ _ (hr p.2) (hL p hp)) hKball hT e x₀ y₀
  rw [← n₁, hzero]
  exact P.mul_natural' h₀ h c RL RK T hL hK hT e x₀ y₀

end Lasagna.GlTwo

end
