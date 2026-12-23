/-
Horofunctions and asymptotic rays in complete spaces of curvature at most `-1`.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Horofunctions

In a complete space all of whose balls are hyperbolically convex a ray has a Busemann function.
From every point starts exactly one ray along which it falls at unit speed, and along that ray
the hyperbolic cosine of the distance to any point is bounded by the two exponentials of the
hyperbolic plane.  So two such rays approach each other exponentially, and an isometry that
moves the points of the ray a bounded distance shifts the function by a constant.

## Main definitions

* `HypConvex.IsRay`, `HypConvex.busemann`, `HypConvex.IsDescRay`, `HypConvex.IsHoro`.

## Main results

* `HypConvex.isHoro_busemann`: Busemann functions are horofunctions.
* `HypConvex.IsHoro.cosh_dist_sub_one_le`: exponential approach of descending rays.
* `HypConvex.busemann_apply_isometry`: isometries fixing the end shift the function.
-/

open Real Set Metric Filter
open scoped Topology

namespace HypConvex

variable {X : Type*} [MetricSpace X]

/-- A unit-speed geodesic ray. -/
def IsRay (γ : ℝ → X) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|

/-- A ray along which `b` falls at unit speed. -/
def IsDescRay (b : X → ℝ) (γ : ℝ → X) : Prop :=
  IsRay γ ∧ ∀ t : ℝ, 0 ≤ t → b (γ t) = b (γ 0) - t

/-- A horofunction: a `1`-Lipschitz function with a descending ray from every point, below which
the distances from any point lie as in the hyperbolic plane. -/
structure IsHoro (b : X → ℝ) : Prop where
  lipschitz : ∀ x y, b x ≤ b y + dist x y
  descend : ∀ x, ∃ γ, γ 0 = x ∧ IsDescRay b γ
  below : ∀ {γ : ℝ → X}, IsDescRay b γ → ∀ z, ∀ t : ℝ, 0 ≤ t →
    cosh (dist z (γ t)) ≤ exp (-t) * cosh (dist z (γ 0)) + sinh t * exp (b z - b (γ 0))

/-- The Busemann function of a ray. -/
noncomputable def busemann (c : ℝ → X) (z : X) : ℝ :=
  ⨅ t : ℝ, (dist z (c (max t 0)) - max t 0)

/-- The square of a number is bounded by the excess of its hyperbolic cosine over `1`. -/
theorem sq_le_two_mul_cosh_sub_one (x : ℝ) : x ^ 2 ≤ 2 * (cosh x - 1) := by
  have h : |x| / 2 ≤ sinh (|x| / 2) := self_le_sinh_iff.2 (by positivity)
  have e : cosh x = 1 + 2 * sinh (|x| / 2) ^ 2 := by
    rw [← cosh_abs, show |x| = 2 * (|x| / 2) by ring, cosh_two_mul, cosh_sq']
    ring_nf
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ |x| / 2) h 2, sq_abs x]

/-- `exp x ≤ 2 * cosh x`. -/
theorem exp_le_two_mul_cosh (x : ℝ) : exp x ≤ 2 * cosh x := by
  rw [cosh_eq]; linarith [exp_pos (-x)]

/-- `cosh t * exp (-t) + sinh t * exp (-t) = 1`. -/
theorem exp_neg_mul_cosh_add_sinh (t : ℝ) : exp (-t) * cosh t + sinh t * exp (-t) = 1 := by
  rw [← cosh_sub_sinh]; nlinarith [cosh_sq t]

variable (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hX

/-- The comparison along any segment. -/
theorem below_of_forall_isHypBall {c : ℝ → X} {p q : X} (hc : IsSegment c p q) (z : X) :
    Below z c (dist p q) := by
  have hpos : 0 < dist z p + dist p q + 1 := by positivity
  refine (hX z _ hpos).below hc (fun t ht => ?_) (mem_ball_self hpos)
  rw [mem_ball, dist_comm]
  have h := dist_triangle z p (c t)
  rw [hc.dist_left ht] at h
  nlinarith [mul_le_mul_of_nonneg_right ht.2 (dist_nonneg (x := p) (y := q))]

/-- A segment parametrised by arc length, with the comparison at each of its points. -/
theorem exists_unitSegment (p q : X) :
    ∃ σ : ℝ → X, σ 0 = p ∧ ∀ t ∈ Icc 0 (dist p q), dist p (σ t) = t ∧
      dist (σ t) q = dist p q - t ∧ ∀ z, cosh (dist z (σ t)) * sinh (dist p q) ≤
        sinh (dist p q - t) * cosh (dist z p) + sinh t * cosh (dist z q) := by
  have hpos : 0 < dist p q + 1 := by positivity
  obtain ⟨c, hc, -⟩ := (hX p _ hpos).segment p (mem_ball_self hpos) q
    (mem_ball.2 (by rw [dist_comm]; linarith))
  refine ⟨fun t => c (t / dist p q), by simp [hc.zero], fun t ht => ?_⟩
  rcases eq_or_ne (dist p q) 0 with h0 | h0
  · have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
    subst ht0
    simp [hc.zero, h0]
  have hL : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  have hu : t / dist p q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩
  have e : t / dist p q * dist p q = t := div_mul_cancel₀ t h0
  refine ⟨by rw [hc.dist_left hu, e], by rw [hc.dist_right hu, sub_mul, one_mul, e], fun z => ?_⟩
  have h := below_of_forall_isHypBall hX hc z _ hu
  rwa [hc.zero, hc.one, sub_mul, one_mul, e] at h

omit hX

variable {c : ℝ → X}

/-- The defining sequence of the Busemann function decreases and is bounded below. -/
theorem busemann_antitone (hc : IsRay c) (z : X) :
    Antitone (fun t : ℝ => dist z (c (max t 0)) - max t 0) ∧
      BddBelow (range fun t : ℝ => dist z (c (max t 0)) - max t 0) := by
  refine ⟨fun s t hst => ?_, ⟨-dist z (c 0), ?_⟩⟩
  · have hm : max s 0 ≤ max t 0 := max_le_max hst le_rfl
    have h := dist_triangle z (c (max s 0)) (c (max t 0))
    rw [hc _ _ (le_max_right _ _) (le_max_right _ _), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hm)] at h
    show dist z (c (max t 0)) - max t 0 ≤ _
    linarith
  · rintro _ ⟨t, rfl⟩
    have h := dist_triangle (c 0) z (c (max t 0))
    rw [hc 0 _ le_rfl (le_max_right _ _), zero_sub, abs_neg, abs_of_nonneg (le_max_right t 0),
      dist_comm (c 0) z] at h
    show -dist z (c 0) ≤ dist z (c (max t 0)) - max t 0
    linarith

/-- The Busemann function is a limit. -/
theorem tendsto_busemann (hc : IsRay c) (z : X) :
    Tendsto (fun n : ℕ => dist z (c n) - n) atTop (𝓝 (busemann c z)) := by
  have h := tendsto_atTop_ciInf (busemann_antitone hc z).1 (busemann_antitone hc z).2
  refine ((h.comp tendsto_natCast_atTop_atTop).congr fun n => ?_)
  simp [Function.comp]

/-- The Busemann function is below each of the terms of its limit. -/
theorem busemann_le (hc : IsRay c) (z : X) {t : ℝ} (ht : 0 ≤ t) :
    busemann c z ≤ dist z (c t) - t := by
  have h := ciInf_le (busemann_antitone hc z).2 t
  rwa [max_eq_left ht] at h

/-- The Busemann function vanishes at the start of the ray. -/
theorem busemann_zero (hc : IsRay c) : busemann c (c 0) = 0 := by
  refine tendsto_nhds_unique (tendsto_busemann hc (c 0)) (tendsto_const_nhds.congr fun n => ?_)
  rw [hc 0 n le_rfl (Nat.cast_nonneg n)]
  simp

/-- The Busemann function is `1`-Lipschitz. -/
theorem busemann_lipschitz (hc : IsRay c) (x y : X) :
    busemann c x ≤ busemann c y + dist x y :=
  le_of_tendsto_of_tendsto' (tendsto_busemann hc x) ((tendsto_busemann hc y).add_const _)
    fun n => by linarith [dist_triangle x y (c n)]

variable [CompleteSpace X]

include hX in
/-- From every point starts a descending ray, the limit of the segments to the points of `c`. -/
theorem exists_descRay (hc : IsRay c) (x : X) :
    ∃ γ, γ 0 = x ∧ IsDescRay (busemann c) γ ∧ ∀ z, ∀ t : ℝ, 0 ≤ t →
      cosh (dist z (γ t)) ≤ exp (-t) * cosh (dist z (γ 0)) +
        sinh t * exp (busemann c z - busemann c (γ 0)) := by
  choose σ hσ0 hσ using fun n : ℕ => exists_unitSegment hX x (c n)
  set L : ℕ → ℝ := fun n => dist x (c n)
  set D := dist x (c 0)
  have hLn : ∀ n : ℕ, (n : ℝ) - D ≤ L n := fun n => by
    have h := dist_triangle (c 0) x (c n)
    rw [hc 0 n le_rfl (Nat.cast_nonneg n), zero_sub, abs_neg, Nat.abs_cast, dist_comm (c 0)] at h
    show (n : ℝ) - D ≤ dist x (c n)
    linarith
  have hLto : Tendsto L atTop atTop :=
    tendsto_atTop_mono hLn (tendsto_atTop_add_const_right _ (-D) tendsto_natCast_atTop_atTop)
  have hratio : ∀ {L' : ℝ}, 0 < L' → ∀ {t : ℝ}, 0 ≤ t → sinh (L' - t) / sinh L' ≤ exp (-t) := by
    intro L' hL' t ht
    rw [div_le_iff₀ (sinh_pos_iff.2 hL'), sinh_eq, sinh_eq,
      show -(L' - t) = t + -L' by ring, show L' - t = -t + L' by ring, exp_add, exp_add]
    nlinarith [mul_le_mul_of_nonneg_left ((exp_le_one_iff.2 (neg_nonpos.2 ht)).trans
      (one_le_exp ht)) (exp_pos (-L')).le]
  set δ : ℕ → ℝ := fun n => exp (2 * D) * exp (-(2 * (n : ℝ))) with hδdef
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_two (α := ℝ)))).const_mul (exp (2 * D))
    simpa [hδdef] using h
  have hcauchy : ∀ t : ℝ, 0 ≤ t → CauchySeq fun n => σ n t := fun t ht => by
    obtain ⟨M, hM⟩ := exists_nat_ge (t + D + 1)
    set κ := 2 * (sinh t * exp (-t) * 8 + sinh t ^ 2 * 64)
    have hκ : Tendsto (fun n => √(κ * δ (n + M))) atTop (𝓝 0) := by
      simpa using ((hδ0.comp (tendsto_add_atTop_nat M)).const_mul κ).sqrt
    refine (cauchySeq_shift M).1 (cauchySeq_of_le_tendsto_0' _ (fun i j hij => ?_) hκ)
    set n := i + M
    set k := j + M
    have hnk : (n : ℝ) ≤ k := by
      simp only [n, k]; exact_mod_cast Nat.add_le_add_right hij M
    have hn : t + D + 1 ≤ n := hM.trans (by simp [n])
    have hD : 0 ≤ D := dist_nonneg
    have hn2 : 1 ≤ L n := by linarith [hLn n]
    have hk2 : 1 ≤ L k := by linarith [hLn k]
    have hsn : 0 < sinh (L n) := sinh_pos_iff.2 (by linarith)
    have hsk : 0 < sinh (L k) := sinh_pos_iff.2 (by linarith)
    obtain ⟨ek, -, Bk⟩ := hσ k t ⟨ht, by linarith [hLn k]⟩
    obtain ⟨-, -, Bn⟩ := hσ n t ⟨ht, by linarith [hLn n]⟩
    have hst := sinh_nonneg_iff.2 ht
    have h1 := Bn (σ k t)
    rw [dist_comm (σ k t) x, ek] at h1
    have h2 := Bk (c n)
    rw [dist_comm (c n) x, hc n k (Nat.cast_nonneg n) (Nat.cast_nonneg k), cosh_abs,
      dist_comm (c n) (σ k t)] at h2
    have h3 : cosh (dist (σ k t) (c n)) ≤ exp (-t) * cosh (L n) +
        sinh t * (cosh ((n : ℝ) - k) / sinh (L k)) := by
      have h := hratio (show 0 < L k by linarith) ht
      refine le_trans ((le_div_iff₀ hsk).2 h2) ?_
      rw [add_div, mul_div_right_comm, mul_div_assoc (sinh t)]
      exact add_le_add (mul_le_mul_of_nonneg_right h (cosh_pos _).le) le_rfl
    have h4 : cosh (dist (σ n t) (σ k t)) ≤ exp (-t) * cosh t +
        sinh t * (cosh (dist (σ k t) (c n)) / sinh (L n)) := by
      have h := hratio (show 0 < L n by linarith) ht
      rw [dist_comm]
      refine le_trans ((le_div_iff₀ hsn).2 h1) ?_
      rw [add_div, mul_div_right_comm, mul_div_assoc (sinh t)]
      exact add_le_add (mul_le_mul_of_nonneg_right h (cosh_pos _).le) le_rfl
    have hδn : δ n = exp (-(2 * ((n : ℝ) - D))) := by
      show exp (2 * D) * exp (-(2 * (n : ℝ))) = _
      rw [← exp_add]; ring_nf
    have hlow : ∀ m : ℕ, 1 ≤ L m → exp ((m : ℝ) - D) / 4 ≤ sinh (L m) := fun m hm => by
      refine le_trans (div_le_div_of_nonneg_right (exp_le_exp.2 (hLn m)) (by norm_num)) ?_
      rw [sinh_eq]
      nlinarith [exp_le_one_iff.2 (show -L m ≤ 0 by linarith), add_one_le_exp (L m)]
    have h5 : cosh (L n) / sinh (L n) ≤ 1 + 8 * δ n := by
      rw [div_le_iff₀ hsn, hδn]
      have e : exp (-(2 * ((n : ℝ) - D))) * exp ((n : ℝ) - D) = exp (-((n : ℝ) - D)) := by
        rw [← exp_add]; ring_nf
      have h6 : cosh (L n) - sinh (L n) ≤ exp (-((n : ℝ) - D)) := by
        rw [cosh_sub_sinh]; exact exp_le_exp.2 (neg_le_neg (hLn n))
      nlinarith [mul_le_mul_of_nonneg_left (hlow n hn2) (exp_pos (-(2 * ((n : ℝ) - D)))).le,
        exp_pos (-((n : ℝ) - D))]
    have h6 : cosh ((n : ℝ) - k) / sinh (L k) / sinh (L n) ≤ 64 * δ n := by
      rw [div_div, div_le_iff₀ (mul_pos hsk hsn), hδn]
      have e : exp (-(2 * ((n : ℝ) - D))) * (exp ((k : ℝ) - D) * exp ((n : ℝ) - D)) =
          exp ((k : ℝ) - n) := by rw [← exp_add, ← exp_add]; ring_nf
      have h7 : cosh ((n : ℝ) - k) ≤ exp ((k : ℝ) - n) := by
        rw [cosh_eq, neg_sub]; linarith [exp_le_exp.2 (show (n : ℝ) - k ≤ k - n by linarith)]
      have h8 : exp ((k : ℝ) - D) / 4 * (exp ((n : ℝ) - D) / 4) ≤ sinh (L k) * sinh (L n) :=
        mul_le_mul (hlow k hk2) (hlow n hn2) (by positivity) hsk.le
      nlinarith [mul_le_mul_of_nonneg_left h8 (exp_pos (-(2 * ((n : ℝ) - D)))).le,
        exp_pos ((k : ℝ) - n)]
    refine le_sqrt_of_sq_le ((sq_le_two_mul_cosh_sub_one _).trans ?_)
    have h9 : cosh (dist (σ k t) (c n)) / sinh (L n) ≤
        exp (-t) * (cosh (L n) / sinh (L n)) +
          sinh t * (cosh ((n : ℝ) - k) / sinh (L k) / sinh (L n)) :=
      (div_le_div_of_nonneg_right h3 hsn.le).trans_eq (by ring)
    nlinarith [exp_neg_mul_cosh_add_sinh t, mul_le_mul_of_nonneg_left h9 hst,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (exp_pos (-t)).le) hst,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hst) hst]
  choose γ' hγ' using fun t ht => cauchySeq_tendsto_of_complete (hcauchy t ht)
  let γ : ℝ → X := fun t => γ' (max t 0) (le_max_right t 0)
  have hγ : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => σ n t) atTop (𝓝 (γ t)) := fun t ht => by
    simpa [γ, max_eq_left ht] using hγ' (max t 0) (le_max_right t 0)
  have hev : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, t ∈ Icc 0 (L n) := fun t ht =>
    (hLto.eventually_ge_atTop t).mono fun n h => ⟨ht, h⟩
  have hγ0 : γ 0 = x := tendsto_nhds_unique (hγ 0 le_rfl)
    (tendsto_const_nhds.congr fun n => (hσ0 n).symm)
  have hray : IsRay γ := by
    intro s t hs ht
    refine tendsto_nhds_unique ((hγ s hs).dist (hγ t ht)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev s hs, hev t ht, hLto.eventually_ge_atTop 1] with n hsn htn hL1
    -- both points lie on the segment to `c n`
    obtain ⟨a1, b1, B⟩ := hσ n s hsn
    obtain ⟨a2, b2, -⟩ := hσ n t htn
    have hsL : 0 < sinh (L n) := sinh_pos_iff.2 (by linarith)
    have h := B (σ n t)
    rw [dist_comm (σ n t) x, a2, b2, dist_comm (σ n t) (σ n s)] at h
    have e : sinh (L n - s) * cosh t + sinh s * cosh (L n - t) = sinh (L n) * cosh (s - t) := by
      simp only [sinh_sub, cosh_sub]; linear_combination (cosh t * sinh (L n)) * cosh_sq_sub_sinh_sq s - (cosh t * sinh (L n)) * cosh_sq_sub_sinh_sq s
    have h' : cosh (dist (σ n s) (σ n t)) ≤ cosh (s - t) :=
      le_of_mul_le_mul_right (by linarith) hsL
    refine le_antisymm ?_ (by simpa [abs_of_nonneg dist_nonneg] using cosh_le_cosh.1 h')
    have l1 := dist_triangle x (σ n s) (σ n t)
    have l2 := dist_triangle x (σ n t) (σ n s)
    rw [dist_comm (σ n t) (σ n s)] at l2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hLb : Tendsto (fun n : ℕ => L n - n) atTop (𝓝 (busemann c x)) := tendsto_busemann hc x
  have hdesc : ∀ t : ℝ, 0 ≤ t → busemann c (γ t) = busemann c x - t := fun t ht => by
    refine le_antisymm ?_ ?_
    · have hlim : Tendsto (fun n : ℕ => dist (γ t) (σ n t) + (L n - n) - t) atTop
          (𝓝 (busemann c x - t)) := by
        simpa using (((tendsto_const_nhds (x := γ t)).dist (hγ t ht)).add hLb).sub_const t
      refine ge_of_tendsto hlim ((hev t ht).mono fun n hn => ?_)
      have h1 := busemann_le hc (γ t) (Nat.cast_nonneg n)
      have h2 := dist_triangle (γ t) (σ n t) (c n)
      rw [(hσ n t hn).2.1] at h2
      linarith
    · have h := busemann_lipschitz hc x (γ t)
      have e := hray 0 t le_rfl ht
      rw [hγ0, zero_sub, abs_neg, abs_of_nonneg ht] at e
      linarith
  refine ⟨γ, hγ0, ⟨hray, fun t ht => by rw [hγ0]; exact hdesc t ht⟩, fun z t ht => ?_⟩
  rw [hγ0]
  have hquot : Tendsto (fun n : ℕ => cosh (dist z (c n)) / sinh (L n)) atTop
      (𝓝 (exp (busemann c z - busemann c x))) := by
    have h1 := (tendsto_busemann hc z).sub hLb
    have h2 : Tendsto (fun n : ℕ => exp (-(dist z (c n)) - L n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (exp_pos _).le) (fun n => ?_)
        (tendsto_exp_neg_atTop_nhds_zero.comp hLto)
      exact exp_le_exp.2 (by linarith [dist_nonneg (x := z) (y := c n)])
    have h3 : Tendsto (fun n : ℕ => exp (-L n - L n)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => (exp_pos _).le)
        ((hLto.eventually_ge_atTop 0).mono fun n hn => ?_)
        (tendsto_exp_neg_atTop_nhds_zero.comp hLto)
      exact exp_le_exp.2 (by linarith)
    have h4 := ((((continuous_exp.tendsto _).comp h1).add h2).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h3) (by norm_num))
    simp only [sub_zero, div_one, add_zero] at h4
    refine h4.congr fun n => ?_
    simp only [Function.comp, cosh_eq, sinh_eq, Pi.div_apply, L]
    rw [show dist z (c n) - (n : ℝ) - (dist x (c n) - n) = dist z (c n) - dist x (c n) by ring,
      exp_sub, exp_sub, exp_sub, exp_neg (dist x (c n))]
    field_simp
  refine le_of_tendsto_of_tendsto
    ((continuous_cosh.tendsto _).comp ((tendsto_const_nhds (x := z)).dist (hγ t ht)))
    ((hquot.const_mul (sinh t)).const_add (exp (-t) * cosh (dist z x))) ?_
  filter_upwards [hev t ht, hLto.eventually_ge_atTop 1] with n hn hn1
  have hsn : 0 < sinh (L n) := sinh_pos_iff.2 (by linarith)
  refine le_trans ((le_div_iff₀ hsn).2 ((hσ n t hn).2.2 z)) ?_
  rw [add_div, mul_div_right_comm, mul_div_assoc (sinh t)]
  exact add_le_add (mul_le_mul_of_nonneg_right (hratio (by linarith) ht) (cosh_pos _).le) le_rfl

include hX in
/-- **Busemann functions are horofunctions.** -/
theorem isHoro_busemann (hc : IsRay c) : IsHoro (busemann c) where
  lipschitz := busemann_lipschitz hc
  descend x := by
    obtain ⟨γ, h0, h, -⟩ := exists_descRay hX hc x
    exact ⟨γ, h0, h⟩
  below {γ} hγ z t ht := by
    obtain ⟨γ₁, h0, h1, B⟩ := exists_descRay hX hc (γ 0)
    suffices h : ∀ s : ℝ, 0 ≤ s → γ₁ s = γ s by
      rw [← h t ht, ← h0]
      exact B z t ht
    intro s hs
    have h := B (γ s) s hs
    rw [h0, hγ.1 s 0 hs le_rfl, hγ.2 s hs, sub_zero, abs_of_nonneg hs,
      show busemann c (γ 0) - s - busemann c (γ 0) = -s by ring,
      exp_neg_mul_cosh_add_sinh] at h
    by_contra hne
    exact (one_lt_cosh.2 (dist_ne_zero.2 (Ne.symm hne))).not_ge h

omit [CompleteSpace X]

namespace IsHoro

variable {b : X → ℝ} {γ γ' : ℝ → X}

/-- **Exponential approach** of two descending rays, read at points of equal height. -/
theorem cosh_dist_sub_one_le (hb : IsHoro b) (hγ : IsDescRay b γ) (hγ' : IsDescRay b γ')
    {δ t : ℝ} (hδ : b (γ 0) - b (γ' 0) = δ) (ht : 0 ≤ t) (hu : 0 ≤ t + δ) :
    cosh (dist (γ (t + δ)) (γ' t)) - 1 ≤
      exp (-(2 * t + δ)) * (cosh (dist (γ 0) (γ' 0)) - cosh δ) := by
  have h1 := hb.below hγ' (γ (t + δ)) t ht
  have h2 := hb.below hγ (γ' 0) (t + δ) hu
  rw [dist_comm (γ' 0) (γ (t + δ)), dist_comm (γ' 0) (γ 0)] at h2
  rw [hγ.2 _ hu, show b (γ 0) - (t + δ) - b (γ' 0) = -t by linarith] at h1
  rw [show b (γ' 0) - b (γ 0) = -δ by linarith] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-t)).le
  refine (sub_le_sub_right (h1.trans (add_le_add h3 le_rfl)) 1).trans (le_of_eq ?_)
  simp only [sinh_eq, cosh_eq, neg_add, exp_add, two_mul, exp_neg]
  field_simp
  ring

/-- Descending rays from one point agree. -/
theorem eq_of_descRay (hb : IsHoro b) (hγ : IsDescRay b γ) (hγ' : IsDescRay b γ')
    (h0 : γ 0 = γ' 0) {t : ℝ} (ht : 0 ≤ t) : γ t = γ' t := by
  have h := hb.cosh_dist_sub_one_le hγ hγ' (δ := 0) (sub_eq_zero.2 (congrArg b h0)) ht
    (by linarith)
  rw [h0, dist_self, cosh_zero, sub_self, mul_zero, add_zero] at h
  by_contra hne
  linarith [one_lt_cosh.2 (dist_ne_zero.2 hne)]

/-- The tail of a descending ray descends. -/
theorem _root_.HypConvex.IsDescRay.tail (hγ : IsDescRay b γ) {s : ℝ} (hs : 0 ≤ s) :
    IsDescRay b fun t => γ (s + t) := by
  refine ⟨fun t u ht hu => ?_, fun t ht => ?_⟩
  · rw [hγ.1 _ _ (add_nonneg hs ht) (add_nonneg hs hu), add_sub_add_left_eq_sub]
  · rw [hγ.2 _ (add_nonneg hs ht), hγ.2 _ (add_nonneg hs le_rfl)]
    ring

end IsHoro

variable [CompleteSpace X]

include hX in
/-- **An isometry that moves a ray a bounded distance shifts its Busemann function.** -/
theorem busemann_apply_isometry (hc : IsRay c) (g : X ≃ᵢ X) {K : ℝ}
    (hK : ∀ t : ℝ, 0 ≤ t → dist (c t) (g (c t)) ≤ K) (z : X) :
    busemann c (g z) = busemann c z + busemann c (g (c 0)) := by
  have hb := isHoro_busemann hX hc
  set b := busemann c with hbdef
  obtain ⟨γ, h0, hγ⟩ := hb.descend (g (c 0))
  set β := b (g (c 0)) with hβ
  have hb0 : b (c 0) = 0 := busemann_zero hc
  have hcd : IsDescRay b c := by
    refine ⟨hc, fun t ht => le_antisymm ?_ ?_⟩
    · have h := busemann_le hc (c t) ht
      rw [dist_self] at h
      rw [hb0]; linarith
    · have h := busemann_lipschitz hc (c 0) (c t)
      rw [hc 0 t le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht] at h
      linarith
  -- the moved ray stays near the descending ray from the same point
  have hKγ : ∀ T : ℝ, |β| ≤ T → dist (γ T) (g (c T)) ≤
      |β| + √(2 * (exp |β| * cosh (dist (g (c 0)) (c 0)))) + K := fun T hT => by
    have hT0 : 0 ≤ T := (abs_nonneg β).trans hT
    have hu : 0 ≤ T + β := by linarith [neg_abs_le β]
    have h := hb.cosh_dist_sub_one_le hγ hcd (δ := β) (by rw [h0, hb0, sub_zero]) hT0 hu
    have e : exp (-(2 * T + β)) ≤ exp |β| := exp_le_exp.2 (by linarith [neg_abs_le β])
    have h1 : dist (γ (T + β)) (c T) ≤ √(2 * (exp |β| * cosh (dist (g (c 0)) (c 0)))) := by
      refine le_sqrt_of_sq_le ((sq_le_two_mul_cosh_sub_one _).trans ?_)
      rw [h0] at h
      nlinarith [cosh_pos β, cosh_pos (dist (g (c 0)) (c 0)), exp_pos (-(2 * T + β))]
    have h2 := dist_triangle4 (γ T) (γ (T + β)) (c T) (g (c T))
    rw [hγ.1 T (T + β) hT0 hu, show T - (T + β) = -β by ring, abs_neg] at h2
    linarith [hK T hT0]
  set K' := |β| + √(2 * (exp |β| * cosh (dist (g (c 0)) (c 0)))) + K
  have hgc : IsRay fun t => g (c t) := fun s t hs ht => by
    rw [g.isometry.dist_eq]; exact hc s t hs ht
  have heq : ∀ t : ℝ, 0 ≤ t → γ t = g (c t) := fun t ht => by
    rw [← dist_le_zero]
    have hlim : Tendsto (fun T : ℝ => t / T * K') atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := t)).div_atTop tendsto_id).mul_const K'
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (max (t + 1) |β|)] with T hT
    have hT1 : t + 1 ≤ T := (le_max_left _ _).trans hT
    have hTpos : 0 < T := by linarith
    have seg : ∀ {r : ℝ → X}, IsRay r → IsSegment (fun u => r (u * T)) (r 0) (r T) :=
      fun {r} hr => ⟨by simp, by simp, fun u hu v hv => by
        rw [hr _ _ (mul_nonneg hu.1 hTpos.le) (mul_nonneg hv.1 hTpos.le), hr 0 T le_rfl hTpos.le,
          ← sub_mul, abs_mul, zero_sub, abs_neg]⟩
    have hpos : 0 < T + 1 := by linarith
    have hin : ∀ {r : ℝ → X}, IsRay r → r 0 = g (c 0) →
        MapsTo (fun u => r (u * T)) (Icc 0 1) (ball (g (c 0)) (T + 1)) := fun {r} hr e u hu => by
      show r (u * T) ∈ ball (g (c 0)) (T + 1)
      rw [mem_ball, ← e, hr _ 0 (mul_nonneg hu.1 hTpos.le) le_rfl, sub_zero, abs_mul,
        abs_of_nonneg hu.1, abs_of_pos hTpos]
      nlinarith [hu.2]
    have h := (hX (g (c 0)) _ hpos).dist_le_interp (seg hγ.1) (seg hgc) (hin hγ.1 h0) (hin hgc rfl)
      (t := t / T) ⟨div_nonneg ht hTpos.le, (div_le_one hTpos).2 (by linarith)⟩
    rw [h0, dist_self, mul_zero, zero_add, div_mul_cancel₀ t hTpos.ne'] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hKγ T ((le_max_right _ _).trans hT))
      (div_nonneg ht hTpos.le))
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto ((tendsto_busemann hc z).add_const β) (Eventually.of_forall fun n => ?_)
    have h1 := hb.lipschitz (g z) (g (c n))
    have h2 := hγ.2 n (Nat.cast_nonneg n)
    rw [g.isometry.dist_eq, ← heq n (Nat.cast_nonneg n), h2, h0] at h1
    linarith
  · have hlim : Tendsto (fun t : ℝ => 2 * cosh (dist (g z) (g (c 0))) * exp (-(2 * t)) +
        exp (b (g z) - β)) atTop (𝓝 (exp (b (g z) - β))) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (zero_lt_two (α := ℝ)))).const_mul _).add_const _
    have key : exp (b z) ≤ exp (b (g z) - β) := by
      refine ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
      have h1 := hb.below hγ (g z) t ht
      rw [h0, heq t ht, g.isometry.dist_eq] at h1
      have h2 : exp (b z + t) ≤ 2 * cosh (dist z (c t)) :=
        (exp_le_exp.2 (by linarith [busemann_le hc z ht])).trans (exp_le_two_mul_cosh _)
      rw [← mul_le_mul_iff_left₀ (exp_pos t), add_mul, mul_assoc, ← exp_add, ← exp_add]
      rw [show -(2 * t) + t = -t by ring, sinh_eq] at *
      nlinarith [mul_nonneg (exp_pos (-t)).le (exp_pos (b (g z) - β)).le]
    linarith [exp_le_exp.1 key]

end HypConvex
