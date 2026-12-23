/-
Typical points of an invariant quadratic differential, at every small scale.
-/
import Canon.Lemmas.Kleinian.Gluing.TypicalPoints
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Typical points at every small scale

Near a point where an invariant differential is typical, its density is comparable to a constant
on the typical points.  Vitali's covering lemma there bounds the mass of the points about which a
second invariant density exceeds a multiple of the area at some small scale, and averaging over
the centre gives the bound on a fundamental domain.

## Main results

* `Kleinian.Gluing.mul_measure_le_of_forall_exists_lt`: the maximal inequality on a ball.
* `Kleinian.Gluing.mul_setLIntegral_exceptional_le`: averaged over a fundamental domain.
* `Kleinian.Gluing.exists_typical_scales`: typical points of the half-plane at all small scales.
-/

open Metric Set MeasureTheory Function Pointwise
open scoped ENNReal NNReal Real UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

section Vitali

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X}

/-- **The maximal inequality.**  If about each point of a subset of a ball of radius one some
ball of radius at most one carries more than `a` times the square of its radius, the subset has
measure at most `c / a` times what the ball of twice the radius carries. -/
theorem mul_measure_le_of_forall_exists_lt {c a : ℝ≥0∞} {g : X → ℝ≥0∞} {S : Set X} {x : X}
    (hc : ∀ y, ∀ r ∈ Ioc (0 : ℝ) 1, μ (closedBall y (4 * r)) ≤ c * ENNReal.ofReal (r ^ 2))
    (hS : S ⊆ ball x 1)
    (h : ∀ z ∈ S, ∃ r ∈ Ioc (0 : ℝ) 1, a * ENNReal.ofReal (r ^ 2) < ∫⁻ y in ball z r, g y ∂μ) :
    a * μ S ≤ c * ∫⁻ y in ball x 2, g y ∂μ := by
  choose! r hr hlt using h
  obtain ⟨u, huS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S id r 1 (fun z hz => (hr z hz).2) 4 (by norm_num)
  have hdisj' : u.PairwiseDisjoint fun z => ball z (r z) :=
    hdisj.mono fun z => ball_subset_closedBall
  have hu : u.Countable := hdisj'.countable_of_isOpen (fun _ _ => isOpen_ball) fun z hz =>
    nonempty_ball.2 (hr z (huS hz)).1
  have hsub : S ⊆ ⋃ z ∈ u, closedBall z (4 * r z) := fun z hz => by
    obtain ⟨b, hb, hbz⟩ := hcov z hz
    exact mem_iUnion₂.2 ⟨b, hb, hbz (mem_closedBall_self (hr z hz).1.le)⟩
  have := hu.to_subtype
  calc a * μ S ≤ a * ∑' z : u, c * ENNReal.ofReal (r z ^ 2) := by
        refine mul_le_mul_right ((measure_mono hsub).trans ?_) a
        exact (measure_biUnion_le μ hu _).trans
          (ENNReal.tsum_le_tsum fun z => hc _ _ (hr _ (huS z.2)))
    _ = c * ∑' z : u, a * ENNReal.ofReal (r z ^ 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_left_comm]
    _ ≤ c * ∑' z : u, ∫⁻ y in ball (z : X) (r z), g y ∂μ := by
        gcongr with z
        exact (hlt _ (huS z.2)).le
    _ = c * ∫⁻ y in ⋃ z ∈ u, ball z (r z), g y ∂μ := by
        rw [lintegral_biUnion hu (fun _ _ => measurableSet_ball) hdisj']
    _ ≤ c * ∫⁻ y in ball x 2, g y ∂μ := by
        refine mul_le_mul_right (lintegral_mono_set (iUnion₂_subset fun z hz => ?_)) c
        refine ball_subset_ball' ?_
        linarith [(hr z (huS hz)).2, mem_ball.1 (hS (huS hz))]

variable {G : Type*} [Group G] [Countable G] [MulAction G X] [IsIsometricSMul G X] [SFinite μ]
  [SMulInvariantMeasure G X μ] {D : Set X}

/-- **The maximal inequality on a fundamental domain.**  On a set where `f` is at least `1 / C`
times its mass on the ball of radius three, and where about each point some ball of radius at
most one carries more than `a` times `f` times the square of the radius, the mass of `f` is
bounded by a multiple of the mass of `g` over `a`. -/
theorem mul_setLIntegral_exceptional_le (hD : IsFundamentalDomain G D μ) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfG : ∀ (b : G) x, f (b • x) = f x)
    (hgG : ∀ (b : G) x, g (b • x) = g x) {c v w m C a : ℝ≥0∞}
    (hc : ∀ y, ∀ r ∈ Ioc (0 : ℝ) 1, μ (closedBall y (4 * r)) ≤ c * ENNReal.ofReal (r ^ 2))
    (hv : ∀ y, v ≤ μ (ball y 1)) (hw : ∀ y, μ (ball y 2) ≤ w)
    (hmean : ∀ z, f z ≤ m * ∫⁻ y in ball z 1, f y ∂μ) {E : Set X} (hE : MeasurableSet E)
    (hEG : ∀ (b : G) x, b • x ∈ E ↔ x ∈ E)
    (hC0 : C ≠ 0) (hC : C ≠ ⊤) (hlow : ∀ z ∈ E, ∫⁻ y in ball z 3, f y ∂μ ≤ C * f z)
    (hlarge : ∀ z ∈ E, ∃ r ∈ Ioc (0 : ℝ) 1,
      a * f z * ENNReal.ofReal (r ^ 2) < ∫⁻ y in ball z r, g y ∂μ) :
    a * v * ∫⁻ x in E ∩ D, f x ∂μ ≤ m * C * c * w * ∫⁻ x in D, g x ∂μ := by
  set F : X → ℝ≥0∞ := E.indicator f with hF
  have hFm : Measurable F := hf.indicator hE
  have hFG : ∀ (b : G) x, F (b • x) = F x := fun b x => by
    by_cases hx : x ∈ E
    · simp only [hF, indicator_of_mem hx, indicator_of_mem ((hEG b x).2 hx), hfG]
    · simp only [hF, indicator_of_notMem hx, indicator_of_notMem (mt (hEG b x).1 hx)]
  have hlocal : ∀ x, a * ∫⁻ y in ball x 1, F y ∂μ ≤ m * C * c * ∫⁻ y in ball x 2, g y ∂μ := by
    intro x
    set A : ℝ≥0∞ := ∫⁻ y in ball x 2, f y ∂μ
    have hup : ∀ z ∈ E ∩ ball x 1, f z ≤ m * A := fun z hz => (hmean z).trans <| by
      refine mul_le_mul_right (lintegral_mono_set (ball_subset_ball' ?_)) m
      linarith [mem_ball.1 hz.2]
    have hdown : ∀ z ∈ E ∩ ball x 1, A ≤ C * f z := fun z hz => by
      refine le_trans (lintegral_mono_set (ball_subset_ball' ?_)) (hlow z hz.1)
      linarith [mem_ball'.1 hz.2]
    have hS : ∫⁻ y in ball x 1, F y ∂μ ≤ m * A * μ (E ∩ ball x 1) := by
      rw [hF, setLIntegral_indicator hE, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const hup
    refine (mul_le_mul_right hS a).trans ?_
    have key := mul_measure_le_of_forall_exists_lt (g := g) (a := a * A / C) hc
      (inter_subset_right (s := E)) fun z hz => by
        obtain ⟨r, hr, hlt⟩ := hlarge z hz.1
        refine ⟨r, hr, lt_of_le_of_lt (mul_le_mul_left ?_ _) hlt⟩
        rw [mul_div_assoc]
        exact mul_le_mul_right (ENNReal.div_le_of_le_mul' (hdown z hz)) a
    calc a * (m * A * μ (E ∩ ball x 1))
        = m * C * (a * A / C * μ (E ∩ ball x 1)) := by
          rw [mul_assoc m C, ← mul_assoc C, ENNReal.mul_div_cancel hC0 hC]
          ring
      _ ≤ m * C * (c * ∫⁻ y in ball x 2, g y ∂μ) := mul_le_mul_right key _
      _ = m * C * c * ∫⁻ y in ball x 2, g y ∂μ := (mul_assoc _ _ _).symm
  calc a * v * ∫⁻ x in E ∩ D, f x ∂μ = a * (v * ∫⁻ x in D, F x ∂μ) := by
        rw [mul_assoc, hF, setLIntegral_indicator hE]
    _ ≤ a * ∫⁻ x in D, μ (ball x 1) * F x ∂μ := by
        rw [← lintegral_const_mul v hFm]
        exact mul_le_mul_right (lintegral_mono fun x => mul_le_mul_left (hv x) _) a
    _ = ∫⁻ x in D, a * ∫⁻ y in ball x 1, F y ∂μ ∂μ := by
        rw [lintegral_const_mul _ (measurable_lintegral_ball hFm),
          setLIntegral_lintegral_ball hD hFm hFG]
    _ ≤ ∫⁻ x in D, m * C * c * ∫⁻ y in ball x 2, g y ∂μ ∂μ := lintegral_mono hlocal
    _ = m * C * c * ∫⁻ y in D, μ (ball y 2) * g y ∂μ := by
        rw [lintegral_const_mul _ (measurable_lintegral_ball hg),
          setLIntegral_lintegral_ball hD hg hgG]
    _ ≤ m * C * c * (w * ∫⁻ y in D, g y ∂μ) := by
        rw [← lintegral_const_mul w hg]
        exact mul_le_mul_right (lintegral_mono fun y => mul_le_mul_left (hw y) _) _
    _ = m * C * c * w * ∫⁻ x in D, g x ∂μ := (mul_assoc _ _ _).symm

end Vitali

section HalfPlane

open UpperHalfPlane

/-- Small balls have area at most a multiple of the square of the radius. -/
theorem volume_closedBall_four_mul_le {z : ℍ} {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    volume (closedBall z (4 * r)) ≤
      ENNReal.ofReal (16 * π * Real.exp 16) * ENNReal.ofReal (r ^ 2) := by
  obtain ⟨b, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I z
  rw [← Metric.smul_closedBall b I]
  refine (measure_smul volume (b : GL (Fin 2) ℝ) (closedBall I (4 * r))).le.trans ?_
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * r := ⟨_, rfl⟩
  rw [← hR, volume_eq_lintegral, image_coe_closedBall]
  have him : ∀ w ∈ closedBall (I.center R : ℂ) (I.im * Real.sinh R), Real.exp (-R) ≤ w.im :=
    fun w hw => by
      have h := (Complex.abs_im_le_norm (w - I.center R)).trans (mem_closedBall_iff_norm.1 hw)
      rw [Complex.sub_im, coe_im, center_im, I_im, one_mul, one_mul, abs_le] at h
      linarith [Real.cosh_sub_sinh R]
  calc ∫⁻ w in closedBall (I.center R : ℂ) (I.im * Real.sinh R), ((1 / ‖w.im‖₊) ^ 2 : ℝ≥0)
      ≤ ∫⁻ _ in closedBall (I.center R : ℂ) (I.im * Real.sinh R),
          ENNReal.ofReal (Real.exp (2 * R)) := by
        refine setLIntegral_mono measurable_const fun w hw => ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : 0 < w.im := (Real.exp_pos _).trans_le (him w hw)
        push_cast
        rw [Real.norm_of_nonneg h0.le, show Real.exp (2 * R) = (1 / Real.exp (-R)) ^ 2 by
          rw [one_div, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]; norm_num]
        gcongr
        exact him w hw
    _ ≤ ENNReal.ofReal (16 * π * Real.exp 16) * ENNReal.ofReal (r ^ 2) := by
        rw [setLIntegral_const, Complex.volume_closedBall, I_im, one_mul,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (Real.sinh_nonneg_iff.2
            (by linarith [hr.1])), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsinh : Real.sinh R ≤ R * Real.exp R := by
          rw [Real.sinh_eq]
          have h1 := Real.add_one_le_exp (-(2 * R))
          have h2 : Real.exp (-R) = Real.exp R * Real.exp (-(2 * R)) := by
            rw [← Real.exp_add]; ring_nf
          rw [h2]
          nlinarith [Real.exp_pos R]
        have hs0 : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.2 (by linarith [hr.1])
        calc Real.exp (2 * R) * (Real.sinh R ^ 2 * (NNReal.pi : ℝ))
            ≤ Real.exp (2 * R) * ((R * Real.exp R) ^ 2 * π) := by
              rw [NNReal.coe_real_pi]; gcongr
          _ = R ^ 2 * π * Real.exp (4 * R) := by
              rw [show 4 * R = 2 * R + (R + R) by ring, Real.exp_add, Real.exp_add]
              ring
          _ ≤ R ^ 2 * π * Real.exp 16 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hr.2])) (by positivity)
          _ = 16 * π * Real.exp 16 * r ^ 2 := by rw [hR]; ring

/-- Hyperbolic balls have positive area. -/
theorem volume_ball_ne_zero {z : ℍ} {r : ℝ} (hr : 0 < r) : volume (ball z r) ≠ 0 := fun h => by
  have h1 := setLIntegral_sq_mul (s := ball z r) measurableSet_ball (g := fun _ => 1)
    measurable_const
  rw [setLIntegral_measure_zero _ _ h, setLIntegral_one, image_coe_ball] at h1
  exact (Metric.isOpen_ball.measure_pos volume
    (nonempty_ball.2 (mul_pos z.im_pos (Real.sinh_pos_iff.2 hr)))).ne h1

/-- The Euclidean disc of radius `t · Im z`, for `t ≤ 1/2`, lies in the hyperbolic ball of radius
`3 t / 2`. -/
theorem dist_lt_of_dist_coe_lt {z w : ℍ} {t : ℝ} (ht : t ≤ 1 / 2)
    (h : dist (w : ℂ) z < t * z.im) : dist w z < 3 * t / 2 := by
  have ht0 : 0 < t := by nlinarith [z.im_pos, dist_nonneg (x := (w : ℂ)) (y := z)]
  have him : z.im / 2 ≤ w.im := by
    have h' := (Complex.abs_im_le_norm ((w : ℂ) - z)).trans (Complex.dist_eq _ _ ▸ h).le
    rw [Complex.sub_im, coe_im, coe_im, abs_le] at h'
    nlinarith [z.im_pos]
  refine Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg (show (0 : ℝ) ≤ 3 * t / 2 by linarith) |>.1 ?_
  rw [cosh_dist]
  have hcosh : 1 + (3 * t / 2) ^ 2 / 2 ≤ Real.cosh (3 * t / 2) := by
    have h1 := Real.cosh_two_mul (3 * t / 4)
    have h2 := Real.cosh_sq (3 * t / 4)
    have h3 : 3 * t / 4 ≤ Real.sinh (3 * t / 4) := Real.self_le_sinh_iff.2 (by linarith)
    rw [show 2 * (3 * t / 4) = 3 * t / 2 by ring] at h1
    nlinarith
  refine lt_of_lt_of_le ?_ hcosh
  have hsq : dist (w : ℂ) z ^ 2 ≤ (t * z.im) ^ 2 := by gcongr
  have hden : z.im ^ 2 ≤ 2 * w.im * z.im := by nlinarith [z.im_pos]
  have : dist (w : ℂ) z ^ 2 / (2 * w.im * z.im) ≤ t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **Typical points at small scales.**  Outside a set of small mass of an invariant differential,
an invariant density of small integral has on every small Euclidean disc about the point at most a
multiple of that integral times the area relative to the height. -/
theorem exists_typical_scales {κ : ℝ≥0} (hκ : κ ≠ 0) :
    ∃ K : ℝ≥0, ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ] [IsIsometricSMul G ℍ]
      [SMulInvariantMeasure G ℍ volume] (D : Set ℍ) (ψ : ℂ → ℂ) (g : ℍ → ℝ≥0∞) (η : ℝ≥0),
      η ≠ 0 → IsFundamentalDomain G D → DifferentiableOn ℂ ψ {z | 0 < z.im} → Measurable ψ →
      (∀ (a : G) (z : ℍ), ENNReal.ofReal ((a • z).im ^ 2) * ‖ψ (a • z : ℍ)‖ₑ =
        ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ) →
      ∫⁻ z in D, ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ ≤ 1 →
      Measurable g → (∀ (a : G) z, g (a • z) = g z) → ∫⁻ z in D, g z ≤ η →
      ∃ B : Set ℍ, MeasurableSet B ∧ (∀ (a : G) z, a • z ∈ B ↔ z ∈ B) ∧
        ∫⁻ z in D ∩ B, ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ ≤ κ ∧
        ∀ z ∉ B, ∀ ρ : ℝ, 0 < ρ → ρ ≤ z.im / 2 →
          ∫⁻ w in {w : ℍ | dist (w : ℂ) z < ρ}, g w ≤
            (K * η : ℝ≥0) * ENNReal.ofReal ((ρ / z.im) ^ 2) *
              (ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ) := by
  have hκ2 : κ / 2 ≠ 0 := div_ne_zero hκ two_ne_zero
  -- the constants
  set v : ℝ≥0 := (volume (ball UpperHalfPlane.I 1)).toNNReal
  set v₂ : ℝ≥0 := (volume (ball UpperHalfPlane.I 2)).toNNReal
  set v₃ : ℝ≥0 := (volume (ball UpperHalfPlane.I 3)).toNNReal
  set c : ℝ≥0 := (16 * π * Real.exp 16).toNNReal
  set m : ℝ≥0 := ((π * (1 - Real.exp (-(1 : ℝ))) ^ 2)⁻¹).toNNReal
  have hvol : ∀ (z : ℍ) (R : ℝ),
      volume (ball z R) = ((volume (ball UpperHalfPlane.I R)).toNNReal : ℝ≥0∞) := fun z R => by
    rw [volume_ball_eq, ENNReal.coe_toNNReal isBounded_ball.measure_lt_top.ne]
  have hpos : ∀ R : ℝ, 0 < R → (volume (ball UpperHalfPlane.I R)).toNNReal ≠ 0 := fun R hR h =>
    volume_ball_ne_zero (z := UpperHalfPlane.I) hR (by rw [hvol, h, ENNReal.coe_zero])
  have hv : v ≠ 0 := hpos 1 one_pos
  set C : ℝ≥0 := v₃ * 1 / (κ / 2)
  have hC0 : C ≠ 0 := div_ne_zero (mul_ne_zero (hpos 3 three_pos) one_ne_zero) hκ2
  set K₀ : ℝ≥0 := m * C * c * v₂ / (v * (κ / 2)) + 1
  refine ⟨4 * K₀, ?_⟩
  intro G _ _ _ _ _ D ψ g η hη hD hψ hψm hψG hψ1 hg hgG hgη
  set f : ℍ → ℝ≥0∞ := fun z => ENNReal.ofReal (z.im ^ 2) * ‖ψ z‖ₑ with hf
  have hfm : Measurable f :=
    ((UpperHalfPlane.continuous_im.pow 2).measurable.ennreal_ofReal).mul
      (hψm.comp measurable_coe).enorm
  obtain ⟨B₁, hB₁, hB₁G, hB₁κ, hB₁f⟩ := exists_invariant_exceptional (R := 3) hD hfm hfm hψG hψG
    (fun y => (hvol y 3).le) hκ2 (M := 1) (by simpa using hψ1)
  -- the points with too much at some rational scale
  set bad : Set ℍ := ⋃ q : {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1}, {z |
    ((K₀ * η : ℝ≥0) : ℝ≥0∞) * f z * ENNReal.ofReal ((q : ℝ) ^ 2) <
      ∫⁻ y in ball z ((q : ℚ) : ℝ), g y} with hbad
  have hbadm : MeasurableSet bad := MeasurableSet.iUnion fun q => measurableSet_lt
    ((hfm.const_mul _).mul_const _) (measurable_lintegral_ball hg)
  have hbadG : ∀ (a : G) z, a • z ∈ bad ↔ z ∈ bad := fun a z => by
    have hfa : f (a • z) = f z := hψG a z
    simp only [hbad, mem_iUnion, mem_ofPred_eq, hfa, lintegral_ball_smul hgG]
  refine ⟨B₁ ∪ bad, hB₁.union hbadm, fun a z => by simp only [mem_union, hB₁G, hbadG], ?_,
    fun z hz ρ hρ hρz => ?_⟩
  · have hmain := mul_setLIntegral_exceptional_le hD hfm hg hψG hgG
      (fun y r hr => volume_closedBall_four_mul_le hr) (fun y => (hvol y 1).ge)
      (fun y => (hvol y 2).le)
      (fun z => sq_mul_enorm_le_setLIntegral_ball hψ hψm one_pos z)
      (E := bad \ B₁) (a := ((K₀ * η : ℝ≥0) : ℝ≥0∞)) (C := (C : ℝ≥0∞)) (hbadm.diff hB₁)
      (fun a z => by simp only [Set.mem_sdiff, hbadG, hB₁G]) (ENNReal.coe_ne_zero.2 hC0)
      ENNReal.coe_ne_top (fun z hz => hB₁f z hz.2)
      fun z hz => by
        obtain ⟨⟨q, hq⟩, hqz⟩ := mem_iUnion.1 hz.1
        exact ⟨_, hq, hqz⟩
    have hbound : ∫⁻ z in (bad \ B₁) ∩ D, f z ≤ (κ / 2 : ℝ≥0) := by
      refine (ENNReal.mul_le_mul_iff_right (a := ((K₀ * η * v : ℝ≥0) : ℝ≥0∞)) ?_
        ENNReal.coe_ne_top).1 ?_
      · simp [K₀, hη, hv]
      refine le_trans (le_of_eq (by rw [ENNReal.coe_mul])) (hmain.trans ?_)
      refine (mul_le_mul_right hgη _).trans ?_
      rw [show ENNReal.ofReal _ = (m : ℝ≥0∞) from rfl, show ENNReal.ofReal _ = (c : ℝ≥0∞) from rfl,
        ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      calc m * C * c * v₂ * η = m * C * c * v₂ / (v * (κ / 2)) * (v * (κ / 2)) * η := by
            rw [div_mul_cancel₀ _ (mul_ne_zero hv hκ2)]
        _ ≤ K₀ * (v * (κ / 2)) * η := by gcongr; exact le_self_add
        _ = K₀ * η * v * (κ / 2) := by ring
    calc ∫⁻ z in D ∩ (B₁ ∪ bad), f z
        ≤ (∫⁻ z in D ∩ B₁, f z) + ∫⁻ z in (bad \ B₁) ∩ D, f z := by
          rw [← union_sdiff_self, inter_union_distrib_left, inter_comm (bad \ B₁) D]
          exact lintegral_union_le _ _ _
      _ ≤ (κ / 2 : ℝ≥0) + (κ / 2 : ℝ≥0) := add_le_add hB₁κ hbound
      _ = κ := by rw [← ENNReal.coe_add, add_halves]
  · simp only [mem_union, not_or] at hz
    set t : ℝ := ρ / z.im
    have ht : 0 < t := div_pos hρ z.im_pos
    have ht2 : t ≤ 1 / 2 := by rw [div_le_iff₀ z.im_pos]; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show 3 * t / 2 < 2 * t by linarith)
    have hqmem : (q : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hgood := hz.2
    simp only [hbad, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hgood
    calc ∫⁻ w in {w : ℍ | dist (w : ℂ) z < ρ}, g w ≤ ∫⁻ y in ball z (q : ℝ), g y := by
          refine lintegral_mono_set fun w (hw : dist (w : ℂ) z < ρ) => mem_ball.2 ?_
          refine (dist_lt_of_dist_coe_lt ht2 ?_).trans hq1
          rwa [div_mul_cancel₀ ρ z.im_ne_zero]
      _ ≤ ((K₀ * η : ℝ≥0) : ℝ≥0∞) * f z * ENNReal.ofReal ((q : ℝ) ^ 2) := hgood ⟨q, hqmem⟩
      _ ≤ ((K₀ * η : ℝ≥0) : ℝ≥0∞) * f z * (4 * ENNReal.ofReal (t ^ 2)) := by
          gcongr
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = (4 * K₀ * η : ℝ≥0) * ENNReal.ofReal (t ^ 2) * f z := by push_cast; ring

end HalfPlane

end Kleinian.Gluing
