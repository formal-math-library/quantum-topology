/-
The angles of the torus over a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.EdgedTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ArcTurns

/-!
# Angles of the torus over a thin knot

The torus over a thin knot, as a part of the quadric, is near the torus over the circle, so it has
angles.

## Main results

* `KnotContact.Thin.IsSteep.exists_hasAngles`
* `KnotContact.Thin.half_turns_of_level`: the zeros of a disc with chords that are level or short.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped Topology

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ}

/-- **The angles of the torus over a thin knot.** -/
theorem IsSteep.exists_hasAngles (n : ℕ) (hm : 0 < m) (C : ℝ) : ∃ B : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      (∀ s, ‖K 0 s‖ ≤ 2) ∧ ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∃ (Λ : (Fin 3 → ℝ) → ℂ) (Ψ : (Fin 3 → ℝ) → ℝ),
        HasAngles m (fun v => quadricPoint (torusPoint K S.normal (v 0) (v 1))) Λ Ψ
          (fun v => n * v 0) ∧
        ∀ v, ‖Λ v - (Θ v + Real.arsinh ((1 + ε * (r i₀ (n * v 0) + z i₀ (n * v 0) * Complex.I)) *
            Complex.exp (-Θ v * Complex.I)).im * Complex.I)‖ ≤ B * ε ^ 2 ∧
          (Real.sin (2 * m * (n * v 0)) = 0 → (Λ v).re = Θ v ∧
            |(Λ v).im - Real.arsinh (-Real.sin (Θ v))| ≤ B * ε) := by
  have hB : 15000 * C ^ 2 ≤ 15000 * C ^ 2 + 2 * |C| ∧ 2 * C ≤ 15000 * C ^ 2 + 2 * |C| :=
    ⟨by linarith [abs_nonneg C], by linarith [le_abs_self C, sq_nonneg C]⟩
  have hlim (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ ε in 𝓝[>] 0, f ε < δ :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt_const (by rwa [h0]))
  have ha : 0 < Real.arsinh (3 / 8) := Real.arsinh_pos_iff.2 (by norm_num)
  refine ⟨15000 * C ^ 2 + 2 * |C|, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlim (fun ε => 1000 * m * C * ε) (by fun_prop)
      (by simp) one_pos,
    hlim (fun ε => 15000 * C ^ 2 * ε ^ 2) (by fun_prop) (by simp) ha,
    hlim (fun ε => 15000 * C ^ 2 * ε ^ 2) (by fun_prop) (by simp)
      (show (0 : ℝ) < 1 / 16 by norm_num),
    hlim (fun ε => 2 * C * ε) (by fun_prop) (by simp) (show (0 : ℝ) < 1 / 16 by norm_num)]
    with ε (hε : 0 < ε) hε' h5 h6 h7 ρ r z h K p i₀ hK
  have hC : 0 < C := (h.pos i₀ 0).trans_le ((le_abs_self _).trans (h.abs_le i₀ 0).1)
  obtain ⟨hK2, h₁⟩ := h.exists_torus_angles hm hε hε' K p i₀ hK
  refine ⟨hK2, fun S Θ hΘ hΘ' => ?_⟩
  obtain ⟨Λ, Ψ, hΛ, hΨ, key⟩ := h₁ S Θ hΘ hΘ'
  replace key := fun v => key v _ rfl
  refine ⟨Λ, Ψ, ⟨⟨hΛ, hΨ⟩, fun v => (key v).1, fun v hv => ?_, fun v => ⟨(key v).2.2.2.1,
    (key v).2.2.2.2.1⟩, fun v => (key v).2.2.2.2.2.1, fun v => (key v).2.2.2.2.2.2.1,
    fun v => (key v).2.2.2.2.2.2.2⟩, fun v => ⟨(key v).2.1.trans
      (mul_le_mul_of_nonneg_right hB.1 (sq_nonneg ε)), fun h0 => ⟨((key v).2.2.1 h0).1,
        ((key v).2.2.1 h0).2.trans (mul_le_mul_of_nonneg_right hB.2 hε.le)⟩⟩⟩
  have h8 := (key v).2.1
  rw [im_mul_exp] at h8
  have h10 := ((Complex.abs_re_le_norm _).trans h8).trans h6.le
  have h11 := (Complex.abs_im_le_norm _).trans_lt (h8.trans_lt h5)
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero] at h10
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.I_im, mul_one, zero_add] at h11
  refine im_mul_sin_neg h10 ?_ h11 hv
  have h12 := abs_sub (z i₀ (n * v 0) * Real.cos (Θ v)) (r i₀ (n * v 0) * Real.sin (Θ v))
  rw [abs_mul, abs_mul] at h12
  have h13 := mul_le_mul (h.abs_le i₀ (n * v 0)).1 (Real.abs_sin_le_one (Θ v)) (abs_nonneg _) hC.le
  have h14 := mul_le_mul (h.abs_le i₀ (n * v 0)).2 (Real.abs_cos_le_one (Θ v)) (abs_nonneg _) hC.le
  rw [show ε * z i₀ (n * v 0) * Real.cos (Θ v) - (1 + ε * r i₀ (n * v 0)) * Real.sin (Θ v) +
    Real.sin (Θ v) = ε * (z i₀ (n * v 0) * Real.cos (Θ v) - r i₀ (n * v 0) * Real.sin (Θ v)) by
      ring,
    abs_mul, abs_of_pos hε]
  nlinarith

/-- Passes of whole turns. -/
private theorem passes_add (α x : ℝ) (l : ℤ) :
    passes α (x + 2 * Real.pi * l) = passes α x + 2 * l := by
  have h1 : (x + 2 * Real.pi * l - α) / (2 * Real.pi) = (x - α) / (2 * Real.pi) + l := by
    field_simp
    ring
  have h2 : (Real.pi - (x + 2 * Real.pi * l) - α) / (2 * Real.pi) =
      (Real.pi - x - α) / (2 * Real.pi) - l := by
    field_simp
    ring
  rw [passes, passes, h1, h2, Int.floor_add_intCast, Int.floor_sub_intCast]
  ring

private theorem passes_of_abs_lt {α ψ : ℝ} (hα : α ≤ Real.pi / 2) (hψ : |ψ| < α) :
    passes α ψ = -1 ∧ passes α (Real.pi - ψ) = 1 ∧ passes α (-(Real.pi - ψ)) = -1 := by
  have h1 {y : ℝ} {l : ℤ} (h1 : 2 * Real.pi * l ≤ y) (h2 : y < 2 * Real.pi * (l + 1)) :
      ⌊y / (2 * Real.pi)⌋ = l := by
    rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    constructor <;> linarith
  have h2 := abs_lt.1 hψ
  have h3 := Real.pi_pos
  have h4 := h1 (y := ψ - α) (l := -1) (by push_cast; linarith) (by push_cast; linarith)
  have h5 := h1 (y := Real.pi - ψ - α) (l := 0) (by push_cast; linarith) (by push_cast; linarith)
  have h6 := h1 (y := Real.pi - (Real.pi - ψ) - α) (l := -1) (by push_cast; linarith)
    (by push_cast; linarith)
  have h7 := h1 (y := -(Real.pi - ψ) - α) (l := -1) (by push_cast; linarith)
    (by push_cast; linarith)
  have h8 := h1 (y := Real.pi - -(Real.pi - ψ) - α) (l := 0) (by push_cast; linarith)
    (by push_cast; linarith)
  rw [passes, passes, passes, h4, h5, h6, h7, h8]
  norm_num

/-- How often the angle `x` and its negative have passed `α`. -/
private def count (α x : ℝ) : ℤ := passes α x + passes α (-x)

/-- The angle `x` without the half turns that it makes. -/
private def rest (α x : ℝ) : ℝ := x - Real.pi / 2 * (passes α x - passes α (-x))

private theorem count_rest_add (α x : ℝ) (l : ℤ) :
    count α (x + 2 * Real.pi * l) = count α x ∧ rest α (x + 2 * Real.pi * l) = rest α x := by
  have h1 := passes_add α x l
  have h2 := passes_add α (-x) (-l)
  rw [show -x + 2 * Real.pi * (-l : ℤ) = -(x + 2 * Real.pi * l) by push_cast; ring] at h2
  rw [count, count, rest, rest, h1, h2]
  constructor
  · ring
  · push_cast
    ring

private theorem count_rest_of_abs_lt {α ψ : ℝ} (hα : α ≤ Real.pi / 2) (hψ : |ψ| < α) :
    (count α ψ = -2 ∧ rest α ψ = ψ) ∧
      count α (Real.pi - ψ) = 0 ∧ rest α (Real.pi - ψ) = -ψ := by
  obtain ⟨h1, h2, h3⟩ := passes_of_abs_lt hα hψ
  have h4 := (passes_of_abs_lt hα ((abs_neg ψ).trans_lt hψ)).1
  rw [count, count, rest, rest, h1, h2, h3, h4]
  norm_num

open Classical in
/-- The half turns of a boundary from a level chord to a level one. -/
theorem half_turns_of_level {l : ℕ} {α η : ℝ} (hα : α ≤ Real.pi / 2) (hη : η ≤ α)
    {a b : Fin (l + 1) → ℝ} {Q : Fin l → Prop} {ψ₀ ψ₁ : ℝ} {σ : Bool} (h0 : |ψ₀| < η)
    (h1 : |ψ₁| < η) (ha : ∃ k : ℤ, a 0 = ψ₀ + 2 * Real.pi * k)
    (hb : ∃ k : ℤ, b (Fin.last l) = (bif σ then Real.pi - ψ₁ else ψ₁) + 2 * Real.pi * k)
    (hQ : ∀ i : Fin l, ¬ Q i ∧ (∃ k : ℤ, b i.castSucc = a i.succ + 2 * Real.pi * k) ∨ Q i ∧
      ∃ ψ, |ψ| < η ∧ (∃ k : ℤ, b i.castSucc = ψ + 2 * Real.pi * k) ∧
        ∃ k : ℤ, a i.succ = Real.pi - ψ + 2 * Real.pi * k) {N N' : ℕ}
    (hN : ∑ j, (passes α (b j) - passes α (a j)) = 2 * N)
    (hN' : ∑ j, (passes α (-b j) - passes α (-a j)) = 2 * N') :
    |∑ j, (b j - a j) - Real.pi * (N - N')| ≤ 4 * η ∧
      (N + N' + ∑ i, if Q i then 1 else 0) = bif σ then 1 else 0 := by
  have tele {G : Type} [AddCommGroup G] (g : ℝ → G) : ∑ j, (g (b j) - g (a j)) =
      g (b (Fin.last l)) - g (a 0) + ∑ i : Fin l, (g (b i.castSucc) - g (a i.succ)) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => g (a j)),
      Finset.sum_sub_distrib]
    abel
  obtain ⟨k, ha⟩ := ha
  obtain ⟨k', hb⟩ := hb
  have h2 := count_rest_of_abs_lt hα (h0.trans_le hη)
  have h3 := count_rest_of_abs_lt hα (h1.trans_le hη)
  have h4 (i : Fin l) : count α (b i.castSucc) - count α (a i.succ) = -2 * (if Q i then 1 else 0) ∧
      |rest α (b i.castSucc) - rest α (a i.succ)| ≤ 2 * η * (if Q i then 1 else 0) := by
    obtain ⟨h5, k, h6⟩ | ⟨h5, ψ, hψ, ⟨k, h6⟩, k', h7⟩ := hQ i
    · rw [h6, (count_rest_add _ _ _).1, (count_rest_add _ _ _).2, if_neg h5, if_neg h5]
      simp
    · have h8 := count_rest_of_abs_lt hα (hψ.trans_le hη)
      rw [h6, h7, (count_rest_add _ _ _).1, (count_rest_add _ _ _).2, (count_rest_add _ _ _).1,
        (count_rest_add _ _ _).2, if_pos h5, if_pos h5, h8.1.1, h8.1.2, h8.2.1, h8.2.2]
      refine ⟨by norm_num, ?_⟩
      rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
      linarith
  set q : ℕ := ∑ i, if Q i then 1 else 0 with hq
  have h5 : count α (b (Fin.last l)) - count α (a 0) = (bif σ then 2 else 0) ∧
      |rest α (b (Fin.last l)) - rest α (a 0)| ≤ 2 * η := by
    rw [ha, hb, (count_rest_add _ _ _).1, (count_rest_add _ _ _).2, (count_rest_add _ _ _).1,
      (count_rest_add _ _ _).2, h2.1.1, h2.1.2]
    have h6 := abs_lt.1 h0
    have h7 := abs_lt.1 h1
    cases σ
    · rw [cond_false, h3.1.1, h3.1.2, _root_.abs_le]
      exact ⟨by norm_num, by linarith, by linarith⟩
    · rw [cond_true, h3.2.1, h3.2.2, _root_.abs_le]
      exact ⟨by norm_num, by linarith, by linarith⟩
  have h6 : (N + N' + q : ℤ) = bif σ then 1 else 0 := by
    have h7 := tele (count α)
    rw [h5.1, Finset.sum_congr rfl fun i _ => (h4 i).1, ← Finset.mul_sum] at h7
    have h8 : ∑ j, (count α (b j) - count α (a j)) = 2 * N + 2 * N' := by
      rw [← hN, ← hN', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [count, count]
      ring
    have h9 : (q : ℤ) = ∑ i, if Q i then 1 else 0 := by
      rw [hq]
      push_cast
      rfl
    rw [h8, ← h9] at h7
    cases σ <;> simp only [cond_true, cond_false] at h7 ⊢ <;> linarith
  have h7 : (N + N' + q : ℕ) = bif σ then 1 else 0 := by
    cases σ <;> simp only [cond_true, cond_false] at h6 ⊢ <;> exact_mod_cast h6
  refine ⟨?_, h7⟩
  have h8 : ∑ j, (b j - a j) - Real.pi * (N - N') = ∑ j, (rest α (b j) - rest α (a j)) := by
    have h9 : (∑ j, ((passes α (b j) : ℝ) - passes α (a j))) = 2 * N := by exact_mod_cast hN
    have h10 : (∑ j, ((passes α (-b j) : ℝ) - passes α (-a j))) = 2 * N' := by exact_mod_cast hN'
    rw [show Real.pi * (N - N' : ℝ) = Real.pi / 2 * (2 * N - 2 * N') by ring, ← h9, ← h10,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rest, rest]
    ring
  have h9 : (q : ℝ) ≤ 1 := by
    have h10 : q ≤ 1 := by cases σ <;> simp only [cond_true, cond_false] at h7 <;> omega
    exact_mod_cast h10
  have h10 : |∑ i : Fin l, (rest α (b i.castSucc) - rest α (a i.succ))| ≤ 2 * η * q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => (h4 i).2).trans_eq ?_)
    rw [hq, ← Finset.mul_sum]
    push_cast
    rfl
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h0.le
  rw [h8, tele]
  refine (abs_add_le _ _).trans ?_
  nlinarith [h5.2]

/-- The covectors along lines through the origin are nearly level. -/
theorem IsSteep.eventually_level (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (i : Fin n) (t φ a : ℝ) (q : Space), ‖q‖ = 1 → HasAngle t φ q → point r z ε i t = a • q →
        (0 < a → ∃ ψ, |ψ| < δ ∧ ∃ k : ℤ, φ = ψ + 2 * Real.pi * k) ∧
          (a < 0 → ∃ ψ, |ψ| < δ ∧ ∃ k : ℤ, φ = Real.pi - ψ + 2 * Real.pi * k) := by
  obtain ⟨η, hη, hδη⟩ := Metric.continuousAt_iff.1
    (Complex.continuousAt_arg Complex.one_mem_slitPlane) δ hδ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((continuous_mul_const (2 * C)).continuousAt.eventually_lt_const
      (show 0 * (2 * C) < min η 1 by simp [hη]))] with ε (hε : 0 < ε) hεC ρ r z h i t φ a q hq hφ hp
  set w : ℂ := (1 + ε * r i t : ℝ) + (ε * z i t : ℝ) * Complex.I with hw
  have hw1 : ‖w - 1‖ < min η 1 := by
    refine lt_of_le_of_lt ?_ hεC
    rw [show w - 1 = ((ε * r i t : ℝ) + (ε * z i t : ℝ) * Complex.I : ℂ) by
      rw [hw]; push_cast; ring]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (h.abs_le i t).1 hε.le
    have h2 := mul_le_mul_of_nonneg_left (h.abs_le i t).2 hε.le
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add, abs_mul, abs_of_pos hε]
    linarith
  have hw0 : w ≠ 0 := fun h1 => by
    rw [h1, zero_sub, norm_neg, norm_one] at hw1
    exact (hw1.trans_le (min_le_right _ _)).false
  have harg : |Complex.arg w| < δ := by
    have h1 := hδη (x := w) (by rw [dist_eq_norm]; exact hw1.trans_le (min_le_left _ _))
    rwa [Complex.arg_one, Real.dist_0_eq_abs] at h1
  have key {b ψ : ℝ} {q' : Space} (hb : 0 < b) (hq' : ‖q'‖ = 1) (hψ : HasAngle t ψ q')
      (hp' : point r z ε i t = b • q') : ∃ k : ℤ, ψ = Complex.arg w + 2 * Real.pi * k :=
    HasArg.exists_eq_add ⟨b, hb, hψ.eq_mul_exp hq' hb hp'.symm⟩ (.arg hw0)
  refine ⟨fun ha => ⟨_, harg, key ha hq hφ hp⟩, fun ha => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := hφ
  obtain ⟨k, hk⟩ := key (q' := -q) (ψ := φ - Real.pi) (neg_pos.2 ha) (by rwa [norm_neg])
    ⟨s, hs, by rw [inner_neg_right, h1, Real.cos_sub_pi, mul_neg],
      by rw [PiLp.neg_apply, h2, Real.sin_sub_pi, mul_neg]⟩ (by rw [neg_smul_neg, hp])
  exact ⟨-Complex.arg w, by rwa [abs_neg], k, by linarith⟩

end KnotContact.Thin
