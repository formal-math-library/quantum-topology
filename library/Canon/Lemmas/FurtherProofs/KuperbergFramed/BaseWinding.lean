/-
Winding numbers next to a line with zeros.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle

/-!
# Winding numbers next to a line with zeros

A periodic function of the plane vanishes at the multiples of the period only. Above the real line
it has a continuous angle, which grows by one integer along the period. This integer is known from
the angle along the real line between two zeros, and from the half turn which a multiple of the
function makes around a zero.

## Main results

* `exists_isAngleOn_upper`: the angle above the real line.
-/

open Set Filter Kuperberg
open scoped Topology Real

namespace FurtherProofs.KuperbergFramed

/-- The angle of a quotient. -/
theorem isAngle_of_mul {v w : ℂ} {a b : ℝ} (hvw : IsAngle (v * w).re (v * w).im a)
    (hw : IsAngle w.re w.im b) : IsAngle v.re v.im (a - b) := by
  obtain ⟨r, hr, h1⟩ := isAngle_iff.1 hvw
  obtain ⟨s, hs, h2⟩ := isAngle_iff.1 hw
  refine isAngle_iff.2 ⟨r / s, div_pos hr hs, ?_⟩
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have he := Complex.exp_ne_zero ((2 * π * b : ℝ) * Complex.I)
  rw [h2] at h1
  have h3 : ((2 * π * (a - b) : ℝ) : ℂ) * Complex.I =
      (2 * π * a : ℝ) * Complex.I - (2 * π * b : ℝ) * Complex.I := by
    push_cast
    ring
  rw [h3, Complex.exp_sub, Complex.ofReal_div, div_mul_div_comm, eq_div_iff (mul_ne_zero hs' he)]
  exact h1

/-- A continuous function without zeros on an open convex set has a continuous angle. -/
theorem exists_isAngleOn_convex {D : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D) {x₀ : ℂ}
    (hx₀ : x₀ ∈ D) {f : ℂ → ℂ} (hf : ContinuousOn f D) (h0 : ∀ x ∈ D, f x ≠ 0) :
    ∃ a, IsAngleOn f a D := by
  obtain ⟨a, h1, h2, -⟩ := exists_continuousOn_isAngle hD hDo hf h0 hx₀
    (isAngle_arg_div (h0 x₀ hx₀))
  exact ⟨a, h1, h2⟩

/-- **The angle above the real line** grows by the angle between two zeros less half a turn. -/
theorem exists_isAngleOn_upper {n Z : ℂ → ℂ} (hn : Continuous n)
    (h0 : ∀ z, n z = 0 → ∃ k : ℤ, z = (2 * π * k : ℝ)) (hper : ∀ z, n (z + (2 * π : ℝ)) = n z)
    {ψ : ℝ → ℝ} (hψ : IsAngleOn (fun τ : ℝ => n τ) ψ (Ioo 0 (2 * π))) {ψ₀ ψ₁ : ℝ}
    (hψ₀ : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (hψ₁ : Tendsto ψ (𝓝[<] (2 * π)) (𝓝 ψ₁)) {r : ℝ} (hr : 0 < r)
    (hZ : ∀ᶠ z in 𝓝 0, ContinuousAt Z z) (hZ0 : Z 0 ≠ 0) {a : ℂ → ℝ}
    (ha : IsAngleOn (fun z => n z * Z z) a {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ z.im})
    (ha1 : ∀ x : ℝ, x ∈ Ioo 0 r → |a x| < 1 / 4 ∧ |a (-x) - 1 / 2| < 1 / 4) {w : ℤ}
    (hw : ψ₁ - ψ₀ = w + 1 / 2) :
    ∃ Ψ, IsAngleOn n Ψ {z | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → Ψ (z + (2 * π : ℝ)) = Ψ z + w := by
  have hS : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have hSo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hC : Convex ℝ {z : ℂ | 0 < z.re ∧ z.re < 2 * π} :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)
  have hCo : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 2 * π} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hnS : ∀ z ∈ {z : ℂ | 0 < z.im}, n z ≠ 0 := fun z hz h1 => by
    obtain ⟨k, rfl⟩ := h0 z h1
    exact (lt_irrefl (0 : ℝ)) (by simpa only [mem_ofPred_eq, Complex.ofReal_im] using hz)
  have hnC : ∀ z ∈ {z : ℂ | 0 < z.re ∧ z.re < 2 * π}, n z ≠ 0 := fun z hz h1 => by
    obtain ⟨k, rfl⟩ := h0 z h1
    obtain ⟨h2, h3⟩ := hz
    rw [Complex.ofReal_re] at h2 h3
    have h4 : (0 : ℝ) < k := pos_of_mul_pos_right h2 Real.two_pi_pos.le
    have h5 : (k : ℝ) < 1 := by
      by_contra! h6
      nlinarith [Real.two_pi_pos]
    have h6 : 0 < k := by exact_mod_cast h4
    have h7 : k < 1 := by exact_mod_cast h5
    omega
  obtain ⟨Ψ, hΨ⟩ := exists_isAngleOn_convex hS hSo (x₀ := Complex.I) (by simp) hn.continuousOn hnS
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_isAngleOn_convex hC hCo (x₀ := (π : ℂ))
    (by constructor <;> simp [Real.pi_pos]) hn.continuousOn hnC
  -- the growth along the period
  obtain ⟨v, hv⟩ := hΨ.exists_int ((hΨ.comp (φ := fun z : ℂ => z + (2 * π : ℝ))
    (U := {z | 0 < z.im}) (by fun_prop) fun z hz => by simpa using hz).congr
      fun z _ => (hper z).symm) hS.isPreconnected
  -- the angle of the factor near zero
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hZ.and (hZ.self_of_nhds.eventually_ne hZ0))
  obtain ⟨ζ, hζ⟩ := exists_isAngleOn_convex (convex_ball (0 : ℂ) r') Metric.isOpen_ball
    (Metric.mem_ball_self hr') (fun z hz => (hball z hz).1.continuousWithinAt) fun z hz =>
      (hball z hz).2
  set ρ := min (min r r') π with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hr hr') Real.pi_pos
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρr' : ρ ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
  have hρπ : ρ ≤ π := min_le_right _ _
  have hb : IsAngleOn n (fun z => a z - ζ z) {z | z ≠ 0 ∧ ‖z‖ < ρ ∧ 0 ≤ z.im} := by
    have h1 : ∀ z ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < ρ ∧ 0 ≤ z.im}, z ∈ Metric.ball (0 : ℂ) r' := fun z hz =>
      mem_ball_zero_iff.2 (hz.2.1.trans_le hρr')
    have h2 : ∀ z ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < ρ ∧ 0 ≤ z.im},
        z ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ z.im} := fun z hz => ⟨hz.1, hz.2.1.trans_le hρr, hz.2.2⟩
    exact ⟨(ha.continuousOn.mono h2).sub (hζ.continuousOn.mono h1), fun z hz =>
      isAngle_of_mul (ha.isAngle z (h2 z hz)) (hζ.isAngle z (h1 z hz))⟩
  have hpre : IsPreconnected {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ} := by
    have h1 := (hS.inter (convex_ball (0 : ℂ) ρ)).isPreconnected
    convert h1 using 1
    ext z
    simp
  obtain ⟨k₁, hk₁⟩ := (hb.mono (T := {z : ℂ | 0 < z.im ∧ ‖z‖ < ρ}) fun z hz =>
    ⟨fun h1 => by simp [h1] at hz, hz.2, hz.1.le⟩).exists_int (hΨ.mono fun z hz => hz.1) hpre
  obtain ⟨k₀, hk₀⟩ := (hΨ₀.mono inter_subset_left).exists_int (hΨ.mono inter_subset_right)
    (hC.inter hS).isPreconnected
  obtain ⟨k₂, hk₂⟩ := hψ.exists_int (hΨ₀.comp (φ := fun τ : ℝ => (τ : ℂ)) (U := Ioo 0 (2 * π))
    Complex.continuous_ofReal.continuousOn fun τ hτ => by simpa using hτ) isPreconnected_Ioo
  have hup : ∀ {f : ℂ → ℝ} {U : Set ℂ} {x : ℝ}, ContinuousOn f U → (x : ℂ) ∈ U →
      (∀ᶠ y : ℝ in 𝓝[>] 0, (x : ℂ) + y * Complex.I ∈ U) →
      Tendsto (fun y : ℝ => f (x + y * Complex.I)) (𝓝[>] 0) (𝓝 (f x)) := fun {f U x} hf hx hU => by
    refine (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hU⟩)
    have h1 : Continuous fun y : ℝ => (x : ℂ) + y * Complex.I := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have key : ∀ x ∈ Ioo 0 ρ, (v : ℝ) =
      ψ (2 * π - x) - ψ x - (a (-x : ℝ) - ζ (-x : ℝ) - (a x - ζ x)) := fun x hx => by
    have hsmall : ∀ x' : ℝ, |x'| = x → ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ ‖(x' : ℂ) + y * Complex.I‖ < ρ :=
      fun x' hx' => by
        have h1 : Continuous fun y : ℝ => ‖(x' : ℂ) + y * Complex.I‖ := by fun_prop
        refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
          (h1.continuousAt.eventually_lt_const ?_))
        simpa [hx'] using hx.2
    have hH : ∀ {x' y : ℝ}, 0 < y → ‖(x' : ℂ) + y * Complex.I‖ < ρ →
        (x' : ℂ) + y * Complex.I ∈ {z : ℂ | z ≠ 0 ∧ ‖z‖ < ρ ∧ 0 ≤ z.im} := fun {x' y} hy h => by
      refine ⟨fun h1 => ?_, h, by simpa using hy.le⟩
      have h2 := congrArg Complex.im h1
      simp at h2
      exact hy.ne' h2
    have hC' : ∀ {x' : ℝ}, x' ∈ Ioo 0 (2 * π) → ∀ y : ℝ,
        (x' : ℂ) + y * Complex.I ∈ {z : ℂ | 0 < z.re ∧ z.re < 2 * π} := fun hx' y => by
      simpa using hx'
    have hxπ : x < π := hx.2.trans_le hρπ
    have hx0 : ((-x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hx.1.ne')
    have e1 : Ψ₀ x + k₀ = a x - ζ x + k₁ := by
      have h1 := hsmall x (abs_of_pos hx.1)
      have hxC : x ∈ Ioo 0 (2 * π) := ⟨hx.1, by linarith [Real.pi_pos]⟩
      refine tendsto_nhds_unique_of_eventuallyEq ((hup hΨ₀.continuousOn (by simpa using hxC)
        (.of_forall (hC' hxC))).add_const _) ((hup (f := fun z => a z - ζ z) hb.continuousOn
          ⟨Complex.ofReal_ne_zero.2 hx.1.ne', by simpa [abs_of_pos hx.1] using hx.2, by simp⟩
          (h1.mono fun y hy => hH hy.1 hy.2)).add_const _) (h1.mono fun y hy => ?_)
      have h2 : 0 < ((x : ℂ) + y * Complex.I).im := by simpa using hy.1
      exact (hk₀ _ ⟨hC' hxC y, h2⟩).symm.trans (hk₁ _ ⟨h2, hy.2⟩)
    have e2 : Ψ₀ (2 * π - x : ℝ) + k₀ = a (-x : ℝ) - ζ (-x : ℝ) + (k₁ + v) := by
      have h1 := hsmall (-x) (by rw [abs_neg, abs_of_pos hx.1])
      have hxC : 2 * π - x ∈ Ioo 0 (2 * π) := ⟨by linarith [Real.pi_pos], by linarith [hx.1]⟩
      refine tendsto_nhds_unique_of_eventuallyEq ((hup hΨ₀.continuousOn (by simpa using hxC)
        (.of_forall (hC' hxC))).add_const _) ((hup (f := fun z => a z - ζ z) hb.continuousOn
          ⟨hx0, by simpa [abs_of_pos hx.1] using hx.2, by simp⟩
          (h1.mono fun y hy => hH hy.1 hy.2)).add_const _) (h1.mono fun y hy => ?_)
      have h2 : 0 < (((-x : ℝ) : ℂ) + y * Complex.I).im := by simpa using hy.1
      have h3 : ((2 * π - x : ℝ) : ℂ) + y * Complex.I =
          ((-x : ℝ) : ℂ) + y * Complex.I + (2 * π : ℝ) := by
        push_cast
        ring
      have h4 : 0 < (((2 * π - x : ℝ) : ℂ) + y * Complex.I).im := by simpa using hy.1
      refine (hk₀ _ ⟨hC' hxC y, h4⟩).symm.trans ?_
      rw [h3]
      refine (hv _ h2).trans ?_
      rw [hk₁ _ ⟨h2, hy.2⟩, add_assoc]
    have e3 := hk₂ x ⟨hx.1, by linarith [Real.pi_pos]⟩
    have e4 := hk₂ (2 * π - x) ⟨by linarith [Real.pi_pos], by linarith [hx.1]⟩
    linarith
  have hvw : v = w := by
    have h1 : Tendsto (fun x : ℝ => ψ (2 * π - x)) (𝓝[>] 0) (𝓝 ψ₁) := by
      refine hψ₁.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 : Continuous fun x : ℝ => 2 * π - x := by fun_prop
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx
    have h2 : Tendsto (fun x : ℝ => ζ (-x : ℝ) - ζ x) (𝓝[>] 0) (𝓝 0) := by
      have h3 : ContinuousAt ζ 0 := hζ.continuousOn.continuousAt (Metric.ball_mem_nhds _ hr')
      have h4 : ∀ {q : ℝ → ℝ}, Continuous q → q 0 = 0 →
          Tendsto (fun x : ℝ => ζ (q x)) (𝓝[>] 0) (𝓝 (ζ 0)) := fun {q} hq hq0 => by
        refine h3.tendsto.comp ?_
        simpa [hq0, Function.comp_def] using
          ((Complex.continuous_ofReal.comp hq).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (h4 (q := fun x => -x) continuous_neg neg_zero).sub (h4 continuous_id rfl)
    have hρ' : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
    obtain ⟨x, hx, h3, h4, h5⟩ := (hρ'.and
      ((Metric.tendsto_nhds.1 hψ₀ (1 / 8) (by norm_num)).and
        ((Metric.tendsto_nhds.1 h1 (1 / 8) (by norm_num)).and
          (Metric.tendsto_nhds.1 h2 (1 / 4) (by norm_num))))).exists
    obtain ⟨h6, h7⟩ := ha1 x ⟨hx.1, hx.2.trans_le hρr⟩
    have h8 := key x hx
    rw [Real.dist_eq, abs_lt] at h3 h4 h5
    rw [abs_lt] at h6 h7
    rw [← Complex.ofReal_neg] at h7
    have h9 : |((v - w : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      push_cast
      constructor <;> linarith
    have h10 : v - w = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h9)
    omega
  exact ⟨Ψ, hΨ, fun z hz => by rw [← hvw]; exact hv z hz⟩

end FurtherProofs.KuperbergFramed
