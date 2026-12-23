/-
A small left-capped representative of a knot, in the coordinates of a chart around the circle.
-/
import Canon.Lemmas.Knot.ConnectedSumUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A small left-capped representative in chart coordinates

Every knot of `ℝ³` is isotopic to a left-capped knot that runs along the unit circle
`t ↦ (cos t, sin t, 0)` outside an arbitrarily short window `|t| < δ₀` of parameters and stays
arbitrarily close to the point `(1, 0, 0)` inside it.  Such a knot is written in the coordinates
`(s, y, z) ↦ (cos s + y, sin s, z)` around the circle as `t ↦ (σ t, η t, ζ t)`, where `σ t = t`
and `η t = ζ t = 0` outside the window (`Knot.SumConcordance.exists_isotopic_chartForm`).

The knot is obtained from a right-capped representative by a Möbius map `Knot.SumUnique.push l`
with `l` close to `1`, which fixes the unit circle and moves the half-space `x ≤ 0` into a small
ball around `(-1, 0, 0)`, followed by the half turn `Knot.Link.swapSides`.  The coordinate `σ` is
`t + B (cos t) (arcsin y - arcsin (sin t))` for the second coordinate `y` of the knot and a smooth
step `B`.
-/

open scoped ContDiff Manifold

namespace Knot

namespace SumConcordance

open SumUnique

/-- The Möbius map `push l` contracts towards the point `(-1, 0, 0)`: the squared distance from
`push l v` to `(-1, 0, 0)` is that of `v`, times `(1 - l) ^ 2`, divided by `den l v`. -/
theorem push_add_sq {l : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : den l v ≠ 0) :
    (push l v 0 + 1) ^ 2 + push l v 1 ^ 2 + push l v 2 ^ 2 =
      (1 - l) ^ 2 * ((v 0 + 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2) / den l v := by
  have hD : den l v = 1 - 2 * l * v 0 + l ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := rfl
  rw [push_apply_zero, push_apply_one, push_apply_two]
  field_simp
  rw [hD]
  ring

/-- Where the cosine is positive, `arcsin (sin t)` differs from `t` by a multiple of `2π`. -/
theorem exists_arcsin_sin_eq {t : ℝ} (ht : 0 < Real.cos t) :
    ∃ n : ℤ, Real.arcsin (Real.sin t) = t - n * (2 * Real.pi) := by
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos t (-Real.pi)
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul] at hn
  have hcos : Real.cos (t - n * (2 * Real.pi)) = Real.cos t := Real.cos_sub_int_mul_two_pi t n
  have hsin : Real.sin (t - n * (2 * Real.pi)) = Real.sin t := Real.sin_sub_int_mul_two_pi t n
  rw [← hsin]
  rw [← hcos] at ht
  obtain ⟨h1, h2⟩ := hn
  have h3 : -(Real.pi / 2) < t - n * (2 * Real.pi) := by
    by_contra hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := -(t - n * (2 * Real.pi))) (by linarith) (by linarith)
    rw [Real.cos_neg] at this
    linarith
  have h4 : t - n * (2 * Real.pi) < Real.pi / 2 := by
    by_contra hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := t - n * (2 * Real.pi)) (by linarith) (by linarith)
    linarith
  exact Real.arcsin_sin h3.le h4.le

/-- There are parameters `l < 1` so close to `1` that the reparametrisation `angle l` moves the
parameters with `cos s > -c₀` to parameters with cosine above `c`, and that `(1 - l) ^ 2` is
small against a given bound. -/
theorem exists_push_parameter_near {c c₀ C ρ : ℝ} (hc : c < 0) (hc₀ : c₀ < 1) (hρ : 0 < ρ) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ (1 - l) ^ 2 * C < ρ ∧
      ∀ s, -c₀ < Real.cos s → c < Real.cos (angle l s) := by
  have e0 : ∀ᶠ l : ℝ in nhds 1, 0 < l :=
    continuousAt_const.eventually_lt continuousAt_id (by norm_num)
  have e1 : ∀ᶠ l : ℝ in nhds 1, (c₀ + c) * (1 + l ^ 2) < 2 * l * (1 + c₀ * c) := by
    have c1 : Continuous fun l : ℝ => (c₀ + c) * (1 + l ^ 2) := by fun_prop
    have c2 : Continuous fun l : ℝ => 2 * l * (1 + c₀ * c) := by fun_prop
    refine c1.continuousAt.eventually_lt c2.continuousAt ?_
    nlinarith [mul_pos (sub_pos.2 hc₀) (sub_pos.2 (lt_trans hc one_pos))]
  have e2 : ∀ᶠ l : ℝ in nhds 1, (1 - l) ^ 2 * C < ρ := by
    have c1 : Continuous fun l : ℝ => (1 - l) ^ 2 * C := by fun_prop
    exact c1.continuousAt.eventually_lt continuousAt_const (by norm_num; exact hρ)
  have e : ∀ᶠ l : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < l ∧ l < 1 ∧
      (c₀ + c) * (1 + l ^ 2) < 2 * l * (1 + c₀ * c) ∧ (1 - l) ^ 2 * C < ρ := by
    filter_upwards [nhdsWithin_le_nhds e0, nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2,
      self_mem_nhdsWithin] with l h0 h1 h2 h3
    exact ⟨h0, h3, h1, h2⟩
  obtain ⟨l, hl0, hl1, h1, h2⟩ := e.exists
  refine ⟨l, hl0, hl1, h2, fun s hs => ?_⟩
  have habs : |l| < 1 := abs_lt.2 ⟨by linarith, hl1⟩
  rw [cos_angle habs, lt_div_iff₀ (one_add_two_mul_cos_add_sq_pos habs s)]
  have hA : 0 < 1 + l ^ 2 - 2 * l * c := by nlinarith [mul_pos hl0 (neg_pos.2 hc)]
  nlinarith [mul_pos (sub_pos.2 hs) hA]

/-- **A small left-capped representative in chart coordinates.**  For `0 < δ < π / 2` and
`r > 0`, every knot `K` of `ℝ³` is isotopic to a left-capped knot of the form
`t ↦ (cos (σ t) + η t, sin (σ t), ζ t)` with smooth functions `σ`, `η`, `ζ` such that `σ - id`,
`η`, `ζ` are `2π`-periodic, `σ t = t` and `η t = ζ t = 0` where `cos t < cos δ₀` for some
`0 < δ₀ < δ`, and `|σ t| < δ`, `|η t| < r`, `|ζ t| < r` for `|t| < δ`. -/
theorem exists_isotopic_chartForm
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {δ r : ℝ}
    (hδ : 0 < δ) (hδ2 : δ < Real.pi / 2) (hr : 0 < r) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (σ η ζ : ℝ → ℝ)
      (δ₀ : ℝ), k.IsotopicB K ∧ IsLeftCapped (k 0) ∧ 0 < δ₀ ∧ δ₀ < δ ∧
      ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ ζ ∧
      (∀ t, σ (t + 2 * Real.pi) = σ t + 2 * Real.pi) ∧ (∀ t, η (t + 2 * Real.pi) = η t) ∧
      (∀ t, ζ (t + 2 * Real.pi) = ζ t) ∧
      (∀ t, k 0 t = !₂[Real.cos (σ t) + η t, Real.sin (σ t), ζ t]) ∧
      (∀ t, Real.cos t < Real.cos δ₀ → σ t = t ∧ η t = 0 ∧ ζ t = 0) ∧
      ∀ t, |t| < δ → |σ t| < δ ∧ |η t| < r ∧ |ζ t| < r := by
  obtain ⟨k₁, hk₁K, hk₁⟩ := exists_isotopic_isRightCapped K
  obtain ⟨c, hc, hcap, hrest⟩ := id hk₁
  -- a bound for the squared distance from the knot to the point `(-1, 0, 0)`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s, (k₁ 0 s 0 + 1) ^ 2 + k₁ 0 s 1 ^ 2 + k₁ 0 s 2 ^ 2 ≤ C := by
    have hcont : Continuous fun s => (k₁ 0 s 0 + 1) ^ 2 + k₁ 0 s 1 ^ 2 + k₁ 0 s 2 ^ 2 := by
      have h := contDiff_euclidean.1 (k₁.contDiff 0)
      exact ((((h 0).continuous.add continuous_const).pow 2).add ((h 1).continuous.pow 2)).add
        ((h 2).continuous.pow 2)
    have hper : Function.Periodic
        (fun s => (k₁ 0 s 0 + 1) ^ 2 + k₁ 0 s 1 ^ 2 + k₁ 0 s 2 ^ 2) (2 * Real.pi) := by
      intro s
      simp only [k₁.periodic 0 s]
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (hper.isBounded_of_continuous Real.two_pi_pos.ne' hcont)
    exact ⟨C, fun s => (le_abs_self _).trans (hC _ ⟨s, rfl⟩)⟩
  -- the constants
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max (Real.cos (δ / 2)) (1 / 2) := ⟨_, rfl⟩
  have hc₀1 : c₀ < 1 := by
    rw [hc₀]
    refine max_lt ?_ (by norm_num)
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith : δ / 2 ≤ Real.pi / 2)
      (by linarith : (0 : ℝ) < δ / 2)
    rwa [Real.cos_zero] at this
  have hc₀2 : (1 : ℝ) / 2 ≤ c₀ := hc₀ ▸ le_max_right _ _
  have hc₀δ : Real.cos (δ / 2) ≤ c₀ := hc₀ ▸ le_max_left _ _
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (min (r / 2) (Real.sin δ)) (1 / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min (lt_min (by linarith) hsinδ) (by norm_num)
  have hρr : ρ ≤ r / 2 := hρ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ Real.sin δ := hρ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρ2 : ρ ≤ 1 / 2 := hρ ▸ min_le_right _ _
  obtain ⟨l, hl0, hl1, hlC, hlc⟩ :=
    exists_push_parameter_near (C := C) hc hc₀1 (pow_pos hρ0 2)
  have habs : |l| < 1 := abs_lt.2 ⟨by linarith, hl1⟩
  -- the pushed knot, as a link
  have hpush : CapIsotopic (k₁ 0) (fun t => push l (k₁ 0 (angle l t))) :=
    capIsotopic_push k₁ hk₁ hl0.le hl1
  have hpushcap : IsRightCapped fun t => push l (k₁ 0 (angle l t)) := by
    obtain ⟨Γ, c', hc', -, -, -, -, hcapΓ, hrestΓ, -, h1⟩ := hpush
    rw [← h1]
    exact ⟨c', hc', fun t ht => hcapΓ 1 t ht, fun t ht => hrestΓ 1 t ht⟩
  obtain ⟨S, hS, hk₁S⟩ := hpush.exists_sum unknot k₁ isLeftCapped_unknotCurve (fun t => by
    split_ifs with h
    · rfl
    · exact hcap t (by linarith))
  have hS' : ∀ t, S 0 t = push l (k₁ 0 (angle l t)) := by
    intro t
    rw [hS]
    split_ifs with h
    · rfl
    · have h1 : c < Real.cos (angle l t) :=
        lt_of_lt_of_le (by linarith) (cos_le_cos_angle hl0.le hl1 t)
      rw [hcap _ h1]
      exact (push_unknotCurve_angle habs t).symm
  have hSK : S.swapSides.IsotopicB K := (S.isotopic_swapSides.trans hk₁S.symm).trans hk₁K
  have hk : ∀ t, S.swapSides 0 t = rotZ Real.pi (push l (k₁ 0 (angle l (t + Real.pi)))) :=
    fun t => by rw [Link.swapSides_apply, hS']
  have hleft : IsLeftCapped (S.swapSides 0) := by
    have h := hpushcap.swap
    have e : S.swapSides 0 = fun t => rotZ Real.pi (push l (k₁ 0 (angle l (t + Real.pi)))) :=
      funext hk
    rw [e]
    exact h
  -- the knot runs along the circle or stays close to the point `(1, 0, 0)`
  have hF : ∀ t, S.swapSides 0 t = unknotCurve t ∨ (c₀ ≤ Real.cos t ∧
      |S.swapSides 0 t 0 - 1| < ρ ∧ |S.swapSides 0 t 1| < ρ ∧ |S.swapSides 0 t 2| < ρ) := by
    intro t
    by_cases h : c < Real.cos (angle l (t + Real.pi))
    · left
      rw [hk, hcap _ h]
      have h1 := push_unknotCurve_angle habs (t + Real.pi)
      rw [show (!₂[Real.cos (angle l (t + Real.pi)), Real.sin (angle l (t + Real.pi)), 0] :
        EuclideanSpace ℝ (Fin 3)) = unknotCurve (angle l (t + Real.pi)) from rfl, h1]
      exact rotZ_pi_circle t
    · right
      rw [not_lt] at h
      refine ⟨?_, ?_⟩
      · by_contra hcon
        rw [not_le] at hcon
        exact absurd (hlc (t + Real.pi) (by rw [Real.cos_add_pi]; linarith)) (not_lt.2 h)
      · obtain ⟨v, hv⟩ : ∃ v, v = k₁ 0 (angle l (t + Real.pi)) := ⟨_, rfl⟩
        have hv0 : v 0 < 0 := hv ▸ hrest _ (by linarith)
        have hD : 1 ≤ den l v := by
          have h1 : 0 ≤ l * -v 0 := mul_nonneg hl0.le (by linarith)
          have h2 : 0 ≤ l ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by positivity
          unfold den
          linarith
        have hsum : (push l v 0 + 1) ^ 2 + push l v 1 ^ 2 + push l v 2 ^ 2 < ρ ^ 2 := by
          rw [push_add_sq (by linarith)]
          have h1 : 0 ≤ (1 - l) ^ 2 * ((v 0 + 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by positivity
          have h2 : (1 - l) ^ 2 * ((v 0 + 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ (1 - l) ^ 2 * C :=
            mul_le_mul_of_nonneg_left (hv ▸ hC _) (sq_nonneg _)
          exact lt_of_le_of_lt ((div_le_self h1 hD).trans h2) hlC
        have e : S.swapSides 0 t = !₂[-push l v 0, -push l v 1, push l v 2] := by
          rw [hk, ← hv, rotZ_pi]
        have e0 : S.swapSides 0 t 0 - 1 = -(push l v 0 + 1) := by
          rw [e]
          simp only [Fin.isValue, Matrix.cons_val_zero]
          ring
        have e1 : S.swapSides 0 t 1 = -push l v 1 := by
          rw [e]
          rfl
        have e2 : S.swapSides 0 t 2 = push l v 2 := by
          rw [e]
          rfl
        have p0 := sq_nonneg (push l v 0 + 1)
        have p1 := sq_nonneg (push l v 1)
        have p2 := sq_nonneg (push l v 2)
        rw [e0, e1, e2, abs_neg, abs_neg]
        exact ⟨abs_lt_of_sq_lt_sq (by linarith) hρ0.le, abs_lt_of_sq_lt_sq (by linarith) hρ0.le,
          abs_lt_of_sq_lt_sq (by linarith) hρ0.le⟩
  -- the chart coordinates
  obtain ⟨k, hkdef⟩ : ∃ k, k = S.swapSides := ⟨_, rfl⟩
  rw [← hkdef] at hSK hleft hF
  have hsin1 : ∀ t, 0 < Real.cos t → |Real.sin t| < 1 := by
    intro t ht
    rw [abs_lt]
    constructor <;> nlinarith [Real.sin_sq_add_cos_sq t]
  have hY1 : ∀ t, 0 < Real.cos t → |k 0 t 1| < 1 := by
    intro t ht
    rcases hF t with h | ⟨-, -, h, -⟩
    · rw [h]
      exact hsin1 t ht
    · linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = fun t => t + Real.smoothTransition (4 * Real.cos t - 1) *
      (Real.arcsin (k 0 t 1) - Real.arcsin (Real.sin t)) := ⟨_, rfl⟩
  have hσcirc : ∀ t, k 0 t = unknotCurve t → σ t = t := by
    intro t h
    have h1 : k 0 t 1 = Real.sin t := by
      rw [h]
      rfl
    simp only [hσ, h1, sub_self, mul_zero, add_zero]
  have hσknot : ∀ t, c₀ ≤ Real.cos t →
      σ t = t + (Real.arcsin (k 0 t 1) - Real.arcsin (Real.sin t)) := by
    intro t h
    have h1 : Real.smoothTransition (4 * Real.cos t - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [hσ, h1, one_mul]
  have hsinσ : ∀ t, Real.sin (σ t) = k 0 t 1 := by
    intro t
    rcases hF t with h | ⟨h0, -, h1, -⟩
    · rw [hσcirc t h, h]
      rfl
    · obtain ⟨n, hn⟩ := exists_arcsin_sin_eq (lt_of_lt_of_le (by norm_num) (hc₀2.trans h0))
      have e : t + (Real.arcsin (k 0 t 1) - (t - n * (2 * Real.pi))) =
          Real.arcsin (k 0 t 1) + n * (2 * Real.pi) := by ring
      rw [hσknot t h0, hn, e, Real.sin_add_int_mul_two_pi,
        Real.sin_arcsin (by linarith [(abs_lt.1 h1).1]) (by linarith [(abs_lt.1 h1).2])]
  have hσper : ∀ t, σ (t + 2 * Real.pi) = σ t + 2 * Real.pi := by
    intro t
    simp only [hσ, k.periodic 0 t, Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  have hσs : ContDiff ℝ ∞ σ := by
    have hk1 : ContDiff ℝ ∞ fun t => k 0 t 1 := contDiff_euclidean.1 (k.contDiff 0) 1
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 0 < Real.cos t
    · have hY := abs_lt.1 (hY1 t ht)
      have hs := abs_lt.1 (hsin1 t ht)
      have h1 : ContDiffAt ℝ ∞ (fun t => Real.arcsin (k 0 t 1)) t :=
        (Real.contDiffAt_arcsin (by linarith) (by linarith)).comp t hk1.contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun t => Real.arcsin (Real.sin t)) t :=
        (Real.contDiffAt_arcsin (by linarith) (by linarith)).comp t Real.contDiff_sin.contDiffAt
      have h3 : ContDiffAt ℝ ∞ (fun t => Real.smoothTransition (4 * Real.cos t - 1)) t :=
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul Real.contDiff_cos).sub contDiff_const)).contDiffAt
      rw [hσ]
      exact contDiffAt_id.add (h3.mul (h1.sub h2))
    · have hopen : IsOpen {s : ℝ | Real.cos s < 1 / 4} :=
        isOpen_lt Real.continuous_cos continuous_const
      have he : σ =ᶠ[nhds t] id := by
        filter_upwards [hopen.mem_nhds (show Real.cos t < 1 / 4 by linarith)] with s hs
        have h0 : Real.smoothTransition (4 * Real.cos s - 1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith [show Real.cos s < 1 / 4 from hs])
        simp only [hσ, h0, zero_mul, add_zero, id]
      exact contDiffAt_id.congr_of_eventuallyEq he
  refine ⟨k, σ, fun t => k 0 t 0 - Real.cos (σ t), fun t => k 0 t 2, δ / 2, hSK, hleft,
    by linarith, by linarith, hσs,
    (contDiff_euclidean.1 (k.contDiff 0) 0).sub (Real.contDiff_cos.comp hσs),
    contDiff_euclidean.1 (k.contDiff 0) 2, hσper, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · show k 0 (t + 2 * Real.pi) 0 - Real.cos (σ (t + 2 * Real.pi)) = k 0 t 0 - Real.cos (σ t)
    rw [hσper, k.periodic 0 t, Real.cos_add_two_pi]
  · show k 0 (t + 2 * Real.pi) 2 = k 0 t 2
    rw [k.periodic 0 t]
  · ext i
    fin_cases i
    · show k 0 t 0 = Real.cos (σ t) + (k 0 t 0 - Real.cos (σ t))
      ring
    · exact (hsinσ t).symm
    · rfl
  · have hcirc : k 0 t = unknotCurve t :=
      (hF t).resolve_right fun h => absurd h.1 (not_le.2 (lt_of_lt_of_le ht hc₀δ))
    refine ⟨hσcirc t hcirc, ?_, ?_⟩
    · show k 0 t 0 - Real.cos (σ t) = 0
      rw [hσcirc t hcirc, hcirc]
      exact sub_self _
    · show k 0 t 2 = 0
      rw [hcirc]
      rfl
  · rcases hF t with h | ⟨h0, hX, hY, hZ⟩
    · have e1 := hσcirc t h
      refine ⟨by rw [e1]; exact ht, ?_, ?_⟩
      · show |k 0 t 0 - Real.cos (σ t)| < r
        rw [e1, h]
        show |Real.cos t - Real.cos t| < r
        rw [sub_self, abs_zero]
        exact hr
      · show |k 0 t 2| < r
        rw [h]
        show |(0 : ℝ)| < r
        rw [abs_zero]
        exact hr
    · have ht' := abs_lt.1 ht
      have hX' := abs_lt.1 hX
      have hY' := abs_lt.1 hY
      have e1 : σ t = Real.arcsin (k 0 t 1) := by
        rw [hσknot t h0, Real.arcsin_sin (by linarith) (by linarith)]
        ring
      have hσlt : Real.arcsin (k 0 t 1) < δ :=
        (Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩).2 (by linarith)
      have hσgt : -δ < Real.arcsin (k 0 t 1) :=
        (Real.lt_arcsin_iff_sin_lt' ⟨by linarith, by linarith⟩).2
          (by rw [Real.sin_neg]; linarith)
      refine ⟨by rw [e1]; exact abs_lt.2 ⟨hσgt, hσlt⟩, ?_, ?_⟩
      · show |k 0 t 0 - Real.cos (σ t)| < r
        rw [e1, Real.cos_arcsin]
        have hY2 : k 0 t 1 ^ 2 < ρ ^ 2 := sq_lt_sq' hY'.1 hY'.2
        have hρ2' : ρ ^ 2 ≤ ρ / 2 := by nlinarith
        have h1 : Real.sqrt (1 - k 0 t 1 ^ 2) ≤ 1 :=
          Real.sqrt_le_one.2 (by linarith [sq_nonneg (k 0 t 1)])
        have h2 : 1 - k 0 t 1 ^ 2 ≤ Real.sqrt (1 - k 0 t 1 ^ 2) :=
          Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (k 0 t 1)])
        rw [abs_lt]
        constructor <;> linarith
      · show |k 0 t 2| < r
        linarith

end SumConcordance

end Knot
