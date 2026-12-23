/-
Levels valid for all balls near one ball whose only bad level has its pair split.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Crossing

/-!
# Balls near a ball with bad levels

At nearby times each tangency is near one of the same sign. Small shifts at finitely many points
raise the nearby tangencies by their amounts and make no others. Levels are valid for a ball whose
tangencies are near those of one ball, with signs, if they separate these and split each pair of
opposite signs on one level.

## Main results

* `HandleCalculus.Gamma4.eventually_near_signs`
* `HandleCalculus.Gamma4.eventually_shift_tangency`
* `HandleCalculus.Gamma4.isValid_of_split`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {t₀ : ℝ}

/-- At nearby times each tangency is near one with its sign. -/
theorem eventually_near_signs (hΦ : IsDiffeoPath Φ)
    (hfin : {x | ∃ τ, IsTangency (Φ t₀ '' unitBall) x τ}.Finite) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝 t₀, ∀ z τ, IsTangency (Φ t '' unitBall) z τ →
      ∃ i τi, IsTangency (Φ t₀ '' unitBall) i τi ∧ dist z i < η ∧ 0 < τi * τ := by
  set T := {x | ∃ τ, IsTangency (Φ t₀ '' unitBall) x τ}
  have hrad : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ η ∧ ∀ i ∈ T, ∃ τi, IsTangency (Φ t₀ '' unitBall) i τi ∧
      ∀ q ∈ ball (t₀, i) r, ∀ υ, IsTangency (Φ q.1 '' unitBall) q.2 υ → 0 < τi * υ := by
    refine (Eventually.mono (nhdsWithin_le_nhds (eventually_lt_nhds hη)) fun r h => h.le).and
      (hfin.eventually_all.2 fun i hi => ?_)
    obtain ⟨τi, hτi⟩ := hi
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_sign_tangency hΦ hτi)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds he)] with r hr
    exact ⟨τi, hτi, fun q hq => hball q (ball_subset_ball hr.le hq)⟩
  obtain ⟨r, ⟨hrη, hrT⟩, hr⟩ := (hrad.and self_mem_nhdsWithin).exists
  filter_upwards [eventually_near_tangency hΦ (isOpen_biUnion fun i (_ : i ∈ T) => isOpen_ball)
    (fun x τ hx => mem_biUnion (show x ∈ T from ⟨τ, hx⟩) (mem_ball_self (ε := r) hr)),
    ball_mem_nhds t₀ hr] with t ht htr z τ hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht z τ hz)
  obtain ⟨τi, hτi, hsign⟩ := hrT i hi
  refine ⟨i, τi, hτi, (mem_ball.1 hzi).trans_le hrη, hsign (t, z) ?_ τ hz⟩
  rw [← ball_prod_same]
  exact ⟨htr, hzi⟩

/-- Small shifts at points holding the tangencies raise those nearby by their amounts. -/
theorem eventually_shift_tangency (hΦ : IsDiffeoPath Φ) {T : Finset (ℂ × ℝ)}
    {V : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hV : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => V q.1 q.2)
    (hVi : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => (V q.1).symm q.2) (hV0 : ∀ p, V 0 p = p)
    {r : ℝ} (hr : 0 < r)
    (hshift : ∀ s : T → ℝ, ‖s‖ ≤ r → ∀ i : T, ∀ p, dist p (i : ℂ × ℝ) ≤ r →
      V s p = (p.1, p.2 + s i))
    (hT : ∀ x τ, IsTangency (Φ t₀ '' unitBall) x τ → x ∈ T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℝ × (T → ℝ) in 𝓝 (t₀, 0), ∀ x τ,
      IsTangency ((Φ q.1).trans (V q.2) '' unitBall) x τ →
        ∃ (i : T) (y : ℂ × ℝ), dist y (i : ℂ × ℝ) < η ∧ IsTangency (Φ q.1 '' unitBall) y τ ∧
          x = (y.1, y.2 + q.2 i) := by
  set e := min η r
  have he : 0 < e := lt_min hη hr
  have hnear := eventually_shifted_tangency_near hΦ V hV hVi hV0 (t₀ := t₀)
    (U := ⋃ i : T, ball (i : ℂ × ℝ) e) (isOpen_iUnion fun i => isOpen_ball)
    fun x τ hx => mem_iUnion.2 ⟨⟨x, hT x τ hx⟩, mem_ball_self he⟩
  have hsmall : ∀ᶠ q : ℝ × (T → ℝ) in 𝓝 (t₀, 0), ‖q.2‖ < r :=
    (continuous_snd.norm.tendsto' (t₀, (0 : T → ℝ)) 0 norm_zero).eventually_lt_const hr
  filter_upwards [hnear, hsmall] with q hq hqr x τ hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hq x τ hx)
  set y := (V q.2).symm x
  have hyr : dist y (i : ℂ × ℝ) < r := (mem_ball.1 hi).trans_le (min_le_right _ _)
  have hxy : x = (y.1, y.2 + q.2 i) := by
    rw [← hshift q.2 hqr.le i y hyr.le, (V q.2).apply_symm_apply]
  refine ⟨i, y, (mem_ball.1 hi).trans_le (min_le_left _ _), ?_, hxy⟩
  rw [image_trans, hxy, show ((y.1, y.2 + q.2 i) : ℂ × ℝ) = y + (0, q.2 i) by
    simp [Prod.ext_iff]] at hx
  refine (isTangency_image_translate ?_).1 hx
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hyr)] with p hp
  rw [hshift q.2 hqr.le i p (mem_ball.1 hp).le]
  simp [Prod.ext_iff]

/-- **Valid levels near a ball with bad levels.** The levels separate the tangencies of `B` by a
margin; each tangency of `B'` is near one of `B` with its sign, and on each level of `B` where
`B'` has tangencies of opposite signs some level lies between them. -/
theorem isValid_of_split {A : Finset ℝ} {B B' : Set (ℂ × ℝ)} {η : ℝ}
    (hmargin : ∀ i τi, IsTangency B i τi → ∀ j τj, IsTangency B j τj → i.2 + η ≤ j.2 - η →
      τi * τj < 0 → ∃ a ∈ A, i.2 + η ≤ a ∧ a ≤ j.2 - η)
    (hreg : ∀ a ∈ A, IsRegularLevel B' a)
    (hdist : ∀ i τi, IsTangency B i τi → ∀ j τj, IsTangency B j τj → i.2 < j.2 →
      i.2 + η ≤ j.2 - η)
    (hnear : ∀ z τ, IsTangency B' z τ →
      ∃ i τi, IsTangency B i τi ∧ 0 < τi * τ ∧ |z.2 - i.2| < η)
    (hpair : ∀ z τ z' τ' i τi j τj, IsTangency B' z τ → IsTangency B' z' τ' →
      IsTangency B i τi → IsTangency B j τj → 0 < τi * τ → 0 < τj * τ' → τ * τ' < 0 →
      |z.2 - i.2| < η → |z'.2 - j.2| < η → i.2 = j.2 → ∃ a ∈ A, a ∈ uIcc z.2 z'.2) :
    IsValid A B' := by
  refine isValid_of_separated hreg fun z τ z' τ' hz hz' hneg => ?_
  obtain ⟨i, τi, hi, hiτ, hzi⟩ := hnear z τ hz
  obtain ⟨j, τj, hj, hjτ, hzj⟩ := hnear z' τ' hz'
  have hij : τi * τj < 0 := by nlinarith [mul_pos hiτ hjτ]
  rcases lt_trichotomy i.2 j.2 with h | h | h
  · obtain ⟨a, ha, h1, h2⟩ := hmargin i τi hi j τj hj (hdist i τi hi j τj hj h) hij
    exact ⟨a, ha, mem_uIcc_of_le (by linarith [(abs_lt.1 hzi).2])
      (by linarith [(abs_lt.1 hzj).1])⟩
  · exact hpair z τ z' τ' i τi j τj hz hz' hi hj hiτ hjτ hneg hzi hzj h
  · obtain ⟨a, ha, h1, h2⟩ := hmargin j τj hj i τi hi (hdist j τj hj i τi hi h)
      (by rwa [mul_comm])
    exact ⟨a, ha, mem_uIcc_of_ge (by linarith [(abs_lt.1 hzj).2])
      (by linarith [(abs_lt.1 hzi).1])⟩

end HandleCalculus.Gamma4

end
