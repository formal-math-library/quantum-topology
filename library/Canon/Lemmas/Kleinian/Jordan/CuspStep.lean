/-
The frontier of a set covered by translates of a compact set and of half-planes at parabolic points.
-/
import Canon.Lemmas.Kleinian.Jordan.FrontierLimit

/-!
# Frontier points of a component with cusps

A Möbius image of the half-plane which misses a point of the plane is moved by the translation by
`1`, above a fixed height, by at most a multiple of the distance to that point.  So if translates
of a compact set and of half-planes at parabolic points of a group cover an invariant open set,
points deep in the translates of the half-planes that tend to a frontier point keep doing so under
many elements of the group, and the frontier consists of accumulation points of loxodromic fixed
points.

## Main results

* `Kleinian.Jordan.norm_sub_translate_le`: the step.
* `Kleinian.Jordan.exists_moved_of_cusps`: the moved points.
* `Kleinian.Jordan.accPt_of_mem_frontier_of_cover`: the frontier.
-/

open Filter Topology Set Complex
open Hyperbolic Kleinian.Uniformisation Kleinian.SubgroupTranslates
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

/-- An affine function without zeros in the half-plane grows with the height. -/
theorem norm_mul_im_le {α β : ℂ} (h : ∀ z : ℂ, 0 < z.im → α * z + β ≠ 0) (u : ℂ) :
    ‖α‖ * u.im ≤ ‖α * u + β‖ := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have hp : (-β / α).im ≤ 0 := by
      by_contra! hp
      exact h _ hp (by field_simp; ring)
    rw [show α * u + β = α * (u - -β / α) by field_simp; ring, norm_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (abs_im_le_norm _)) (norm_nonneg α)
    rw [sub_im]
    exact le_trans (by linarith) (le_abs_self _)

/-- **The step of a Möbius map along a translation**: if the image of the half-plane misses `∞`
and `x`, then at height `Y` the translation by `1` moves it by a multiple of the distance to
`x`. -/
theorem norm_sub_translate_le {g : SL(2, ℂ)} {x : ℂ} {Y : ℝ} (hY : 0 < Y)
    (hden : ∀ z : ℂ, 0 < z.im → g 1 0 * z + g 1 1 ≠ 0)
    (hx : ∀ z : ℂ, 0 < z.im → (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) ≠ x) {u : ℂ}
    (hu : Y ≤ u.im) :
    ‖(g 0 0 * (u + 1) + g 0 1) / (g 1 0 * (u + 1) + g 1 1) -
        (g 0 0 * u + g 0 1) / (g 1 0 * u + g 1 1)‖ ≤
      (1 / Y ^ 2 + 2 / Y) * ‖x - (g 0 0 * u + g 0 1) / (g 1 0 * u + g 1 1)‖ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hu0 : 0 < u.im := hY.trans_le hu
  have hu1 : 0 < (u + 1).im := by simpa using hu0
  set α := x * g 1 0 - g 0 0
  set β := x * g 1 1 - g 0 1
  have hα : ∀ z : ℂ, 0 < z.im → α * z + β ≠ 0 := fun z hz e => hx z hz (by
    rw [div_eq_iff (hden z hz)]
    simp only [α, β] at e
    linear_combination -e)
  set a := α * u + β with ha
  set b := g 1 0 * (u + 1) + g 1 1 with hb
  have key : α * b - g 1 0 * a = α * g 1 0 - 1 := by
    simp only [a, b, α, β]; linear_combination -hdet
  have hA : ‖α‖ ≤ ‖a‖ / Y := by
    rw [le_div_iff₀ hY]
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans (norm_mul_im_le hα u)
  have hB : ‖g 1 0‖ ≤ ‖b‖ / Y := by
    rw [le_div_iff₀ hY]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (norm_mul_im_le hden (u + 1))
    simpa using hu
  have hone : 1 ≤ (1 / Y ^ 2 + 2 / Y) * (‖a‖ * ‖b‖) := by
    have h1 : (1 : ℝ) ≤ ‖α‖ * ‖g 1 0‖ + ‖α‖ * ‖b‖ + ‖g 1 0‖ * ‖a‖ := by
      calc (1 : ℝ) = ‖α * g 1 0 - (α * b - g 1 0 * a)‖ := by rw [key, sub_sub_cancel, norm_one]
        _ ≤ ‖α * g 1 0‖ + (‖α * b‖ + ‖g 1 0 * a‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        _ = _ := by rw [norm_mul, norm_mul, norm_mul, add_assoc]
    calc (1 : ℝ) ≤ ‖a‖ / Y * (‖b‖ / Y) + ‖a‖ / Y * ‖b‖ + ‖b‖ / Y * ‖a‖ := by
          refine h1.trans ?_
          gcongr
      _ = _ := by field_simp; ring
  have hd0 := hden u hu0
  have hd1 := hden (u + 1) hu1
  rw [show (g 0 0 * (u + 1) + g 0 1) / b - (g 0 0 * u + g 0 1) / (g 1 0 * u + g 1 1) =
      1 / (b * (g 1 0 * u + g 1 1)) by
      rw [div_sub_div _ _ hd1 hd0]
      congr 1
      linear_combination hdet,
    show x - (g 0 0 * u + g 0 1) / (g 1 0 * u + g 1 1) = a / (g 1 0 * u + g 1 1) by
      rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0, ha]
      simp only [α, β]
      ring]
  have hb0 : (0 : ℝ) < ‖b‖ := norm_pos_iff.2 hd1
  have hc0 : (0 : ℝ) < ‖g 1 0 * u + g 1 1‖ := norm_pos_iff.2 hd0
  rw [norm_div, norm_div, norm_one, norm_mul, div_le_iff₀ (mul_pos hb0 hc0)]
  refine hone.trans (le_of_eq ?_)
  field_simp

/-- **Points deep in cusps stay near under many elements**: a sequence in the translates of the
half-planes that tends to a point outside tends to it after any fixed number of parabolic steps. -/
theorem exists_moved_of_cusps {H : Subgroup SL(2, ℂ)} {U : Set (OnePoint ℂ)}
    (hout : Uᶜ.Nontrivial) (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ U ↔ x ∈ U) {κ : Type*}
    (M τ : κ → SL(2, ℂ)) {Y : ℝ} (hY : 0 < Y)
    (hτ : ∀ j, τ j ∈ H ∧ ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
      moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ))
    (hMU : ∀ j (z : ℂ), 0 < z.im → moebiusAtInfinity (M j) z ∈ U) {x : OnePoint ℂ} (hxU : x ∉ U)
    {w : ℕ → OnePoint ℂ} (hw : ∀ n, ∃ h ∈ H, ∃ j, ∃ z : ℂ, Y ≤ z.im ∧
      moebiusAtInfinity h (w n) = moebiusAtInfinity (M j) z) (hwx : Tendsto w atTop (𝓝 x)) :
    ∃ e : ℕ → ℕ → SL(2, ℂ), (∀ n, Function.Injective fun k => e k n) ∧ (∀ k n, e k n ∈ H) ∧
      ∀ k, Tendsto (fun n => moebiusAtInfinity (e k n) (w n)) atTop (𝓝 x) := by
  choose h hh j u hu he using hw
  have hpow : ∀ (i : κ) (k : ℕ) (z : ℂ), moebiusAtInfinity (τ i ^ k) (moebiusAtInfinity (M i) z) =
      moebiusAtInfinity (M i) ((z + k : ℂ) : OnePoint ℂ) := by
    intro i k
    induction k with
    | zero => simp [moebiusAtInfinity_one]
    | succ k ih =>
      intro z
      rw [pow_succ, moebiusAtInfinity_mul, (hτ i).2, ih]
      push_cast
      ring_nf
  -- a chart with an omitted point at infinity
  obtain ⟨y, hyU, hyx⟩ := hout.exists_ne x
  obtain ⟨A, hA⟩ := exists_moebiusAtInfinity_infty_eq y
  change moebiusAtInfinity A ∞ = y at hA
  have hAA : ∀ p, moebiusAtInfinity A (moebiusAtInfinity A⁻¹ p) = p := fun p => by
    rw [← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  obtain ⟨x', hx'⟩ := OnePoint.ne_infty_iff_exists.1 fun e : moebiusAtInfinity A⁻¹ x = ∞ =>
    hyx (by rw [← hA, ← e, hAA])
  set g : ℕ → SL(2, ℂ) := fun n => A⁻¹ * ((h n)⁻¹ * M (j n))
  have hg : ∀ n (z : ℂ), moebiusAtInfinity (h n)⁻¹ (moebiusAtInfinity (M (j n)) z) =
      moebiusAtInfinity A (moebiusAtInfinity (g n) z) := fun n z => by
    simp only [g, moebiusAtInfinity_mul, hAA]
  have hmem : ∀ n (z : ℂ), 0 < z.im → moebiusAtInfinity A (moebiusAtInfinity (g n) z) ∈ U :=
    fun n z hz => hg n z ▸ (hinv _ (inv_mem (hh n)) _).2 (hMU _ z hz)
  have hden : ∀ n (z : ℂ), 0 < z.im → g n 1 0 * z + g n 1 1 ≠ 0 := fun n z hz e => hyU (by
    have := hmem n z hz
    rwa [moebiusAtInfinity_coe_pole e, hA] at this)
  set F : ℕ → ℂ → ℂ := fun n z => (g n 0 0 * z + g n 0 1) / (g n 1 0 * z + g n 1 1)
  have hgF : ∀ n (z : ℂ), 0 < z.im → moebiusAtInfinity (g n) z = (F n z : OnePoint ℂ) :=
    fun n z hz => moebiusAtInfinity_coe_div (hden n z hz)
  have hFx : ∀ n (z : ℂ), 0 < z.im → F n z ≠ x' := fun n z hz e => hxU (by
    have := hmem n z hz
    rwa [hgF n z hz, e, hx', hAA] at this)
  set C := 1 / Y ^ 2 + 2 / Y
  have him : ∀ n (k : ℕ), Y ≤ (u n + k).im := fun n k => by simpa using hu n
  have hle : ∀ n (k : ℕ), ‖F n (u n + k) - x'‖ ≤ (1 + C) ^ k * ‖F n (u n) - x'‖ := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := norm_sub_translate_le hY (hden n) (hFx n) (him n k)
      have e : u n + ((k + 1 : ℕ) : ℂ) = u n + k + 1 := by push_cast; ring
      rw [e]
      calc ‖F n (u n + k + 1) - x'‖
          ≤ ‖F n (u n + k + 1) - F n (u n + k)‖ + ‖F n (u n + k) - x'‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * ‖x' - F n (u n + k)‖ + ‖F n (u n + k) - x'‖ := by gcongr
        _ = (1 + C) * ‖F n (u n + k) - x'‖ := by rw [norm_sub_rev x']; ring
        _ ≤ (1 + C) * ((1 + C) ^ k * ‖F n (u n) - x'‖) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
  have hw' : ∀ n, moebiusAtInfinity A⁻¹ (w n) = (F n (u n) : OnePoint ℂ) := fun n => by
    have e := congrArg (moebiusAtInfinity (h n)⁻¹) (he n)
    rw [moebiusAtInfinity_inv_apply, hg] at e
    rw [e, moebiusAtInfinity_inv_apply, hgF n _ (hY.trans_le (hu n))]
  have hF0 : Tendsto (fun n => F n (u n)) atTop (𝓝 x') := by
    have h1 := ((Deformation.moebiusHomeomorph A⁻¹).continuous.tendsto x).comp hwx
    simp only [Function.comp_def, Deformation.moebiusHomeomorph_apply, hw', ← hx'] at h1
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h1
  refine ⟨fun k n => (h n)⁻¹ * τ (j n) ^ k * h n, fun n k l e => ?_,
    fun k n => mul_mem (mul_mem (inv_mem (hh n)) (pow_mem (hτ _).1 _)) (hh n), fun k => ?_⟩
  · have e' : τ (j n) ^ k = τ (j n) ^ l := mul_left_cancel (mul_right_cancel e)
    have := congrArg (moebiusAtInfinity · (moebiusAtInfinity (M (j n)) ((0 : ℂ) : OnePoint ℂ))) e'
    simp only [hpow, zero_add] at this
    exact Nat.cast_injective
      (OnePoint.coe_injective ((Deformation.moebiusHomeomorph (M (j n))).injective this))
  · have hk : Tendsto (fun n => F n (u n + k)) atTop (𝓝 x') := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hF0 ⊢
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => hle n k) ?_
      simpa using hF0.const_mul ((1 + C) ^ k)
    have h2 := ((Deformation.moebiusHomeomorph A).continuous.tendsto (x' : OnePoint ℂ)).comp
      ((OnePoint.continuous_coe.tendsto x').comp hk)
    rw [Deformation.moebiusHomeomorph_apply, hx', hAA] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, Deformation.moebiusHomeomorph_apply, moebiusAtInfinity_mul,
      he n, hpow]
    rw [hg, hgF n _ (hY.trans_le (him n k))]

/-- **The frontier of a set covered by a compact set and cusps.** -/
theorem accPt_of_mem_frontier_of_cover {H : Subgroup SL(2, ℂ)} [DiscreteTopology H]
    (hH : ∀ u v, ∃ h ∈ H, moebiusAtInfinity h u ∉ ({u, v} : Set (OnePoint ℂ)) ∨
      moebiusAtInfinity h v ∉ ({u, v} : Set (OnePoint ℂ)))
    (hne : (loxodromicPoints H).Nonempty) {U K : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hout : Uᶜ.Nontrivial) (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ U ↔ x ∈ U)
    (hK : IsCompact K) (hKU : K ⊆ U) {κ : Type*} (M τ : κ → SL(2, ℂ)) {Y : ℝ} (hY : 0 < Y)
    (hτ : ∀ j, τ j ∈ H ∧ ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
      moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ))
    (hMU : ∀ j (z : ℂ), 0 < z.im → moebiusAtInfinity (M j) z ∈ U)
    (hcover : ∀ w ∈ U, ∃ h ∈ H, moebiusAtInfinity h w ∈ K ∨
      ∃ j, ∃ z : ℂ, Y ≤ z.im ∧ moebiusAtInfinity h w = moebiusAtInfinity (M j) z)
    {x : OnePoint ℂ} (hx : x ∈ frontier U) : AccPt x (𝓟 (loxodromicPoints H)) := by
  set D : Set (OnePoint ℂ) := {w | ∃ h ∈ H, ∃ j, ∃ z : ℂ, Y ≤ z.im ∧
    moebiusAtInfinity h w = moebiusAtInfinity (M j) z}
  refine accPt_of_mem_frontier (D := D) hH hne hU hout hinv hK hKU (fun w hw => ?_)
    (fun x hxU w hw hwx => exists_moved_of_cusps hout hinv M τ hY hτ hMU hxU hw hwx) hx
  · obtain ⟨h, hh, hc | hc⟩ := hcover w hw
    · exact Or.inl ⟨h⁻¹, inv_mem hh, _, hc, moebiusAtInfinity_inv_apply h w⟩
    · exact Or.inr ⟨h, hh, hc⟩

end Kleinian.Jordan

end
