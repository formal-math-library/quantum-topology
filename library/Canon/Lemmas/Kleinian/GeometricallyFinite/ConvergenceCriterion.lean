/-
A criterion for a point at infinity to be conical for a group of Möbius transformations.
-/
import Canon.Lemmas.Kleinian.ConicalNull
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics

/-!
# Conical points as convergence points

A point `z` is conical for `Γ` as soon as a sequence in `Γ` leaving all compact sets carries `z`
to a point `b` and two other points to points different from `b`: the sequence then collapses
everything but `z` to one point `a ≠ b`, and with the image of `∞` near `∞` and that of `z` near
`0` its entries have the sizes that make `z` conical.  Conversely every conical point has
such a sequence.  As this involves the sphere only, a homeomorphism of the sphere which conjugates
one group into another carries conical points to conical points.

## Main results

* `Kleinian.isConical_of_tendsto`: the criterion.
* `Kleinian.IsConical.exists_tendsto`: conical points have such sequences.
* `Kleinian.IsConical.map_homeomorph`: invariance under conjugating homeomorphisms.
-/

open Filter Topology Set OnePoint Hyperbolic Kleinian.Uniformisation
open scoped MatrixGroups

noncomputable section

namespace Kleinian

/-- If homogeneous coordinates represent points tending to `∞`, the second is eventually small
against the first. -/
theorem eventually_div_of_tendsto_spherePoint_infty {u v : ℕ → ℂ}
    (h : Tendsto (fun n => spherePoint (u n) (v n)) atTop (𝓝 ∞))
    (hne : ∀ n, v n = 0 → u n ≠ 0) :
    (∀ᶠ n in atTop, u n ≠ 0) ∧ Tendsto (fun n => v n / u n) atTop (𝓝 0) := by
  have key : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, u n ≠ 0 ∧ ‖v n / u n‖ < ε := fun ε hε => by
    have hs := OnePoint.hasBasis_nhds_infty.tendsto_right_iff.1 h (Metric.closedBall (0 : ℂ) ε⁻¹)
      ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [hs] with n hn
    by_cases hv : v n = 0
    · exact ⟨hne n hv, by simpa [hv] using hε⟩
    rw [spherePoint, if_neg hv] at hn
    have hlt : ε⁻¹ < ‖u n / v n‖ := by
      rcases hn with ⟨w, hw, he⟩ | he
      · simpa [OnePoint.coe_injective he] using hw
      · exact absurd he (OnePoint.coe_ne_infty _)
    have hu : u n ≠ 0 := fun e => by
      simp only [e, zero_div, norm_zero] at hlt
      linarith [inv_pos.2 hε]
    refine ⟨hu, ?_⟩
    rw [norm_div] at hlt ⊢
    rw [lt_div_iff₀ (norm_pos_iff.2 hv), inv_mul_lt_iff₀ hε] at hlt
    rwa [div_lt_iff₀ (norm_pos_iff.2 hu)]
  refine ⟨(key 1 one_pos).mono fun n hn => hn.1, ?_⟩
  exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n hn => by simpa using hn.2

/-- If homogeneous coordinates represent points tending to `0`, the first is eventually small
against the second. -/
theorem eventually_div_of_tendsto_spherePoint_zero {u v : ℕ → ℂ}
    (h : Tendsto (fun n => spherePoint (u n) (v n)) atTop (𝓝 ((0 : ℂ) : OnePoint ℂ))) :
    (∀ᶠ n in atTop, v n ≠ 0) ∧ Tendsto (fun n => u n / v n) atTop (𝓝 0) := by
  rw [OnePoint.nhds_coe_eq] at h
  have hv : ∀ᶠ n in atTop, v n ≠ 0 := by
    filter_upwards [h.eventually_mem (image_mem_map univ_mem)] with n hn h0
    obtain ⟨w, -, hw⟩ := hn
    simp [spherePoint, h0] at hw
  refine ⟨hv, tendsto_def.2 fun s hs => ?_⟩
  filter_upwards [hv, h.eventually_mem (image_mem_map hs)] with n hn hw
  obtain ⟨w, hw, he⟩ := hw
  rw [spherePoint, if_neg hn] at he
  rwa [Set.mem_preimage, ← OnePoint.coe_injective he]

/-- The product with a rescaling. -/
theorem mul_rescale_apply (g : SL(2, ℂ)) (z : ℂ) {r : ℝ} (hr : 0 < r) (i : Fin 2) :
    (g * rescale z r hr) i 0 = g i 0 * (Real.sqrt r : ℂ) ∧
      (g * rescale z r hr) i 1 = (g i 0 * z + g i 1) / (Real.sqrt r : ℂ) := by
  constructor <;>
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [rescale]
  ring

/-- The rescaled entries are eventually bounded when the images of `∞` and of a neighbour of `z`
tend to `∞` and that of `z` to `0`. -/
theorem exists_rescale_bounded {g : ℕ → SL(2, ℂ)} {z : ℂ}
    (hinf : Tendsto (fun n => moebiusAtInfinity (g n) ∞) atTop (𝓝 ∞))
    (hz : Tendsto (fun n => moebiusAtInfinity (g n) (z : OnePoint ℂ)) atTop
      (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    (hz1 : Tendsto (fun n => moebiusAtInfinity (g n) ((z + 1 : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n r, ∃ hr : 0 < r, r < ε ∧ ∀ i j, ‖(g n * rescale z r hr) i j‖ ≤ 2 := by
  set p := fun n => g n 0 0
  set q := fun n => g n 1 0
  set u := fun n => g n 0 0 * z + g n 0 1
  set v := fun n => g n 1 0 * z + g n 1 1
  have hdet : ∀ n, p n * v n - q n * u n = 1 := fun n => by
    have := Kleinian.Deformation.det_entries (g n)
    simp only [p, q, u, v]; linear_combination this
  -- the image of `∞`
  have hi : ∀ n, moebiusAtInfinity (g n) ∞ = spherePoint (p n) (q n) := fun n => by
    rw [moebiusAtInfinity, smul_infty_eq_ite]
    rfl
  simp only [hi] at hinf
  obtain ⟨hp, hqp⟩ := eventually_div_of_tendsto_spherePoint_infty hinf
    fun n h0 h1 => by simpa [h0, h1] using hdet n
  -- the image of `z`
  simp only [moebiusAtInfinity_coe] at hz
  obtain ⟨hv, huv⟩ := eventually_div_of_tendsto_spherePoint_zero (u := u) (v := v) hz
  -- the image of `z + 1`
  have hw : ∀ n, moebiusAtInfinity (g n) ((z + 1 : ℂ) : OnePoint ℂ) =
      spherePoint (u n + p n) (v n + q n) := fun n => by
    rw [moebiusAtInfinity_coe]; congr 1 <;> simp only [u, v, p, q] <;> ring
  simp only [hw] at hz1
  obtain ⟨hs, hη⟩ := eventually_div_of_tendsto_spherePoint_infty hz1 fun n h0 h1 => by
    have : p n * v n - q n * u n = 0 := by linear_combination p n * h0 - q n * h1
    simp [hdet n] at this
  -- `p v → 1` and `v / p → 0`
  have hpv : Tendsto (fun n => p n * v n) atTop (𝓝 1) := by
    have h := (((hqp.mul huv).const_sub (1 : ℂ))).inv₀ (by simp)
    rw [zero_mul, sub_zero, inv_one] at h
    refine h.congr' ?_
    filter_upwards [hp, hv] with n hpn hvn
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    have := hdet n
    field_simp
    linear_combination this
  have hτ : Tendsto (fun n => v n / p n) atTop (𝓝 0) := by
    have h := (hη.sub hqp).div ((hη.mul huv).const_sub (1 : ℂ))
      (show (1 : ℂ) - 0 * 0 ≠ 0 by simp)
    rw [zero_sub, neg_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [hp, hv, hs, ((hη.mul huv).const_sub (1 : ℂ)).eventually_ne (show (1 : ℂ) - 0 * 0 ≠ 0 by simp)]
      with n hpn hvn hsn hne
    rw [Pi.div_apply, div_eq_iff hne]
    field_simp
    ring
  obtain ⟨n, ⟨hpn, hvn⟩, hr, hb, hqn, hun⟩ := ((hp.and hv).and
    ((hτ.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ε by simpa using hε)).and
      ((hpv.norm.eventually_le_const (show ‖(1 : ℂ)‖ < 4 by norm_num)).and
      ((hqp.norm.eventually_le_const (show ‖(0 : ℂ)‖ < 1 by simp)).and
        (huv.norm.eventually_le_const (show ‖(0 : ℂ)‖ < 1 by simp)))))).exists
  set r := ‖v n / p n‖
  have hr0 : 0 < r := norm_pos_iff.2 (div_ne_zero hvn hpn)
  refine ⟨n, r, hr0, hr, ?_⟩
  set s := Real.sqrt r
  have hs0 : 0 < s := Real.sqrt_pos.2 hr0
  have hsq : s ^ 2 = r := Real.sq_sqrt hr0.le
  rw [norm_mul] at hb
  have hpp : 0 < ‖p n‖ := norm_pos_iff.2 hpn
  have hrp : s ^ 2 * ‖p n‖ = ‖v n‖ := by
    rw [hsq]; simp only [r, norm_div]; field_simp
  have h1 : ‖p n‖ * s ≤ 2 := by
    nlinarith [sq_nonneg (‖p n‖ * s - 2), mul_nonneg hpp.le hs0.le, norm_nonneg (v n)]
  have h2 : ‖v n‖ / s = ‖p n‖ * s := by
    rw [div_eq_iff hs0.ne', ← hrp]; ring
  have h3 : ‖q n‖ ≤ ‖p n‖ := by
    rwa [norm_div, div_le_one hpp] at hqn
  have h4 : ‖u n‖ ≤ ‖v n‖ := by
    rwa [norm_div, div_le_one (norm_pos_iff.2 hvn)] at hun
  have hn : ∀ x : ℝ, 0 < x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  intro i j
  fin_cases j <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, (mul_rescale_apply (g n) z hr0 _).1,
      (mul_rescale_apply (g n) z hr0 _).2, norm_mul, norm_div]
  · exact hn s hs0 ▸ h1
  · exact hn s hs0 ▸ le_trans (mul_le_mul_of_nonneg_right h3 hs0.le) h1
  · exact hn s hs0 ▸ le_trans (div_le_div_of_nonneg_right h4 hs0.le) (h2 ▸ h1)
  · exact hn s hs0 ▸ h2 ▸ h1

/-- **The criterion**: `z` is conical for `Γ` when a sequence of `Γ` leaving all compact sets
carries `z` to `b`, and two points to points which stay away from `b`. -/
theorem isConical_of_tendsto {Γ : Subgroup SL(2, ℂ)} {z : ℂ} {g : ℕ → SL(2, ℂ)}
    (hg : ∀ n, g n ∈ Γ) (hesc : Tendsto g atTop (cocompact SL(2, ℂ))) {b : OnePoint ℂ}
    (hz : Tendsto (fun n => moebiusAtInfinity (g n) (z : OnePoint ℂ)) atTop (𝓝 b))
    {x y : OnePoint ℂ} (hxy : x ≠ y) {N : Set (OnePoint ℂ)} (hN : N ∈ 𝓝 b)
    (hx : ∀ᶠ n in atTop, moebiusAtInfinity (g n) x ∉ N)
    (hy : ∀ᶠ n in atTop, moebiusAtInfinity (g n) y ∉ N) : IsConical Γ z := by
  obtain ⟨φ, hφ, a, c, hc, -⟩ := exists_collapsesTo hesc
  have hab : a ≠ b := by
    rintro rfl
    rcases eq_or_ne x c with rfl | hxc
    · obtain ⟨n, h1, h2⟩ := (((hc.tendsto_apply hxy.symm).eventually_mem hN).and
        (hφ.tendsto_atTop.eventually hy)).exists
      exact h2 h1
    · obtain ⟨n, h1, h2⟩ := (((hc.tendsto_apply hxc).eventually_mem hN).and
        (hφ.tendsto_atTop.eventually hx)).exists
      exact h2 h1
  have hzc : (z : OnePoint ℂ) = c := by
    by_contra hne
    exact hab (tendsto_nhds_unique (hc.tendsto_apply hne) (hz.comp hφ.tendsto_atTop))
  obtain ⟨h, hha, hhb⟩ := exists_moebiusAtInfinity_eq hab
  set k := h⁻¹
  have hka : moebiusAtInfinity k a = ∞ := by
    rw [← hha]; exact moebiusAtInfinity_inv_apply _ _
  have hkb : moebiusAtInfinity k b = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← hhb]; exact moebiusAtInfinity_inv_apply _ _
  have hmul : ∀ n w, moebiusAtInfinity (k * g (φ n)) w =
      moebiusAtInfinity k (moebiusAtInfinity (g (φ n)) w) := fun n w => by
    rw [moebiusAtInfinity_mul]
  have hk : ∀ {w d : OnePoint ℂ}, Tendsto (fun n => moebiusAtInfinity (g (φ n)) w) atTop (𝓝 d) →
      Tendsto (fun n => moebiusAtInfinity (k * g (φ n)) w) atTop (𝓝 (moebiusAtInfinity k d)) :=
    fun {w d} H => (((OnePoint.continuous_gl_smul
      (Matrix.SpecialLinearGroup.toGL k)).tendsto d).comp H).congr fun n => (hmul n w).symm
  obtain ⟨C, hC⟩ : ∃ C, ∀ i j, ‖k⁻¹ i j‖ ≤ C :=
    ⟨∑ i, ∑ j, ‖k⁻¹ i j‖, fun i j => (Finset.single_le_sum (f := fun j => ‖k⁻¹ i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖k⁻¹ i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))⟩
  refine ⟨C * 2 + C * 2, fun ε hε => ?_⟩
  have hI := hk (hc.tendsto_apply (hzc ▸ infty_ne_coe z : (∞ : OnePoint ℂ) ≠ c))
  have hZ := hk (hz.comp hφ.tendsto_atTop)
  have hZ1 := hk (hc.tendsto_apply
    (x := ((z + 1 : ℂ) : OnePoint ℂ)) fun e => by simp [← hzc] at e)
  rw [hka] at hI hZ1
  rw [hkb] at hZ
  obtain ⟨n, r, hr, hrε, hb⟩ := exists_rescale_bounded (g := fun n => k * g (φ n)) (z := z)
    hI hZ hZ1 hε
  refine ⟨r, hr, hrε, g (φ n), hg _, fun i j => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  rw [show g (φ n) * rescale z r hr = k⁻¹ * (k * g (φ n) * rescale z r hr) by group,
    Matrix.SpecialLinearGroup.coe_mul k⁻¹, Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_mul (hC _ _) (hb _ _) (norm_nonneg _) hC0

/-- A sequence which carries two different points to one point in the limit leaves all compact
sets. -/
theorem tendsto_cocompact_of_tendsto_same {g : ℕ → SL(2, ℂ)} {x y a : OnePoint ℂ} (hxy : x ≠ y)
    (hx : Tendsto (fun n => moebiusAtInfinity (g n) x) atTop (𝓝 a))
    (hy : Tendsto (fun n => moebiusAtInfinity (g n) y) atTop (𝓝 a)) :
    Tendsto g atTop (cocompact SL(2, ℂ)) := by
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : FirstCountableTopology SL(2, ℂ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  by_contra hfreq
  rw [not_eventually] at hfreq
  obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨L, -, χ, hχ, hL⟩ := hK.tendsto_subseq fun n => not_not.1 (hmem n)
  have hlim : ∀ w, Tendsto (fun n => moebiusAtInfinity (g (φ (χ n))) w) atTop
      (𝓝 (moebiusAtInfinity L w)) := fun w =>
    ((OnePoint.continuous_sl_smul_left w).tendsto L).comp hL
  have hsub : Tendsto (fun n => φ (χ n)) atTop atTop := (hφ.comp hχ).tendsto_atTop
  have h := (tendsto_nhds_unique (hlim x) (hx.comp hsub)).trans
    (tendsto_nhds_unique (hlim y) (hy.comp hsub)).symm
  refine hxy ?_
  rw [← moebiusAtInfinity_inv_apply L x, h, moebiusAtInfinity_inv_apply]

/-- Conical points have sequences carrying them apart from all other points. -/
theorem IsConical.exists_tendsto {Γ : Subgroup SL(2, ℂ)} {z : ℂ} (h : IsConical Γ z) :
    ∃ (g : ℕ → SL(2, ℂ)) (a b : OnePoint ℂ), a ≠ b ∧ (∀ n, g n ∈ Γ) ∧
      Tendsto g atTop (cocompact SL(2, ℂ)) ∧
      Tendsto (fun n => moebiusAtInfinity (g n) (z : OnePoint ℂ)) atTop (𝓝 b) ∧
      ∀ x ≠ (z : OnePoint ℂ), Tendsto (fun n => moebiusAtInfinity (g n) x) atTop (𝓝 a) := by
  obtain ⟨C, hC⟩ := h
  choose r hr hrε γ hγ hb using fun n : ℕ => hC (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨L, φ, hφ, hL⟩ := exists_tendsto_subseq_of_bounded
    (M := fun n => γ n * rescale z _ (hr n)) hb
  have hr0 : Tendsto (fun n => ((r (φ n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h' := (Complex.continuous_ofReal.tendsto 0).comp ((squeeze_zero (fun n => (hr n).le)
      (fun n => (hrε n).le) tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop)
    rw [Complex.ofReal_zero] at h'
    exact h'
  have hz : Tendsto (fun n => moebiusAtInfinity (γ (φ n)) (z : OnePoint ℂ)) atTop
      (𝓝 (moebiusAtInfinity L ((0 : ℂ) : OnePoint ℂ))) := by
    refine (((OnePoint.continuous_sl_smul_left _).tendsto L).comp hL).congr fun n => ?_
    simp [moebiusAtInfinity, mul_smul, rescale_smul]
  have hx : ∀ x ≠ (z : OnePoint ℂ), Tendsto (fun n => moebiusAtInfinity (γ (φ n)) x) atTop
      (𝓝 (moebiusAtInfinity L ∞)) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty =>
      refine (((OnePoint.continuous_sl_smul_left _).tendsto L).comp hL).congr fun n => ?_
      have he : moebiusAtInfinity (rescale z _ (hr (φ n))) ∞ = ∞ := by
        rw [moebiusAtInfinity, smul_infty_eq_ite]
        exact if_pos rfl
      calc moebiusAtInfinity (γ (φ n) * rescale z _ (hr (φ n))) ∞
          = moebiusAtInfinity (γ (φ n)) (moebiusAtInfinity (rescale z _ (hr (φ n))) ∞) :=
            moebiusAtInfinity_mul _ _ _
        _ = _ := by rw [he]
    | coe w =>
      have hwz : w - z ≠ 0 := sub_ne_zero.2 fun e => hx (by rw [e])
      set u : ℕ → ℂ := fun n => (w - z) / (r (φ n) : ℂ)
      have hu : ∀ n, u n ≠ 0 := fun n => div_ne_zero hwz (Complex.ofReal_ne_zero.2 (hr _).ne')
      have hu0 : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 0) := by
        simpa [u, inv_div] using hr0.div_const (w - z)
      have hM : ∀ i j, Tendsto (fun n => (γ (φ n) * rescale z _ (hr (φ n))) i j) atTop (𝓝 (L i j)) :=
        fun i j => ((Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_elem
          i j).tendsto L).comp hL
      have key := tendsto_ite_div ((hM 0 0).add ((hM 0 1).mul hu0))
        ((hM 1 0).add ((hM 1 1).mul hu0)) (fun h1 h0 => by
          simp only [mul_zero, add_zero] at h1 h0
          simpa [h1, h0] using Kleinian.Deformation.det_entries L)
      simp only [mul_zero, add_zero] at key
      rw [moebiusAtInfinity, smul_infty_eq_ite]
      refine key.congr fun n => ?_
      have hw : (w : OnePoint ℂ) = ((z + r (φ n) * u n : ℂ) : OnePoint ℂ) := by
        congr 1
        simp only [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hr (φ n)).ne')]
        ring
      have hw' : moebiusAtInfinity (γ (φ n)) (w : OnePoint ℂ) =
          moebiusAtInfinity (γ (φ n) * rescale z _ (hr (φ n))) (u n : OnePoint ℂ) := by
        rw [moebiusAtInfinity_mul, hw, moebiusAtInfinity, moebiusAtInfinity, moebiusAtInfinity,
          rescale_smul]
      rw [hw', moebiusAtInfinity_coe, spherePoint]
      have hn := hu n
      have hf : ∀ a c : ℂ, a + c * (u n)⁻¹ = (a * u n + c) / u n := fun a c => by field_simp
      rw [hf, hf, div_div_div_cancel_right₀ hn]
      simp [hn]
  refine ⟨fun n => γ (φ n), moebiusAtInfinity L ∞, moebiusAtInfinity L ((0 : ℂ) : OnePoint ℂ),
    fun he => infty_ne_coe (0 : ℂ) ?_, fun n => hγ _, ?_, hz, hx⟩
  · rw [← moebiusAtInfinity_inv_apply L ∞, he, moebiusAtInfinity_inv_apply]
  · exact tendsto_cocompact_of_tendsto_same
      (infty_ne_coe (z + 1)) (hx _ (infty_ne_coe z)) (hx _ fun e => by simp at e)

/-- A homeomorphism of the sphere which conjugates one group into another carries conical points
to conical points. -/
theorem IsConical.map_homeomorph {Γ Γ' : Subgroup SL(2, ℂ)} (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hψ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ x, ψ (moebiusAtInfinity γ x) = moebiusAtInfinity γ' (ψ x))
    {z z' : ℂ} (hz' : ψ (z : OnePoint ℂ) = (z' : OnePoint ℂ)) (h : IsConical Γ z) :
    IsConical Γ' z' := by
  obtain ⟨g, a, b, hab, hg, -, hz, hx⟩ := h.exists_tendsto
  choose g' hg' hconj using fun n => hψ _ (hg n)
  have hmap : ∀ {x c : OnePoint ℂ}, Tendsto (fun n => moebiusAtInfinity (g n) x) atTop (𝓝 c) →
      Tendsto (fun n => moebiusAtInfinity (g' n) (ψ x)) atTop (𝓝 (ψ c)) :=
    fun {x c} H => ((ψ.continuous.tendsto c).comp H).congr fun n => hconj n x
  have h1 : ((z + 1 : ℂ) : OnePoint ℂ) ≠ (z : OnePoint ℂ) := fun e => by simp at e
  have hne : ψ ∞ ≠ ψ ((z + 1 : ℂ) : OnePoint ℂ) := ψ.injective.ne (infty_ne_coe _)
  have hi := hmap (hx _ (infty_ne_coe z))
  have hw := hmap (hx _ h1)
  obtain ⟨N, hNo, hbN, haN⟩ : ∃ N, IsOpen N ∧ ψ b ∈ N ∧ ψ a ∉ closure N := by
    obtain ⟨N, O, hN, hO, hbN, haO, hd⟩ := t2_separation (ψ.injective.ne hab.symm)
    exact ⟨N, hN, hbN, fun hc => (hd.closure_left hO).notMem_of_mem_left hc haO⟩
  refine isConical_of_tendsto hg' (tendsto_cocompact_of_tendsto_same hne hi hw) (b := ψ b)
    (by simpa [hz'] using hmap hz) hne (hNo.mem_nhds hbN) ?_ ?_
  · exact (hi.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds haN)).mono
      fun n hn h => hn (subset_closure h)
  · exact (hw.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds haN)).mono
      fun n hn h => hn (subset_closure h)

end Kleinian
