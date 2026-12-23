/-
Segments far from the identity have small images on the sphere.
-/
import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Lemmas.Kleinian.GeometricallyFinite.Radial
import Canon.Lemmas.Kleinian.Jordan.FloydMap

/-!
# Small segments of an orbit on the sphere

Let a finitely generated group act on the Riemann sphere through `SL(2, ℂ)`, preserving an open
set with at least two points outside, and let the square of the word length be bounded by a
multiple of the sum of the squared entries.  Then the orbit map of a point of the open set has
small segments: a step of a path starting at `h` moves the image by at most a multiple of the
reciprocal of the square of the length of `h` in the chordal distance, and these numbers have a
small sum along a geodesic that stays far from `1`.

## Main results

* `Kleinian.Jordan.exists_le_normSq_apply`: points of an invariant open set are not contracted.
* `Kleinian.Jordan.isWordDistance_dist`: the distance in a Cayley graph is a word distance.
* `Kleinian.Jordan.hasSmallSegments_orbit`: the theorem.
-/

open Filter Topology Set Matrix Complex
open Kleinian.Uniformisation Hyperbolic
open scoped MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Jordan

/-- The sum of the squared absolute values of the entries. -/
def entriesNormSq (g : SL(2, ℂ)) : ℝ :=
  normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1)

/-- The point of the unit sphere with homogeneous coordinates `(u : v)`, in linear coordinates. -/
def hopf (u v : ℂ) : ℂ × ℝ :=
  ((((2 : ℂ) * u * conj v) / ((normSq u + normSq v : ℝ) : ℂ)),
    (normSq u - normSq v) / (normSq u + normSq v))

/-- The linear coordinates of a point of the Riemann sphere. -/
def sphereCoord (x : OnePoint ℂ) : ℂ × ℝ :=
  x.elim (0, 1) fun z => hopf z 1

/-- The coordinates of a point given by homogeneous coordinates. -/
theorem sphereCoord_spherePoint {u v : ℂ} (h : v = 0 → u ≠ 0) :
    sphereCoord (spherePoint u v) = hopf u v := by
  by_cases hv : v = 0
  · have hu : normSq u ≠ 0 := (normSq_pos.2 (h hv)).ne'
    simp [spherePoint, hv, sphereCoord, hopf, hu]
  · have hv' : normSq v ≠ 0 := (normSq_pos.2 hv).ne'
    have e : normSq (u / v) + 1 = (normSq u + normSq v) / normSq v := by
      rw [normSq_div]
      field_simp
    rw [spherePoint, if_neg hv]
    show hopf (u / v) 1 = hopf u v
    refine Prod.ext ?_ ?_
    · simp only [hopf, e, map_one, mul_one, ofReal_div]
      rw [div_div_eq_mul_div, ← mul_conj v]
      congr 1
      field_simp
    · simp only [hopf, normSq_div, map_one]
      field_simp

/-- The chordal distance is controlled by the determinant. -/
theorem norm_hopf_sub_sq_le {u v u' v' : ℂ} (hp : 0 < normSq u + normSq v)
    (hq : 0 < normSq u' + normSq v') :
    ‖hopf u v - hopf u' v'‖ ^ 2 ≤
      4 * normSq (u * v' - u' * v) / ((normSq u + normSq v) * (normSq u' + normSq v')) := by
  have key : normSq ((hopf u v - hopf u' v').1) + (hopf u v - hopf u' v').2 ^ 2 =
      4 * normSq (u * v' - u' * v) / ((normSq u + normSq v) * (normSq u' + normSq v')) := by
    simp only [hopf, Prod.fst_sub, Prod.snd_sub]
    generalize hN : normSq u + normSq v = N at hp ⊢
    generalize hM : normSq u' + normSq v' = M at hq ⊢
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, div_ofReal_re,
      div_ofReal_im, re_ofNat, im_ofNat] at hN hM ⊢
    field_simp
    subst hN hM
    ring
  rw [← key, Prod.norm_def]
  rcases le_total ‖(hopf u v - hopf u' v').1‖ ‖(hopf u v - hopf u' v').2‖ with h | h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (normSq_nonneg _)
  · rw [max_eq_left h, ← normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The linear coordinates are continuous. -/
theorem continuous_sphereCoord : Continuous sphereCoord := by
  refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
  · show Tendsto (fun z : ℂ => hopf z 1) (coclosedCompact ℂ) (𝓝 (0, 1))
    rw [coclosedCompact_eq_cocompact]
    have h0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_inv, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
    have hc : Continuous fun w : ℂ => hopf 1 w := by
      have : ∀ w : ℂ, (normSq 1 + normSq w : ℝ) ≠ 0 := fun w => by
        rw [map_one]; linarith [normSq_nonneg w]
      unfold hopf
      fun_prop (disch := first | exact this | exact fun w => ofReal_ne_zero.2 (this w))
    have hlim : Tendsto (fun z : ℂ => hopf 1 z⁻¹) (cocompact ℂ) (𝓝 (0, 1)) := by
      have := (hc.tendsto 0).comp h0
      simpa [hopf, Function.comp_def] using this
    refine hlim.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    have hz0 : z ≠ 0 := hz
    rw [← sphereCoord_spherePoint (u := 1) (v := z⁻¹) (fun _ => one_ne_zero),
      ← sphereCoord_spherePoint (u := z) (v := 1) (fun h => absurd h one_ne_zero)]
    congr 1
    exact spherePoint_eq (fun _ => one_ne_zero) (fun h => absurd h one_ne_zero) (by field_simp)
  · show Continuous fun z : ℂ => hopf z 1
    have : ∀ z : ℂ, (normSq z + normSq 1 : ℝ) ≠ 0 := fun z => by
      rw [map_one]; linarith [normSq_nonneg z]
    unfold hopf
    fun_prop (disch := first | exact this | exact fun z => ofReal_ne_zero.2 (this z))

/-- The linear coordinates determine the point. -/
theorem sphereCoord_injective : Function.Injective sphereCoord := by
  intro x y h
  have hrep : ∀ x : OnePoint ℂ, ∃ u v : ℂ, (v = 0 → u ≠ 0) ∧ x = spherePoint u v := fun x => by
    induction x using OnePoint.rec with
    | infty => exact ⟨1, 0, fun _ => one_ne_zero, by simp [spherePoint]⟩
    | coe z => exact ⟨z, 1, fun h => absurd h one_ne_zero, by simp [spherePoint]⟩
  obtain ⟨u, v, huv, rfl⟩ := hrep x
  obtain ⟨u', v', huv', rfl⟩ := hrep y
  rw [sphereCoord_spherePoint huv, sphereCoord_spherePoint huv'] at h
  have hpos : ∀ {a b : ℂ}, (b = 0 → a ≠ 0) → 0 < normSq a + normSq b := fun {a b} hab => by
    by_cases hb : b = 0
    · simpa [hb] using hab hb
    · linarith [normSq_pos.2 hb, normSq_nonneg a]
  have hp := hpos huv
  have hq := hpos huv'
  refine spherePoint_eq huv huv' (sub_eq_zero.1 (normSq_eq_zero.1 ?_))
  have key : (hopf u v).1 * conj (hopf u' v').1 + conj (hopf u v).1 * (hopf u' v').1 +
      (2 * (hopf u v).2 * (hopf u' v').2 : ℝ) =
        (2 - 4 * normSq (u * v' - u' * v) / ((normSq u + normSq v) * (normSq u' + normSq v')) : ℝ) ∧
      (hopf u v).1 * conj (hopf u v).1 + ((hopf u v).2 * (hopf u v).2 : ℝ) = 1 := by
    simp only [hopf]
    generalize hN : normSq u + normSq v = N at hp ⊢
    generalize hM : normSq u' + normSq v' = M at hq ⊢
    simp only [Complex.ext_iff, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      conj_re, conj_im, div_ofReal_re, div_ofReal_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      one_re, one_im] at hN hM ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> subst hN hM <;> ring
  rw [← h] at key
  have h2 : (0 : ℝ) =
      4 * normSq (u * v' - u' * v) / ((normSq u + normSq v) * (normSq u' + normSq v')) := by
    refine ofReal_injective ?_
    have k2 := key.2
    have k1 := key.1
    push_cast at k1 k2 ⊢
    linear_combination 2 * k2 - k1
  rw [eq_comm, div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · linarith
  · exact absurd h2 (mul_pos hp hq).ne'

/-- The homogeneous coordinates of the image of a point of the plane. -/
theorem apply_coe_ne_zero (g : SL(2, ℂ)) (z : ℂ) :
    g 1 0 * z + g 1 1 = 0 → g 0 0 * z + g 0 1 ≠ 0 := fun h1 h0 => by
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  exact one_ne_zero (h.symm.trans (by linear_combination g 0 0 * h1 - g 1 0 * h0))

/-- The squared length of the image of `(z, 1)`. -/
def applyNormSq (g : SL(2, ℂ)) (z : ℂ) : ℝ :=
  normSq (g 0 0 * z + g 0 1) + normSq (g 1 0 * z + g 1 1)

/-- It is positive. -/
theorem applyNormSq_pos (g : SL(2, ℂ)) (z : ℂ) : 0 < applyNormSq g z := by
  by_cases h : g 1 0 * z + g 1 1 = 0
  · have := normSq_pos.2 (apply_coe_ne_zero g z h)
    rw [applyNormSq, h, map_zero]
    linarith
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.2 h)

/-- The sum of the squared entries is positive. -/
theorem entriesNormSq_pos (g : SL(2, ℂ)) : 0 < entriesNormSq g := by
  rw [entriesNormSq, UpperHalfSpace.normSq_entries_eq]
  linarith [Real.cosh_pos (dist UpperHalfSpace.basePoint (g • UpperHalfSpace.basePoint))]

/-- The sum of the squared entries is submultiplicative. -/
theorem entriesNormSq_mul_le (g h : SL(2, ℂ)) :
    entriesNormSq (g * h) ≤ entriesNormSq g * entriesNormSq h := by
  have cs : ∀ a b c d : ℂ, normSq (a * c + b * d) ≤ (normSq a + normSq b) * (normSq c + normSq d) :=
    fun a b c d => by
    have e : (normSq a + normSq b) * (normSq c + normSq d) =
        normSq (a * c + b * d) + normSq (a * conj d - b * conj c) := by
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
      ring
    linarith [normSq_nonneg (a * conj d - b * conj c)]
  simp only [entriesNormSq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [cs (g 0 0) (g 0 1) (h 0 0) (h 1 0), cs (g 0 0) (g 0 1) (h 0 1) (h 1 1),
    cs (g 1 0) (g 1 1) (h 0 0) (h 1 0), cs (g 1 0) (g 1 1) (h 0 1) (h 1 1)]

/-- **Points of an invariant open set are not contracted**: their squared lengths are bounded
below by a multiple of the squared entries. -/
theorem exists_le_normSq_apply {Γ : Subgroup SL(2, ℂ)} {W : Set (OnePoint ℂ)} (hW : IsOpen W)
    (hout : Wᶜ.Nontrivial) (hinv : ∀ γ ∈ Γ, ∀ x ∈ W, moebiusAtInfinity γ x ∈ W) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∈ W) :
    ∃ c > 0, ∀ γ ∈ Γ, c * entriesNormSq γ ≤ applyNormSq γ z := by
  by_contra! hcon
  choose g hg hlt using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  set s : ℕ → ℝ := fun n => Real.sqrt (entriesNormSq (g n)) with hsdef
  have hs0 : ∀ n, 0 < s n := fun n => Real.sqrt_pos.2 (entriesNormSq_pos _)
  have hmem : ∀ n, (fun i j => g n i j / (s n : ℂ) : Fin 2 → Fin 2 → ℂ) ∈
      Metric.closedBall (0 : Fin 2 → Fin 2 → ℂ) 1 := fun n => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    refine fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [norm_div, norm_real, Real.norm_of_nonneg (hs0 n).le, div_le_one (hs0 n), Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [entriesNormSq]
    have h00 := normSq_nonneg (g n 0 0)
    have h01 := normSq_nonneg (g n 0 1)
    have h10 := normSq_nonneg (g n 1 0)
    have h11 := normSq_nonneg (g n 1 1)
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  obtain ⟨N, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
  have hN : ∀ i j, Tendsto (fun n => g (φ n) i j / (s (φ n) : ℂ)) atTop (𝓝 (N i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j
  have hnorm : normSq (N 0 0) + normSq (N 0 1) + normSq (N 1 0) + normSq (N 1 1) = 1 := by
    refine tendsto_nhds_unique (((((continuous_normSq.tendsto _).comp (hN 0 0)).add
      ((continuous_normSq.tendsto _).comp (hN 0 1))).add
      ((continuous_normSq.tendsto _).comp (hN 1 0))).add
      ((continuous_normSq.tendsto _).comp (hN 1 1))) (tendsto_const_nhds.congr fun n => ?_)
    simp only [Function.comp_apply, normSq_div, normSq_ofReal, ← add_div]
    rw [← pow_two, hsdef, Real.sq_sqrt (entriesNormSq_pos _).le]
    exact (div_self (entriesNormSq_pos _).ne').symm
  have hzero : normSq (N 0 0 * z + N 0 1) + normSq (N 1 0 * z + N 1 1) = 0 := by
    refine tendsto_nhds_unique ((((continuous_normSq.tendsto _).comp
      (((hN 0 0).mul_const z).add (hN 0 1)))).add ((continuous_normSq.tendsto _).comp
      (((hN 1 0).mul_const z).add (hN 1 1)))) ?_
    refine squeeze_zero (fun n => add_nonneg (normSq_nonneg _) (normSq_nonneg _))
      (fun n => (?_ : _ ≤ 1 / ((φ n : ℝ) + 1))) (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hφ.tendsto_atTop)
    simp only [Function.comp_apply, div_mul_eq_mul_div, ← add_div, normSq_div, normSq_ofReal]
    rw [← pow_two, hsdef, Real.sq_sqrt (entriesNormSq_pos _).le,
      div_le_iff₀ (entriesNormSq_pos _)]
    exact (hlt _).le
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).1 hzero
  rw [normSq_eq_zero] at h0 h1
  -- an outside point whose preimages converge to `z`
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hout
  have hrep : ∀ x : OnePoint ℂ, ∃ u v : ℂ, (v = 0 → u ≠ 0) ∧ x = spherePoint u v := fun x => by
    induction x using OnePoint.rec with
    | infty => exact ⟨1, 0, fun _ => one_ne_zero, by simp [spherePoint]⟩
    | coe w => exact ⟨w, 1, fun h => absurd h one_ne_zero, by simp [spherePoint]⟩
  obtain ⟨y, hy, u, v, huv, rfl, hne0⟩ : ∃ y ∈ Wᶜ, ∃ u v : ℂ, (v = 0 → u ≠ 0) ∧
      y = spherePoint u v ∧ -(N 1 0) * u + N 0 0 * v ≠ 0 := by
    obtain ⟨u, v, huv, rfl⟩ := hrep y₁
    obtain ⟨u', v', huv', rfl⟩ := hrep y₂
    by_cases hA : -(N 1 0) * u + N 0 0 * v = 0
    · refine ⟨_, hy₂, u', v', huv', rfl, fun hB => hne (spherePoint_eq huv huv' ?_)⟩
      by_cases h10 : N 1 0 = 0
      · have h00 : N 0 0 ≠ 0 := fun e => by
          rw [e, zero_mul, zero_add] at h0
          rw [h10, zero_mul, zero_add] at h1
          simp [e, h0, h10, h1] at hnorm
        rw [h10, neg_zero, zero_mul, zero_add, mul_eq_zero, or_iff_right h00] at hA hB
        rw [hA, hB, mul_zero, mul_zero]
      · refine mul_left_cancel₀ h10 ?_
        linear_combination (-v') * hA + v * hB
    · exact ⟨_, hy₁, u, v, huv, rfl, hA⟩
  have hpre : Tendsto (fun n => spherePoint (g (φ n) 1 1 / (s (φ n) : ℂ) * u -
      g (φ n) 0 1 / (s (φ n) : ℂ) * v) (-(g (φ n) 1 0 / (s (φ n) : ℂ)) * u +
      g (φ n) 0 0 / (s (φ n) : ℂ) * v)) atTop (𝓝 (z : OnePoint ℂ)) := by
    have := tendsto_spherePoint (((hN 1 1).mul_const u).sub ((hN 0 1).mul_const v))
      (((hN 1 0).neg.mul_const u).add ((hN 0 0).mul_const v)) (fun h => absurd h hne0)
    rwa [show spherePoint (N 1 1 * u - N 0 1 * v) (-(N 1 0) * u + N 0 0 * v) = (z : OnePoint ℂ) by
      rw [spherePoint, if_neg hne0, OnePoint.coe_eq_coe, div_eq_iff hne0]
      linear_combination u * h1 - v * h0] at this
  obtain ⟨n, hn⟩ := (hpre.eventually_mem (hW.mem_nhds hz)).exists
  refine hy ?_
  have hk := hinv _ (hg (φ n)) _ hn
  convert hk using 1
  have hsn : (s (φ n) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hs0 _).ne'
  rw [show g (φ n) 1 1 / (s (φ n) : ℂ) * u - g (φ n) 0 1 / (s (φ n) : ℂ) * v =
      (s (φ n) : ℂ)⁻¹ * (g (φ n) 1 1 * u - g (φ n) 0 1 * v) by ring,
    show -(g (φ n) 1 0 / (s (φ n) : ℂ)) * u + g (φ n) 0 0 / (s (φ n) : ℂ) * v =
      (s (φ n) : ℂ)⁻¹ * (-(g (φ n) 1 0) * u + g (φ n) 0 0 * v) by ring,
    spherePoint_mul (inv_ne_zero hsn)]
  set a := g (φ n) 1 1 * u - g (φ n) 0 1 * v with ha
  set b := -(g (φ n) 1 0) * u + g (φ n) 0 0 * v with hb
  have hd : g (φ n) 0 0 * g (φ n) 1 1 - g (φ n) 0 1 * g (φ n) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact (g (φ n)).det_coe
  by_cases hb0 : b = 0
  · rw [show spherePoint a b = OnePoint.infty by simp [spherePoint, hb0],
      moebiusAtInfinity_infty_eq]
    refine spherePoint_eq huv (fun h10 h00 => by simp [h10, h00] at hd) ?_
    linear_combination (-1 : ℂ) * hb0
  · rw [show spherePoint a b = ((a / b : ℂ) : OnePoint ℂ) by simp [spherePoint, hb0],
      moebiusAtInfinity_coe]
    refine spherePoint_eq huv (apply_coe_ne_zero _ _) ?_
    field_simp
    rw [ha, hb]
    ring

/-- The sum of the reciprocals of the squares of numbers from `M + 1` on. -/
theorem sum_inv_sq_le {M : ℝ} (hM : 0 < M) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (M + 1 + j) ^ 2 ≤ 1 / M - 1 / (M + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < M + n := by positivity
    have h2 : 0 < M + (n + 1 : ℕ) := by positivity
    have key : 1 / (M + 1 + n) ^ 2 ≤ 1 / (M + n) - 1 / (M + (n + 1 : ℕ)) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    linarith

/-- The sum of a decreasing bound along both sides of an index. -/
theorem sum_inv_sq_abs_le {M : ℝ} (hM : 0 < M) (n m : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (M + 1 + |(i : ℝ) - m|) ^ 2 ≤ 2 / M := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => m ≤ i)]
  have hle : ∀ k, ∑ j ∈ Finset.range k, 1 / (M + 1 + (j : ℝ)) ^ 2 ≤ 1 / M := fun k =>
    (sum_inv_sq_le hM k).trans (sub_le_self _ (by positivity))
  have hA : ∑ i ∈ (Finset.range n).filter (fun i => m ≤ i),
      1 / (M + 1 + |(i : ℝ) - m|) ^ 2 ≤ 1 / M := by
    rw [Finset.sum_congr rfl fun (i : ℕ) hi => show 1 / (M + 1 + |(i : ℝ) - m|) ^ 2 =
      1 / (M + 1 + (((i : ℕ) - m : ℕ) : ℝ)) ^ 2 by
        have h := (Finset.mem_filter.1 hi).2
        rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))],
      ← Finset.sum_image (f := fun j : ℕ => 1 / (M + 1 + (j : ℝ)) ^ 2) (g := fun i => i - m)
        (fun i hi k hk e => by
          simp only [Finset.coe_filter, mem_ofPred_eq] at hi hk
          simp only at e
          omega)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (n + 1)) ?_
      fun _ _ _ => by positivity) (hle _)
    exact fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
  have hB : ∑ i ∈ (Finset.range n).filter (fun i => ¬ m ≤ i),
      1 / (M + 1 + |(i : ℝ) - m|) ^ 2 ≤ 1 / M := by
    rw [Finset.sum_congr rfl fun (i : ℕ) hi => show 1 / (M + 1 + |(i : ℝ) - m|) ^ 2 =
      1 / (M + 1 + ((m - i : ℕ) : ℝ)) ^ 2 by
        have h := (not_le.1 (Finset.mem_filter.1 hi).2).le
        rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h)), neg_sub],
      ← Finset.sum_image (f := fun j : ℕ => 1 / (M + 1 + (j : ℝ)) ^ 2) (g := fun i => m - i)
        (fun i hi k hk e => by
          simp only [Finset.coe_filter, mem_ofPred_eq] at hi hk
          simp only at e
          omega)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (m + 1)) ?_
      fun _ _ _ => by positivity) (hle _)
    exact fun j hj => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      simp only [Finset.mem_range]
      omega
  rw [show (2 : ℝ) / M = 1 / M + 1 / M by ring]
  exact add_le_add hA hB

variable {H : Type*} [Group H] {S : Set H}

/-- The distance in a Cayley graph of finitely many generators is a word distance. -/
theorem isWordDistance_dist (hS : Subgroup.closure S = ⊤) (hfin : S.Finite) :
    IsWordDistance (SimpleGraph.mulCayley S).dist where
  symm _ _ := SimpleGraph.dist_comm
  triangle _ _ _ := (SimpleGraph.connected_mulCayley hS).dist_triangle
  mul_left g a b := by
    have hle : ∀ g a b : H, (SimpleGraph.mulCayley S).dist (g * a) (g * b) ≤
        (SimpleGraph.mulCayley S).dist a b := fun g a b => by
      obtain ⟨p, hp⟩ := (SimpleGraph.connected_mulCayley hS).exists_walk_length_eq_dist a b
      rw [← hp]
      exact (SimpleGraph.dist_le (p.map (⟨fun v => g * v, fun {v w} h => by
        simpa [SimpleGraph.mulCayley_adj, mul_assoc] using h⟩ :
        SimpleGraph.mulCayley S →g SimpleGraph.mulCayley S))).trans_eq
          (SimpleGraph.Walk.length_map _ p)
    exact le_antisymm (hle g a b) (by simpa using hle g⁻¹ (g * a) (g * b))
  finite_ball N := by
    induction N with
    | zero =>
      refine (finite_singleton (1 : H)).subset fun h hh => ?_
      exact ((SimpleGraph.connected_mulCayley hS).dist_eq_zero_iff.1 (Nat.le_zero.1 hh)).symm
    | succ N ih =>
      refine ((ih.image2 (fun h s => h * s) ((hfin.union hfin.inv).insert 1))).subset fun h hh => ?_
      obtain ⟨p, hp⟩ := (SimpleGraph.connected_mulCayley hS).exists_walk_length_eq_dist 1 h
      rcases Nat.eq_zero_or_pos p.length with h0 | h0
      · refine ⟨h, ?_, 1, mem_insert _ _, mul_one h⟩
        show _ ≤ N
        omega
      · have hnil : ¬ p.Nil := by rw [← SimpleGraph.Walk.length_eq_zero_iff]; omega
        refine ⟨p.penultimate, ?_, p.penultimate⁻¹ * h, Or.inr ?_, mul_inv_cancel_left _ _⟩
        · show _ ≤ N
          have := SimpleGraph.dist_le p.dropLast
          rw [SimpleGraph.Walk.length_dropLast] at this
          have hh' : (SimpleGraph.mulCayley S).dist 1 h ≤ N + 1 := hh
          omega
        · rcases ((SimpleGraph.mulCayley_adj _ _ _).1 (p.adj_penultimate hnil)).2 with e | e
          · exact Or.inl e
          · exact Or.inr (by simpa using e)

/-- **Small segments**: if the squared word length is bounded by a multiple of the squared
entries, the orbit of a point of an invariant open set has small segments on the sphere. -/
theorem hasSmallSegments_orbit (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (ρ : H →* SL(2, ℂ)) {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hout : Wᶜ.Nontrivial)
    (hinv : ∀ h, ∀ x ∈ W, moebiusAtInfinity (ρ h) x ∈ W) {z : ℂ} (hz : (z : OnePoint ℂ) ∈ W)
    {C : ℝ} (hC : 0 < C) (hgrowth : ∀ h,
      ((SimpleGraph.mulCayley S).dist 1 h : ℝ) ^ 2 ≤ C * entriesNormSq (ρ h)) :
    HasSmallSegments (SimpleGraph.mulCayley S).dist
      (fun h => moebiusAtInfinity (ρ h) (z : OnePoint ℂ)) := by
  have hD := isWordDistance_dist hS hfin
  obtain ⟨c, hc, hlow⟩ := exists_le_normSq_apply (Γ := ρ.range) hW hout
    (by rintro _ ⟨h, rfl⟩; exact hinv h) hz
  set T := (hfin.union hfin.inv).toFinset
  set K₀ := ∑ s ∈ T, entriesNormSq (ρ s) + ∑ s ∈ T, entriesNormSq (ρ s⁻¹) + 1 with hK₀
  set F : H → ℂ × ℝ := fun h => sphereCoord (moebiusAtInfinity (ρ h) (z : OnePoint ℂ))
  set P : H → ℝ := fun h => entriesNormSq (ρ h)
  obtain ⟨K, hK, hstep⟩ : ∃ K > 0, ∀ g g',
      (SimpleGraph.mulCayley S).Adj g g' → ‖F g - F g'‖ ≤ K / P g := by
    refine ⟨2 * Real.sqrt (K₀ * (normSq z + 1) ^ 2 * K₀) / c + 1, by positivity,
      fun g g' hadj => ?_⟩
    set s := g⁻¹ * g' with hs
    have hsT : s ∈ T := by
      refine (hfin.union hfin.inv).mem_toFinset.2 ?_
      rcases ((SimpleGraph.mulCayley_adj _ _ _).1 hadj).2 with e | e
      · exact Or.inl e
      · exact Or.inr (by simpa [hs] using e)
    have hg' : g' = g * s := by rw [hs, mul_inv_cancel_left]
    set A := ρ g
    set B := ρ s
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.det_coe
    have hq := sphereCoord_spherePoint (apply_coe_ne_zero A z)
    have hq' := sphereCoord_spherePoint (apply_coe_ne_zero (A * B) z)
    have hAB : (A * B) 0 0 * z + (A * B) 0 1 =
          A 0 0 * (B 0 0 * z + B 0 1) + A 0 1 * (B 1 0 * z + B 1 1) ∧
        (A * B) 1 0 * z + (A * B) 1 1 =
          A 1 0 * (B 0 0 * z + B 0 1) + A 1 1 * (B 1 0 * z + B 1 1) := by
      constructor <;>
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hF : F g - F g' = hopf (A 0 0 * z + A 0 1) (A 1 0 * z + A 1 1) -
        hopf ((A * B) 0 0 * z + (A * B) 0 1) ((A * B) 1 0 * z + (A * B) 1 1) := by
      simp only [F]
      rw [hg', map_mul, moebiusAtInfinity_coe, moebiusAtInfinity_coe, hq, hq']
    have h1 := norm_hopf_sub_sq_le (applyNormSq_pos A z) (applyNormSq_pos (A * B) z)
    have e : (A 0 0 * z + A 0 1) * ((A * B) 1 0 * z + (A * B) 1 1) -
        ((A * B) 0 0 * z + (A * B) 0 1) * (A 1 0 * z + A 1 1) =
        z * (B 1 0 * z + B 1 1) - (B 0 0 * z + B 0 1) := by
      rw [hAB.1, hAB.2]
      linear_combination (z * (B 1 0 * z + B 1 1) - (B 0 0 * z + B 0 1)) * hdet
    rw [e] at h1
    have hB : normSq (z * (B 1 0 * z + B 1 1) - (B 0 0 * z + B 0 1)) ≤
        K₀ * (normSq z + 1) ^ 2 := by
      have cs : ∀ a b w : ℂ, normSq (a * w + b) ≤ (normSq a + normSq b) * (normSq w + 1) :=
        fun a b w => by
        have : (normSq a + normSq b) * (normSq w + 1) = normSq (a * w + b) +
            normSq (a - b * conj w) := by
          simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re,
            conj_im]
          ring
        linarith [normSq_nonneg (a - b * conj w)]
      have hB1 : entriesNormSq B ≤ K₀ := by
        have h := Finset.single_le_sum (f := fun s => entriesNormSq (ρ s))
          (fun x _ => (entriesNormSq_pos _).le) hsT
        have h' := Finset.sum_nonneg (s := T) fun x _ => (entriesNormSq_pos (ρ x⁻¹)).le
        rw [hK₀]
        linarith
      have c2 := cs (B 1 0 * z + B 1 1) (-(B 0 0 * z + B 0 1)) z
      rw [normSq_neg] at c2
      rw [show z * (B 1 0 * z + B 1 1) - (B 0 0 * z + B 0 1) =
        (B 1 0 * z + B 1 1) * z + -(B 0 0 * z + B 0 1) by ring]
      refine c2.trans ?_
      rw [pow_two, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [normSq_nonneg z])
      refine le_trans (add_le_add (cs _ _ _) (cs _ _ _)) ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [normSq_nonneg z])
      rw [entriesNormSq] at hB1
      linarith
    have hlow1 : c * P g ≤ applyNormSq A z := hlow A ⟨g, rfl⟩
    have hlow2 : c * P g ≤ K₀ * applyNormSq (A * B) z := by
      have hl := hlow (A * B) ⟨g', by rw [hg', map_mul]⟩
      have hsub : P g ≤ entriesNormSq (A * B) * entriesNormSq (ρ s⁻¹) := by
        refine le_of_eq_of_le ?_ (entriesNormSq_mul_le _ _)
        show entriesNormSq (ρ g) = _
        rw [← map_mul ρ g s, ← map_mul, mul_inv_cancel_right]
      have hsK : entriesNormSq (ρ s⁻¹) ≤ K₀ := by
        have h := Finset.single_le_sum (f := fun s => entriesNormSq (ρ s⁻¹))
          (fun x _ => (entriesNormSq_pos _).le) hsT
        have h' := Finset.sum_nonneg (s := T) fun x _ => (entriesNormSq_pos (ρ x)).le
        rw [hK₀]
        linarith
      calc c * P g ≤ c * (entriesNormSq (A * B) * K₀) := mul_le_mul_of_nonneg_left
            (hsub.trans (mul_le_mul_of_nonneg_left hsK (entriesNormSq_pos _).le)) hc.le
        _ = K₀ * (c * entriesNormSq (A * B)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl
            (by rw [hK₀]; exact add_nonneg (add_nonneg
              (Finset.sum_nonneg fun x _ => (entriesNormSq_pos _).le)
              (Finset.sum_nonneg fun x _ => (entriesNormSq_pos _).le)) zero_le_one)
    have hP : 0 < P g := entriesNormSq_pos _
    have hK₀pos : 0 < K₀ := by
      rw [hK₀]
      exact add_pos_of_nonneg_of_pos (add_nonneg
        (Finset.sum_nonneg fun x _ => (entriesNormSq_pos _).le)
        (Finset.sum_nonneg fun x _ => (entriesNormSq_pos _).le)) zero_lt_one
    have hsq : ‖F g - F g'‖ ^ 2 ≤ 4 * (K₀ * (normSq z + 1) ^ 2 * K₀) / (c * P g) ^ 2 := by
      rw [hF]
      refine h1.trans ?_
      show 4 * _ / (applyNormSq A z * applyNormSq (A * B) z) ≤ _
      rw [div_le_div_iff₀ (mul_pos (applyNormSq_pos A z) (applyNormSq_pos (A * B) z))
        (by positivity)]
      calc 4 * normSq (z * (B 1 0 * z + B 1 1) - (B 0 0 * z + B 0 1)) * (c * P g) ^ 2
          ≤ 4 * (K₀ * (normSq z + 1) ^ 2) * (applyNormSq A z * (K₀ * applyNormSq (A * B) z)) := by
            rw [pow_two (c * P g)]
            have := applyNormSq_pos A z
            gcongr
        _ = _ := by
          rw [applyNormSq, applyNormSq]
          ring
    refine ((abs_le_of_sq_le_sq' (le_of_le_of_eq hsq ?_) (by positivity)).2).trans
      (le_of_le_of_eq (b := 2 * Real.sqrt (K₀ * (normSq z + 1) ^ 2 * K₀) / (c * P g)) le_rfl ?_
        |>.trans (show 2 * Real.sqrt (K₀ * (normSq z + 1) ^ 2 * K₀) / c / P g ≤ _ from
          div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hP.le))
    · rw [div_pow, mul_pow 2, Real.sq_sqrt (by positivity)]
      ring
    · rw [div_div]
  intro a b x y hx hy hxy
  have hpos : 0 < ‖sphereCoord x - sphereCoord y‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun e => hxy (sphereCoord_injective e))
  set δ := ‖sphereCoord x - sphereCoord y‖ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * K * C / δ + 1)
  refine ⟨N, ?_⟩
  have hlim : Tendsto (fun k => ‖F (a k) - F (b k)‖) atTop (𝓝 ‖sphereCoord x - sphereCoord y‖) :=
    (((continuous_sphereCoord.tendsto x).comp hx).sub
      ((continuous_sphereCoord.tendsto y).comp hy)).norm
  filter_upwards [hlim.eventually (eventually_gt_nhds (show δ < _ by rw [hδdef]; linarith))]
    with k hk
  obtain ⟨p, hp⟩ := (SimpleGraph.connected_mulCayley hS).exists_walk_length_eq_dist (a k) (b k)
  by_contra! hcon
  have hbig : ∀ i ≤ p.length, N < (SimpleGraph.mulCayley S).dist 1 (p.getVert i) := fun i hi => by
    refine not_le.1 fun hle => hcon _ hle ?_
    have h1 := SimpleGraph.dist_le (p.take i)
    have h2 := SimpleGraph.dist_le (p.drop i)
    have h3 := (SimpleGraph.connected_mulCayley hS).dist_triangle (u := a k) (v := p.getVert i)
      (w := b k)
    rw [SimpleGraph.Walk.take_length, min_eq_left hi] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    omega
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range (p.length + 1))
    (fun i => (SimpleGraph.mulCayley S).dist 1 (p.getVert i)) ⟨0, by simp⟩
  have hfar : ∀ i ≤ p.length, ((N : ℝ) + |(i : ℝ) - m|) / 4 ≤
      (SimpleGraph.mulCayley S).dist 1 (p.getVert i) := by
    intro i hi
    have hmi : m ≤ p.length := by simpa [Nat.lt_succ_iff] using hm
    have key : ∀ i j, i ≤ j → j ≤ p.length →
        j - i ≤ (SimpleGraph.mulCayley S).dist (p.getVert i) (p.getVert j) := by
      intro i j hij hj
      have h1 := SimpleGraph.dist_le (p.take i)
      have h2 := SimpleGraph.dist_le (p.drop j)
      have h3 := (SimpleGraph.connected_mulCayley hS).dist_triangle (u := a k) (v := p.getVert i)
        (w := b k)
      have h4 := (SimpleGraph.connected_mulCayley hS).dist_triangle (u := p.getVert i)
        (v := p.getVert j) (w := b k)
      rw [SimpleGraph.Walk.take_length, min_eq_left (hij.trans hj)] at h1
      rw [SimpleGraph.Walk.drop_length] at h2
      omega
    have htri : ∀ u v, (SimpleGraph.mulCayley S).dist u v ≤
        (SimpleGraph.mulCayley S).dist 1 u + (SimpleGraph.mulCayley S).dist 1 v := fun u v => by
      have := (SimpleGraph.connected_mulCayley hS).dist_triangle (u := u) (v := 1) (w := v)
      rwa [SimpleGraph.dist_comm (u := u) (v := 1)] at this
    have hmn := hmin i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have hN' := hbig i hi
    have e : |(i : ℝ) - m| ≤ 2 * ((SimpleGraph.mulCayley S).dist 1 (p.getVert i) : ℝ) := by
      rcases le_total i m with h | h
      · have := (key i m h hmi).trans (htri _ _)
        rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h)), neg_sub, ← Nat.cast_sub h]
        exact_mod_cast (show m - i ≤ 2 * _ by omega)
      · have := (key m i h hi).trans (htri _ _)
        rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)), ← Nat.cast_sub h]
        exact_mod_cast (show i - m ≤ 2 * _ by omega)
    have : (N : ℝ) ≤ (SimpleGraph.mulCayley S).dist 1 (p.getVert i) := by exact_mod_cast hN'.le
    linarith
  have hsum : dist (F (a k)) (F (b k)) ≤ 32 * K * C / (N - 1 : ℝ) := by
    have h := dist_le_range_sum_dist (fun i => F (p.getVert i)) p.length
    simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h
    refine h.trans ?_
    have hN1 : (1 : ℝ) < N := by
      have : 0 ≤ 32 * K * C / δ := by positivity
      linarith
    calc ∑ i ∈ Finset.range p.length, dist (F (p.getVert i)) (F (p.getVert (i + 1)))
        ≤ ∑ i ∈ Finset.range p.length, 16 * K * C * (1 / ((N - 1 : ℝ) + 1 +
            |(i : ℝ) - m|) ^ 2) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          rw [dist_eq_norm]
          refine (hstep _ _ (p.adj_getVert_succ hi')).trans ?_
          rw [sub_add_cancel]
          have h4 := hfar i hi'.le
          have h5 : (((N : ℝ) + |(i : ℝ) - m|) / 4) ^ 2 ≤ C * P (p.getVert i) :=
            (pow_le_pow_left₀ (by positivity) h4 2).trans (hgrowth _)
          rw [mul_one_div, div_le_div_iff₀ (entriesNormSq_pos _) (by positivity)]
          nlinarith
      _ = 16 * K * C * ∑ i ∈ Finset.range p.length,
            1 / ((N - 1 : ℝ) + 1 + |(i : ℝ) - m|) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 16 * K * C * (2 / (N - 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_abs_le (by linarith) _ _) (by positivity)
      _ = _ := by ring
  rw [dist_eq_norm] at hsum
  have h32 : 32 * K * C / (N - 1 : ℝ) < δ := by
    have h0 : 0 < 32 * K * C / δ := by positivity
    rw [div_lt_iff₀ (by linarith), ← div_lt_iff₀' hδ]
    linarith
  linarith

end Kleinian.Jordan
