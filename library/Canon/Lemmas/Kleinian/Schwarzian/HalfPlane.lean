/-
The section of Ahlfors and Weill for the lower half plane.
-/
import Canon.Lemmas.Kleinian.Deformation.Invariance
import Canon.Lemmas.Kleinian.Schwarzian.Section

/-!
# The section of Ahlfors and Weill for the lower half plane

For `q` holomorphic in the lower half plane with `y² |q| ≤ k / 2` the coefficient `-2 y² q (z̄)` on
the upper half plane, zero below, has length at most `k`, and its normalised solution is univalent
in the lower half plane with Schwarzian derivative `q`: the Cayley transformation carries it to the
coefficient of the disc.  If `q` is a quadratic differential for a real Möbius transformation, the
coefficient is invariant under it.

## Main results

* `Kleinian.Schwarzian.schwarzianOf_eq_of_halfCoefficient`
* `Kleinian.Schwarzian.beltramiPullback_halfCoefficient`
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open StableMappingClass.Moduli MeasurableRiemann TopologicalRecursion Kleinian.Deformation
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace Kleinian.Schwarzian

variable {q : ℂ → ℂ} {k : ℝ} {z w : ℂ}

/-- The coefficient on the upper half plane of a function on the lower one. -/
def halfCoefficient (q : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then -2 * (z.im : ℂ) ^ 2 * q (conj z) else 0

/-- The Cayley transformation, of the lower half plane onto the disc. -/
def cayley : SL(2, ℂ) :=
  ⟨!![(1 + I) / 2, (1 + I) / 2 * I; (1 + I) / 2, -((1 + I) / 2 * I)], by
    rw [Matrix.det_fin_two_of]
    linear_combination (-(1 : ℂ) / 2 * (I + 2)) * I_sq⟩

/-- The denominator of the Cayley transformation. -/
theorem cayley_denom (z : ℂ) : cayley 1 0 * z + cayley 1 1 = (1 + I) / 2 * (z - I) := by
  simp [cayley]
  ring

/-- The Cayley transformation and its derivative. -/
theorem moebiusMap_cayley (z : ℂ) :
    moebiusMap cayley z = (z + I) / (z - I) ∧ moebiusDeriv cayley z = -2 * I / (z - I) ^ 2 := by
  have hc : (1 + I) / 2 ≠ 0 := by simp [Complex.ext_iff]
  have hc2 : ((1 + I) / 2) ^ 2 = I / 2 := by linear_combination (1 / 4 : ℂ) * I_sq
  refine ⟨?_, ?_⟩
  · rw [moebiusMap, cayley_denom,
      show cayley 0 0 * z + cayley 0 1 = (1 + I) / 2 * (z + I) by simp [cayley]; ring,
      mul_div_mul_left _ _ hc]
  · rw [moebiusDeriv, cayley_denom, mul_pow, hc2, mul_inv, inv_div, div_I, div_eq_mul_inv]
    ring

/-- The function of the disc that the Cayley transformation carries to `q`. -/
def pushDisc (q : ℂ → ℂ) (w : ℂ) : ℂ :=
  q (I * (w + 1) / (w - 1)) * (-4 / (w - 1) ^ 4)

/-- The imaginary part of the inverse Cayley transformation. -/
theorem im_inv_cayley (hw : w ≠ 1) : (I * (w + 1) / (w - 1)).im = (‖w‖ ^ 2 - 1) / ‖w - 1‖ ^ 2 := by
  have h : normSq (w - 1) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 hw)).ne'
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_im, ← sub_div]
  refine congrArg (· / _) ?_
  simp [normSq_apply]
  ring

/-- The transported function is holomorphic on the disc, with the bound of the disc. -/
theorem pushDisc_spec (hd : DifferentiableOn ℂ q {z | z.im < 0})
    (hq : ∀ z : ℂ, z.im < 0 → z.im ^ 2 * ‖q z‖ ≤ k / 2) :
    DifferentiableOn ℂ (pushDisc q) (ball 0 1) ∧
      ∀ w : ℂ, ‖w‖ < 1 → (1 - ‖w‖ ^ 2) ^ 2 * ‖pushDisc q w‖ ≤ 2 * k := by
  have key : ∀ w : ℂ, ‖w‖ < 1 → w - 1 ≠ 0 ∧ (I * (w + 1) / (w - 1)).im < 0 := fun w hw => by
    have h1 : w ≠ 1 := fun h => by simp [h] at hw
    refine ⟨sub_ne_zero.2 h1, ?_⟩
    rw [im_inv_cayley h1]
    refine div_neg_of_neg_of_pos ?_ (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 h1)) 2)
    nlinarith [norm_nonneg w]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, h2⟩ := key w (mem_ball_zero_iff.1 hw)
    have ho : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
    have hi : DifferentiableAt ℂ (fun w : ℂ => I * (w + 1) / (w - 1)) w :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => I * (w + 1)) w).div (by fun_prop) h1
    exact (((hd.differentiableAt (ho.mem_nhds h2)).comp w hi).mul
      ((differentiableAt_const (-4 : ℂ)).div
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (w - 1) ^ 4) w)
        (pow_ne_zero 4 h1))).differentiableWithinAt
  · obtain ⟨h1, h2⟩ := key w hw
    have h := hq _ h2
    rw [im_inv_cayley (sub_ne_zero.1 h1)] at h
    rw [pushDisc, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
    refine le_of_eq_of_le ?_ (show 4 * (((‖w‖ ^ 2 - 1) / ‖w - 1‖ ^ 2) ^ 2 *
      ‖q (I * (w + 1) / (w - 1))‖) ≤ 2 * k by linarith)
    field_simp
    ring

/-- The pushed function is carried to `q`. -/
theorem pushDisc_cayley (hz : z ≠ I) :
    pushDisc q (moebiusMap cayley z) * moebiusDeriv cayley z ^ 2 = q z := by
  obtain ⟨e1, e2⟩ := moebiusMap_cayley z
  have h : z - I ≠ 0 := sub_ne_zero.2 hz
  have h1 : (z + I) / (z - I) - 1 = 2 * I / (z - I) := by field_simp; ring
  have h2 : I * ((z + I) / (z - I) + 1) / ((z + I) / (z - I) - 1) = z := by
    rw [h1]; field_simp; ring
  rw [pushDisc, e1, e2, h2, h1]
  field_simp
  ring_nf
  simp

/-- The Cayley transformation sends a point of the closed lower half plane into the closed disc,
and only those. -/
theorem norm_cayley_le_one_iff (hz : z ≠ I) : ‖moebiusMap cayley z‖ ≤ 1 ↔ z.im ≤ 0 := by
  rw [(moebiusMap_cayley z).1, norm_div, div_le_one (norm_pos_iff.2 (sub_ne_zero.2 hz)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp
  constructor <;> intro h <;> linarith

/-- The coefficient of the half plane is the pullback of that of the disc. -/
theorem halfCoefficient_eq (hz : z ≠ I) :
    halfCoefficient q z = beltramiPullback cayley (discCoefficient (pushDisc q)) z := by
  rw [halfCoefficient, beltramiPullback, discCoefficient]
  by_cases hy : 0 < z.im
  · rw [if_pos hy, if_neg ((norm_cayley_le_one_iff hz).not.2 hy.not_ge), outerCoefficient]
    obtain ⟨e1, e2⟩ := moebiusMap_cayley z
    have h : z - I ≠ 0 := sub_ne_zero.2 hz
    have h' : z + I ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp at this
      linarith
    have hc : conj z + I ≠ 0 := fun h0 =>
      hz (sub_eq_zero.1 (by simpa [sub_eq_add_neg] using congrArg conj h0))
    have hc' : conj z - I ≠ 0 := fun h0 => h' (by simpa using congrArg conj h0)
    have hw : conj ((z + I) / (z - I))⁻¹ = (conj z + I) / (conj z - I) := by
      simp [map_div₀, sub_eq_add_neg]
    have h1 : (conj z + I) / (conj z - I) - 1 = 2 * I / (conj z - I) := by field_simp; ring
    have h2 : I * ((conj z + I) / (conj z - I) + 1) / ((conj z + I) / (conj z - I) - 1) =
        conj z := by
      rw [h1]; field_simp; ring
    rw [e1, e2, hw, pushDisc, h2, h1, im_eq_sub_conj]
    simp only [map_div₀, map_pow, map_mul, map_sub, map_neg, map_add, conj_I, Complex.conj_ofNat,
      sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp
    ring_nf
  · rw [if_neg hy, if_pos ((norm_cayley_le_one_iff hz).2 (not_lt.1 hy)), zero_mul]

/-- The coefficient of the half plane is measurable. -/
theorem aestronglyMeasurable_halfCoefficient (hd : DifferentiableOn ℂ q {z | z.im < 0}) :
    AEStronglyMeasurable (halfCoefficient q) volume := by
  have hU : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const measurable_im
  rw [show halfCoefficient q =
    {z : ℂ | 0 < z.im}.indicator fun z => -2 * (z.im : ℂ) ^ 2 * q (conj z) from
    funext fun z => by simp [halfCoefficient, Set.indicator_apply]]
  refine (aestronglyMeasurable_indicator_iff hU).2 (ContinuousOn.aestronglyMeasurable ?_ hU)
  exact (by fun_prop : Continuous fun z : ℂ => -2 * (z.im : ℂ) ^ 2).continuousOn.mul
    (hd.continuousOn.comp continuous_conj.continuousOn fun z hz => by simpa using hz)

/-- The coefficient of the half plane has length at most `k`. -/
theorem norm_halfCoefficient_le (hk : 0 ≤ k)
    (hq : ∀ z : ℂ, z.im < 0 → z.im ^ 2 * ‖q z‖ ≤ k / 2) (z : ℂ) : ‖halfCoefficient q z‖ ≤ k := by
  unfold halfCoefficient
  split_ifs with h
  · have h2 := hq (conj z) (by simpa using h)
    rw [conj_im, neg_sq] at h2
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_real, Real.norm_eq_abs,
      sq_abs]
    linarith
  · simpa using hk

/-- **The section of Ahlfors and Weill.**  The normalised solution with the coefficient of `q` is
univalent in the lower half plane, with Schwarzian derivative `q`. -/
theorem schwarzianOf_eq_of_halfCoefficient (hk0 : 0 ≤ k) (hk : k < 1)
    (hd : DifferentiableOn ℂ q {z | z.im < 0})
    (hq : ∀ z : ℂ, z.im < 0 → z.im ^ 2 * ‖q z‖ ≤ k / 2) {F : ℂ ≃ₜ ℂ} {a b : ℂ → ℂ}
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F a b)
    (hb : ∀ᵐ z, b z = halfCoefficient q z * a z) (hz : z.im < 0) :
    DifferentiableAt ℂ F z ∧ deriv F z ≠ 0 ∧ schwarzianOf (deriv F) z = q z := by
  obtain ⟨hpd, hpb⟩ := pushDisc_spec hd hq
  obtain ⟨hm, G, a', G0, G1, hG, hGd, hGS⟩ := exists_solution_discCoefficient hk0 hk hpd hpb
  have hae : halfCoefficient q =ᵐ[volume] beltramiPullback cayley (discCoefficient (pushDisc q)) :=
    (Measure.ae_ne volume I).mono fun z hz => halfCoefficient_eq hz
  obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions hk0 hk hm
    (ae_of_all _ (norm_discCoefficient_le hk0 hpb)) cayley hae
    (aestronglyMeasurable_halfCoefficient hd) G0 G1 hG (ae_of_all _ fun _ => rfl) F0 F1 hF hb
  have hne : ∀ u : ℂ, u.im < 0 → u ≠ I := fun u hu h => by simp [h] at hu; linarith
  have hden : ∀ u : ℂ, u.im < 0 → cayley 1 0 * u + cayley 1 1 ≠ 0 := fun u hu => by
    rw [cayley_denom]
    exact mul_ne_zero (by simp [Complex.ext_iff]) (sub_ne_zero.2 (hne u hu))
  have heq : ∀ u : ℂ, u.im < 0 → M 1 0 * G (moebiusMap cayley u) + M 1 1 ≠ 0 ∧
      F u = moebiusMap M (G (moebiusMap cayley u)) := fun u hu => by
    have h := hM (u : OnePoint ℂ)
    rw [moebiusAtInfinity_coe_of_ne (hden u hu)] at h
    change ((F u : ℂ) : OnePoint ℂ) =
      moebiusAtInfinity M ((G (moebiusMap cayley u) : ℂ) : OnePoint ℂ) at h
    have hd' := denom_ne_zero_of_ne_infty (h.symm ▸ OnePoint.coe_ne_infty (F u))
    rw [moebiusAtInfinity_coe_of_ne hd'] at h
    exact ⟨hd', OnePoint.coe_injective h⟩
  set w := moebiusMap cayley z with hwdef
  have hw : ‖w‖ < 1 := by
    refine lt_of_le_of_ne ((norm_cayley_le_one_iff (hne z hz)).2 hz.le) fun h => ?_
    rw [hwdef, (moebiusMap_cayley z).1, norm_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne z hz))), Complex.norm_def,
      Complex.norm_def, Real.sqrt_inj (normSq_nonneg _) (normSq_nonneg _), normSq_apply,
      normSq_apply] at h
    simp at h
    linarith
  obtain ⟨hG', hS⟩ := hGS w (mem_ball_zero_iff.2 hw)
  have hGa : AnalyticAt ℂ G w := hGd.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
  have hev : ⇑F =ᶠ[𝓝 z] fun u => moebiusMap M (G (moebiusMap cayley u)) := by
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz] with u hu
    exact (heq u hu).2
  have hC := hasDerivAt_moebiusMap (hden z hz)
  have hCa : AnalyticAt ℂ (moebiusMap cayley) z :=
    (analyticAt_const.mul analyticAt_id |>.add analyticAt_const).div
      (analyticAt_const.mul analyticAt_id |>.add analyticAt_const) (hden z hz)
  have hC0 : deriv (moebiusMap cayley) z ≠ 0 := hC.deriv ▸ moebiusDeriv_ne_zero (hden z hz)
  have hGC : HasDerivAt (fun u => G (moebiusMap cayley u))
      (deriv G w * moebiusDeriv cayley z) z := hGa.differentiableAt.hasDerivAt.comp z hC
  have hFd := ((hasDerivAt_moebiusMap (heq z hz).1).comp z hGC).congr_of_eventuallyEq hev
  refine ⟨hFd.differentiableAt, ?_, ?_⟩
  · rw [hFd.deriv]
    exact mul_ne_zero (moebiusDeriv_ne_zero (heq z hz).1)
      (mul_ne_zero hG' (moebiusDeriv_ne_zero (hden z hz)))
  · have hfa : AnalyticAt ℂ (fun u => G (moebiusMap cayley u)) z :=
      AnalyticAt.comp (g := ⇑G) (f := moebiusMap cayley) hGa hCa
    have hdet : cayley 0 0 * cayley 1 1 - cayley 0 1 * cayley 1 0 ≠ 0 := by
      rw [det_entries]; exact one_ne_zero
    rw [schwarzianOf_congr hev]
    have h1 : schwarzianOf (deriv fun u => moebiusMap M (G (moebiusMap cayley u))) z =
        schwarzianOf (deriv fun u => G (moebiusMap cayley u)) z :=
      schwarzianOf_moebius_comp (by rw [det_entries]; exact one_ne_zero) hfa
        (hGC.deriv ▸ mul_ne_zero hG' (moebiusDeriv_ne_zero (hden z hz))) (heq z hz).1
    have h2 : schwarzianOf (deriv (moebiusMap cayley)) z = 0 :=
      schwarzianOf_linearFractional hdet (hden z hz)
    rw [h1, schwarzianOf_comp hGa hCa hG' hC0, h2, add_zero, hS, hC.deriv]
    exact pushDisc_cayley (hne z hz)

/-- **Naturality.**  A real Möbius transformation pulls the coefficient of `q` back to that of the
pullback of `q` as a quadratic differential on the lower half plane. -/
theorem beltramiPullback_halfCoefficient {g : SL(2, ℂ)} (hg : ∀ i j, conj (g i j) = g i j)
    {q' : ℂ → ℂ} (hinv : ∀ z : ℂ, z.im < 0 → q (moebiusMap g z) * moebiusDeriv g z ^ 2 = q' z)
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    beltramiPullback g (halfCoefficient q) z = halfCoefficient q' z := by
  set N := g 1 0 * z + g 1 1 with hN
  have hcz : conj N = g 1 0 * conj z + g 1 1 := by simp [hN, hg]
  have hc : conj (moebiusMap g z) = moebiusMap g (conj z) := by
    simp [moebiusMap, map_div₀, hg]
  have him : ((moebiusMap g z).im : ℂ) = (z.im : ℂ) / (N * conj N) := by
    rw [im_eq_sub_conj (moebiusMap g z), hc, im_eq_sub_conj z, moebiusMap, moebiusMap, ← hN, ← hcz,
      div_sub_div _ _ hz ((map_ne_zero (starRingEnd ℂ)).2 hz), div_right_comm]
    refine congrArg (· / _) (congrArg (· / _) ?_)
    rw [hcz, hN]
    linear_combination (z - conj z) * det_entries g
  have hre : (moebiusMap g z).im = z.im / normSq N := by
    rw [mul_conj, ← ofReal_div] at him
    exact_mod_cast him
  rw [beltramiPullback, halfCoefficient, halfCoefficient]
  have hpos : 0 < normSq N := normSq_pos.2 hz
  by_cases hy : 0 < z.im
  · rw [if_pos (hre ▸ div_pos hy hpos), if_pos hy, hc, him]
    have h := hinv (conj z) (by simpa using hy)
    have hcd : moebiusDeriv g (conj z) = ((conj N) ^ 2)⁻¹ := by rw [moebiusDeriv, hcz]
    rw [hcd] at h
    have hc0 : conj N ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hz
    rw [show moebiusDeriv g z = (N ^ 2)⁻¹ from rfl, map_inv₀, map_pow, ← h]
    field_simp
  · rw [if_neg hy, if_neg, zero_mul]
    rw [hre, div_pos_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hy h
    · exact h.not_ge hpos.le

end Kleinian.Schwarzian
