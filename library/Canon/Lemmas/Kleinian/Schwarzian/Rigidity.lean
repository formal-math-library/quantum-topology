/-
Normalised maps with the same Schwarzian derivative on the lower half plane.
-/
import Canon.Lemmas.Kleinian.Schwarzian.HalfPlane
import Canon.Lemmas.Kleinian.Teichmueller.Conjugation

/-!
# The Schwarzian derivative on the lower half plane determines the boundary values

A function with Schwarzian derivative zero on a connected open set is linear fractional, since
the reciprocal of its derivative is a quadratic polynomial with double root.  So two homeomorphisms
of the plane fixing `0` and `1`, holomorphic below the real line with the same Schwarzian
derivative there, agree on the closed lower half plane.  In particular a normalised map whose
coefficient vanishes below and whose Schwarzian derivative `q` has `y² |q| ≤ k / 2` agrees there
with the solution for `halfCoefficient q`, of dilatation at most `k`.

## Main results

* `Kleinian.Schwarzian.exists_linearFractional_of_schwarzianOf_eq_zero`
* `Kleinian.Schwarzian.eqOn_of_schwarzianOf_eq`
* `Kleinian.Schwarzian.differentiableOn_of_coefficient_eq_zero`
* `Kleinian.Schwarzian.schwarzianOf_moebiusMap_mul_sq`: equivariant maps give differentials.
* `Kleinian.Schwarzian.exists_eqOn_halfCoefficient`
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open StableMappingClass.Moduli MeasurableRiemann TopologicalRecursion Kleinian.Deformation
open scoped MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Schwarzian

variable {U : Set ℂ} {h : ℂ → ℂ} {F G : ℂ ≃ₜ ℂ} {k : ℝ}

/-- **A function with Schwarzian derivative zero is linear fractional.** -/
theorem exists_linearFractional_of_schwarzianOf_eq_zero (hU : IsOpen U) (hUc : IsPreconnected U)
    (hh : DifferentiableOn ℂ h U) (hne : ∀ z ∈ U, deriv h z ≠ 0)
    (h0 : ∀ z ∈ U, schwarzianOf (deriv h) z = 0) (hUne : U.Nonempty) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ z ∈ U, c * z + d ≠ 0 ∧ h z = (a * z + b) / (c * z + d) := by
  obtain ⟨z₀, hz₀⟩ := hUne
  have d1 := hh.deriv hU
  have d2 := d1.deriv hU
  have hat : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f U → ∀ z ∈ U, HasDerivAt f (deriv f z) z :=
    fun hf z hz => (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  -- `r = 1 / h'` has a constant second derivative `c₂ = (r')² / (2 r)`
  set r : ℂ → ℂ := fun z => (deriv h z)⁻¹
  set s : ℂ → ℂ := fun z => -deriv (deriv h) z / deriv h z ^ 2
  set c₂ : ℂ → ℂ := fun z => s z ^ 2 / (2 * r z)
  have hr : ∀ z ∈ U, HasDerivAt r (s z) z := fun z hz => (hat d1 z hz).inv (hne z hz)
  have hs : ∀ z ∈ U, HasDerivAt s (c₂ z) z := fun z hz => by
    refine ((hat d2 z hz).neg.div ((hat d1 z hz).pow 2) (pow_ne_zero 2 (hne z hz))).congr_deriv ?_
    have h3 := h0 z hz
    rw [schwarzianOf, sub_eq_zero, div_eq_iff (hne z hz)] at h3
    simp only [c₂, s, r, Pi.pow_apply, Pi.neg_apply, h3]
    field_simp [hne z hz]
    ring
  have hr0 : ∀ z ∈ U, r z ≠ 0 := fun z hz => inv_ne_zero (hne z hz)
  have hc : ∀ z ∈ U, HasDerivAt c₂ 0 z := fun z hz => by
    refine (((hs z hz).pow 2).div ((hr z hz).const_mul 2)
      (mul_ne_zero two_ne_zero (hr0 z hz))).congr_deriv ?_
    simp only [c₂, Pi.pow_apply]
    field_simp [hr0 z hz]
    ring
  obtain ⟨A, hA⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz => (hc z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hc z hz).deriv)
  have hlin : ∀ z ∈ U, HasDerivAt (fun z => s z - A * z) 0 z := fun z hz =>
    ((hs z hz).sub ((hasDerivAt_id z).const_mul A)).congr_deriv (by rw [hA z hz]; ring)
  obtain ⟨B, hB⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz => (hlin z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hlin z hz).deriv)
  have key : ∀ z ∈ U, (A * z + B) ^ 2 = 2 * A * r z := fun z hz => by
    have h1 : s z = A * z + B := by linear_combination hB z hz
    rw [← h1, ← hA z hz]
    simp only [c₂]
    field_simp [hr0 z hz]
  rcases eq_or_ne A 0 with rfl | hA0
  · have hB0 : B = 0 := by simpa using key z₀ hz₀
    have hd' : ∀ z ∈ U, HasDerivAt (deriv h) 0 z := fun z hz => by
      refine (hat d1 z hz).congr_deriv ?_
      have h1 := hB z hz
      simpa [s, hB0, hne z hz] using h1
    obtain ⟨α, hα⟩ := hU.exists_is_const_of_deriv_eq_zero hUc d1 fun z hz => (hd' z hz).deriv
    have hd : ∀ z ∈ U, HasDerivAt (fun z => h z - α * z) 0 z := fun z hz =>
      ((hat hh z hz).sub ((hasDerivAt_id z).const_mul α)).congr_deriv (by rw [hα z hz]; ring)
    obtain ⟨β, hβ⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) fun z hz => (hd z hz).deriv
    refine ⟨α, β, 0, 1, ?_, fun z hz => ⟨by simp, ?_⟩⟩
    · rw [← hα z₀ hz₀]; simpa using hne z₀ hz₀
    · simp only [zero_mul, zero_add, div_one]
      linear_combination hβ z hz
  · have hden : ∀ z ∈ U, A * z + B ≠ 0 := fun z hz hz0 => hr0 z hz <| by
      simpa [hz0, hA0] using (key z hz).symm
    have hd : ∀ z ∈ U, HasDerivAt (fun z => h z + 2 / (A * z + B)) 0 z := fun z hz => by
      refine ((hat hh z hz).add ((hasDerivAt_const z (2 : ℂ)).div
        (((hasDerivAt_id z).const_mul A).add_const B) (hden z hz))).congr_deriv ?_
      have h1 := key z hz
      simp only [r] at h1
      simp only [id]
      field_simp [hne z hz, hden z hz] at h1 ⊢
      linear_combination h1
    obtain ⟨C, hC⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) fun z hz => (hd z hz).deriv
    refine ⟨C * A, C * B - 2, A, B, ?_, fun z hz => ⟨hden z hz, ?_⟩⟩
    · ring_nf
      simpa using hA0
    · rw [← hC z hz]
      field_simp [hden z hz]
      ring

/-- A linear fractional map is the map of a transformation of determinant one. -/
theorem exists_moebiusMap_eq {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    ∃ M : SL(2, ℂ), ∀ z, c * z + d ≠ 0 →
      M 1 0 * z + M 1 1 ≠ 0 ∧ moebiusMap M z = (a * z + b) / (c * z + d) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (a * d - b * c)⁻¹
  have hr0 : r ≠ 0 := fun h => inv_ne_zero hdet (by simp [hr, h])
  refine ⟨⟨!![r * a, r * b; r * c, r * d], ?_⟩, fun z hz => ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination inv_mul_cancel₀ hdet - (a * d - b * c) * hr
  · have e : r * c * z + r * d = r * (c * z + d) := by ring
    refine ⟨by simpa [e] using mul_ne_zero hr0 hz, ?_⟩
    simp only [moebiusMap]
    simp [e, show r * a * z + r * b = r * (a * z + b) by ring, mul_div_mul_left _ _ hr0]

/-- **The Schwarzian derivative below determines the map on the closed lower half plane.** -/
theorem eqOn_of_schwarzianOf_eq (F0 : F 0 = 0) (F1 : F 1 = 1) (G0 : G 0 = 0) (G1 : G 1 = 1)
    (hF : DifferentiableOn ℂ F {z | z.im < 0}) (hG : DifferentiableOn ℂ G {z | z.im < 0})
    (hS : ∀ z : ℂ, z.im < 0 → schwarzianOf (deriv F) z = schwarzianOf (deriv G) z) :
    EqOn F G {z | z.im ≤ 0} := by
  set L : Set ℂ := {z | z.im < 0}
  have hL : IsOpen L := isOpen_lt continuous_im continuous_const
  have hU : IsOpen (F '' L) := F.isOpenMap _ hL
  have hF' : ∀ z ∈ L, deriv F z ≠ 0 := fun z hz =>
    deriv_ne_zero_of_injOn hL hF F.injective.injOn hz
  have hG' : ∀ z ∈ L, deriv G z ≠ 0 := fun z hz =>
    deriv_ne_zero_of_injOn hL hG G.injective.injOn hz
  have hsymm : ∀ z ∈ L, HasDerivAt F.symm (deriv F z)⁻¹ (F z) := fun z hz => by
    refine HasDerivAt.of_local_left_inverse F.symm.continuous.continuousAt ?_ (hF' z hz)
      (Eventually.of_forall F.apply_symm_apply)
    rw [F.symm_apply_apply]
    exact (hF.differentiableAt (hL.mem_nhds hz)).hasDerivAt
  set h : ℂ → ℂ := fun w => G (F.symm w)
  have hh : ∀ z ∈ L, HasDerivAt h (deriv G z * (deriv F z)⁻¹) (F z) := fun z hz => by
    refine HasDerivAt.comp (F z) ?_ (hsymm z hz)
    rw [F.symm_apply_apply]
    exact (hG.differentiableAt (hL.mem_nhds hz)).hasDerivAt
  have hhd : DifferentiableOn ℂ h (F '' L) := by
    rintro w ⟨z, hz, rfl⟩
    exact (hh z hz).differentiableAt.differentiableWithinAt
  have hhne : ∀ w ∈ F '' L, deriv h w ≠ 0 := by
    rintro w ⟨z, hz, rfl⟩
    rw [(hh z hz).deriv]
    exact mul_ne_zero (hG' z hz) (inv_ne_zero (hF' z hz))
  have h0 : ∀ w ∈ F '' L, schwarzianOf (deriv h) w = 0 := by
    rintro w ⟨z, hz, rfl⟩
    have hc := schwarzianOf_comp (hhd.analyticAt (hU.mem_nhds (mem_image_of_mem F hz)))
      (hF.analyticAt (hL.mem_nhds hz)) (hhne _ (mem_image_of_mem F hz)) (hF' z hz)
    rw [show (fun u => h (F u)) = ⇑G from funext fun u => congrArg G (F.symm_apply_apply u),
      hS z hz, eq_comm, add_eq_right, mul_eq_zero] at hc
    exact hc.resolve_right (pow_ne_zero 2 (hF' z hz))
  obtain ⟨a, b, c, d, hdet, hlf⟩ := exists_linearFractional_of_schwarzianOf_eq_zero hU
    ((convex_halfSpace_im_lt 0).isPreconnected.image F F.continuous.continuousOn) hhd hhne h0
    (Set.Nonempty.image F ⟨-I, by simp [L]⟩)
  obtain ⟨M, hM⟩ := exists_moebiusMap_eq hdet
  -- the identity of the sphere maps `G = M ∘ F` passes to the closure
  set T : Set (OnePoint ℂ) :=
    {x | G.onePointCongr x = moebiusAtInfinity M (F.onePointCongr x)}
  have hT : IsClosed T := isClosed_eq G.onePointCongr.continuous
    ((moebiusHomeomorph M).continuous.comp F.onePointCongr.continuous)
  have hLT : ((↑) '' L : Set (OnePoint ℂ)) ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hlf (F z) (mem_image_of_mem F hz)
    obtain ⟨h3, h4⟩ := hM _ h1
    show G.onePointCongr (z : OnePoint ℂ) = moebiusAtInfinity M (F.onePointCongr (z : OnePoint ℂ))
    simp only [onePointCongr_coe, moebiusAtInfinity_coe_of_ne h3, h4, ← h2, h,
      F.symm_apply_apply]
  have hclos : ∀ z : ℂ, z.im ≤ 0 → (z : OnePoint ℂ) ∈ T := fun z hz => by
    have hzc : z ∈ closure L := by rw [closure_setOfPred_im_lt]; exact hz
    exact closure_minimal hLT hT
      (image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hzc))
  have hinf : ∞ ∈ T := by
    refine closure_minimal hLT hT (mem_closure_of_tendsto
      (f := fun n : ℕ => (((-(n + 1 : ℝ) : ℝ) * I : ℂ) : OnePoint ℂ)) (b := atTop) ?_
      (Eventually.of_forall fun n => mem_image_of_mem _ (by
        show ((-(n + 1 : ℝ) : ℝ) * I : ℂ).im < 0
        simp; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])))
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, norm_I, mul_one, norm_real, norm_neg, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hfix : M = 1 ∨ M = -1 := by
    have e0 := hclos 0 (by simp)
    have e1 := hclos 1 (by simp)
    refine eq_or_eq_neg_one_of_fixed ?_ ?_ ?_
    · simpa [T, onePointCongr_coe, F0, G0] using e0.symm
    · simpa [T, onePointCongr_coe, F1, G1] using e1.symm
    · exact hinf.symm
  intro z hz
  have e := hclos z hz
  refine OnePoint.coe_injective (Eq.symm ?_)
  have e' : ∀ w : ℂ, moebiusAtInfinity M (w : OnePoint ℂ) = (w : OnePoint ℂ) := fun w => by
    rcases hfix with rfl | rfl <;> simp [moebiusAtInfinity_coe, moebiusMap]
  simpa [T, onePointCongr_coe, e'] using e

/-- A weak solution is holomorphic where its coefficient vanishes. -/
theorem differentiableOn_of_coefficient_eq_zero {p r μ : ℂ → ℂ} (hF : HasWeakWirtinger F p r)
    (hr : ∀ᵐ z, r z = μ z * p z) (hU : IsOpen U) (hμ : ∀ᵐ z, z ∈ U → μ z = 0) :
    DifferentiableOn ℂ F U := by
  obtain ⟨g, hg, hgF⟩ := exists_differentiableOn_ae_eq hU
    (F.continuous.locallyIntegrable.locallyIntegrableOn _) fun φ hφ hc hsub => by
      rw [hF.integral_right φ hφ hc, neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hr, hμ] with z hz hz'
      by_cases h : z ∈ U
      · simp [hz, hz' h]
      · simp [image_eq_zero_of_notMem_tsupport fun h' => h (hsub h')]
  exact hg.congr (Measure.eqOn_open_of_ae_eq hgF hU F.continuous.continuousOn hg.continuousOn)

/-- **Equivariant maps give quadratic differentials.**  If `F ∘ g = M ∘ H` for a
real transformation `g`, the Schwarzian derivative of `F` below pulls back to that of `H`. -/
theorem schwarzianOf_moebiusMap_mul_sq {H : ℂ ≃ₜ ℂ} (hF : DifferentiableOn ℂ F {z | z.im < 0})
    (hH : DifferentiableOn ℂ H {z | z.im < 0})
    {g : SL(2, ℂ)} (hg : ∀ i j, conj (g i j) = g i j) {M : SL(2, ℂ)}
    (hM : ∀ x, F.onePointCongr (moebiusAtInfinity g x) =
      moebiusAtInfinity M (H.onePointCongr x)) {z : ℂ} (hz : z.im < 0) :
    schwarzianOf (deriv F) (moebiusMap g z) * moebiusDeriv g z ^ 2 =
      schwarzianOf (deriv H) z := by
  have hL : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hden : ∀ u : ℂ, u.im < 0 → g 1 0 * u + g 1 1 ≠ 0 := fun u hu h => by
    have h' : g 1 0 * conj u + g 1 1 = 0 := by simpa [hg] using congrArg conj h
    have hne : u - conj u ≠ 0 := fun e =>
      hu.ne (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm)
    have h0 : g 1 0 = 0 :=
      (mul_eq_zero.1 (show g 1 0 * (u - conj u) = 0 by linear_combination h - h')).resolve_right hne
    rw [h0, zero_mul, zero_add] at h
    simpa [h0, h] using det_entries g
  have him : ∀ u : ℂ, u.im < 0 → (moebiusMap g u).im < 0 := fun u hu => by
    have hN := normSq_pos.2 (hden u hu)
    have hd := congrArg Complex.re (det_entries g)
    simp only [sub_re, mul_re, one_re] at hd
    rw [moebiusMap, div_im, ← sub_div]
    refine div_neg_of_neg_of_pos ?_ hN
    simp [conj_eq_iff_im.1 (hg _ _)] at hd ⊢
    nlinarith [hd, mul_neg_of_pos_of_neg zero_lt_one hu]
  have heq : ∀ u : ℂ, u.im < 0 → M 1 0 * H u + M 1 1 ≠ 0 ∧
      F (moebiusMap g u) = moebiusMap M (H u) := fun u hu => by
    have h := hM (u : OnePoint ℂ)
    rw [moebiusAtInfinity_coe_of_ne (hden u hu), onePointCongr_coe, onePointCongr_coe] at h
    have hd' := denom_ne_zero_of_ne_infty (h.symm ▸ OnePoint.coe_ne_infty (F (moebiusMap g u)))
    rw [moebiusAtInfinity_coe_of_ne hd'] at h
    exact ⟨hd', OnePoint.coe_injective h⟩
  have hev : (fun u => F (moebiusMap g u)) =ᶠ[𝓝 z] fun u => moebiusMap M (H u) :=
    (hL.eventually_mem hz).mono fun u hu => (heq u hu).2
  have hFa := fun (u : ℂ) (hu : u.im < 0) => hF.analyticAt (hL.mem_nhds hu)
  have hF' := fun (u : ℂ) (hu : u.im < 0) => deriv_ne_zero_of_injOn hL hF F.injective.injOn hu
  have hga : AnalyticAt ℂ (moebiusMap g) z :=
    (analyticAt_const.mul analyticAt_id |>.add analyticAt_const).div
      (analyticAt_const.mul analyticAt_id |>.add analyticAt_const) (hden z hz)
  have hdet : ∀ N : SL(2, ℂ), N 0 0 * N 1 1 - N 0 1 * N 1 0 ≠ 0 := fun N => by
    rw [det_entries]; exact one_ne_zero
  have h1 : schwarzianOf (deriv fun u => moebiusMap M (H u)) z = schwarzianOf (deriv H) z :=
    schwarzianOf_moebius_comp (hdet M) (hH.analyticAt (hL.mem_nhds hz))
      (deriv_ne_zero_of_injOn hL hH H.injective.injOn hz) (heq z hz).1
  have h2 : schwarzianOf (deriv (moebiusMap g)) z = 0 :=
    schwarzianOf_linearFractional (hdet g) (hden z hz)
  have hgd := hasDerivAt_moebiusMap (hden z hz)
  rw [← h1, ← schwarzianOf_congr hev, schwarzianOf_comp (hFa _ (him z hz)) hga
    (hF' _ (him z hz)) (hgd.deriv ▸ moebiusDeriv_ne_zero (hden z hz)), h2, add_zero, hgd.deriv]

/-- **The section represents small classes.**  If the coefficient of `F` vanishes below and the
Schwarzian derivative `q` there has `y² |q| ≤ k / 2`, then on the closed lower half plane `F` is
the normalised solution with coefficient `halfCoefficient q`. -/
theorem exists_eqOn_halfCoefficient (hk0 : 0 ≤ k) (hk : k < 1) {p r μ : ℂ → ℂ} (F0 : F 0 = 0)
    (F1 : F 1 = 1) (hF : HasWeakWirtinger F p r) (hr : ∀ᵐ z, r z = μ z * p z)
    (hμ : ∀ᵐ z : ℂ, z.im < 0 → μ z = 0)
    (hq : ∀ z : ℂ, z.im < 0 → z.im ^ 2 * ‖schwarzianOf (deriv F) z‖ ≤ k / 2) :
    ∃ (H : ℂ ≃ₜ ℂ) (a : ℂ → ℂ), H 0 = 0 ∧ H 1 = 1 ∧
      HasWeakWirtinger H a (fun z => halfCoefficient (schwarzianOf (deriv F)) z * a z) ∧
      EqOn F H {z | z.im ≤ 0} := by
  set q := schwarzianOf (deriv F)
  set L : Set ℂ := {z | z.im < 0}
  have hL : IsOpen L := isOpen_lt continuous_im continuous_const
  have hFd : DifferentiableOn ℂ F L := differentiableOn_of_coefficient_eq_zero hF hr hL hμ
  have hqd : DifferentiableOn ℂ q L := fun z hz =>
    (((((hFd.deriv hL).deriv hL).deriv hL).differentiableAt (hL.mem_nhds hz)).div
      ((hFd.deriv hL).differentiableAt (hL.mem_nhds hz))
      (deriv_ne_zero_of_injOn hL hFd F.injective.injOn hz) |>.sub
      (((((hFd.deriv hL).deriv hL).differentiableAt (hL.mem_nhds hz)).div
        ((hFd.deriv hL).differentiableAt (hL.mem_nhds hz))
        (deriv_ne_zero_of_injOn hL hFd F.injective.injOn hz)).pow 2 |>.const_mul
        (3 / 2 : ℂ))).differentiableWithinAt
  obtain ⟨H, a, H0, H1, hH⟩ := Teichmueller.exists_solution hk0 hk
    (aestronglyMeasurable_halfCoefficient hqd) (ae_of_all _ (norm_halfCoefficient_le hk0 hq))
  have key := fun (z : ℂ) (hz : z.im < 0) => schwarzianOf_eq_of_halfCoefficient hk0 hk hqd hq H0 H1 hH
    (ae_of_all _ fun _ => rfl) hz
  exact ⟨H, a, H0, H1, hH, eqOn_of_schwarzianOf_eq F0 F1 H0 H1 hFd
    (fun z hz => (key z hz).1.differentiableWithinAt) fun z hz => (key z hz).2.2.symm⟩

end Kleinian.Schwarzian
