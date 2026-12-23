/-
The translation of a symplectisation as a function in the kernel of the operator of a curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndFrames
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NormalQuotients
import Canon.Lemmas.FloerApplications.Taubes.Surface.DecayingFields

/-!
# The translation as a function

The translations of a symplectisation carry holomorphic curves to holomorphic curves.  So the
vertical vector field along a curve, modulo the tangent planes, is a function in the kernel of the
operator of the curve.  It decays at the punctures, where the curve is nearly vertical.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_isBigO_quotient`: the decay.
* `FarFloer.Taubes.IsTransverseFrame.exists_translationFunction`: the function.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

theorem fst_complexLine (x : M) (w : ℝ × Space) (c : ℂ) :
    (complexLine α J x w c).1 = c.re * w.1 - c.im * contactCovector α x w.2 := by
  rw [complexLine_apply, sub_eq_add_neg, ← mul_neg]
  rfl

theorem contactCovector_complexLine (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (x : M) (w : ℝ × Space) (c : ℂ) :
    contactCovector α x (complexLine α J x w c).2 =
      c.re * contactCovector α x w.2 + c.im * w.1 := by
  have h1 := congrArg Prod.fst (complexStructure_complexLine hα hJ x w c)
  rw [fst_complexLine, I_mul_re, I_mul_im] at h1
  have h2 : (complexStructure α J x (complexLine α J x w c)).1 =
    -contactCovector α x (complexLine α J x w c).2 := rfl
  linarith

/-- If the vertical vector is the sum of a multiple of a nearly vertical vector `d` and a vector in
the contact plane, then the latter is small. -/
theorem metricForm_complexLine_le (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {x : M}
    {d : ℝ × Space} {w : Space} {c s : ℂ} {T : ℝ} (hT : 0 < T)
    (hw : contactCovector α x w = 0)
    (h : ((1, 0) : ℝ × Space) = complexLine α J x (0, w) s + complexLine α J x d c)
    (hd : metricForm α J x (d - (T, 0)) (d - (T, 0)) ≤ (T / 2) ^ 2) :
    (‖s‖ * metricLength α J x (0, w)) ^ 2 ≤
      (2 / T) ^ 2 * metricForm α J x (d - (T, 0)) (d - (T, 0)) := by
  set u := complexLine α J x (0, w) s
  have h1 (r : ℝ) (v : ℝ × Space) : metricForm α J x (r, 0) v = r * v.1 := by
    rw [metricForm_apply, map_zero, zero_mul, zero_add, add_eq_left]
    exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl
  have h0 (r : ℝ) (v : ℝ × Space) : metricForm α J x (v - (r, 0)) (v - (r, 0)) =
      metricForm α J x v v - 2 * r * v.1 + r ^ 2 := by
    rw [map_sub, metricForm_comm hα hJ x _ v, map_sub, metricForm_comm hα hJ x _ (r, 0),
      metricForm_comm hα hJ x _ (r, 0), h1, h1, Prod.fst_sub]
    ring
  have h2 : u.1 = 0 := by simp [u, fst_complexLine, hw]
  have h3 : contactCovector α x u.2 = 0 := by
    simp [u, contactCovector_complexLine hα hJ, hw]
  have h4 := congrArg Prod.fst h
  have h5 := congrArg (fun v : ℝ × Space => contactCovector α x v.2) h
  simp only [Prod.fst_add, Prod.snd_add, map_add, map_zero, h2, h3, fst_complexLine,
    contactCovector_complexLine hα hJ, zero_add] at h4 h5
  have h6 : ‖c‖ ^ 2 * metricForm α J x d d = 1 + ‖s‖ ^ 2 * metricForm α J x (0, w) (0, w) := by
    have h7 := h0 1 u
    rw [← neg_sub, ← eq_sub_of_add_eq' h.symm, map_neg, metricForm_comm hα hJ, map_neg, neg_neg,
      metricForm_complexLine hα hJ, metricForm_complexLine hα hJ, h2] at h7
    linarith
  have h7 : 0 ≤ metricForm α J x (0, w) (0, w) := by
    obtain h0 | h0 := eq_or_ne ((0, w) : ℝ × Space) 0
    · rw [h0, map_zero]
    · exact (metricForm_self_pos hα hJ x h0).le
  rw [mul_pow, metricLength, Real.sq_sqrt h7]
  set P := ‖s‖ ^ 2 * metricForm α J x (0, w) (0, w)
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) h7
  have h8 : ‖c‖ ^ 2 * (d.1 ^ 2 + contactCovector α x d.2 ^ 2) = 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    nlinarith
  rw [h0] at hd ⊢
  set a := contactCovector α x d.2
  set G := metricForm α J x d d
  have hc : 0 < ‖c‖ ^ 2 := (sq_nonneg _).lt_of_ne fun h => by
    rw [← h, zero_mul] at h8
    exact zero_ne_one h8
  have h9 : ‖c‖ ^ 2 * (G - d.1 ^ 2 - a ^ 2) = P := by linear_combination h6 - h8
  have h10 : 0 ≤ G - d.1 ^ 2 - a ^ 2 := (mul_nonneg_iff_of_pos_left hc).1 (h9 ▸ hP)
  have h11 : T / 2 ≤ d.1 := by
    have h12 := abs_le_of_sq_le_sq (a := d.1 - T) (by nlinarith [sq_nonneg a]) (half_pos hT).le
    linarith [(abs_le.1 h12).1]
  have h12 : ‖c‖ ^ 2 ≤ (2 / T) ^ 2 := by
    rw [← inv_div T 2, inv_pow, ← one_div, le_div_iff₀ (by positivity), ← h8]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg a]) hc.le
  rw [← h9]
  exact mul_le_mul h12 (by nlinarith [sq_nonneg a, sq_nonneg (d.1 - T)]) h10 (sq_nonneg _)

variable {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- A vector in terms of a section of the normal bundle and the tangent plane. -/
theorem exists_eq_complexLine_add (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hh : v.IsHolomorphicAt α J z) (h0 : curveDeriv v z 1 ≠ 0)
    {n e w : ℝ × Space} {τ b : ℂ} (hb : b ≠ 0)
    (he : e = complexLine α J (v.map z).2 (normalPart α J v z n) τ)
    (he0 : normalPart α J v z e ≠ 0) : ∃ c, w = complexLine α J (v.map z).2 n
      (complexQuotient α J (v.map z).2 (normalPart α J v z e) (normalPart α J v z w) * τ) +
        complexLine α J (v.map z).2 (curveDeriv v z b) c := by
  have hN := normalPart_normalPart hα hJ hh h0
  have h4 : normalPart α J v z e = e := by rw [he, normalPart_complexLine hα hJ hh, hN]
  rw [h4] at he0 ⊢
  set t := complexQuotient α J (v.map z).2 e (normalPart α J v z w)
  have h3 : normalPart α J v z w =
      normalPart α J v z (complexLine α J (v.map z).2 n (t * τ)) := by
    rw [normalPart_complexLine hα hJ hh, ← complexLine_complexLine hα hJ, ← he]
    exact (complexLine_complexQuotient hα hJ hh h0 he0 h4 (hN w)).symm
  obtain ⟨a, ha⟩ := exists_add_curveDeriv (α := α) (J := J) (v := v) (z := z)
    (w - complexLine α J (v.map z).2 n (t * τ))
  rw [map_sub, h3, sub_self, zero_add, sub_eq_iff_eq_add'] at ha
  refine ⟨a / b, ha.trans (congrArg _ ?_)⟩
  rw [curveDeriv_eq_complexLine hα hJ hh, curveDeriv_eq_complexLine hα hJ hh b,
    complexLine_complexLine hα hJ, div_mul_cancel₀ a hb]

/-- The quotient of the vertical vector decays at the punctures. -/
theorem IsTransverseFrame.exists_isBigO_quotient [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : IsTransverseFrame α J v σ l e X T A) {t : v.Domain → ℂ}
    (ht : ∀ z ∈ immersedPart v, t z = normalQuotient α J v e z (1, 0)) {p : v.Domain}
    (hp : p ∈ v.punctures) : ∃ δ > 0,
      t =O[𝓝[≠] p] fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) := by
  have := hv.isCurve.2.1
  obtain ⟨ψ, k, hψ, hk⟩ := hv.exists_turns
  obtain ⟨C, m, hC, hC1⟩ := hψ.exists_isEnd p hp
  obtain ⟨T', c, δ, K, hT, hδ, h⟩ :=
    exists_end_estimates hα hn hJ hv.isCurve hv.isSurfaceField hp hC
  have h1 : ∀ᶠ z in 𝓝[≠] p, K * Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) ≤ T' / 2 := by
    have h3 := (Real.tendsto_exp_atBot.comp ((tendsto_re_endCoordinate p
      (σ p)).const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul K
    rw [mul_zero] at h3
    filter_upwards [h3.eventually_le_const (half_pos hT), eventually_abs_re_endCoordinate p (σ p)]
      with z h4 h5
    rwa [h5]
  have h2 : ∀ᶠ z in 𝓝[≠] p, 1 / 2 ≤ metricLength α J (v.map z).2 (0, ψ (v.map z).2) := by
    have h3 := hα.1.extDeriv.contMDiff_apply_vectorFields hψ.contMDiff
      fun x => IsSmoothEndomorphism.contMDiffAt_along hJ.1 (f := id) (hψ.contMDiff x)
    have h4 := (isOpen_lt continuous_const h3.continuous).mem_nhdsSet.2 fun y hy =>
      (by norm_num : (1 / 2 : ℝ) ^ 2 < 1).trans_eq (hC1 y hy).symm
    filter_upwards [(hC.tendsToEnd hα).near h4] with z hz
    refine Real.le_sqrt_of_sq_le ((hz 0 ⟨le_rfl, zero_le_one⟩).le.trans_eq
      (Eq.trans ?_ (metricForm_apply _ _ _).symm))
    rw [mul_zero, zero_add, contactCovector_apply, hψ.contact_apply, mul_zero, zero_add]
    rfl
  refine ⟨δ, hδ, .of_bound (4 * K / T') ?_⟩
  filter_upwards [h, h1, h2, hk p hp, eventually_mem_interior p,
    eventually_injective_curveDeriv hα hJ hn hv.isCurve hp] with z hz hz1 hz2 hze hzi hzj
  have hh := hv.isCurve.2.2.2.2.2.1 z hzi
  have h0 : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hzj (h.trans (map_zero _).symm))
  set τ := endTurn v p (σ p) (k p) z
  set b := conj (endTurn v p (σ p) (l p) z) * X z
  have hb : b ≠ 0 := mul_ne_zero ((map_ne_zero _).2 (norm_ne_zero_iff.1 (by
    rw [norm_endTurn]
    exact one_ne_zero))) (hv.isSurfaceField.ne_zero z hzi)
  obtain ⟨a, ha⟩ := exists_eq_complexLine_add (w := (1, 0)) hα hJ hh h0 hb hze
    (hv.normalPart_ne_zero z ⟨hzi, hzj⟩)
  have h5 := metricForm_complexLine_le hα hJ hT
    ((contactCovector_apply _ _).trans (hψ.contact_apply _)) ha
    ((Real.sqrt_le_left (half_pos hT).le).1 (hz.2.trans hz1))
  rw [← normalQuotient, ← ht z ⟨hzi, hzj⟩, norm_mul, norm_endTurn, mul_one] at h5
  have h6 := (Real.sqrt_nonneg _).trans hz.2
  have h7 := h5.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_left h6).1 hz.2) (sq_nonneg _))
  rw [← mul_pow] at h7
  have h8 := (mul_le_mul_of_nonneg_left hz2 (norm_nonneg (t z))).trans
    ((le_abs_self _).trans (abs_le_of_sq_le_sq h7 (mul_nonneg (by positivity) h6)))
  rw [Real.norm_eq_abs, Real.abs_exp]
  calc ‖t z‖ = 2 * (‖t z‖ * (1 / 2)) := by ring
    _ ≤ 2 * (2 / T' * (K * Real.exp (-δ * |(endCoordinate v p (σ p) z).re|))) := by gcongr
    _ = 4 * K / T' * Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) := by ring

/-- The structure is invariant under translations. -/
theorem linearisedEquation_vertical (r : ℝ) (z : v.Domain) :
    linearisedEquation α J v (fun _ => (r, 0)) z = 0 := by
  have h1 : sectionInChart v (fun _ => ((r, 0) : ℝ × Space)) z = fun _ => (r, 0) :=
    funext fun y => Prod.ext rfl (map_zero _)
  have h2 : alongDeriv v (fun _ => ((r, 0) : ℝ × Space)) z = 0 :=
    alongDeriv_eq (by rw [h1]; exact hasMFDerivAt_const _ _)
  refine ContinuousLinearMap.ext fun h => ?_
  rw [linearisedEquation_apply, h2]
  simp

theorem isSmoothAlong_vertical [T1Space v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) (r : ℝ) :
    IsSmoothAlong v (fun _ => (r, 0)) v.interior :=
  ⟨contMDiffOn_const, fun z hz => (Manifold.contMDiffAt_zero_along (contMDiffAt_snd.comp z
    (hv.contMDiffAt (isOpen_punctured.mem_nhds hz)))).contMDiffWithinAt⟩

/-- The quotient of the vertical vector is in the kernel of the operator. -/
theorem IsTransverseFrame.surfaceOperator_eq_zero (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A) {t : v.Domain → ℂ}
    (hts : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ t v.interior)
    (ht : ∀ z ∈ immersedPart v, t z = normalQuotient α J v e z (1, 0)) :
    surfaceOperator v X T t = 0 := by
  have := hv.isCurve.2.1
  have := hv.isCurve.2.2.2.1
  funext z
  by_cases hz : z ∈ v.interior
  · have h1 {y : v.Domain} (hy : y ∈ immersedPart v) : surfaceOperator v X T t y = 0 := by
      rw [hv.surfaceOperator_eq hα hJ (isSmoothAlong_vertical hv.isCurve.2.2.2.2.1 1) hts ht hy,
        sectionVariation, linearisedEquation_vertical, normalQuotient, zero_apply, map_zero,
        ← quotientMap_apply, map_zero]
    have := Parametrisation.neBot_nhdsNE z
    have h2 := (contMDiffOn_surfaceOperator (fun _ => exists_isCoordinate hv.isSurfaceField)
      hv.isSurfacePotential.contMDiffOn hts).continuousOn.continuousAt
        (isOpen_punctured.mem_nhds hz)
    exact tendsto_nhds_unique (h2.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((eventually_mem_immersedPart_of_mem (J := ⟨J, hJ⟩) hα hv.isCurve
        hz).mono fun y hy => (h1 hy).symm))
  · exact surfaceOperator_of_mem_punctures (not_not.1 hz)

/-- **The translation** as a function in the kernel of the operator. -/
theorem IsTransverseFrame.exists_translationFunction [CompactSpace M] [T2Space M]
    {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) :
    ∃ t ∈ surfaceFields v σ, surfaceOperator v X T t = 0 ∧
      ∀ z ∈ immersedPart v, t z = normalQuotient α J.1 v e z (1, 0) := by
  have := hv.isCurve.2.1
  obtain ⟨t, ht0, hts, ht, -⟩ := hv.exists_quotientFunction hα J.2
    (isSmoothAlong_vertical hv.isCurve.2.2.2.2.1 1)
  refine ⟨t, ⟨ht0, hts, fun p hp => ?_⟩, hv.surfaceOperator_eq_zero hα J.2 hts ht, ht⟩
  obtain ⟨δ, hδ, h⟩ := hv.exists_isBigO_quotient hα hn J.2 ht hp
  have h1 := h.congr' .rfl (eventuallyEq_exp_abs_re p (σ p) δ).symm
  exact ⟨fun h2 => ⟨δ, hδ, by simpa [h2] using h1⟩, fun h2 ε hε =>
    h1.trans (isBigO_exp_exp (by simp [h2]; linarith))⟩

end FarFloer.Taubes
