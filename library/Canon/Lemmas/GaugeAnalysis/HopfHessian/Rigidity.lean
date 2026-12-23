/-
Closed bounded 1-forms on the complement of the Hopf link with its arc are exact.
-/
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Classes
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Primitive

/-!
# Infinitesimal rigidity of the flat connections on the Hopf link with its arc

The primitives of a closed bounded form in the developing gauges of the three charts differ on
the overlaps by constants, a cocycle on the monodromy `(K₁, K₂)`.  Around a small circle that
links the arc the primitives hardly change, so the cocycle is killed by the relation
`[K₁, K₂] = -1`, and for two anticommuting units such a cocycle is a coboundary.

## Main results

* `GaugeAnalysis.HopfHessian.exists_bounded_potential`: closed bounded forms are derivatives of
  bounded sections.
-/

open scoped Quaternion ContDiff Topology Real RealInnerProductSpace
open Metric Filter SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace GaugeAnalysis.HopfHessian

variable {B b : Form} {K₁ K₂ : ℍ[ℝ]} {W : Fin 3 → ℍ[ℝ] → ℍ[ℝ]}

/-- On a connected overlap the primitives differ by a constant. -/
theorem exists_overlap_const {f : Fin 3 → ℍ[ℝ] → ℍ[ℝ]} {i : Fin 3} {k : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (hf : ∀ i, ∀ y ∈ chart i, HasFDerivAt (f i) (pullForm b (W i) y) y) {P : Set ℍ[ℝ]}
    (hP : IsOpen P) (hPc : IsPreconnected P) (hsub : ∀ y ∈ P, y ∈ chart 0 ∧ y ∈ chart i)
    (hW : ∀ y ∈ P, W i y = W 0 y * k) {y₀ : ℍ[ℝ]} (hy₀ : y₀ ∈ P) :
    ∀ y ∈ P, k * f i y * star k - f 0 y = k * f i y₀ * star k - f 0 y₀ := fun y hy => by
  have hd : ∀ z ∈ P, HasFDerivAt (fun z => k * f i z * star k - f 0 z)
      (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) z := fun z hz => by
    refine ((((hf i z (hsub z hz).2).const_mul k).mul_const' (star k)).sub
      (hf 0 z (hsub z hz).1)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have hcan : ∀ q : ℍ[ℝ], k * (star k * q) = q := fun q => by
      rw [← mul_assoc, mul_star_of_norm_eq_one hk, one_mul]
    simp [pullForm_apply, hW z hz, mul_assoc, hcan, mul_star_of_norm_eq_one hk]
  exact hP.is_const_of_fderiv_eq_zero hPc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).fderiv)
    hy hy₀

/-- The normalised primitives and their cocycle. -/
theorem exists_primitive_cocycle {C : ℝ}
    (hBre : ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0)
    (hb : ∀ a, SmoothOn (b a) greatHopf.complement)
    (hbre : ∀ a, ∀ x ∈ greatHopf.complement, (b a x).re = 0)
    (hclosed : ∀ a, ∀ x ∈ greatHopf.complement, covCurl B b a x = 0) (hC : 0 ≤ C)
    (hbd : ∀ a, ∀ x ∈ greatHopf.complement, ‖b a x‖ ≤ C * Real.sqrt (coneMetric hopfFn x a a))
    (hW : IsMonodromy B W K₁ K₂) :
    ∃ f : Fin 3 → ℍ[ℝ] → ℍ[ℝ], ∃ c₁ c₂ : ℍ[ℝ], c₁.re = 0 ∧ c₂.re = 0 ∧
      (∀ i, ∀ y ∈ chart i, HasFDerivAt (f i) (pullForm b (W i) y) y ∧ (f i y).re = 0) ∧
      (∃ M, ∀ i, ∀ y ∈ chart i, ‖f i y‖ ≤ M) ∧
      (∀ y ∈ chart 0, y ∈ chart 1 → 0 < (coordPair y).1.im → f 1 y = f 0 y) ∧
      (∀ y ∈ chart 0, y ∈ chart 1 → (coordPair y).1.im < 0 →
        K₁ * f 1 y * star K₁ = f 0 y + c₁) ∧
      (∀ y ∈ chart 0, y ∈ chart 2 → 0 < (coordPair y).2.im → f 2 y = f 0 y) ∧
      ∀ y ∈ chart 0, y ∈ chart 2 → (coordPair y).2.im < 0 →
        K₂ * f 2 y * star K₂ = f 0 y + c₂ := by
  choose g hg hgre M hM using fun i =>
    exists_bounded_primitive i hBre hb hbre hclosed hC hbd (hW.developing i)
  have hup : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hlo : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
  have oup : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have olo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hneg : (-1 : ℂ) ∈ negSlit := by simp [negSlit, Complex.one_mem_slitPlane]
  have h1 : ∀ {S : Set ℂ}, (∀ z ∈ S, z.im ≠ 0) → ∀ y ∈ coordPair ⁻¹' (S ×ˢ negSlit),
      y ∈ chart 0 ∧ y ∈ chart 1 := fun {S} hS y hy =>
    ⟨mem_chart_zero.2 ⟨Or.inr (hS _ hy.1), by
      simpa [negSlit, Complex.mem_slitPlane_iff] using hy.2⟩,
      mem_chart_one.2 ⟨Or.inr (hS _ hy.1), by
      simpa [negSlit, Complex.mem_slitPlane_iff] using hy.2⟩⟩
  have h2 : ∀ {S : Set ℂ}, (∀ z ∈ S, z.im ≠ 0) → ∀ y ∈ coordPair ⁻¹' (negSlit ×ˢ S),
      y ∈ chart 0 ∧ y ∈ chart 2 := fun {S} hS y hy =>
    ⟨mem_chart_zero.2 ⟨by simpa [negSlit, Complex.mem_slitPlane_iff] using hy.1,
      Or.inr (hS _ hy.2)⟩, mem_chart_two.2 ⟨by
      simpa [negSlit, Complex.mem_slitPlane_iff] using hy.1, Or.inr (hS _ hy.2)⟩⟩
  have key : ∀ (i : Fin 3) {S T : Set ℂ} {k : ℍ[ℝ]}, ‖k‖ = 1 → IsOpen S → IsOpen T →
      IsPreconnected S → IsPreconnected T →
      (∀ y ∈ coordPair ⁻¹' (S ×ˢ T), y ∈ chart 0 ∧ y ∈ chart i) →
      (∀ y ∈ coordPair ⁻¹' (S ×ˢ T), W i y = W 0 y * k) → ∀ p ∈ S ×ˢ T,
      ∃ c : ℍ[ℝ], c.re = 0 ∧ ∀ y ∈ coordPair ⁻¹' (S ×ˢ T),
        k * g i y * star k - g 0 y = c := by
    intro i S T k hk hS hT hS' hT' hsub hWi p hp
    have hp' : ofCoordPair p ∈ coordPair ⁻¹' (S ×ˢ T) := by
      rwa [Set.mem_preimage, coordPair_ofCoordPair]
    refine ⟨k * g i (ofCoordPair p) * star k - g 0 (ofCoordPair p), ?_, exists_overlap_const hk hg
      ((hS.prod hT).preimage coordPair.continuous) (isPreconnected_preimage_prod hS' hT') hsub hWi
      hp'⟩
    rw [Quaternion.re_sub, re_mul_comm, ← mul_assoc, star_mul_of_norm_eq_one hk, one_mul,
      hgre i _ (hsub _ hp').2, hgre 0 _ (hsub _ hp').1, sub_zero]
  obtain ⟨a₁, ha₁, hA₁⟩ := key 1 norm_one oup isOpen_negSlit hup isPreconnected_negSlit
    (h1 fun z hz => ne_of_gt hz) (fun y hy => by
      rw [mul_one]
      exact hW.one_pos y (h1 (fun z hz => ne_of_gt hz) y hy).1 (h1 (fun z hz => ne_of_gt hz) y hy).2
        hy.1) (Complex.I, -1) ⟨by simp, hneg⟩
  obtain ⟨d₁, hd₁, hD₁⟩ := key 1 hW.norm_one olo isOpen_negSlit hlo isPreconnected_negSlit
    (h1 fun z hz => ne_of_lt hz) (fun y hy =>
      hW.one_neg y (h1 (fun z hz => ne_of_lt hz) y hy).1 (h1 (fun z hz => ne_of_lt hz) y hy).2
        hy.1) (-Complex.I, -1) ⟨by simp, hneg⟩
  obtain ⟨a₂, ha₂, hA₂⟩ := key 2 norm_one isOpen_negSlit oup isPreconnected_negSlit hup
    (h2 fun z hz => ne_of_gt hz) (fun y hy => by
      rw [mul_one]
      exact hW.two_pos y (h2 (fun z hz => ne_of_gt hz) y hy).1 (h2 (fun z hz => ne_of_gt hz) y hy).2
        hy.2) (-1, Complex.I) ⟨hneg, by simp⟩
  obtain ⟨d₂, hd₂, hD₂⟩ := key 2 hW.norm_two isOpen_negSlit olo isPreconnected_negSlit hlo
    (h2 fun z hz => ne_of_lt hz) (fun y hy =>
      hW.two_neg y (h2 (fun z hz => ne_of_lt hz) y hy).1 (h2 (fun z hz => ne_of_lt hz) y hy).2
        hy.2) (-1, -Complex.I) ⟨hneg, by simp⟩
  set e : Fin 3 → ℍ[ℝ] := ![0, a₁, a₂]
  refine ⟨fun i y => g i y - e i, d₁ - K₁ * a₁ * star K₁, d₂ - K₂ * a₂ * star K₂, ?_, ?_,
    fun i y hy => ⟨(hg i y hy).sub_const _, ?_⟩,
    ⟨|M 0| + |M 1| + |M 2| + ‖a₁‖ + ‖a₂‖, fun i y hy => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Quaternion.re_sub, hd₁, re_mul_comm, ← mul_assoc, star_mul_of_norm_eq_one hW.norm_one,
      one_mul, ha₁, sub_zero]
  · rw [Quaternion.re_sub, hd₂, re_mul_comm, ← mul_assoc, star_mul_of_norm_eq_one hW.norm_two,
      one_mul, ha₂, sub_zero]
  · rw [Quaternion.re_sub, hgre i y hy, zero_sub, neg_eq_zero]
    fin_cases i <;> simp [e, ha₁, ha₂]
  · refine (norm_sub_le _ _).trans ((add_le_add (hM i y hy) le_rfl).trans ?_)
    have h0 := abs_nonneg (M 0)
    have h1 := abs_nonneg (M 1)
    have h2 := abs_nonneg (M 2)
    have h3 := norm_nonneg a₁
    have h4 := norm_nonneg a₂
    fin_cases i <;>
      simp only [e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, norm_zero] <;>
      linarith [le_abs_self (M 0), le_abs_self (M 1), le_abs_self (M 2)]
  all_goals
    intro y h0 hi him
    have n0 := mem_chart_zero.1 h0
    simp only [e, Matrix.cons_val, sub_zero]
  · have h := hA₁ y ⟨him, by simpa [negSlit, Complex.mem_slitPlane_iff] using n0.2⟩
    simp only [one_mul, star_one, mul_one] at h
    rw [← h]
    abel
  · have h := hD₁ y ⟨him, by simpa [negSlit, Complex.mem_slitPlane_iff] using n0.2⟩
    rw [← h, mul_sub, sub_mul]
    abel
  · have h := hA₂ y ⟨by simpa [negSlit, Complex.mem_slitPlane_iff] using n0.1, him⟩
    simp only [one_mul, star_one, mul_one] at h
    rw [← h]
    abel
  · have h := hD₂ y ⟨by simpa [negSlit, Complex.mem_slitPlane_iff] using n0.1, him⟩
    rw [← h, mul_sub, sub_mul]
    abel

/-- Around small circles that link the arc the primitives hardly change, so the cocycle satisfies
the linearised relation. -/
theorem cocycle_relation {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ a, ∀ x ∈ greatHopf.complement, ‖b a x‖ ≤ C * Real.sqrt (coneMetric hopfFn x a a))
    (hW : IsMonodromy B W K₁ K₂) (hanti : K₁ * K₂ = -(K₂ * K₁))
    {f : Fin 3 → ℍ[ℝ] → ℍ[ℝ]} {c₁ c₂ : ℍ[ℝ]}
    (hf : ∀ i, ∀ y ∈ chart i, HasFDerivAt (f i) (pullForm b (W i) y) y)
    (u₁ : ∀ y ∈ chart 0, y ∈ chart 1 → 0 < (coordPair y).1.im → f 1 y = f 0 y)
    (l₁ : ∀ y ∈ chart 0, y ∈ chart 1 → (coordPair y).1.im < 0 →
      K₁ * f 1 y * star K₁ = f 0 y + c₁)
    (u₂ : ∀ y ∈ chart 0, y ∈ chart 2 → 0 < (coordPair y).2.im → f 2 y = f 0 y)
    (l₂ : ∀ y ∈ chart 0, y ∈ chart 2 → (coordPair y).2.im < 0 →
      K₂ * f 2 y * star K₂ = f 0 y + c₂) :
    K₂ * c₁ * star K₂ - c₁ = K₁ * c₂ * star K₁ - c₂ := by
  set X := K₂ * c₁ * star K₂ - c₁ - (K₁ * c₂ * star K₁ - c₂)
  set L := 5 * (3 * (C * √2) * (2 * π))
  suffices h : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ‖X‖ ≤ L * r by
    have hlim : Tendsto (fun r : ℝ => L * r) (𝓝[>] 0) (𝓝 0) := by
      have hL : Continuous fun r : ℝ => L * r := continuous_const.mul continuous_id'
      simpa using (hL.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ)))
    have h0 : ‖X‖ ≤ 0 := ge_of_tendsto hlim (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) h)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  intro r hr
  set c := arcCircle r
  have hc := isHopfLoop_arcCircle hr.1.ne'
  set ε := 3 * (C * √2) * r * (2 * π)
  have hε : 0 ≤ ε := by have := hr.1; positivity
  have hvel : ∀ t, ‖radialForm b (c t) (deriv c t)‖ ≤ 3 * (C * √2) * r := fun t => by
    rw [← alongCurve_eq_radialForm b c (hc.mem t).1]
    refine (norm_alongCurve_le (hc.mem t).1 (C := C * √2) fun a => ?_).trans ?_
    · exact (hbd a _ (hc.mem t)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (coneMetric_arcCircle_le hr.1 hr.2 t a)) hC)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_deriv_arcCircle_le hr.1.le t) (by positivity)
  have hvar : ∀ i (a b' : ℝ), a ≤ b' → b' - a ≤ 2 * π → (∀ t ∈ Set.Icc a b', c t ∈ chart i) →
      ‖f i (c b') - f i (c a)‖ ≤ ε := by
    intro i a b' hab hlen hin
    refine (norm_image_sub_le_of_norm_deriv_le_segment' (f := f i ∘ c)
      (f' := fun t => pullForm b (W i) (c t) (deriv c t)) (C := 3 * (C * √2) * r)
      (fun t ht => ((hf i _ (hin t ht)).comp_hasDerivAt t
        ((hc.contDiff.differentiable (by simp)) t).hasDerivAt).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_pullForm b ((hW.developing i).norm_eq _ (hin t (Set.Ico_subset_Icc_self ht)))]
        exact hvel t) b' ⟨hab, le_rfl⟩).trans ?_
    exact mul_le_mul_of_nonneg_left hlen (by have := hr.1; positivity)
  have hk : 0 < (√(2 + r ^ 2))⁻¹ := by positivity
  have h1 : ∀ τ, Real.sin τ ≠ 0 → c τ ∈ chart 1 := fun τ h => mem_chart_one.2 <| by
    simp [c, coordPair_arcCircle, hk, hr.1.ne', h, ne_of_gt (inv_pos.1 hk)]
  have h2 : ∀ τ, Real.cos τ ≠ 0 → c τ ∈ chart 2 := fun τ h => mem_chart_two.2 <| by
    simp [c, coordPair_arcCircle, hk, hr.1.ne', h, ne_of_gt (inv_pos.1 hk)]
  have h0 : ∀ τ, Real.sin τ ≠ 0 → Real.cos τ ≠ 0 → c τ ∈ chart 0 := fun τ h h' =>
    mem_chart_zero.2 ⟨(mem_chart_two.1 (h2 τ h')).1, (mem_chart_one.1 (h1 τ h)).2⟩
  have hz : ∀ τ, (coordPair (c τ)).1.im = (√(2 + r ^ 2))⁻¹ * (r * Real.cos τ) ∧
      (coordPair (c τ)).2.im = (√(2 + r ^ 2))⁻¹ * (r * Real.sin τ) := fun τ => by
    simp [c, coordPair_arcCircle]
  have hπ := Real.pi_pos
  have hsin : ∀ t ∈ Set.Ioo 0 π, 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin' : ∀ t ∈ Set.Ioo π (2 * π), Real.sin t < 0 := fun t ht => by
    have h := hsin (t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.sin_sub_pi] at h
    linarith
  have hcos : ∀ t ∈ Set.Ioo (-(π / 2)) (π / 2), 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ht
  have hcos' : ∀ t ∈ Set.Ioo (π / 2) (3 * π / 2), Real.cos t < 0 := fun t ht =>
    Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])
  have hcos'' : ∀ t ∈ Set.Ioo (3 * π / 2) (5 * π / 2), 0 < Real.cos t := fun t ht => by
    rw [← Real.cos_sub_two_pi]
    exact hcos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have s1 := hvar 2 0 (π / 4) (by positivity) (by linarith) fun t ht =>
    h2 t (hcos t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have s2 := hvar 1 (π / 4) (3 * π / 4) (by linarith) (by linarith) fun t ht =>
    h1 t (hsin t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have s3 := hvar 2 (3 * π / 4) (5 * π / 4) (by linarith) (by linarith) fun t ht =>
    h2 t (hcos' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne
  have s4 := hvar 1 (5 * π / 4) (7 * π / 4) (by linarith) (by linarith) fun t ht =>
    h1 t (hsin' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne
  have s5 := hvar 2 (7 * π / 4) (2 * π) (by linarith) (by linarith) fun t ht =>
    h2 t (hcos'' t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  rw [show c (2 * π) = c 0 from hc.periodic.eq] at s5
  have hn : ∀ {x : ℝ}, x < 0 → (√(2 + r ^ 2))⁻¹ * (r * x) < 0 := fun hx =>
    mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg hr.1 hx)
  have hp : ∀ {x : ℝ}, 0 < x → 0 < (√(2 + r ^ 2))⁻¹ * (r * x) := fun hx =>
    mul_pos hk (mul_pos hr.1 hx)
  have p1 := hsin (π / 4) ⟨by positivity, by linarith⟩
  have q1 := hcos (π / 4) ⟨by linarith, by linarith⟩
  have p3 := hsin (3 * π / 4) ⟨by positivity, by linarith⟩
  have q3 := hcos' (3 * π / 4) ⟨by linarith, by linarith⟩
  have p5 := hsin' (5 * π / 4) ⟨by linarith, by linarith⟩
  have q5 := hcos' (5 * π / 4) ⟨by linarith, by linarith⟩
  have p7 := hsin' (7 * π / 4) ⟨by linarith, by linarith⟩
  have q7 := hcos'' (7 * π / 4) ⟨by linarith, by linarith⟩
  have e11 := u₁ _ (h0 _ p1.ne' q1.ne') (h1 _ p1.ne') ((hz _).1 ▸ hp q1)
  have e12 := u₂ _ (h0 _ p1.ne' q1.ne') (h2 _ q1.ne') ((hz _).2 ▸ hp p1)
  have e31 := l₁ _ (h0 _ p3.ne' q3.ne) (h1 _ p3.ne') ((hz _).1 ▸ hn q3)
  have e32 := u₂ _ (h0 _ p3.ne' q3.ne) (h2 _ q3.ne) ((hz _).2 ▸ hp p3)
  have e51 := l₁ _ (h0 _ p5.ne q5.ne) (h1 _ p5.ne) ((hz _).1 ▸ hn q5)
  have e52 := l₂ _ (h0 _ p5.ne q5.ne) (h2 _ q5.ne) ((hz _).2 ▸ hn p5)
  have e71 := u₁ _ (h0 _ p7.ne q7.ne') (h1 _ p7.ne) ((hz _).1 ▸ hp q7)
  have e72 := l₂ _ (h0 _ p7.ne q7.ne') (h2 _ q7.ne') ((hz _).2 ▸ hn p7)
  set g₁ := f 0 (c (π / 4))
  set g₃ := f 0 (c (3 * π / 4))
  set g₅ := f 0 (c (5 * π / 4))
  set g₇ := f 0 (c (7 * π / 4))
  have hiso : ∀ {k : ℍ[ℝ]}, ‖k‖ = 1 → ∀ q, ‖k * q * star k‖ = ‖q‖ := fun hk q => by
    rw [norm_mul, norm_mul, norm_star, hk, one_mul, mul_one]
  have t2 : ‖g₃ + c₁ - K₁ * g₁ * star K₁‖ ≤ ε := by
    rw [← e31, ← e11, ← sub_mul, ← mul_sub, hiso hW.norm_one]
    exact s2
  have t3 : ‖g₅ + c₂ - K₂ * g₃ * star K₂‖ ≤ ε := by
    rw [← e52, ← e32, ← sub_mul, ← mul_sub, hiso hW.norm_two]
    exact s3
  have t4 : ‖K₁ * g₇ * star K₁ - (g₅ + c₁)‖ ≤ ε := by
    rw [← e51, ← e71, ← sub_mul, ← mul_sub, hiso hW.norm_one]
    exact s4
  have t5 : ‖K₂ * g₁ * star K₂ - (g₇ + c₂)‖ ≤ 2 * ε := by
    rw [← e72, ← e12, ← sub_mul, ← mul_sub, hiso hW.norm_two]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f 2 (c 0)) _).trans ?_
    linarith
  have hcomm : K₂ * (K₁ * g₁ * star K₁) * star K₂ = K₁ * (K₂ * g₁ * star K₂) * star K₁ := by
    calc K₂ * (K₁ * g₁ * star K₁) * star K₂ = (K₂ * K₁) * g₁ * star (K₂ * K₁) := by
          simp only [star_mul, mul_assoc]
      _ = (K₁ * K₂) * g₁ * star (K₁ * K₂) := by
          rw [hanti, star_neg, neg_mul, neg_mul_neg]
      _ = _ := by simp only [star_mul, mul_assoc]
  have eX : X = K₂ * (g₃ + c₁ - K₁ * g₁ * star K₁) * star K₂ +
      (g₅ + c₂ - K₂ * g₃ * star K₂) + (K₁ * g₇ * star K₁ - (g₅ + c₁)) +
      K₁ * (K₂ * g₁ * star K₂ - (g₇ + c₂)) * star K₁ := by
    have hcomm' := hcomm
    simp only [X, mul_add, add_mul, mul_sub, sub_mul] at *
    rw [hcomm']
    abel
  rw [eX]
  refine (norm_add₄_le ..).trans ?_
  rw [hiso hW.norm_two, hiso hW.norm_one]
  have : L * r = 5 * ε := by simp only [L, ε]; ring
  linarith

/-- For anticommuting units a cocycle is a coboundary. -/
theorem exists_coboundary (h₁ : ‖K₁‖ = 1) (h₂ : ‖K₂‖ = 1) (hanti : K₁ * K₂ = -(K₂ * K₁))
    {c₁ c₂ : ℍ[ℝ]} (r₁ : c₁.re = 0) (r₂ : c₂.re = 0)
    (h : K₂ * c₁ * star K₂ - c₁ = K₁ * c₂ * star K₁ - c₂) :
    ∃ m : ℍ[ℝ], m.re = 0 ∧ m - K₁ * m * star K₁ = c₁ ∧ m - K₂ * m * star K₂ = c₂ := by
  obtain ⟨q, hq, hq₁, hq₂⟩ := exists_conj h₁ h₂ (norm_imUnit 0) (norm_imUnit 1) hanti
    (by ext <;> simp [re_imUnit, imUnit_coords])
  have hqq := mul_star_of_norm_eq_one hq
  have hqq' := star_mul_of_norm_eq_one hq
  have hback : ∀ w : ℍ[ℝ], q * (star q * w * q) * star q = w := fun w => by
    simp only [← mul_assoc, hqq, one_mul]
    rw [mul_assoc w, hqq, mul_one]
  have hK : ∀ {K u : ℍ[ℝ]}, K * q = q * u → ∀ w : ℍ[ℝ],
      K * w * star K = q * (u * (star q * w * q) * star u) * star q := fun {K u} hKu w => by
    have e1 : q * (u * (star q * w * q) * star u) * star q =
        (q * u) * star q * w * (q * star (q * u)) := by
      simp only [star_mul, mul_assoc]
    have e2 : (q * u) * star q = K := by rw [← hKu, mul_assoc, hqq, mul_one]
    have e3 : q * star (q * u) = star K := by
      rw [← hKu, star_mul, ← mul_assoc, hqq, one_mul]
    rw [e1, e2, e3]
  set p₁ := star q * c₁ * q with hp₁
  set p₂ := star q * c₂ * q with hp₂
  have hrel : imUnit 1 * p₁ * star (imUnit 1) - p₁ = imUnit 0 * p₂ * star (imUnit 0) - p₂ := by
    have e := congrArg (fun w => star q * w * q) h
    have hc : ∀ u w : ℍ[ℝ], star q * (q * (u * (star q * w * q) * star u) * star q) * q =
        u * (star q * w * q) * star u := fun u w => by
      simp only [← mul_assoc, hqq', one_mul]
      simp only [mul_assoc, hqq', mul_one]
    simp only [mul_sub, sub_mul, hK hq₁, hK hq₂, hc] at e
    exact e
  have hI := congrArg QuaternionAlgebra.imI hrel
  have hJ := congrArg QuaternionAlgebra.imJ hrel
  have hK' := congrArg QuaternionAlgebra.imK hrel
  have s₁ : p₁.re = 0 := by rw [hp₁, re_star_mul_mul, r₁, mul_zero]
  have s₂ : p₂.re = 0 := by rw [hp₂, re_star_mul_mul, r₂, mul_zero]
  simp [re_imUnit, imUnit_coords, star_imUnit] at hI hJ hK'
  set n : ℍ[ℝ] := (p₂.imI / 2) • imUnit 0 + (p₁.imJ / 2) • imUnit 1 + (p₁.imK / 2) • imUnit 2
  have n1 : n - imUnit 0 * n * star (imUnit 0) = p₁ := by
    ext <;> simp [n, re_imUnit, imUnit_coords, star_imUnit, s₁]
    linarith
  have n2 : n - imUnit 1 * n * star (imUnit 1) = p₂ := by
    ext <;> simp [n, re_imUnit, imUnit_coords, star_imUnit, s₂] <;> linarith
  have hn : star q * (q * n * star q) * q = n := by
    simp only [← mul_assoc, hqq', one_mul]
    rw [mul_assoc n, hqq', mul_one]
  refine ⟨q * n * star q, ?_, ?_, ?_⟩
  · rw [re_mul_comm, ← mul_assoc, hqq', one_mul]
    simp [n, re_imUnit]
  · rw [hK hq₁, hn, ← sub_mul, ← mul_sub, n1, hp₁, hback]
  · rw [hK hq₂, hn, ← sub_mul, ← mul_sub, n2, hp₂, hback]

/-- **Infinitesimal rigidity**: on a flat connection of the configuration space a closed bounded
form is the derivative of a bounded section. -/
theorem exists_bounded_potential
    (hB : B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn) hopfModel)
    (hflat : ∀ a, ∀ x ∈ greatHopf.complement, curvatureForm B a x = 0)
    (hb : ∀ a, SmoothOn (b a) greatHopf.complement)
    (hbre : ∀ a, ∀ x ∈ greatHopf.complement, (b a x).re = 0)
    (hclosed : ∀ a, ∀ x ∈ greatHopf.complement, covCurl B b a x = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ a, ∀ x ∈ greatHopf.complement, ‖b a x‖ ≤ C * Real.sqrt (coneMetric hopfFn x a a)) :
    ∃ ξ : ℍ[ℝ] → ℍ[ℝ], SmoothOn ξ greatHopf.complement ∧
      (∀ x ∈ greatHopf.complement, (ξ x).re = 0) ∧
      (∃ M, ∀ x ∈ greatHopf.complement, ‖ξ x‖ ≤ M) ∧
      ∀ a, ∀ x ∈ greatHopf.complement, covDeriv B ξ a x = b a x := by
  classical
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  obtain ⟨hs, hre⟩ := smoothOn_of_mem_configurationSpace hB
  obtain ⟨W, K₁, K₂, hW⟩ := exists_isMonodromy hs hre hflat
  have hanti := anticomm_of_commutator hW.norm_one hW.norm_two (re_commutator_of_mem hB hW)
  obtain ⟨f, c₁, c₂, r₁, r₂, hf, ⟨M, hM⟩, u₁, l₁, u₂, l₂⟩ :=
    exists_primitive_cocycle hre hb hbre hclosed hC hbd hW
  obtain ⟨m, hm, hm₁, hm₂⟩ := exists_coboundary hW.norm_one hW.norm_two hanti r₁ r₂
    (cocycle_relation hC hbd hW hanti (fun i y hy => (hf i y hy).1) u₁ l₁ u₂ l₂)
  let G : Fin 3 → ℍ[ℝ] → ℍ[ℝ] := fun i y => W i y * (f i y + m) * star (W i y)
  have hstep : ∀ {u k p p₀ c : ℍ[ℝ]}, k * p * star k = p₀ + c → m - k * m * star k = c →
      u * k * (p + m) * star (u * k) = u * (p₀ + m) * star u := fun {u k p p₀ c} hp hc => by
    have e : k * (p + m) * star k = p₀ + m := by
      rw [mul_add, add_mul, hp, ← hc]
      abel
    rw [← e, star_mul]
    simp only [mul_assoc]
  have h01 : ∀ y ∈ chart 0, y ∈ chart 1 → G 1 y = G 0 y := fun y h0 h1 => by
    rcases lt_trichotomy (coordPair y).1.im 0 with h | h | h
    · simp only [G, hW.one_neg y h0 h1 h]
      exact hstep (l₁ y h0 h1 h) hm₁
    · have e0 := (mem_chart_zero.1 h0).1
      have e1 := (mem_chart_one.1 h1).1
      simp [h] at e0 e1
      linarith
    · simp only [G, hW.one_pos y h0 h1 h, u₁ y h0 h1 h]
  have h02 : ∀ y ∈ chart 0, y ∈ chart 2 → G 2 y = G 0 y := fun y h0 h1 => by
    rcases lt_trichotomy (coordPair y).2.im 0 with h | h | h
    · simp only [G, hW.two_neg y h0 h1 h]
      exact hstep (l₂ y h0 h1 h) hm₂
    · have e0 := (mem_chart_zero.1 h0).2
      have e1 := (mem_chart_two.1 h1).2
      simp [h] at e0 e1
      linarith
    · simp only [G, hW.two_pos y h0 h1 h, u₂ y h0 h1 h]
  let ξ : ℍ[ℝ] → ℍ[ℝ] := fun y => if y ∈ chart 0 then G 0 y else if y ∈ chart 1 then G 1 y
    else G 2 y
  have hξ : ∀ i, ∀ y ∈ chart i, ξ y = G i y := by
    have h12 : ∀ y ∈ chart 1, y ∈ chart 2 → y ∈ chart 0 := fun y h1 h2 =>
      mem_chart_zero.2 ⟨(mem_chart_two.1 h2).1, (mem_chart_one.1 h1).2⟩
    intro i y hy
    simp only [ξ]
    split_ifs with h0 h1
    · fin_cases i
      · rfl
      · exact (h01 y h0 hy).symm
      · exact (h02 y h0 hy).symm
    · fin_cases i
      · exact absurd hy h0
      · rfl
      · exact absurd (h12 y h1 hy) h0
    · fin_cases i
      · exact absurd hy h0
      · exact absurd hy h1
      · rfl
  have hloc : ∀ i, ∀ y ∈ chart i, ξ =ᶠ[𝓝 y] G i := fun i y hy =>
    mem_of_superset ((isOpen_chart i).mem_nhds hy) fun z hz => hξ i z hz
  refine ⟨ξ, fun y hy => ?_, fun x hx => ?_, ⟨M + ‖m‖, fun x hx => ?_⟩, fun a x hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_cone_iff.1 (mem_complement_greatHopf_iff.1 hy).2
    have hy0 : y ≠ 0 := fun e => (chart_subset i _ hi).1 (by simp [e])
    have hw := (hW.developing i).smooth.contDiffAt ((isOpen_chart i).mem_nhds hi)
    have hfi := (contDiffOn_primitive hb (hW.developing i) (isOpen_chart i) (chart_subset i)
      fun z hz => (hf i z hz).1).contDiffAt ((isOpen_chart i).mem_nhds hi)
    have hG : ContDiffAt ℝ ∞ (G i) (‖y‖⁻¹ • y) := (hw.mul (hfi.add contDiffAt_const)).mul
      ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp _ hw)
    exact (ContDiffAt.comp (g := ξ) (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y
      (hG.congr_of_eventuallyEq (hloc i _ hi))
      (contDiffAt_inv_norm_smul hy0)).contDiffWithinAt
  all_goals
    obtain ⟨i, hi⟩ := mem_cone_iff.1 (mem_complement_greatHopf_iff.1 hx).2
  · rw [hξ i x hi, re_mul_comm, ← mul_assoc,
      star_mul_of_norm_eq_one ((hW.developing i).norm_eq x hi), one_mul, Quaternion.re_add,
      (hf i x hi).2, hm, add_zero]
  · rw [hξ i x hi]
    simp only [G, norm_mul, norm_star, (hW.developing i).norm_eq x hi, one_mul, mul_one]
    exact (norm_add_le _ _).trans (add_le_add (hM i x hi) le_rfl)
  · exact covDeriv_developing hre (hW.developing i) (isOpen_chart i)
      (mem_complement_greatHopf_iff.1 hx).1 hx hi ((hf i x hi).1.add_const m) (hloc i x hi) a

end GaugeAnalysis.HopfHessian
