/-
The linearisation of the vector field of the perturbed functional, in square mean.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# The linearised vector field

At a connection `A` the vector field `*F + grad π` changes along `a` by its linearisation, the
second component of the Hessian, up to the product of the supremum and the square mean of `a`.
The gradient and its derivative are linear in the perturbation.

## Main results

* `FarTopology.InstantonClosed.gradientField`: the gradient, linear in the perturbation.
* `FarTopology.InstantonClosed.exists_norm_gradientField_sub_le`: its Lipschitz bound.
* `FarTopology.InstantonClosed.exists_abs_inner_vectorField_sub_le`: the linearisation.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed Asymptotics
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the field of a form. -/
theorem toPair_formField {b : Form M} (hb : IsConnection b) :
    toPair (formField e b hb) = (0, b) := toPair_ofPair _ _

variable [CompactSpace M] (P : PerturbationFamily e)

omit [CompactSpace M] in
/-- The gradient is additive in the perturbation. -/
theorem gradient_add_element (π η : P.Element) {A : Form M} (hA : IsConnection A) :
    P.gradient (π + η) A = P.gradient π A + P.gradient η A := by
  funext a x
  simp only [PerturbationFamily.gradient, Pi.add_apply]
  rw [← (P.summable_gradient π hA a x).tsum_add (P.summable_gradient η hA a x)]
  exact tsum_congr fun i => add_smul _ _ _

omit [CompactSpace M] in
/-- The gradient is homogeneous in the perturbation. -/
theorem gradient_smul_element (c : ℝ) (π : P.Element) {A : Form M} (hA : IsConnection A) :
    P.gradient (c • π) A = c • P.gradient π A := by
  funext a x
  simp only [PerturbationFamily.gradient, Pi.smul_apply]
  rw [← (P.summable_gradient π hA a x).tsum_const_smul c]
  exact tsum_congr fun i => mul_smul _ _ _

/-- The gradient at a connection as a linear map into the fields. -/
def gradientField {A : Form M} (hA : IsConnection A) : P.Element →ₗ[ℝ] PairFields e where
  toFun π := formField e (P.gradient π A) (P.isConnection_gradient π hA)
  map_add' π η := toPair_injective <| by
    simp [toPair_formField, gradient_add_element P π η hA]
  map_smul' c π := toPair_injective <| by
    simp [toPair_formField, gradient_smul_element P c π hA]

/-- The derivative of the gradient is additive in the perturbation. -/
theorem gradientDerivEnd_add_element (π η : P.Element) {A : Form M} (hA : IsConnection A)
    (u : PairFields e) : gradientDerivEnd P (π + η) hA u =
      gradientDerivEnd P π hA u + gradientDerivEnd P η hA u := by
  refine toPair_injective ?_
  have hb := (isSmoothPair_toPair u).2.2
  simp only [gradientDerivEnd, map_add, toPair_liftPairMap, Prod.mk_add_mk,
    add_zero, Prod.mk.injEq, true_and]
  funext a x
  refine (((hasDerivAt_gradient_zero P π hA hb a x).fun_add
    (hasDerivAt_gradient_zero P η hA hb a x)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)).deriv
  simp [gradient_add_element P π η (hA.add (hb.smul s))]

/-- The Hessians of two perturbations differ by the derivative of the gradient of the
difference. -/
theorem hessianEnd_sub_element (π η : P.Element) {A : Form M} (hA : IsConnection A)
    (u : PairFields e) :
    hessianEnd P π hA u - hessianEnd P η hA u = gradientDerivEnd P (π - η) hA u := by
  have h := gradientDerivEnd_add_element P (π - η) η hA u
  rw [sub_add_cancel] at h
  simp only [hessianEnd, LinearMap.add_apply, h]
  abel

/-- The derivative of the gradient is bounded in square mean by the norm of the perturbation. -/
theorem exists_norm_gradientDerivEnd_le_norm : ∃ K : ℝ, 0 ≤ K ∧ ∀ (π : P.Element) {A : Form M}
    (hA : IsConnection A) (u : PairFields e),
      ‖gradientDerivEnd P π hA u‖ ≤ K * ‖π‖ * ‖u‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_l2_gradientDeriv_le P
  refine ⟨K, hK0, fun π A hA u => ?_⟩
  have hb := (isSmoothPair_toPair u).2.2
  have hsq : ∀ {b : Form M} (hb : IsConnection b), ‖formField e b hb‖ ^ 2 =
      ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := fun hb => by
    rw [← real_inner_self_eq_norm_sq, inner_formField, toPair_formField]
    simp [l2Inner]
  have hu : ‖formField e _ hb‖ ≤ ‖u‖ := by
    have h : ⟪formField e _ hb, u⟫ = ‖formField e _ hb‖ ^ 2 := by
      rw [inner_formField, hsq]; simp [l2Inner]
    have h' := h.symm.trans_le (real_inner_le_norm _ _)
    rcases (norm_nonneg (formField e _ hb)).eq_or_lt with h0 | h0
    · exact h0 ▸ norm_nonneg u
    · exact le_of_mul_le_mul_left (by rwa [← sq]) h0
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [gradientDerivEnd_eq, hsq, mul_pow]
  exact (hK π A _ hA hb).trans (mul_le_mul_of_nonneg_left
    ((hsq hb).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hu 2)) (sq_nonneg _))

/-- The gradient is Lipschitz in square mean, by the norm of the perturbation. -/
theorem exists_norm_gradientField_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (π : P.Element) {A A' : Form M}
    (hA : IsConnection A) (hA' : IsConnection A') (hd : IsConnection (A - A')),
      ‖gradientField P hA π - gradientField P hA' π‖ ≤ K * ‖π‖ * ‖formField e (A - A') hd‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_l2_lipschitz P
  refine ⟨K, hK0, fun π A A' hA hA' hd => ?_⟩
  have hg : IsConnection (P.gradient π A - P.gradient π A') := by
    simpa [sub_eq_add_neg] using (P.isConnection_gradient π hA).add
      ((P.isConnection_gradient π hA').smul (-1))
  have heq : gradientField P hA π - gradientField P hA' π = formField e _ hg :=
    toPair_injective <| by simp [gradientField, toPair_formField]
  have hsq : ∀ {b : Form M} (hb : IsConnection b), ‖formField e b hb‖ ^ 2 =
      ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := fun hb => by
    rw [← real_inner_self_eq_norm_sq, inner_formField, toPair_formField]
    simp [l2Inner]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [heq, mul_pow, hsq, hsq]
  exact hK π A A' hA hA'

/-- The inner product with a field without function is that of the forms. -/
theorem inner_eq_inner_formField_snd (u : PairFields e) {w : PairFields e}
    (hw : (toPair w).1 = 0) :
    ⟪u, w⟫ = ⟪formField e (toPair u).2 (isSmoothPair_toPair u).2.2, w⟫ := by
  rw [inner_formField, inner_eq_integral_pairInner]
  simp [l2Inner, pairInner, hw]

variable [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The bracket term of the curvature is bounded by the supremum times the value. -/
theorem norm_bracket_field_le {a : Form M} (ha : IsConnection a) {R : ℝ}
    (hR : ∀ j x, ‖a j x‖ ≤ R) {Q : Form M} (hQ : IsConnection Q)
    (hQa : ∀ j x, Q j x = ⁅a (j + 1) x, a (j + 2) x⁆) (x : M) :
    ‖formField e Q hQ x‖ ≤ 4 * R * ‖formField e a ha x‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 x)
  set N := ‖formField e a ha x‖
  have hcoord : ∀ {b : Form M} (hb : IsConnection b) (j : Fin 3),
      (formField e b hb x).1 j.succ = b j x := fun hb j => by
    rw [← pairVec_toPair, toPair_formField]
    fin_cases j <;> rfl
  have hN : ∀ j, ‖a j x‖ ≤ N := fun j => by
    rw [← hcoord ha j]
    exact PiLp.norm_apply_le (formField e a ha x).1 _
  have h0 : (formField e Q hQ x).1 0 = 0 := by
    rw [← pairVec_toPair, toPair_formField]
    rfl
  have hk : ∀ j : Fin 3, ‖(formField e Q hQ x).1 j.succ‖ ≤ 2 * R * N := fun j => by
    rw [hcoord, hQa]
    refine (norm_lie_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hR _ x) (hN _) (norm_nonneg _) hR0) (by norm_num)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg _)) ?_
  rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_three, h0,
    norm_zero]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hk 0) 2, pow_le_pow_left₀ (norm_nonneg _) (hk 1) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hk 2) 2, sq_nonneg (R * N)]

/-- The linearised gradient in the product with a field. -/
theorem exists_abs_inner_gradientField_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : P.Element)
    {A a : Form M} (hA : IsConnection A) (ha : IsConnection a) (R : ℝ), 0 < R →
      (∀ j x, ‖a j x‖ ≤ R) → ∀ w : PairFields e,
        |⟪gradientField P (hA.add ha) π, w⟫ - ⟪gradientField P hA π, w⟫ -
            ⟪gradientDerivEnd P π hA (formField e a ha), w⟫| ≤
          C * ‖π‖ * R * ‖formField e a ha‖ * ‖w‖ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_gradientDeriv_sub_le P
  obtain ⟨T, -, hT⟩ := exists_norm_gradient_taylor_le P
  refine ⟨K, hK0, fun π A a hA ha R hR haR w => ?_⟩
  set b := (toPair w).2
  have hb : IsConnection b := (isSmoothPair_toPair w).2.2
  have hint : ∀ {f : Form M}, IsConnection f →
      Integrable (fun x => ∑ j, ⟪f j x, b j x⟫) (Manifold.frameVolume e.toFun) := fun hf =>
    integrable_inner_forms e (fun j => (hf j).1.continuous) fun j => (hb j).1.continuous
  set φ : ℝ → ℝ := fun s => l2Inner e (P.gradient π (A + s • a)) b
  set φ' : ℝ → ℝ := fun s => l2Inner e (P.gradientDeriv π (A + s • a) a) b
  set J := ∫ x, ∑ j, ‖b j x‖ ∂Manifold.frameVolume e.toFun
  have hder : ∀ s, HasDerivAt φ (φ' s) s := fun s => by
    refine hasDerivAt_iff_isLittleO_nhds_zero.2 (IsBigO.trans_isLittleO ?_
      ((isLittleO_norm_pow_id (one_lt_two (α := ℕ))).congr_left (fun h => rfl)))
    refine .of_bound (T * P.norm π * R ^ 2 * J) (Eventually.of_forall fun h => ?_)
    rcases eq_or_ne h 0 with rfl | hne
    · simp
    have hAs := hA.add (ha.smul s)
    have hB : A + (s + h) • a = A + s • a + h • a := by rw [add_smul]; abel
    have hbd : ∀ j x, ‖(h • a) j x‖ ≤ ‖h‖ * R := fun j x => by
      simp only [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (haR j x) (norm_nonneg h)
    have hd := hT π (A + s • a) (h • a) (‖h‖ * R) hAs (ha.smul h)
      (mul_pos (norm_pos_iff.2 hne) hR) hbd
    have hiB := hint (P.isConnection_gradient π (hAs.add (ha.smul h)))
    have hiA := hint (P.isConnection_gradient π hAs)
    have hiD := hint (isConnection_gradientDeriv P π hAs ha)
    simp only [φ, φ', l2Inner, hB, ← integral_sub hiB hiA, smul_eq_mul, ← integral_const_mul]
    have hiBA : Integrable (fun x => ∑ j, ⟪P.gradient π (A + s • a + h • a) j x, b j x⟫ -
        ∑ j, ⟪P.gradient π (A + s • a) j x, b j x⟫) (Manifold.frameVolume e.toFun) := hiB.sub hiA
    rw [← integral_sub hiBA (hiD.const_mul h), norm_pow, norm_norm]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun x => norm_nonneg _)
      (((continuous_finsetSum _ fun j _ => (hb j).1.continuous.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul (T * P.norm π * (‖h‖ * R) ^ 2))
      (ae_of_all _ fun x => ?_)).trans_eq (by rw [integral_const_mul]; ring))
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← inner_sub_left, ← real_inner_smul_left, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2 := hd j x
    rwa [gradientDeriv_smul P π hAs ha] at h2
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      |φ' s - φ' 0| ≤ K * P.norm π * R * ‖formField e a ha‖ * ‖w‖ := fun s hs => by
    have hs' : ∀ j x, ‖(s • a) j x‖ ≤ R := fun j x => by
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (haR j x)
    set D := P.gradientDeriv π (A + s • a) a - P.gradientDeriv π A a with hDdef
    have hD : IsConnection D := by
      simpa [hDdef, sub_eq_add_neg] using
        (isConnection_gradientDeriv P π (hA.add (ha.smul s)) ha).add
          ((isConnection_gradientDeriv P π hA ha).smul (-1))
    have heq : φ' s - φ' 0 = ⟪formField e D hD, w⟫ := by
      rw [inner_formField]
      simp only [φ', zero_smul, add_zero, l2Inner]
      rw [← integral_sub (hint (isConnection_gradientDeriv P π (hA.add (ha.smul s)) ha))
        (hint (isConnection_gradientDeriv P π hA ha))]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp [D, b, inner_sub_left, Finset.sum_sub_distrib])
    rw [heq]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h := hK π A (s • a) a R hA (ha.smul s) ha hR hs'
    have hnorm : ∀ {f : Form M} (hf : IsConnection f),
        ‖formField e f hf‖ ^ 2 = l2Inner e f f := fun hf => by
      rw [← real_inner_self_eq_norm_sq, inner_formField, toPair_formField]
    rw [mul_pow, hnorm, hnorm]
    exact h
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => φ s - s * φ' 0)
    (fun s _ => ((hder s).sub (hasDerivAt_mul_const (φ' 0))).hasDerivWithinAt)
    fun s hs => hbound s ⟨hs.1, hs.2.le⟩
  simp only [one_mul, zero_mul, sub_zero, Real.norm_eq_abs] at hmv
  change _ ≤ K * P.norm π * R * _ * _
  simp only [gradientField, LinearMap.coe_mk, AddHom.coe_mk, gradientDerivEnd_eq, inner_formField,
    toPair_formField]
  refine le_of_eq_of_le (congrArg (|·|) ?_) hmv
  simp only [φ, φ', one_smul, zero_smul, add_zero]
  ring

/-- **The linearisation of the vector field**, tested with fields without function. -/
theorem exists_abs_inner_vectorField_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : P.Element) {A a : Form M}
    (hA : IsConnection A) (ha : IsConnection a) (R : ℝ), 0 < R → (∀ j x, ‖a j x‖ ≤ R) →
      ∀ w : PairFields e, (toPair w).1 = 0 →
        |⟪formField e _ (isConnection_vectorField P π (hA.add ha)), w⟫ -
            ⟪formField e _ (isConnection_vectorField P π hA), w⟫ -
            ⟪hessianEnd P π hA (formField e a ha), w⟫| ≤
          C * (1 + ‖π‖) * R * ‖formField e a ha‖ * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_inner_gradientField_sub_le P
  refine ⟨4 + C, by positivity, fun π A a hA ha R hR haR w hw => ?_⟩
  have hsplit : ∀ {B : Form M} (hB : IsConnection B),
      formField e _ (isConnection_vectorField P π hB) =
        formField e _ (isConnection_starCurvature (e := e) hB) + gradientField P hB π := fun hB =>
    toPair_injective <| by simp [gradientField, toPair_formField, vectorField]
  set X := formField e _ (isConnection_starCurvature (e := e) (hA.add ha)) -
    formField e _ (isConnection_starCurvature (e := e) hA) - extendedHessianEnd hA (formField e a ha)
  set Q : Form M := (toPair X).2
  have hQ : IsConnection Q := (isSmoothPair_toPair X).2.2
  have hQa : ∀ j x, Q j x = ⁅a (j + 1) x, a (j + 2) x⁆ := fun j x => by
    have hd : ∀ i k, e.deriv i (A k + a k) x = e.deriv i (A k) x + e.deriv i (a k) x := fun i k =>
      e.deriv_fun_add i ((hA k).1.mdifferentiableAt (by simp))
        ((ha k).1.mdifferentiableAt (by simp))
    have hz : e.deriv j (0 : M → ℍ[ℝ]) x = 0 := deriv_const' e j 0 x
    simp only [Q, X, map_sub, toPair_extendedHessianEnd, toPair_formField, extendedHessian,
      Prod.snd_sub, Pi.sub_apply, covDeriv, starCovCurl, starCurvature, Pi.add_apply, hd,
      Pi.zero_apply, hz, Ring.lie_def, smul_add, Finset.sum_add_distrib, add_mul,
      mul_add, mul_zero, zero_mul, sub_zero, add_zero]
    abel
  have hX : |⟪X, w⟫| ≤ 4 * R * ‖formField e a ha‖ * ‖w‖ := by
    rw [inner_eq_inner_formField_snd X hw]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_le_mul_of_pointwise (by positivity) (norm_bracket_field_le ha haR hQ hQa))
      (norm_nonneg _))
  have hG := hC π hA ha R hR haR w
  rw [show ⟪formField e _ (isConnection_vectorField P π (hA.add ha)), w⟫ -
      ⟪formField e _ (isConnection_vectorField P π hA), w⟫ -
      ⟪hessianEnd P π hA (formField e a ha), w⟫ =
      ⟪X, w⟫ + (⟪gradientField P (hA.add ha) π, w⟫ - ⟪gradientField P hA π, w⟫ -
        ⟪gradientDerivEnd P π hA (formField e a ha), w⟫) by
    rw [hsplit (hA.add ha), hsplit hA]
    simp only [hessianEnd, X, inner_add_left, inner_sub_left, LinearMap.add_apply]
    ring]
  refine (abs_add_le _ _).trans ((add_le_add hX hG).trans ?_)
  have h1 : 0 ≤ R * ‖formField e a ha‖ * ‖w‖ := by positivity
  nlinarith [mul_nonneg hC0 h1, mul_nonneg (norm_nonneg π) h1]

end FarTopology.InstantonClosed
