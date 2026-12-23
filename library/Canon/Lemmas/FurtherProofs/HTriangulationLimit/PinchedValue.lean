import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fourier
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.ConstraintMeasure
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.DampedDelta
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.Pinched
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# Partition values of pinched triangulations

The free direction of a pinched triangulation occurs in the integrand only in a phase, so the
damped integrals tend to the integral over the points where the coefficient of the phase is zero,
modulo the free direction.  Every shape of the triangulation has this partition value.

## Main results

* `FurtherProofs.HTriangulationLimit.integrand_eq`: the integrand as a phase times a product of
  functions of one variable.
* `FurtherProofs.HTriangulationLimit.IsPinched.exists_hasPartitionValue`: the partition values.
-/

noncomputable section

open Complex Filter MeasureTheory QuantisationTheory.FiveTwo QuantumTeichmuller
open scoped Real Topology

namespace FurtherProofs.HTriangulationLimit

variable {X : OrderedTriangulation} {b : ℂ}

/-- The weight of a tetrahedron of the sign `ε` at `x₀ = 0`, as a function of `u = x₃ - x₂`. -/
def signedWeight (b : ℂ) (ε : ℤˣ) (a c u : ℝ) : ℂ :=
  if ε = 1 then positiveWeight b a c u 0 else starRingEnd ℂ (positiveWeight b a c u 0)

/-- The phase of the weights of a triangulation, a quadratic form of the face variables. -/
def phase (X : OrderedTriangulation) (x : X.Face → ℝ) : ℝ :=
  ∑ t, ((X.sign t : ℤ) : ℝ) * difference X t x * x (X.face t 0)

/-- The phase grows linearly along a direction on which the variables of all dilogarithms
vanish. -/
theorem phase_smul_add {w : X.Face → ℝ} (hw : ∀ t, difference X t w = 0) (z : ℝ)
    (x : X.Face → ℝ) : phase X (z • w + x) = momentum X w x * z + phase X x := by
  simp only [phase, momentum, map_add, map_smul, hw, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The weight of a tetrahedron is a phase times its value at `x₀ = 0`. -/
theorem tetrahedralFactor_eq_mul (hb : IsParameter b) (ε : ℤˣ) (a c : ℝ) (x : Fin 4 → ℝ) :
    tetrahedralFactor b ε a c x =
      exp (2 * π * I * (((ε : ℤ) : ℝ) * (x 3 - x 2) * x 0 : ℝ)) *
        signedWeight b ε a c (x 3 - x 2) := by
  rw [tetrahedralFactor_eq hb, signedWeight]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, positiveWeight, positiveWeight, mul_div_assoc', ← exp_add]
    congr 2
    push_cast
    ring
  · rw [if_neg (by decide), if_neg (by decide), conj_positiveWeight]
    congr 2
    push_cast
    ring

/-- **The integrand** is the exponential of the phase times a product of functions of the variables
of the dilogarithms. -/
theorem integrand_eq (hb : IsParameter b) (α : X.Shape) (x : X.Face → ℝ) :
    α.integrand b x = exp (2 * π * I * phase X x) *
      ∏ t, signedWeight b (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π) (difference X t x) := by
  rw [OrderedTriangulation.Shape.integrand,
    Finset.prod_congr rfl fun t _ => tetrahedralFactor_eq_mul hb _ _ _ _, Finset.prod_mul_distrib,
    ← exp_sum, ← Finset.mul_sum, ← ofReal_sum]
  rfl

/-- The modulus of a weight does not depend on the sign. -/
theorem norm_signedWeight (b : ℂ) (ε : ℤˣ) (a c u : ℝ) :
    ‖signedWeight b ε a c u‖ = ‖positiveWeight b a c u 0‖ := by
  rw [signedWeight]
  split_ifs
  · rfl
  · exact norm_conj _

/-- The weight of a tetrahedron decays exponentially. -/
theorem exists_norm_signedWeight_le (hb : IsParameter b) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ (ε : ℤˣ) (u : ℝ),
      ‖signedWeight b ε a c u‖ ≤ K * Real.exp (-κ * |u|) := by
  obtain ⟨K, hK, h⟩ := exists_norm_exp_div_dilogAt_le hb ha hc hac
  have hh := hb.halfWidth_pos
  refine ⟨K, 2 * π * halfWidth b * min c (1 - a - c), hK, ?_, fun ε u => ?_⟩
  · have : 0 < min c (1 - a - c) := lt_min hc (by linarith)
    positivity
  · refine le_of_eq_of_le ?_ (h u)
    rw [norm_signedWeight, positiveWeight, norm_div, norm_div, norm_exp, norm_exp]
    simp

/-- A product of exponentially decaying functions of linear forms without common zeros decays
exponentially. -/
theorem exists_norm_prod_le_exp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset ι) {f : ι → E → ℂ} (D : ι → E →ₗ[ℝ] ℝ)
    (hf : ∀ i ∈ s, ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ x, ‖f i x‖ ≤ K * Real.exp (-κ * |D i x|))
    (hD : ∀ x, (∀ i ∈ s, D i x = 0) → x = 0) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ x : E, ‖∏ i ∈ s, f i x‖ ≤ K * Real.exp (-κ * ‖x‖) := by
  choose! K κ hK hκ hle using hf
  obtain ⟨c, hc, hcle⟩ := AndersenKashaev.exists_mul_norm_le
    (Φ := fun x : E => ∑ i ∈ s, κ i * |D i x|)
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_abs.comp (D i).continuous_of_finiteDimensional))
    (fun r hr x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr]
      ring)
    fun x hx => by
      obtain ⟨i, hi, hix⟩ : ∃ i ∈ s, D i x ≠ 0 := by
        by_contra! h
        exact hx (hD x h)
      exact Finset.sum_pos' (fun j hj => mul_nonneg (hκ j hj).le (abs_nonneg _))
        ⟨i, hi, mul_pos (hκ i hi) (abs_pos.2 hix)⟩
  refine ⟨∏ i ∈ s, K i, c, Finset.prod_pos hK, hc, fun x => ?_⟩
  rw [norm_prod]
  refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i hi => hle i hi x).trans ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Finset.prod_pos hK).le
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact neg_le_neg (hcle x)

/-- A bounded continuous function times the Gaussian damping is integrable in linear coordinates. -/
theorem integrable_mul_gaussianDamping {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure]
    {L : P →ₗ[ℝ] X.Face → ℝ} (hL : Function.Injective L) {f : P → ℂ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ p, ‖f p‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p => f p * (OrderedTriangulation.gaussianDamping ε (L p) : ℝ)) ν := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hLc := L.continuous_of_finiteDimensional
  obtain ⟨c, hc, hcle⟩ := AndersenKashaev.exists_mul_norm_le (Φ := fun p : P => ∑ i, |L p i|)
    (by fun_prop)
    (fun r hr x => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr])
    fun x hx => by
      obtain ⟨i, hi⟩ : ∃ i, L x i ≠ 0 :=
        Function.ne_iff.1 fun h0 => hx ((map_eq_zero_iff L hL).1 h0)
      exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.2 hi⟩
  refine AndersenKashaev.integrable_of_norm_le_exp ν (K := M * Real.exp (ε * Fintype.card X.Face))
    (κ := 2 * ε * c) (hf.mul (continuous_ofReal.comp ?_)) (by positivity) fun p => ?_
  · unfold OrderedTriangulation.gaussianDamping
    fun_prop
  · rw [norm_mul, Complex.norm_real, OrderedTriangulation.gaussianDamping,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (hM p) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hM0
    have h1 : 2 * ∑ i, |L p i| - Fintype.card X.Face ≤ ∑ i, L p i ^ 2 := by
      have : (Fintype.card X.Face : ℝ) = ∑ _i : X.Face, 1 := by simp
      rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (|L p i| - 1), sq_abs (L p i)]
    have h2 := hcle p
    nlinarith [mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_left h2 zero_le_two) _) h1) hε.le]

variable {c c' : X.Tet} {w : X.Face → ℝ}

/-- **The partition values of a pinched triangulation**: every shape has one, the integral of the
integrand over the points where the coefficient of the phase is zero, modulo the free direction.
There the variable at `c` is one of the coordinates. -/
theorem IsPinched.exists_hasPartitionValue (h : IsPinched X c c' w) :
    ∃ (r : ℕ) (L : ℝ × EuclideanSpace ℝ (Fin r) →ₗ[ℝ] X.Face → ℝ) (C : ℝ), 0 < C ∧
      (∀ q, X.faceForms (L q) = 0) ∧ (∀ q, difference X c (L q) = q.1) ∧
        (∀ q, (∀ t, difference X t (L q) = 0) → q = 0) ∧
          ∀ {b : ℂ}, IsParameter b → ∀ α : X.Shape,
            α.HasPartitionValue b (C * ∫ q, α.integrand b (L q)) := by
  obtain ⟨r, L, hL, hr, hz, hm, hd⟩ := h.exists_coordinates
  have hF : ∀ p, X.faceForms (L p) = 0 := fun p => by
    have : L p ∈ LinearMap.ker X.faceForms := hr ▸ LinearMap.mem_range_self L p
    exact this
  -- points on which the variables of all dilogarithms vanish
  have h0 : ∀ p, (∀ t, difference X t (L (0, p)) = 0) → p = 0 := fun p hp => by
    obtain ⟨s, hs⟩ := h.exists_smul _ (hF (0, p)) hp
    have h1 : L (s, 0) = L (0, p) := by
      rw [hz, hs, show ((0 : ℝ), (0 : ℝ × ℝ × EuclideanSpace ℝ (Fin r))) = 0 from rfl, map_zero,
        add_zero]
    exact (congrArg Prod.snd (hL h1)).symm
  have h1 : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin r))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h2 : (volume : Measure (ℝ × ℝ × EuclideanSpace ℝ (Fin r))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h3 : (volume : Measure (ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin r))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨C, hC, hμ⟩ := exists_constraintMeasure_eq_smul_map h.surjective volume hL hr
  set j : ℝ × EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin r) :=
    LinearMap.inr ℝ ℝ _ ∘ₗ LinearMap.inr ℝ ℝ _ with hj
  refine ⟨r, L ∘ₗ j, C, hC, fun q => hF _, fun q => hd _, fun q hq => ?_, fun {b} hb α => ?_⟩
  · exact (congrArg Prod.snd (h0 (0, q) hq))
  have hQ : 0 < 2 * halfWidth b := mul_pos two_pos hb.halfWidth_pos
  have hcont := α.continuous_integrand hQ hb.add_inv_eq
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb.add_inv_eq
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hdc : ∀ ε : ℝ, Continuous fun x =>
      α.integrand b x * ((OrderedTriangulation.gaussianDamping ε x : ℝ) : ℂ) := fun ε =>
    hcont.mul (continuous_ofReal.comp (OrderedTriangulation.continuous_gaussianDamping ε))
  have hint : ∀ ε : ℝ, 0 < ε → Integrable (fun p => α.integrand b (L p) *
      (OrderedTriangulation.gaussianDamping ε (L p) : ℝ)) volume := fun ε hε =>
    integrable_mul_gaussianDamping volume hL (hcont.comp hLc) (fun p => hM _) hε
  have hmap : ∀ ε : ℝ, ∫ x, α.integrand b x * OrderedTriangulation.gaussianDamping ε x
      ∂X.constraintMeasure = C * ∫ p, α.integrand b (L p) *
        (OrderedTriangulation.gaussianDamping ε (L p) : ℝ) := fun ε => by
    rw [hμ, integral_smul_nnreal_measure,
      integral_map hLc.aemeasurable (hdc ε).aestronglyMeasurable]
    rfl
  refine ⟨h.isClosed, h.surjective, ?_, ?_, hb.re_pos, by rw [hb.add_inv_eq, ofReal_im]⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hμ]
    refine Integrable.smul_measure_nnreal ?_
    rw [integrable_map_measure (hdc ε).aestronglyMeasurable hLc.aemeasurable]
    exact hint ε hε
  simp only [hmap]
  refine Tendsto.const_mul _ ?_
  -- the integrand and the damping along the free direction
  have hz' : ∀ p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin r), L p = p.1 • w + L (0, p.2) :=
    fun p => hz p.1 p.2
  have hI : ∀ p, α.integrand b (L p) =
      exp (2 * π * I * p.2.1 * p.1) * α.integrand b (L (0, p.2)) := fun p => by
    rw [hz', integrand_eq hb, integrand_eq hb, phase_smul_add h.difference_eq, hm, ← mul_assoc,
      ← exp_add]
    simp only [map_add, map_smul, h.difference_eq, smul_zero, zero_add]
    congr 2
    push_cast
    ring
  have hG : ∀ (ε : ℝ) (p : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin r)),
      OrderedTriangulation.gaussianDamping ε (L p) = Real.exp (-ε * ((∑ i, w i ^ 2) * p.1 ^ 2 +
        2 * p.1 * (∑ i, w i * L (0, p.2) i) + ∑ i, L (0, p.2) i ^ 2)) := fun ε p => by
    rw [OrderedTriangulation.gaussianDamping, hz']
    congr 2
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨K, κ, hK, hκ, hle⟩ := exists_norm_prod_le_exp Finset.univ
    (f := fun t p => signedWeight b (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
      (difference X t (L (0, p))))
    (fun t => difference X t ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ (ℝ × ℝ × EuclideanSpace ℝ (Fin r)))
    (fun t _ => by
      obtain ⟨K, κ, hK, hκ, h⟩ := exists_norm_signedWeight_le hb
        (div_pos (α.angle_pos t 0) Real.pi_pos) (div_pos (α.angle_pos t 2) Real.pi_pos) (by
          rw [← add_div, div_lt_one Real.pi_pos]
          have := α.sum_angle t
          rw [Fin.sum_univ_three] at this
          linarith [α.angle_pos t 1])
      exact ⟨K, κ, hK, hκ, fun p => h _ _⟩) fun p hp => h0 p fun t => hp t (Finset.mem_univ t)
  refine (tendsto_integral_damped (F := fun p => α.integrand b (L (0, p)))
    (g := fun q => K * Real.exp (-κ * ‖q‖)) (μ := volume) (by fun_prop)
    ((AndersenKashaev.integrable_exp_neg_mul_norm _ hκ).const_mul K) (fun p => ?_)
    (a := ∑ i, w i ^ 2) ?_ (β := fun p => ∑ i, w i * L (0, p) i)
    (γ := fun p => ∑ i, L (0, p) i ^ 2) (by fun_prop) (by fun_prop)
    (fun p => Finset.sum_mul_sq_le_sq_mul_sq _ _ _) ?_).congr fun ε => ?_
  · rw [integrand_eq hb, norm_mul, norm_exp]
    refine le_trans ?_ ((hle p).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le))
    · simp
    · rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (norm_snd_le p) hκ.le)
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.1 h.ne_zero
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (hint ε hε).congr (.of_forall fun p => ?_)
    simp only [hI p, hG]
  · refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hI p, hG]

end FurtherProofs.HTriangulationLimit

end
