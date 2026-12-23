/-
Variation of a weak gauge transformation in the direction of a function of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Cayley
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection

/-!
# Variation of gauge transformations

Let `u` carry `A₀` to `A + b`, and let `η` have the covariant derivative `ζ`.  The product of `u`
and the Cayley transform of `s η` carries `A₀` to `A + c`, where the norm of `c` at a point is that
of `b - 2 s ζ` up to terms of higher order.  So in each Lebesgue norm `c` is not greater than
`(1 - 2 s) b` and `2 s (b - ζ)` together.

## Main definition

* `FurtherProofs.PropertyP.variedForm s η ζ b`: the form `c`.

## Main results

* `FurtherProofs.PropertyP.IsWeakGauge.mul_cayley`: the product is a weak gauge transformation.
* `FurtherProofs.PropertyP.eventually_eLpNorm_variedForm_lt`: the estimate.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type*}

/-- The form `c` to which the product of a gauge transformation and the Cayley transform of `s η`
leads. -/
def variedForm (s : ℝ) (η : M → ℍ[ℝ]) (ζ b : M → FormSpace) (x : M) : FormSpace :=
  mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (cayley s (η x))) (cayley s (η x)))
    (b x - (2 * s) • mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (cayleyInv s (η x))
      (star (cayleyInv s (η x)))) (ζ x))

theorem variedForm_apply (s : ℝ) (η : M → ℍ[ℝ]) (ζ b : M → FormSpace) (x : M) (i : Fin 4) :
    variedForm s η ζ b x i = star (cayley s (η x)) *
      (b x i - (2 * s) • (cayleyInv s (η x) * ζ x i * star (cayleyInv s (η x)))) *
        cayley s (η x) := rfl

/-- A form is measurable if its coefficients are. -/
theorem aestronglyMeasurable_form [MeasurableSpace M] {μ : Measure M} {f : M → FormSpace}
    (h : ∀ i, AEStronglyMeasurable (fun x => f x i) μ) : AEStronglyMeasurable f μ := by
  have h1 : AEStronglyMeasurable
      (fun x => ∑ i, Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) i (f x i)) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (continuous_single i).comp_aestronglyMeasurable (h i)
  simp only [Finset.univ_sum_single] at h1
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable h1

private theorem continuous_variedCoeff (s : ℝ) {R y : ℍ[ℝ] → ℍ[ℝ]} (hR : Continuous R)
    (hy : Continuous y) : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] =>
      star (R p.1) * (p.2.2 - (2 * s) • (y p.1 * p.2.1 * star (y p.1))) * R p.1 := by
  fun_prop

theorem aestronglyMeasurable_variedForm [MeasurableSpace M] {μ : Measure M} {b ζ : M → FormSpace}
    {η : M → ℍ[ℝ]} (hη : AEStronglyMeasurable η μ) (hb : AEStronglyMeasurable b μ)
    (hζ : AEStronglyMeasurable ζ μ) (s : ℝ) : AEStronglyMeasurable (variedForm s η ζ b) μ := by
  have h1 : Continuous (cayleyInv s) := by
    have h := continuous_cayleyInv.comp (Continuous.prodMk_right (X := ℝ) (Y := ℍ[ℝ]) s)
    exact h
  have h2 : ∀ i : Fin 4, Continuous fun a : FormSpace => a i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).continuous
  refine aestronglyMeasurable_form fun i => ?_
  have h3 := (continuous_variedCoeff s (contDiff_cayley s).continuous h1).comp_aestronglyMeasurable
    (hη.prodMk (((h2 i).comp_aestronglyMeasurable hζ).prodMk
      ((h2 i).comp_aestronglyMeasurable hb)))
  exact h3

/-- **The norm of the varied form**: if `b` has at most norm `c` and `b - ζ` a smaller one, then the
forms of small variations have norm less than `c`. -/
theorem eventually_eLpNorm_variedForm_lt [MeasurableSpace M] {μ : Measure M}
    {b ζ : M → FormSpace} {η : M → ℍ[ℝ]} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hη : AEStronglyMeasurable η μ) (hb : MemLp b p μ) (hζ : MemLp ζ p μ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h1 : eLpNorm b p μ ≤ c) (h2 : eLpNorm (fun x => b x - ζ x) p μ < c) :
    ∀ᶠ n : ℕ in atTop, eLpNorm (variedForm (1 / (2 * (n + 1))) η ζ b) p μ < c := by
  set s : ℕ → ℝ := fun n => 1 / (2 * (n + 1))
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    rw [mul_zero] at h
    exact h.congr fun n => by rw [one_div_mul_one_div]
  have hs0 : ∀ n, 0 < 2 * s n ∧ 2 * s n ≤ 1 := fun n => by
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h : 2 * s n = 1 / (n + 1) := by
      simp only [s]
      field_simp
    rw [h]
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  set y : ℕ → M → ℍ[ℝ] := fun n x => cayleyInv (s n) (η x)
  have hy : ∀ n, AEStronglyMeasurable (y n) μ := fun n =>
    (continuous_cayleyInv.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hη
  have hylim : ∀ x, Tendsto (fun n => y n x) atTop (𝓝 1) := fun x => by
    have h := (continuous_cayleyInv.tendsto ((0 : ℝ), η x)).comp (hs.prodMk_nhds tendsto_const_nhds)
    rwa [cayleyInv, zero_smul, add_zero, inv_one] at h
  set ζ' : ℕ → M → FormSpace := fun n x => WithLp.toLp 2 fun i => y n x * ζ x i * star (y n x)
  have h3 : ConvergesInMean p μ ζ' ζ :=
    convergesInMean_toLp (f := fun i x => ζ x i) fun i => (convergesInMean_mul_mul hp (a := y)
      (b := fun n x => star (y n x)) (a₀ := fun _ => 1) (b₀ := fun _ => 1) (C := 1) hy
      (fun n => conjugation.continuous.comp_aestronglyMeasurable (hy n))
      (fun n x => ⟨norm_cayleyInv_le _ _, by rw [norm_star]; exact norm_cayleyInv_le _ _⟩)
      (ae_of_all _ hylim) (ae_of_all _ fun x => by simpa using (hylim x).star)
      (.const ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' hζ))).congr
        (fun n => ae_eq_refl _) (ae_of_all _ fun x => by simp)
  have h4 : ∀ n, eLpNorm (variedForm (s n) η ζ b) p μ ≤ ENNReal.ofReal (1 - 2 * s n) * c +
      ENNReal.ofReal (2 * s n) * (eLpNorm (fun x => b x - ζ x) p μ + eLpNorm (ζ' n - ζ) p μ) :=
    fun n => by
      have e1 : ∀ x, ‖variedForm (s n) η ζ b x‖ = ‖b x - (2 * s n) • ζ' n x‖ := fun x => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [variedForm_apply, norm_mul, norm_mul, norm_star, norm_cayley, one_mul, mul_one]
        rfl
      have e2 : (fun x => b x - (2 * s n) • ζ' n x) = (1 - 2 * s n) • b +
          (2 * s n) • ((fun x => b x - ζ x) - (ζ' n - ζ)) := funext fun x => by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
        module
      have m1 : AEStronglyMeasurable (fun x => b x - ζ x) μ := (hb.sub hζ).1
      have m2 : AEStronglyMeasurable (ζ' n - ζ) μ := ((h3.1 n).sub hζ).1
      rw [eLpNorm_congr_norm_ae (ae_of_all _ e1), e2]
      refine (eLpNorm_add_le (hb.1.const_smul _) ((m1.sub m2).const_smul _) Fact.out).trans ?_
      rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg (by linarith [(hs0 n).2]),
        Real.enorm_of_nonneg (hs0 n).1.le]
      gcongr
      exact eLpNorm_sub_le m1 m2 Fact.out
  have h5 : Tendsto (fun n => eLpNorm (fun x => b x - ζ x) p μ + eLpNorm (ζ' n - ζ) p μ) atTop
      (𝓝 (eLpNorm (fun x => b x - ζ x) p μ)) := by simpa using h3.2.2.const_add _
  filter_upwards [h5.eventually (gt_mem_nhds h2)] with n hn
  refine (h4 n).trans_lt ?_
  have h6 : ENNReal.ofReal (1 - 2 * s n) * c + ENNReal.ofReal (2 * s n) * c = c := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith [(hs0 n).2]) (hs0 n).1.le, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  refine lt_of_lt_of_eq ?_ h6
  refine ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) ?_
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (hs0 n).1).ne' ENNReal.ofReal_ne_top hn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- Products of bounded functions of local class `L²_1`. -/
theorem IsLocalJet.mul {f f' : M → ℍ[ℝ]} {g g' : ι → M → ℍ[ℝ]} (h : IsLocalJet he f g)
    (h' : IsLocalJet he f' g') {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) (hf' : ∀ x, ‖f' x‖ ≤ C) :
    IsLocalJet he (fun x => f x * f' x) fun i x => g i x * f' x + f x * g' i x where
  memLp K hK := (h'.memLp K hK).of_le_mul ((h.memLp K hK).1.mul (h'.memLp K hK).1) (c := C)
    (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _))
  memLp_deriv i K hK := ((h.memLp_deriv i K hK).of_le_mul
      ((h.memLp_deriv i K hK).1.mul (h'.memLp K hK).1) (c := C) (ae_of_all _ fun x => by
        rw [Pi.mul_apply, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf' x) (norm_nonneg _))).add
    ((h'.memLp_deriv i K hK).of_le_mul ((h.memLp K hK).1.mul (h'.memLp_deriv i K hK).1) (c := C)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)))
  isWeakFrameDeriv i := h.isWeakFrameDeriv_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h' i

variable {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A₀ A : Fin 4 → M → ℍ[ℝ]}
  {b ζ : M → FormSpace} {η : M → ℍ[ℝ]} {u : M → ℍ[ℝ]}

/-- **The product with the Cayley transform** is a weak gauge transformation. -/
theorem IsWeakGauge.mul_cayley (ht : IsTwist e q)
    (hu : IsWeakGauge he q A₀ (fun i x => A i x + b x i) u) (hη : IsCovariantJet he q A η ζ)
    (s : ℝ) :
    IsWeakGauge he q A₀ (fun i x => A i x + variedForm s η ζ b x i)
      fun x => u x * cayley s (η x) where
  norm_eq_one x := by rw [norm_mul, hu.norm_eq_one, norm_cayley, one_mul]
  smul_mul g x := by
    rw [hη.isTwisted, (cayley_conj (ht.ne_zero g) (hη.re_eq_zero x)).2, mul_assoc (u _),
      inv_mul_cancel_right₀ (ht.ne_zero g), ← mul_assoc, hu.smul_mul, mul_assoc]
  isLocalJet := by
    have h1 : IsLocalJet he (fun x => cayley s (η x)) fun i x =>
        fderiv ℝ (cayley s) (η x) (ζ x i - ⁅A i x, η x⁆) :=
      hη.isLocalJet.comp (contDiff_cayley s) (C := ⟨2 * |s|, by positivity⟩)
        fun v => norm_fderiv_cayley_le s v
    have h2 := hu.isLocalJet.mul h1 (C := 1) (fun x => (hu.norm_eq_one x).le)
      fun x => (norm_cayley s _).le
    have h3 : (fun i x => (u x * (A i x + b x i) - A₀ i x * u x) * cayley s (η x) +
          u x * fderiv ℝ (cayley s) (η x) (ζ x i - ⁅A i x, η x⁆)) = fun i x =>
        u x * cayley s (η x) * (A i x + variedForm s η ζ b x i) -
          A₀ i x * (u x * cayley s (η x)) := by
      funext i x
      have h4 : (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection (ζ x i - ⁅A i x, η x⁆) = ζ x i - ⁅A i x, η x⁆ := by
        refine Submodule.starProjection_eq_self_iff.2 (mem_orthogonal_one.2 ?_)
        rw [Quaternion.re_sub, hη.isCarried.mem x i, Ring.lie_def, Quaternion.re_sub, re_mul_comm,
          sub_self, sub_zero]
      have h5 := cayley_lie (s := s) (A i x) (hη.re_eq_zero x)
      have h6 : cayley s (η x) * star (cayley s (η x)) = 1 := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_cayley, mul_one,
          Quaternion.coe_one]
      have h7 : star (cayleyInv s (η x)) * cayley s (η x) = cayleyInv s (η x) := by
        rw [← cayleyInv_mul_star_cayley, mul_assoc, Quaternion.star_mul_self,
          ← Quaternion.self_mul_star, h6, mul_one]
      rw [(hasFDerivAt_cayley s (η x)).fderiv, variedForm_apply]
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mulLeftRight_apply, h4]
      set R := cayley s (η x)
      set y := cayleyInv s (η x)
      have h8 : -(2 * s) • (y * (ζ x i - ⁅A i x, η x⁆) * y) =
          R * A i x - A i x * R - (2 * s) • (y * ζ x i * y) := by
        rw [← h5, mul_sub, sub_mul, neg_smul, smul_sub, neg_sub]
      have h9 : R * (star R * (b x i - (2 * s) • (y * ζ x i * star y)) * R) =
          b x i * R - (2 * s) • (y * ζ x i * y) := by
        rw [← mul_assoc, ← mul_assoc, h6, one_mul, sub_mul, smul_mul_assoc, mul_assoc _ (star y),
          h7]
      rw [h8, mul_assoc (u x) R, mul_add R, h9]
      noncomm_ring
    exact h3 ▸ h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The varied form is twisted. -/
theorem isCarried_variedForm (ht : IsTwist e q) (hη : ∀ x, (η x).re = 0) (hηq : IsTwisted q η)
    (hζ : IsCarried (twistForm q) imaginaryForms ζ) (hb : IsCarried (twistForm q) imaginaryForms b)
    (s : ℝ) : IsCarried (twistForm q) imaginaryForms (variedForm s η ζ b) where
  mem x i := by
    have h1 : ∀ v w : ℍ[ℝ], w.re = 0 → (v * w * star v).re = 0 := fun v w hw => by
      rw [re_mul_comm, ← mul_assoc, Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul,
        Quaternion.re_smul, hw, smul_zero]
    have h2 := h1 (star (cayley s (η x)))
      (b x i - (2 * s) • (cayleyInv s (η x) * ζ x i * star (cayleyInv s (η x)))) (by
        rw [Quaternion.re_sub, Quaternion.re_smul, h1 _ _ (hζ.mem x i), hb.mem x i, smul_zero,
          sub_zero])
    rw [star_star] at h2
    exact h2
  smul g x := by
    have hq := ht.ne_zero g
    have h1 : ∀ v : ℍ[ℝ], star (q g * v * (q g)⁻¹) = q g * star v * (q g)⁻¹ := fun v => by
      have h2 : star (q g) = (q g)⁻¹ := (inv_eq_of_mul_eq_one_left (by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one, mul_one,
          Quaternion.coe_one])).symm
      rw [star_mul, star_mul, ← h2, star_star, mul_assoc]
    have h3 : ∀ X : ℍ[ℝ], (q g)⁻¹ * (q g * X) = X := fun X => by
      rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    obtain ⟨h4, h5⟩ := cayley_conj (s := s) hq (hη x)
    ext i : 1
    rw [twistForm_apply, variedForm_apply, variedForm_apply, hηq, h4, h5, h1, h1, hζ.smul, hb.smul,
      twistForm_apply, twistForm_apply]
    simp only [mul_assoc, h3, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]

end FurtherProofs.PropertyP
