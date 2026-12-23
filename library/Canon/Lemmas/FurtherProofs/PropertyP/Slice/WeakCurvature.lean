/-
The self-dual curvature of the transform of a form by a weak gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Potential
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.HomDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakSolution

/-!
# Curvature and weak gauge transformations

If a weak gauge transformation `u` carries `A₀` to `A + b`, the self-dual part of `d_A b + b ∧ b` is
`u⁻¹ F u - F_A`, with `F` the self-dual curvature of `A₀`.  The form `A₀` need not be smooth: it is
enough that it is a limit of smooth forms with convergent curvature.

## Main definitions

* `FurtherProofs.PropertyP.selfDualPart`: the projection to the self-dual part.
* `FurtherProofs.PropertyP.HasSelfDualCurvature he A F`: the self-dual curvature of a limit of
  smooth forms.

## Main results

* `FurtherProofs.PropertyP.IsWeakGauge.isWeakSolution`: the curvature of the transform.
* `FurtherProofs.PropertyP.isWeakSolution_covDeriv`: the self-dual part of `d_A d_A η`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Mean

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Products from both sides with bounded sequences which converge almost everywhere. -/
theorem convergesInMean_mul_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b : ℕ → X → ℍ[ℝ]}
    {a₀ b₀ : X → ℍ[ℝ]} (ha : ∀ n, AEStronglyMeasurable (a n) ν)
    (hb : ∀ n, AEStronglyMeasurable (b n) ν) {C : ℝ} (hC : ∀ n x, ‖a n x‖ ≤ C ∧ ‖b n x‖ ≤ C)
    (ha₀ : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 (a₀ x)))
    (hb₀ : ∀ᵐ x ∂ν, Tendsto (fun n => b n x) atTop (𝓝 (b₀ x)))
    {F : ℕ → X → ℍ[ℝ]} {f : X → ℍ[ℝ]} (hF : ConvergesInMean p ν F f) :
    ConvergesInMean p ν (fun n x => a n x * F n x * b n x) fun x => a₀ x * f x * b₀ x := by
  have h := convergesInMean_clm_apply hp
    (L := fun n x => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (a n x) (b n x)) (C := C * C)
    (fun n => (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).aestronglyMeasurable_comp₂ (ha n) (hb n))
    (fun n => ae_of_all _ fun x =>
      (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ ℍ[ℝ] _ _).trans
        (mul_le_mul (hC n x).1 (hC n x).2 (norm_nonneg _) ((norm_nonneg _).trans (hC n x).1)))
    hF (f := fun x => a₀ x * f x * b₀ x) (by
      filter_upwards [ha₀, hb₀] with x hx hx'
      simp only [ContinuousLinearMap.mulLeftRight_apply]
      exact (hx.mul_const _).mul hx')
  simpa only [ContinuousLinearMap.mulLeftRight_apply] using h

/-- The bracket with a continuous function preserves convergence on a compact set. -/
theorem convergesInMean_lie [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    {a : X → ℍ[ℝ]} (ha : Continuous a) {K : Set X} (hK : IsCompact K) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {F : ℕ → X → ℍ[ℝ]} {f : X → ℍ[ℝ]} (hF : ConvergesInMean p (ν.restrict K) F f) :
    ConvergesInMean p (ν.restrict K) (fun n x => ⁅a x, F n x⁆) fun x => ⁅a x, f x⁆ :=
  convergesInMean_field (L := fun x =>
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (a x) - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (a x))
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp ha).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp ha)) hK hp hF

/-- A sequence of forms converges if its coefficients do. -/
theorem convergesInMean_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Fin 4 → ℕ → X → ℍ[ℝ]}
    {f : Fin 4 → X → ℍ[ℝ]} (h : ∀ i, ConvergesInMean p ν (F i) (f i)) :
    ConvergesInMean p ν (fun n x => (WithLp.toLp 2 fun i => F i n x : FormSpace))
      fun x => WithLp.toLp 2 fun i => f i x := by
  have hsum : ∀ s : Finset (Fin 4), ConvergesInMean p ν
      (fun n x => ∑ i ∈ s, (PiLp.single 2 i (F i n x) : FormSpace))
      fun x => ∑ i ∈ s, (PiLp.single 2 i (f i x) : FormSpace) := fun s => by
    refine Finset.induction_on s ?_ fun i s hi ih => ?_
    · simpa using ConvergesInMean.const (p := p) (ν := ν) (f := fun _ => (0 : FormSpace))
        MemLp.zero
    · simp only [Finset.sum_insert hi]
      exact ((h i).clm (LinearMap.toContinuousLinearMap
        { toFun := fun v : ℍ[ℝ] => (PiLp.single 2 i v : FormSpace)
          map_add' := fun v w => by ext j : 1; by_cases hj : j = i <;> simp [hj]
          map_smul' := fun c v => by ext j : 1; simp })).add ih
  have hs : ∀ v : Fin 4 → ℍ[ℝ], (WithLp.toLp 2 v : FormSpace) = ∑ i, PiLp.single 2 i (v i) :=
    fun v => by
      ext j : 1
      simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  simp only [hs]
  exact hsum Finset.univ

end Mean

/-- The projection of the values of the deformation operator to the self-dual part. -/
def selfDualPart : FormSpace →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (Fin.cons 0 fun i => a i.succ)
      map_add' := fun a b => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c a => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i <;> simp }

theorem selfDualPart_apply_zero (a : FormSpace) : selfDualPart a 0 = 0 := rfl

theorem selfDualPart_apply_succ (a : FormSpace) (i : Fin 3) :
    selfDualPart a i.succ = a i.succ := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The function `F` is the self-dual curvature of the form `A`, a limit of smooth forms with
imaginary values whose curvatures converge to it. -/
def HasSelfDualCurvature (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])
    (F : Fin 3 → M → ℍ[ℝ]) : Prop :=
  ∃ a : ℕ → Fin 4 → M → ℍ[ℝ],
    (∀ n i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a n i) ∧ ∀ x, (a n i x).re = 0) ∧
    (∀ i, ConvergesLocally 2 (frameVolume e) (fun n => a n i) (A i)) ∧
    ∀ i, ConvergesLocally 1 (frameVolume e) (fun n => selfDualCurvature he (a n) i) (F i)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- A continuous function is integrable on compact sets. -/
theorem memLp_restrict_of_continuous (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [SecondCountableTopology V] {f : M → V} (hf : Continuous f) (p : ℝ≥0∞)
    {K : Set M} (hK : IsCompact K) : MemLp f p ((frameVolume e).restrict K) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure ((frameVolume e).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem hK.measurableSet).mono hC)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Smooth forms. -/
theorem hasSelfDualCurvature_of_contMDiff {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) :
    HasSelfDualCurvature he A (selfDualCurvature he A) := by
  refine ⟨fun _ => A, fun _ i => ⟨hA i, hA0 i⟩, fun i K hK =>
    .const (memLp_restrict_of_continuous he (hA i).continuous 2 hK), fun i K hK =>
    .const (memLp_restrict_of_continuous he ?_ 1 hK)⟩
  exact (contMDiff_curvature he hA _ _).continuous.add (contMDiff_curvature he hA _ _).continuous

/-- The self-dual part of the deformation operator on smooth forms, in the weak form. -/
theorem isWeakSolution_selfDualPart (A : Fin 4 → M → ℍ[ℝ]) {b : Fin 4 → M → ℍ[ℝ]}
    (hb : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) :
    IsWeakSolution he (fun k => selfDualPart ∘L deformationSymbol k)
      (fun x => (WithLp.toLp 2 fun i => b i x : FormSpace)) fun x =>
        selfDualPart (WithLp.toLp 2 fun i => deformation he A b i x) -
          selfDualPart (deformationPotential he A x (WithLp.toLp 2 fun i => b i x)) := by
  have hf : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => (WithLp.toLp 2 fun i => b i x : FormSpace) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 hb)
  refine (isWeakSolution_of_contMDiff he _ hf).congr (ae_eq_refl _) (ae_of_all _ fun x => ?_)
  have hd : ∀ k, frameDeriv e k (fun y => (WithLp.toLp 2 fun i => b i y : FormSpace)) x =
      WithLp.toLp 2 fun i => frameDeriv e k (b i) x := fun k => by
    ext i : 1
    exact (frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (hf.mdifferentiableAt (by simp))).symm
  simp only [hd, ContinuousLinearMap.comp_apply, ← map_sum, ← map_sub, toLp_deformation,
    add_sub_cancel_right]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Convergence of the right sides of the equations. -/
private theorem convergesInMean_sub_potential {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, Continuous (A i))
    {K : Set M} (hK : IsCompact K) {f c : ℕ → M → FormSpace} {f₀ c₀ : M → FormSpace}
    (hf : ConvergesInMean 1 ((frameVolume e).restrict K) f f₀)
    (hc : ConvergesInMean 1 ((frameVolume e).restrict K) c c₀) :
    ConvergesInMean 1 ((frameVolume e).restrict K)
      (fun n x => f n x - selfDualPart (deformationPotential he A x (c n x)))
      fun x => f₀ x - selfDualPart (deformationPotential he A x (c₀ x)) := by
  have h := (convergesInMean_field (L := fun x => selfDualPart ∘L deformationPotential he A x)
    (continuous_const.clm_comp (continuous_deformationPotential he hA)) hK
      ENNReal.one_ne_top hc).clm (-ContinuousLinearMap.id ℝ _)
  refine (hf.add h).congr (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (sub_eq_add_neg _ _).symm
  · exact (sub_eq_add_neg _ _).symm

/-- **The curvature of the transform by a weak gauge transformation.** -/
theorem IsWeakGauge.isWeakSolution {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    {A₀ A : Fin 4 → M → ℍ[ℝ]} {F : Fin 3 → M → ℍ[ℝ]} (hF : HasSelfDualCurvature he A₀ F)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    {b : M → FormSpace} (hb0 : ∀ x, b x ∈ imaginaryForms) {u : M → ℍ[ℝ]}
    (hu : IsWeakGauge he q A₀ (fun i x => A i x + b x i) u) :
    IsWeakSolution he (fun k => selfDualPart ∘L deformationSymbol k) b fun x =>
      (WithLp.toLp 2 (Fin.cons 0 fun i => star (u x) * F i x * u x - selfDualCurvature he A i x -
        selfDual (fun j k => ⁅b x j, b x k⁆) i) : FormSpace) -
        selfDualPart (deformationPotential he A x (b x)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨a, ha, haA, haF⟩ := hF
  obtain ⟨w, hw, hw2, hwae, -, hwd⟩ :=
    hu.isLocalJet.exists_approx_bounded fun x => (hu.norm_eq_one x).le
  set μ := frameVolume e
  have hsu : ∀ x, star (u x) * u x = 1 := fun x => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu.norm_eq_one, mul_one,
      Quaternion.coe_one]
  have hwm : ∀ n (ν : Measure M), AEStronglyMeasurable (w n) ν := fun n ν =>
    (hw n).continuous.aestronglyMeasurable
  have hsm : ∀ n (ν : Measure M), AEStronglyMeasurable (fun x => star (w n x)) ν := fun n ν =>
    (conjugation.continuous.comp (hw n).continuous).aestronglyMeasurable
  have hsae : ∀ᵐ x ∂μ, Tendsto (fun n => star (w n x)) atTop (𝓝 (star (u x))) := by
    filter_upwards [hwae] with x hx
    exact (conjugation.continuous.tendsto _).comp hx
  have hone : ‖(1 : ℍ[ℝ])‖ ≤ 2 := by rw [norm_one]; norm_num
  -- the covariant derivatives of the approximations converge
  have h1 : ∀ i (K : Set M), IsCompact K → ConvergesInMean 2 (μ.restrict K)
      (fun n => homDeriv e (a n) A (w n) i) fun x => u x * b x i := fun i K hK => by
    have c1 := convergesInMean_mul_mul (ν := μ.restrict K) (p := 2) ENNReal.ofNat_ne_top
      (a := fun _ _ => 1) (b := w) (fun _ => aestronglyMeasurable_const) (fun n => hwm n _)
      (fun n x => ⟨hone, hw2 n x⟩) (ae_of_all _ fun _ => tendsto_const_nhds)
      (ae_restrict_of_ae hwae) (haA i K hK)
    have c2 := convergesInMean_mul_mul (ν := μ.restrict K) (p := 2) ENNReal.ofNat_ne_top
      (a := w) (b := fun _ _ => 1) (fun n => hwm n _) (fun _ => aestronglyMeasurable_const)
      (fun n x => ⟨hw2 n x, hone⟩) (ae_restrict_of_ae hwae)
      (ae_of_all _ fun _ => tendsto_const_nhds)
      (.const (memLp_restrict_of_continuous he (hA i).continuous 2 hK))
    refine (((hwd i K hK).add c1).add (c2.clm (-ContinuousLinearMap.id ℝ ℍ[ℝ]))).congr
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp [homDeriv_apply, sub_eq_add_neg]
    · simp only [Pi.add_apply, _root_.neg_apply, ContinuousLinearMap.id_apply]
      noncomm_ring
  set c : ℕ → Fin 4 → M → ℍ[ℝ] := fun n i x => star (w n x) * homDeriv e (a n) A (w n) i x
  have hc : ∀ n i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (c n i) := fun n i =>
    contDiff_mul.comp_contMDiff ((conjugation.contDiff.comp_contMDiff (hw n)).prodMk_space
      (contMDiff_homDeriv he (fun i => (ha n i).1) hA (hw n) i))
  have h2 : ∀ i (K : Set M), IsCompact K →
      ConvergesInMean 2 (μ.restrict K) (fun n => c n i) fun x => b x i := fun i K hK => by
    refine (convergesInMean_mul_mul (ν := μ.restrict K) (p := 2) ENNReal.ofNat_ne_top
      (a := fun n x => star (w n x)) (b := fun _ _ => 1) (fun n => hsm n _)
      (fun _ => aestronglyMeasurable_const) (fun n x => ⟨by rw [norm_star]; exact hw2 n x, hone⟩)
      (ae_restrict_of_ae hsae) (ae_of_all _ fun _ => tendsto_const_nhds) (h1 i K hK)).congr
      (fun n => ae_of_all _ fun x => mul_one _) (ae_of_all _ fun x => ?_)
    show star (u x) * (u x * b x i) * 1 = b x i
    rw [mul_one, ← mul_assoc, hsu, one_mul]
  have h3 : ∀ K : Set M, IsCompact K → ConvergesInMean 2 (μ.restrict K)
      (fun n x => (WithLp.toLp 2 fun i => c n i x : FormSpace)) b := fun K hK =>
    convergesInMean_toLp fun i => h2 i K hK
  refine isWeakSolution_of_convergesLocally (fun n => isWeakSolution_selfDualPart A (hc n))
    (ConvergesLocally.of_two h3) fun K hK => ?_
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  -- the quadratic terms
  have q1 : ∀ j k, ConvergesInMean 1 (μ.restrict K)
      (fun n x => star (homDeriv e (a n) A (w n) j x) * homDeriv e (a n) A (w n) k x)
      fun x => star (u x * b x j) * (u x * b x k) := fun j k =>
    convergesInMean_one_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) ((h1 j K hK).clm conjugation)
      (h1 k K hK)
  -- the curvatures
  have q2 : ∀ i, ConvergesInMean 1 (μ.restrict K)
      (fun n x => star (w n x) * selfDualCurvature he (a n) i x * w n x)
      fun x => star (u x) * F i x * u x := fun i =>
    convergesInMean_mul_mul ENNReal.one_ne_top (fun n => hsm n _) (fun n => hwm n _)
      (fun n x => ⟨by rw [norm_star]; exact hw2 n x, hw2 n x⟩) (ae_restrict_of_ae hsae)
      (ae_restrict_of_ae hwae) (haF i K hK)
  have q3 : ∀ i, ConvergesInMean 1 (μ.restrict K)
      (fun n x => star (w n x) * w n x * selfDualCurvature he A i x * 1)
      fun x => star (u x) * u x * selfDualCurvature he A i x * 1 := fun i =>
    convergesInMean_mul_mul ENNReal.one_ne_top (a := fun n x => star (w n x) * w n x)
      (b := fun _ _ => 1) (C := 4) (fun n => (hsm n _).mul (hwm n _))
      (fun _ => aestronglyMeasurable_const) (fun n x => ⟨by
        rw [norm_mul, norm_star]
        nlinarith [hw2 n x, norm_nonneg (w n x)], hone.trans (by norm_num)⟩) (by
        filter_upwards [ae_restrict_of_ae hsae, ae_restrict_of_ae hwae] with x hx hx'
        exact hx.mul hx') (ae_of_all _ fun _ => tendsto_const_nhds)
      (.const (memLp_restrict_of_continuous he ((contMDiff_curvature he hA _ _).continuous.add
        (contMDiff_curvature he hA _ _).continuous) 1 hK))
  have hneg : ∀ {F : ℕ → M → ℍ[ℝ]} {f : M → ℍ[ℝ]}, ConvergesInMean 1 (μ.restrict K) F f →
      ConvergesInMean 1 (μ.restrict K) (fun n x => -F n x) fun x => -f x := fun h =>
    h.clm (-ContinuousLinearMap.id ℝ ℍ[ℝ])
  have q4 : ∀ i : Fin 3, ConvergesInMean 1 (μ.restrict K)
      (fun n x => selfDual (fun j k => covExtDeriv he A (c n) j k x) i) fun x =>
        star (u x) * F i x * u x - selfDualCurvature he A i x -
          selfDual (fun j k => ⁅b x j, b x k⁆) i := fun i => by
    refine ((((q1 0 i.succ).add (hneg (q1 i.succ 0))).add
      ((q1 (i + 1).succ (i + 2).succ).add (hneg (q1 (i + 2).succ (i + 1).succ)))).add
        ((q2 i).add (hneg (q3 i)))).congr (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · simp only [Pi.add_apply, selfDual, selfDualCurvature, c,
        covExtDeriv_star_mul_homDeriv he (fun i => (ha n i).1) hA (fun i => (ha n i).2) hA0 (hw n)]
      noncomm_ring
    · have h4 : ∀ j k, star (u x * b x j) * (u x * b x k) = -(b x j * b x k) := fun j k => by
        rw [star_mul, mul_assoc, ← mul_assoc (star (u x)), hsu, one_mul,
          Quaternion.star_eq_neg.2 (hb0 x j), neg_mul]
      simp only [Pi.add_apply, h4, hsu, selfDual, Ring.lie_def]
      noncomm_ring
  have h5 : ConvergesInMean 1 (μ.restrict K)
      (fun n x => selfDualPart (WithLp.toLp 2 fun i => deformation he A (c n) i x)) fun x =>
        (WithLp.toLp 2 (Fin.cons 0 fun i => star (u x) * F i x * u x - selfDualCurvature he A i x -
          selfDual (fun j k => ⁅b x j, b x k⁆) i) : FormSpace) := by
    refine (convergesInMean_toLp (F := Fin.cons (fun _ _ => 0) fun i n x =>
      selfDual (fun j k => covExtDeriv he A (c n) j k x) i) (f := Fin.cons (fun _ => 0) fun i x =>
        star (u x) * F i x * u x - selfDualCurvature he A i x -
          selfDual (fun j k => ⁅b x j, b x k⁆) i) fun i => ?_).congr
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · refine Fin.cases (.const MemLp.zero) (fun i => q4 i) i
    · ext i : 1
      refine Fin.cases rfl (fun i => rfl) i
    · ext i : 1
      refine Fin.cases rfl (fun i => rfl) i
  exact convergesInMean_sub_potential (fun i => (hA i).continuous) hK h5
    (ConvergesLocally.of_two h3 K hK)

/-- **The self-dual part of `d_A d_A η`** is the bracket of the curvature and `η`. -/
theorem isWeakSolution_covDeriv {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (hη : IsLocalJet he η fun i x => ζ x i - ⁅A i x, η x⁆) :
    IsWeakSolution he (fun k => selfDualPart ∘L deformationSymbol k) ζ fun x =>
      (WithLp.toLp 2 (Fin.cons 0 fun i => ⁅selfDualCurvature he A i x, η x⁆) : FormSpace) -
        selfDualPart (deformationPotential he A x (ζ x)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨w, hw, hwη, hdw⟩ := hη.exists_approx
  set μ := frameVolume e
  set c : ℕ → Fin 4 → M → ℍ[ℝ] := fun n => covDeriv e A (w n)
  have hc : ∀ n i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (c n i) := fun n i => by
    simp only [c, covDeriv_eq_homDeriv]
    exact contMDiff_homDeriv he hA hA (hw n) i
  have h1 : ∀ K : Set M, IsCompact K → ConvergesInMean 2 (μ.restrict K)
      (fun n x => (WithLp.toLp 2 fun i => c n i x : FormSpace)) ζ := fun K hK =>
    convergesInMean_toLp (f := fun i x => ζ x i) fun i => by
      refine ((hdw i K hK).add (convergesInMean_lie (hA i).continuous hK
        ENNReal.ofNat_ne_top (hwη K hK))).congr (fun n => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)
      · rfl
      · simp [Ring.lie_def]
  refine isWeakSolution_of_convergesLocally (fun n => isWeakSolution_selfDualPart A (hc n))
    (ConvergesLocally.of_two h1) fun K hK => ?_
  have h2 : ∀ i, ConvergesInMean 1 (μ.restrict K)
      (fun n x => ⁅selfDualCurvature he A i x, w n x⁆) fun x => ⁅selfDualCurvature he A i x, η x⁆ :=
    fun i => convergesInMean_lie ((contMDiff_curvature he hA _ _).continuous.add
      (contMDiff_curvature he hA _ _).continuous) hK ENNReal.one_ne_top
        (ConvergesLocally.of_two hwη K hK)
  have h3 : ConvergesInMean 1 (μ.restrict K)
      (fun n x => selfDualPart (WithLp.toLp 2 fun i => deformation he A (c n) i x)) fun x =>
        (WithLp.toLp 2 (Fin.cons 0 fun i => ⁅selfDualCurvature he A i x, η x⁆) : FormSpace) := by
    refine (convergesInMean_toLp (F := Fin.cons (fun _ _ => 0) fun i n x =>
      ⁅selfDualCurvature he A i x, w n x⁆) (f := Fin.cons (fun _ => 0) fun i x =>
        ⁅selfDualCurvature he A i x, η x⁆) fun i => ?_).congr
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact Fin.cases (.const MemLp.zero) (fun i => h2 i) i
    · ext i : 1
      refine Fin.cases rfl (fun i => ?_) i
      simp only [Fin.cons_succ, selfDualPart_apply_succ, deformation, selfDual, c,
        covExtDeriv_covDeriv he hA (hw n), selfDualCurvature, Ring.lie_def]
      noncomm_ring
    · ext i : 1
      exact Fin.cases rfl (fun i => rfl) i
  exact convergesInMean_sub_potential (fun i => (hA i).continuous) hK h3
    (ConvergesLocally.of_two h1 K hK)

end FurtherProofs.PropertyP
