/-
The operator `d/dt + K₀ + Z` over the cylinder on the 3-sphere is invertible in `L²`.
-/
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.InstantonFloer.TrivialConnection.Density

/-!
# The operator `d/dt + K₀ + Z` is invertible in `L²`

## Main definitions

* `SingularInstanton.TrivialConnection.IsClosureImage`: the graph of the closure of the operator.

## Main results

* `SingularInstanton.TrivialConnection.IsClosureImage.norm_le`: the estimate.
* `SingularInstanton.TrivialConnection.exists_isClosureImage`: the closure is surjective.
* `SingularInstanton.TrivialConnection.continuousOn_of_isClosureImage`: the solutions depend
  continuously on `Z`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The limits in `L²` of the images of test functions under `d/dt + K₀ + Z`. -/
def rangeClosure (z₀ : ℝ) (z : Fin 3 → ℝ) :
    Submodule ℝ (Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure) :=
  (LinearMap.range (toL2 ∘ₗ cylinderMap z₀ z)).topologicalClosure

section Dense

variable {δ z₀ : ℝ} {z : Fin 3 → ℝ} (h0 : 0 < δ) (h3 : δ < 3 / 2)
  (hz₀ : |3 / 2 + z₀| ≤ 3 / 2 - δ) (hz : ∀ a, |3 / 2 + z a| ≤ 3 / 2 - δ)
include h0 h3 hz₀ hz

/-- The products `η(t) p(x) u` are limits of images. -/
theorem toL2_modeMap_mem {W : Submodule ℝ (ℍ[ℝ] → ℝ)} (h : IsFrameSpace W) (b : Fin 3)
    (η : lineTest) (p : W × (Fin 3 → W)) :
    toL2 (onPairs (h.modeMap b η) p) ∈ rangeClosure z₀ z := by
  refine h.symbol_induction (P := fun p => toL2 (onPairs (h.modeMap b η) p) ∈ rangeClosure z₀ z)
    h0 h3 hz₀ hz ?_ (fun p q hp hq => ?_) (fun μ p hμ hp => ?_) p
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · rw [map_add, map_add]
    exact Submodule.add_mem _ hp hq
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set C := (pairCore h.core.toCore).inner p p
    have hC : 0 ≤ C := (pairCore h.core.toCore).re_inner_nonneg p
    obtain ⟨k, ζ, h1, h2⟩ := h.exists_cylinderMap_modeMap b hμ hp η
      (δ := ε ^ 2 / (C + 1)) (by positivity)
    refine ⟨_, ⟨onPairs (h.modeMap b k) p, rfl⟩, ?_⟩
    rw [dist_eq_norm, LinearMap.comp_apply, h1, map_sub, sub_sub_cancel]
    have h4 := (norm_toL2_sq_le (onPairs (h.modeMap b ζ) p)).1
    rw [h.inner_modeMap] at h4
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 (h4.trans_lt ?_)
    rw [lt_div_iff₀ (by positivity)] at h2
    have h5 : 0 ≤ ∫ t, ζ.1 t ^ 2 := integral_nonneg fun t => sq_nonneg _
    show (∫ t, ζ.1 t ^ 2) * C < ε ^ 2
    linarith

/-- The products of a square integrable function and a constant vector are limits of images. -/
theorem compLp_mem (r : ℝ × (Fin 3 → ℝ)) (b : Fin 3) (U : Lp ℝ 2 cylinderMeasure) :
    (ContinuousLinearMap.toSpanSingleton ℝ ((r.1 • imUnit b, fun a => r.2 a • imUnit b) :
      ℍ[ℝ] × (Fin 3 → ℍ[ℝ]))).compLp U ∈ rangeClosure z₀ z := by
  set L := ContinuousLinearMap.toSpanSingleton ℝ ((r.1 • imUnit b, fun a => r.2 a • imUnit b) :
    ℍ[ℝ] × (Fin 3 → ℍ[ℝ]))
  have h1 : (rangeClosure z₀ z).comap (L.compLpL 2 cylinderMeasure).toLinearMap = ⊤ := by
    refine eq_top_of_mode_mem ((Submodule.isClosed_topologicalClosure _).preimage
      (L.compLpL 2 cylinderMeasure).continuous) fun W hW η hη f hf => ?_
    have h2 := toL2_modeMap_mem h0 h3 hz₀ hz hW b ⟨η, hη⟩
      (r.1 • ⟨f, hf⟩, fun a => r.2 a • ⟨f, hf⟩)
    refine (congrArg (· ∈ rangeClosure z₀ z) (Lp.ext ?_)).mpr h2
    filter_upwards [L.coeFn_compLp (memLp_mode hW hη hf).toLp, (memLp_mode hW hη hf).coeFn_toLp,
      (memLp_valueAt (onPairs (hW.modeMap b ⟨η, hη⟩)
        (r.1 • ⟨f, hf⟩, fun a => r.2 a • ⟨f, hf⟩))).coeFn_toLp] with q h4 h5 h6
    refine (h4.trans (congrArg L h5)).trans (Eq.trans (Prod.ext ?_ (funext fun a => ?_)) h6.symm)
    · show (η q.1 * f (toQuaternion q.2)) • r.1 • imUnit b =
        (η q.1 * (r.1 * f (toQuaternion q.2))) • imUnit b
      module
    · show (η q.1 * f (toQuaternion q.2)) • r.2 a • imUnit b =
        (η q.1 * (r.2 a * f (toQuaternion q.2))) • imUnit b
      module
  exact h1.ge (Submodule.mem_top : U ∈ ⊤)

/-- The images of test functions are dense in the square integrable sections with values in the
imaginary quaternions. -/
theorem mem_rangeClosure {U : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    (hU : ∀ᵐ q ∂cylinderMeasure, (U q).1.re = 0 ∧ ∀ a, ((U q).2 a).re = 0) :
    U ∈ rangeClosure z₀ z := by
  let E : (ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →ₗ[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure :=
    { toFun := fun P => P.compLp U
      map_add' := fun P P' => P.add_compLp P' U
      map_smul' := fun c P => P.smul_compLp c U }
  let T := (rangeClosure z₀ z).comap E
  have h1 : ∀ (A : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℝ) (r : ℝ × (Fin 3 → ℝ)) (b : Fin 3),
      A.smulRight ((r.1 • imUnit b, fun a => r.2 a • imUnit b) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) ∈ T :=
    fun A r b => by
      refine (congrArg (· ∈ rangeClosure z₀ z) (Lp.ext ?_)).mpr
        (compLp_mem h0 h3 hz₀ hz r b (A.compLp U))
      filter_upwards [(A.smulRight ((r.1 • imUnit b, fun a => r.2 a • imUnit b) :
        ℍ[ℝ] × (Fin 3 → ℍ[ℝ]))).coeFn_compLp U, A.coeFn_compLp U,
        (ContinuousLinearMap.toSpanSingleton ℝ ((r.1 • imUnit b, fun a => r.2 a • imUnit b) :
          ℍ[ℝ] × (Fin 3 → ℍ[ℝ]))).coeFn_compLp (A.compLp U)] with q h4 h5 h6
      rw [h6, h5]
      exact h4
  let P : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
    ∑ b, (((innerSL ℝ (imUnit b)).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
      (((1 : ℝ) • imUnit b, fun a => (0 : ℝ) • imUnit b) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) +
        ∑ a, ((innerSL ℝ (imUnit b)).comp ((ContinuousLinearMap.proj a).comp
          (ContinuousLinearMap.snd ℝ _ _))).smulRight (((0 : ℝ) • imUnit b,
            fun c => (Pi.single a (1 : ℝ) : Fin 3 → ℝ) c • imUnit b) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])))
  have h2 : P ∈ T :=
    sum_mem fun b _ => add_mem (h1 _ (1, 0) b) (sum_mem fun a _ => h1 _ (0, Pi.single a 1) b)
  refine (congrArg (· ∈ rangeClosure z₀ z) (Lp.ext ?_)).mpr h2
  filter_upwards [P.coeFn_compLp U, hU] with q h4 h5
  refine Eq.trans ?_ h4.symm
  have h6 : ∀ w : ℍ[ℝ], w.re = 0 → ∑ b, ⟪imUnit b, w⟫ • imUnit b = w := fun w hw => by
    have h7 := sum_inner_smul_mul_imUnit (q := 1) norm_one (w := w) (by
      rw [inner_eq_components]; simp [hw])
    simpa only [one_mul, real_inner_comm] using h7
  refine Prod.ext ?_ (funext fun a => ?_)
  · rw [← h6 _ h5.1]
    simp [P, Prod.fst_sum]
  · rw [← h6 _ (h5.2 a)]
    simp [P, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

end Dense

/-- The operator `d/dt + K₀ + Z` carries `U` to `W` in `L²`: there are test functions that tend to
`U` while their images tend to `W`. -/
def IsClosureImage (z₀ : ℝ) (z : Fin 3 → ℝ) (U W : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure) :
    Prop :=
  ∃ p : ℕ → testSpace × (Fin 3 → testSpace), Tendsto (fun n => toL2 (p n)) atTop (𝓝 U) ∧
    Tendsto (fun n => toL2 (cylinderMap z₀ z (p n))) atTop (𝓝 W)

/-- Limits of test functions have values in the imaginary quaternions. -/
theorem ae_re_eq_zero_of_tendsto {p : ℕ → testSpace × (Fin 3 → testSpace)}
    {U : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    (h : Tendsto (fun n => toL2 (p n)) atTop (𝓝 U)) :
    ∀ᵐ q ∂cylinderMeasure, (U q).1.re = 0 ∧ ∀ a, ((U q).2 a).re = 0 := by
  have hr : ∀ x : ℍ[ℝ], innerSL ℝ (1 : ℍ[ℝ]) x = x.re := fun x => by
    rw [innerSL_apply_apply, inner_eq_components]
    simp
  have key : ∀ A : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℝ, (∀ n q, A (valueAt (testPath (p n)) q) = 0) →
      ∀ᵐ q ∂cylinderMeasure, A (U q) = 0 := fun A hA => by
    have h1 := ((A.compLpL 2 cylinderMeasure).continuous.tendsto U).comp h
    have h2 : ∀ n, A.compLpL 2 cylinderMeasure (toL2 (p n)) = 0 := fun n => by
      refine Lp.ext ?_
      filter_upwards [A.coeFn_compLp (toL2 (p n)), (memLp_valueAt (p n)).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 cylinderMeasure] with q h3 h4 h5
      rw [h5]
      exact h3.trans ((congrArg A h4).trans (hA n q))
    have h3 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (h2 n).symm)
    filter_upwards [A.coeFn_compLp U, Lp.coeFn_zero ℝ 2 cylinderMeasure] with q h4 h5
    rw [← h4]
    exact (congrArg (fun V : Lp ℝ 2 cylinderMeasure => V q) h3).trans h5
  filter_upwards [key ((innerSL ℝ 1).comp (ContinuousLinearMap.fst ℝ _ _)) fun n q =>
      (hr _).trans ((p n).1.2.2.1 _ _), ae_all_iff.2 fun a => key ((innerSL ℝ 1).comp
        ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _))) fun n q =>
          (hr _).trans (((p n).2 a).2.2.1 _ _)] with q h1 h2
  exact ⟨(hr _).symm.trans h1, fun a => (hr _).symm.trans (h2 a)⟩

namespace IsClosureImage

variable {z₀ : ℝ} {z : Fin 3 → ℝ} {U W U' W' : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}

/-- Differences of sections and of their images. -/
theorem sub (h : IsClosureImage z₀ z U W) (h' : IsClosureImage z₀ z U' W') :
    IsClosureImage z₀ z (U - U') (W - W') := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', h1', h2'⟩ := h'
  refine ⟨fun n => p n - p' n, ?_, ?_⟩ <;> simp only [map_sub]
  · exact h1.sub h1'
  · exact h2.sub h2'

/-- The diagonal map with the entries `d₀`, `d 0`, `d 1`, `d 2` on the values. -/
def diagonal (d₀ : ℝ) (d : Fin 3 → ℝ) : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (d₀ • ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun a =>
    d a • (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The image for another diagonal matrix `Z`. -/
theorem add_smul (h : IsClosureImage z₀ z U W) (r d₀ : ℝ) (d : Fin 3 → ℝ) :
    IsClosureImage (z₀ + r * d₀) (fun a => z a + r * d a) U
      (W + r • (diagonal d₀ d).compLp U) := by
  obtain ⟨p, h1, h2⟩ := h
  have h3 := (((diagonal d₀ d).compLpL 2 cylinderMeasure).continuous.tendsto U).comp h1
  refine ⟨p, h1, (h2.add (h3.const_smul r)).congr fun n => ?_⟩
  have h4 : cylinderMap (z₀ + r * d₀) (fun a => z a + r * d a) (p n) =
      cylinderMap z₀ z (p n) + r • (d₀ • (p n).1, fun a => d a • (p n).2 a) := by
    rw [cylinderMap, LinearMap.add_apply, frameSymbol_add, ← add_assoc]
    exact congrArg _ (Prod.ext (mul_smul _ _ _) (funext fun a => mul_smul _ _ _))
  rw [h4, map_add, map_smul]
  refine congrArg (toL2 (cylinderMap z₀ z (p n)) + r • ·) (Lp.ext ?_)
  filter_upwards [(diagonal d₀ d).coeFn_compLp (toL2 (p n)), (memLp_valueAt (p n)).coeFn_toLp,
    (memLp_valueAt (d₀ • (p n).1, fun a => d a • (p n).2 a)).coeFn_toLp] with q h5 h6 h7
  exact (h5.trans (congrArg (diagonal d₀ d) h6)).trans h7.symm

end IsClosureImage

section Invertible

variable {δ z₀ : ℝ} {z : Fin 3 → ℝ} (h0 : 0 < δ) (h3 : δ < 3 / 2)
  (hz₀ : |3 / 2 + z₀| ≤ 3 / 2 - δ) (hz : ∀ a, |3 / 2 + z a| ≤ 3 / 2 - δ)
  {U W : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
include h0 h3 hz₀ hz

/-- The estimate for the closure of the operator. -/
theorem IsClosureImage.norm_le (h : IsClosureImage z₀ z U W) : ‖U‖ ≤ 2 / δ * ‖W‖ := by
  obtain ⟨p, h1, h2⟩ := h
  exact le_of_tendsto_of_tendsto' h1.norm (h2.norm.const_mul (2 / δ)) fun n =>
    norm_toL2_le h0 h3 hz₀ hz (p n)

/-- Each square integrable section with values in the imaginary quaternions is an image. -/
theorem exists_isClosureImage
    (hW : ∀ᵐ q ∂cylinderMeasure, (W q).1.re = 0 ∧ ∀ a, ((W q).2 a).re = 0) :
    ∃ U, IsClosureImage z₀ z U W := by
  obtain ⟨w, hw, h1⟩ := mem_closure_iff_seq_limit.1 (mem_rangeClosure h0 h3 hz₀ hz hW)
  choose p hp using hw
  have hp' : ∀ n, toL2 (cylinderMap z₀ z (p n)) = w n := hp
  have h2 : CauchySeq fun n => toL2 (p n) := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h1.cauchySeq (ε / (2 / δ)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h4 := norm_toL2_le h0 h3 hz₀ hz (p m - p n)
    have h5 := hN m hm n hn
    rw [map_sub, map_sub, map_sub, hp', hp', ← dist_eq_norm, ← dist_eq_norm] at h4
    rw [lt_div_iff₀ (by positivity)] at h5
    linarith
  obtain ⟨U, h4⟩ := cauchySeq_tendsto_of_complete h2
  exact ⟨U, p, h4, by simpa only [hp'] using h1⟩

end Invertible

/-- The solutions for a fixed right-hand side depend continuously on the matrix `Z`. -/
theorem continuousOn_of_isClosureImage {δ z₀ d₀ : ℝ} {z d : Fin 3 → ℝ} {S : Set ℝ} (h0 : 0 < δ)
    (h3 : δ < 3 / 2) (hz₀ : ∀ r ∈ S, |3 / 2 + (z₀ + r * d₀)| ≤ 3 / 2 - δ)
    (hz : ∀ r ∈ S, ∀ a, |3 / 2 + (z a + r * d a)| ≤ 3 / 2 - δ)
    {U : ℝ → Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    {F : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    (hU : ∀ r ∈ S, IsClosureImage (z₀ + r * d₀) (fun a => z a + r * d a) (U r) F) :
    ContinuousOn U S := by
  intro r' hr'
  set E := (IsClosureImage.diagonal d₀ d).compLp (U r')
  have h4 : ∀ r ∈ S, ‖U r - U r'‖ ≤ 2 / δ * (|r - r'| * ‖E‖) := fun r hr => by
    have h5 := (hU r' hr').add_smul (r - r') d₀ d
    have e1 : z₀ + r' * d₀ + (r - r') * d₀ = z₀ + r * d₀ := by ring
    have e2 : (fun a => z a + r' * d a + (r - r') * d a) = fun a => z a + r * d a :=
      funext fun a => by ring
    rw [e1, e2] at h5
    have h6 := ((hU r hr).sub h5).norm_le h0 h3 (hz₀ r hr) (hz r hr)
    rwa [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at h6
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun r => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono h4) ?_)
  have h5 : Continuous fun r : ℝ => 2 / δ * (|r - r'| * ‖E‖) := by fun_prop
  exact (h5.tendsto' r' 0 (by simp)).mono_left nhdsWithin_le_nhds

end SingularInstanton.TrivialConnection
