/-
Integrals over curves as integrals of numbers of points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Convergence
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Integrals over curves as integrals of numbers of points

A function on an oriented curve has each value at some points, with signs.  If the number of these
points is the same for all values, then the integral of a multiple of its differential is this
number times an integral over the values.

## Main results

* `FurtherProofs.InstantonKnot.integral_sign_eq`: numbers of points as integrals.
* `FurtherProofs.InstantonKnot.IsDensityChart.integral_eq_mul_integral`: integrals over curves.
-/

open MeasureTheory Set Function

namespace FurtherProofs.InstantonKnot

/-- **Sums of signs as integrals**, also if there are infinitely many. -/
theorem integral_sign_eq {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure S} (hμ : ∀ x, μ {x} = 1) {σ : S → ℤ} (hσ : ∀ x, |σ x| = 1) :
    ∫ x, (σ x : ℝ) ∂μ = (∑ᶠ x, σ x : ℤ) := by
  have h1 : support σ = univ :=
    eq_univ_of_forall fun x h => by simpa [show σ x = 0 from h] using hσ x
  rcases finite_or_infinite S with h | h
  · have := Fintype.ofFinite S
    have : IsFiniteMeasure μ := ⟨by
      rw [← Finset.coe_univ, ← sum_measure_singleton]
      simp [hμ]⟩
    rw [integral_fintype .of_finite, finsum_eq_sum_of_fintype]
    simp [measureReal_def, hμ]
  · rw [finsum_of_infinite_support (h1 ▸ infinite_univ), Int.cast_zero]
    refine integral_undef fun hi => ?_
    have h2 : μ univ < ⊤ := by
      have h2 := hi.2
      have h3 (x : S) : ‖(σ x : ℝ)‖ₑ = 1 := by
        rw [← ofReal_norm, Real.norm_eq_abs, ← Int.cast_abs, hσ, Int.cast_one, ENNReal.ofReal_one]
      simpa [HasFiniteIntegral, h3] using h2
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h2.ne
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq S n
    refine hn.not_ge (Eq.trans_le ?_ (measure_mono (subset_univ (s : Set S))))
    rw [← sum_measure_singleton]
    simp [hμ, hs]

namespace IsDensityChart

/-- A parametrisation by another space of parameters. -/
theorem comp_equiv {E E' S : Type*} [MeasurableSpace E] [MeasurableSpace E']
    [MeasurableSpace S] {μ : Measure S} {ν : Measure E} {ν' : Measure E'} {V : Set E} {φ : E → S}
    {g : E → ℝ} (h : IsDensityChart μ ν V φ g) (e : E' ≃ᵐ E) (he : MeasurePreserving e ν' ν) :
    IsDensityChart μ ν' (e ⁻¹' V) (φ ∘ e) (g ∘ e) where
  measurableSet := e.measurable h.measurableSet
  measurableEmbedding := by
    refine h.measurableEmbedding.comp (f := fun s : e ⁻¹' V => (⟨e s, s.2⟩ : V))
      ⟨fun s t hst => Subtype.ext (e.injective (congrArg Subtype.val hst)),
        (e.measurable.comp measurable_subtype_coe).subtype_mk, fun {A} hA => ?_⟩
    refine ⟨e '' (Subtype.val '' A), e.measurableSet_image.2
      ((e.measurable h.measurableSet).subtype_image hA), ?_⟩
    ext s
    simp [Subtype.ext_iff]
  nonneg hs := h.nonneg hs
  aemeasurable := h.aemeasurable.comp_quasiMeasurePreserving
    (he.restrict_preimage h.measurableSet).quasiMeasurePreserving
  measure_image {A} hA hAV := by
    rw [image_comp, h.measure_image (e.measurableSet_image.2 hA) (image_subset_iff.2 hAV),
      ← he.setLIntegral_comp_emb e.measurableEmbedding]
    rfl

variable {S ι : Type*} [MeasurableSpace S] {μ : Measure S} {V : ι → Set ℝ} {φ : ι → ℝ → S}
  {g u' : ι → ℝ → ℝ} {f h : S → ℝ} {σ : S → ℤ} {ψ : ℝ → ℝ} {n : ℤ}

/-- The sum of the signs of points, also if there are infinitely many. -/
private theorem tsum_sign_eq {X : Type*} {σ : X → ℤ} (hσ : ∀ x, |σ x| = 1) :
    ∑' x, (σ x : ℝ) = (∑ᶠ x, σ x : ℤ) := by
  have h1 : support (fun x => (σ x : ℝ)) = univ := eq_univ_of_forall fun x h => by
    have h2 : σ x = 0 := Int.cast_eq_zero.1 h
    simpa [h2] using hσ x
  have h2 : support σ = univ :=
    eq_univ_of_forall fun x h => by simpa [show σ x = 0 from h] using hσ x
  rcases finite_or_infinite X with h | h
  · rw [tsum_eq_finsum (toFinite _)]
    exact ((Int.castAddHom ℝ).map_finsum (toFinite _)).symm
  · rw [finsum_of_infinite_support (h2 ▸ infinite_univ), Int.cast_zero]
    refine tsum_eq_zero_of_not_summable fun hs => ?_
    obtain ⟨x, hx⟩ :=
      (hs.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds 0 one_pos)).exists
    have h5 : |(σ x : ℝ)| = 1 := by exact_mod_cast hσ x
    simp [h5] at hx

/-- **Integrals over curves.**  The maps `φ i` parametrise the points at which `ψ ∘ f` does not
vanish, `u' i` is the derivative of `f` in these parameters and `σ` is its sign.  The number of the
points at which `f` has the value `c` is `n`, if `ψ c` is not zero.  Then the integral of the
product of `ψ ∘ f` with the differential of `f` is `n` times the integral of `ψ`. -/
theorem integral_eq_mul_integral [Countable ι]
    (hφ : ∀ i, IsDensityChart μ volume (V i) (φ i) (g i))
    (hh : Integrable h μ) (hcov : ∀ x, ψ (f x) ≠ 0 → ∃ i, ∃ s ∈ V i, φ i s = x)
    (h0 : ∀ x, ψ (f x) = 0 → h x = 0)
    (hu : ∀ i, ∀ s ∈ V i, HasDerivWithinAt (fun s => f (φ i s)) (u' i s) (V i) s)
    (hinj : ∀ i, InjOn (fun s => f (φ i s)) (V i))
    (hgh : ∀ i, ∀ s ∈ V i, g i s * h (φ i s) = ψ (f (φ i s)) * u' i s)
    (hσu : ∀ i, ∀ s ∈ V i, u' i s = σ (φ i s) * |u' i s|)
    (hσ : ∀ x, ψ (f x) ≠ 0 → |σ x| = 1)
    (hn : ∀ c, ψ c ≠ 0 → ∑ᶠ x : {x // f x = c}, σ x = n) :
    ∫ x, h x ∂μ = n * ∫ c, ψ c := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat ι
  -- the points which do not come earlier
  let K (i : ι) : Set ℝ := V i ∩ φ i ⁻¹' (⋃ j ∈ {j | c j < c i}, φ j '' V j)ᶜ
  have hK (i : ι) : MeasurableSet (K i) := (hφ i).measurableSet_inter_preimage
    (.compl (.biUnion (to_countable _) fun m _ =>
      (hφ m).measurableSet_image (hφ m).measurableSet subset_rfl))
  have hKV (i : ι) : K i ⊆ V i := inter_subset_left
  have hKd {i j : ι} {s t : ℝ} (hs : s ∈ K i) (ht : t ∈ K j) (hst : φ i s = φ j t) : i = j := by
    rcases lt_trichotomy (c i) (c j) with hij | hij | hij
    · exact (ht.2 (mem_biUnion hij ⟨s, hKV i hs, hst⟩)).elim
    · exact hc hij
    · exact (hs.2 (mem_biUnion hij ⟨t, hKV j ht, hst.symm⟩)).elim
  have hKcov (x : S) (hx : ψ (f x) ≠ 0) : ∃ i, ∃ s ∈ K i, φ i s = x := by
    have h1 : ∃ m, ∃ i, c i = m ∧ ∃ s ∈ V i, φ i s = x :=
      (hcov x hx).imp' c fun i hi => ⟨i, rfl, hi⟩
    obtain ⟨i, hi, s, hs, hsx⟩ := Nat.find_spec h1
    refine ⟨i, s, ⟨hs, fun h2 => ?_⟩, hsx⟩
    obtain ⟨j, hj, t, ht, hts⟩ := mem_iUnion₂.1 h2
    exact Nat.find_min h1 (lt_of_lt_of_eq hj hi) ⟨j, rfl, t, ht, hts.trans hsx⟩
  let u (i : ι) (s : ℝ) : ℝ := f (φ i s)
  have huK (i : ι) (s : ℝ) (hs : s ∈ K i) : HasDerivWithinAt (u i) (u' i s) (K i) s :=
    (hu i s (hKV i hs)).mono (hKV i)
  have huinj (i : ι) : InjOn (u i) (K i) := (hinj i).mono (hKV i)
  have huK' (i : ι) : MeasurableSet (u i '' K i) :=
    measurable_image_of_fderivWithin (hK i) (fun s hs => (huK i s hs).hasFDerivWithinAt) (huinj i)
  -- the functions of the values
  let w (i : ι) (c : ℝ) : ℝ := ψ c * σ (φ i (invFunOn (u i) (K i) c))
  let G (i : ι) : ℝ → ℝ := (u i '' K i).indicator (w i)
  have hw (i : ι) (s : ℝ) (hs : s ∈ K i) : w i (u i s) = ψ (u i s) * σ (φ i s) := by
    have h1 := (huinj i).leftInvOn_invFunOn hs
    simp only [w, h1]
  have hGi (i : ι) : Integrable (G i) ∧ ∫ c, G i c = ∫ x in φ i '' K i, h x ∂μ ∧
      ∫ c, ‖G i c‖ = ∫ x in φ i '' K i, |h x| ∂μ := by
    have h1 (s : ℝ) (hs : s ∈ K i) : |u' i s| • w i (u i s) = g i s * h (φ i s) := by
      rw [hw i s hs, hgh i s (hKV i hs), smul_eq_mul]
      conv_rhs => rw [hσu i s (hKV i hs)]
      ring
    refine ⟨(integrable_indicator_iff (huK' i)).2
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul (hK i) (huK i) (huinj i) _).2 ?_),
        ?_, ?_⟩
    · exact (((hφ i).integrableOn_image_iff (hK i) (hKV i) h).1 hh.integrableOn).congr_fun
        (fun s hs => (h1 s hs).symm) (hK i)
    · rw [integral_indicator (huK' i), integral_image_eq_integral_abs_deriv_smul (hK i) (huK i)
        (huinj i), (hφ i).setIntegral_image (hK i) (hKV i)]
      exact setIntegral_congr_fun (hK i) h1
    · simp only [G, norm_indicator_eq_indicator_norm]
      rw [integral_indicator (huK' i), integral_image_eq_integral_abs_deriv_smul (hK i) (huK i)
        (huinj i), (hφ i).setIntegral_image (hK i) (hKV i)]
      refine setIntegral_congr_fun (hK i) fun s hs => ?_
      have h2 := congrArg (|·|) (h1 s hs)
      simp only [smul_eq_mul, abs_mul, abs_abs, abs_of_nonneg ((hφ i).nonneg (hKV i hs))] at h2
      simpa using h2
  have hA (i : ι) : MeasurableSet (φ i '' K i) := (hφ i).measurableSet_image (hK i) (hKV i)
  have hAd : Pairwise (Disjoint on fun i => φ i '' K i) := fun i j hij => disjoint_left.2 <| by
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact hij (hKd hs ht hst.symm)
  have h1 := hasSum_integral_iUnion hA hAd hh.integrableOn
  have h2 := hasSum_integral_iUnion hA hAd hh.abs.integrableOn
  have h3 := hasSum_integral_of_summable_integral_norm (fun i => (hGi i).1)
    (by simpa only [(hGi _).2.2] using h2.summable)
  simp only [(hGi _).2.1] at h3
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h1
  rotate_left
  · intro x hx
    by_contra hx0
    obtain ⟨i, s, hs, rfl⟩ := hKcov x fun h => hx0 (h0 x h)
    exact hx (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
  rw [h1.unique h3, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun c => ?_)
  beta_reduce
  by_cases hc : ψ c = 0
  · have h4 (i : ι) : G i c = 0 := by
      by_cases hci : c ∈ u i '' K i
      · rw [show G i c = w i c from indicator_of_mem hci _]
        exact mul_eq_zero_of_left hc _
      · exact indicator_of_notMem hci _
    simp [h4, hc]
  -- the points with the value `c`
  have h4 (x : {x // f x = c}) : ∃ i, ∃ s ∈ K i, φ i s = x := hKcov x (by rwa [x.2])
  choose i s hs hx using h4
  have h5 (x : {x // f x = c}) : G (i x) c = ψ c * σ x := by
    have h5 : u (i x) (s x) = c := (congrArg f (hx x)).trans x.2
    have h6 := hw (i x) (s x) (hs x)
    rw [h5, hx] at h6
    rw [← h6]
    exact indicator_of_mem (s := u (i x) '' K (i x)) ⟨_, hs x, h5⟩ _
  have h6 : Injective i := fun x y hxy => Subtype.ext <| by
    have h6 : s x = s y := huinj (i y) (hxy ▸ hs x) (hs y) (by
      change f (φ (i y) (s x)) = f (φ (i y) (s y))
      rw [← hxy, hx, hxy, hx, x.2, y.2])
    rw [← hx, ← hx, hxy, h6]
  have h7 : support (fun i => G i c) ⊆ range i := fun j hj => by
    obtain ⟨t, ht, htc⟩ : c ∈ u j '' K j := by_contra fun hcj => hj (indicator_of_notMem hcj _)
    exact ⟨⟨φ j t, htc⟩, hKd (hs ⟨φ j t, htc⟩) ht (hx ⟨φ j t, htc⟩)⟩
  rw [← h6.tsum_eq h7]
  simp only [h5]
  rw [tsum_mul_left, tsum_sign_eq fun x : {x // f x = c} => hσ x (by rwa [x.2]), hn c hc, mul_comm]

end IsDensityChart

end FurtherProofs.InstantonKnot
