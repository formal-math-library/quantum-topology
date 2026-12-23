/-
The theta series of an integrable quadratic differential.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.MeanValue
import Canon.Lemmas.Kleinian.PoincareSeries.Transfer
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Theta series

Let a countable group act on an open set `U` of the plane by holomorphic maps, with finite
multiplicity near each point and a measurable fundamental set `F`.  The series of the pullbacks
of a holomorphic `f` integrable on `U` converges to an invariant holomorphic differential
integrable on `F`, and pairing with an invariant coefficient unfolds.

## Main definitions

* `Kleinian.PoincareSeries.IsTiling`: the action and its fundamental set.
* `Kleinian.PoincareSeries.thetaSeries`: the series of the pullbacks.

## Main results

* `Kleinian.PoincareSeries.IsTiling.differentiableOn_thetaSeries`,
  `Kleinian.PoincareSeries.IsTiling.pullback_thetaSeries`,
  `Kleinian.PoincareSeries.IsTiling.integrableOn_thetaSeries`: the series.
* `Kleinian.PoincareSeries.IsTiling.setIntegral_mul_eq_zero`: an invariant coefficient which is
  orthogonal to the invariant differentials integrable on `F` annihilates all integrable `f`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal

noncomputable section

namespace Kleinian.PoincareSeries

variable {Γ : Type*} [Group Γ]

/-- An action of a group on the open set `U` by holomorphic maps, of finite multiplicity near each
point, for which `F` is a fundamental set up to null sets. -/
structure IsTiling (T : Γ → ℂ → ℂ) (U F : Set ℂ) : Prop where
  /-- The set acted on is open. -/
  isOpen : IsOpen U
  /-- The fundamental set is measurable. -/
  measurableSet : MeasurableSet F
  /-- The fundamental set lies in the set acted on. -/
  subset : F ⊆ U
  /-- The maps are holomorphic. -/
  differentiableOn : ∀ a, DifferentiableOn ℂ (T a) U
  /-- The maps preserve the set. -/
  mapsTo : ∀ a, MapsTo (T a) U U
  /-- The unit acts by the identity. -/
  map_one : ∀ z ∈ U, T 1 z = z
  /-- Products act by compositions. -/
  map_mul : ∀ a b, ∀ z ∈ U, T (a * b) z = T a (T b z)
  /-- The translates of the fundamental set cover up to a null set. -/
  cover : U ≤ᵐ[volume] ⋃ a, T a '' F
  /-- They overlap in null sets only. -/
  aedisjoint : Pairwise (Function.onFun (AEDisjoint volume) fun a => T a '' F)
  /-- Near each point the translates have finite multiplicity. -/
  exists_finite : ∀ c ∈ U, ∃ V ∈ 𝓝 c, {a | (T a '' (V ∩ U) ∩ V).Nonempty}.Finite

/-- The theta series of `f`. -/
def thetaSeries (T : Γ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' a, pullback (T a) f z

/-- A holomorphic injection changes the variable in integrals of complex functions. -/
theorem setIntegral_image_complex {T : ℂ → ℂ} {U s : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U) (hinj : InjOn T U) (hs : MeasurableSet s) (hsU : s ⊆ U)
    (h : ℂ → ℂ) :
    ∫ z in T '' s, h z = ∫ z in s, (Complex.normSq (deriv T z) : ℂ) * h (T z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv T z)).restrictScalars ℝ)
    (fun z hz => ((hT.differentiableAt (hU.mem_nhds (hsU hz))).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) (hinj.mono hsU) h]
  refine setIntegral_congr_fun hs fun z _ => ?_
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]

namespace IsTiling

variable {T : Γ → ℂ → ℂ} {U F : Set ℂ} {f ν : ℂ → ℂ}

/-- The inverse element undoes a map. -/
theorem map_inv (h : IsTiling T U F) (a : Γ) {z : ℂ} (hz : z ∈ U) : T a⁻¹ (T a z) = z := by
  rw [← h.map_mul _ _ z hz, inv_mul_cancel, h.map_one z hz]

/-- The maps are injective on the set. -/
theorem injOn (h : IsTiling T U F) (a : Γ) : InjOn (T a) U := fun x hx y hy hxy => by
  rw [← h.map_inv a hx, hxy, h.map_inv a hy]

/-- Images of measurable subsets are measurable. -/
theorem measurableSet_image (h : IsTiling T U F) (a : Γ) {s : Set ℂ} (hs : MeasurableSet s)
    (hsU : s ⊆ U) : MeasurableSet (T a '' s) :=
  hs.image_of_continuousOn_injOn ((h.differentiableOn a).continuousOn.mono hsU)
    ((h.injOn a).mono hsU)

/-- The pullback of a holomorphic function is holomorphic. -/
theorem differentiableOn_pullback (h : IsTiling T U F) (hf : DifferentiableOn ℂ f U) (a : Γ) :
    DifferentiableOn ℂ (pullback (T a) f) U :=
  (hf.comp (h.differentiableOn a) (h.mapsTo a)).mul
    (((h.differentiableOn a).deriv h.isOpen).pow 2)

/-- Pullbacks compose. -/
theorem pullback_pullback (h : IsTiling T U F) (f : ℂ → ℂ) (a b : Γ) {z : ℂ} (hz : z ∈ U) :
    pullback (T b) (pullback (T a) f) z = pullback (T (a * b)) f z := by
  have hev : T (a * b) =ᶠ[𝓝 z] T a ∘ T b := by
    filter_upwards [h.isOpen.mem_nhds hz] with w hw using h.map_mul a b w hw
  simp only [pullback, h.map_mul a b z hz, hev.deriv_eq,
    deriv_comp z ((h.differentiableOn a).differentiableAt (h.isOpen.mem_nhds (h.mapsTo b hz)))
      ((h.differentiableOn b).differentiableAt (h.isOpen.mem_nhds hz))]
  ring

/-- The pullback of an integrable function is integrable on subsets. -/
theorem integrableOn_norm_pullback (h : IsTiling T U F) (hi : IntegrableOn f U) (a : Γ)
    {s : Set ℂ} (hs : MeasurableSet s) (hsU : s ⊆ U) :
    IntegrableOn (fun z => ‖pullback (T a) f z‖) s := by
  have h1 : IntegrableOn (fun z => ‖f z‖) (T a '' s) :=
    IntegrableOn.mono_set hi.norm ((image_mono hsU).trans (h.mapsTo a).image_subset)
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (T a) z)).restrictScalars ℝ)
    (fun z hz => (((h.differentiableOn a).differentiableAt
      (h.isOpen.mem_nhds (hsU hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    ((h.injOn a).mono hsU)] at h1
  refine h1.congr_fun (fun z _ => ?_) hs
  simp [pullback, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    LinearMap.det_ring, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, mul_comm]

/-- The masses of the pullbacks on a fundamental set are summable. -/
theorem summable_mass_fundamental [Countable Γ] (h : IsTiling T U F) (hi : IntegrableOn f U) :
    Summable fun a => mass (pullback (T a) f) F := by
  have hsub : (⋃ a, T a '' F) ⊆ U :=
    iUnion_subset fun a => (image_mono h.subset).trans (h.mapsTo a).image_subset
  have hsum := (hasSum_integral_iUnion_ae
    (fun a => (h.measurableSet_image a h.measurableSet h.subset).nullMeasurableSet) h.aedisjoint
    (IntegrableOn.mono_set hi.norm hsub)).summable
  refine hsum.congr fun a => ?_
  exact mass_image h.isOpen (h.differentiableOn a) (h.injOn a) h.measurableSet h.subset
    fun z _ => rfl

/-- Near each point the pullbacks of an integrable holomorphic function are bounded by a summable
family. -/
theorem exists_summable_bound [Countable Γ] (h : IsTiling T U F) (hf : DifferentiableOn ℂ f U)
    (hi : IntegrableOn f U) {c : ℂ} (hc : c ∈ U) :
    ∃ r > 0, ball c r ⊆ U ∧ ∃ u : Γ → ℝ, Summable u ∧
      ∀ a, ∀ z ∈ ball c r, ‖pullback (T a) f z‖ ≤ u a := by
  classical
  obtain ⟨V, hV, hfin⟩ := h.exists_finite c hc
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (h.isOpen.mem_nhds hc))
  set B := ball c R
  obtain ⟨r, hr, hrsub, A, hA⟩ := exists_locallyBounded (D := B) isOpen_ball (mem_ball_self hR)
  have hBU : B ⊆ U := fun z hz => (hRsub hz).2
  refine ⟨r, hr, hrsub.trans hBU, fun a => A * mass (pullback (T a) f) B, ?_, fun a z hz =>
    hA _ ((h.differentiableOn_pullback hf a).mono hBU)
      (h.integrableOn_norm_pullback hi a measurableSet_ball hBU) z hz⟩
  refine (summable_of_sum_le (fun a => integral_nonneg fun _ => norm_nonneg _)
    (c := (hfin.toFinset.card : ℝ) * ∫ z in U, ‖f z‖) fun s => ?_).mul_left A
  have hmeas : ∀ a, MeasurableSet (T a '' B) := fun a =>
    h.measurableSet_image a measurableSet_ball hBU
  have himU : ∀ a, T a '' B ⊆ U := fun a => (image_mono hBU).trans (h.mapsTo a).image_subset
  have hia : ∀ a, IntegrableOn ((T a '' B).indicator fun z => ‖f z‖) U := fun a =>
    hi.norm.indicator (hmeas a)
  calc ∑ a ∈ s, mass (pullback (T a) f) B
      = ∑ a ∈ s, ∫ z in U, (T a '' B).indicator (fun w => ‖f w‖) z := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [setIntegral_indicator (hmeas a), inter_eq_self_of_subset_right (himU a)]
        exact (mass_image h.isOpen (h.differentiableOn a) (h.injOn a) measurableSet_ball hBU
          fun z _ => rfl).symm
    _ = ∫ z in U, ∑ a ∈ s, (T a '' B).indicator (fun w => ‖f w‖) z :=
        (integral_finsetSum s fun a _ => hia a).symm
    _ ≤ ∫ z in U, (hfin.toFinset.card : ℝ) * ‖f z‖ := by
        refine setIntegral_mono_on (integrable_finsetSum s fun a _ => hia a)
          (hi.norm.const_mul _) h.isOpen.measurableSet fun z _ => ?_
        simp only [Set.indicator_apply]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (norm_nonneg _)
        rcases (s.filter fun a => z ∈ T a '' B).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
        · rw [he, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨-, w₀, hw₀, rfl⟩ := Finset.mem_filter.1 ha₀
        refine Finset.card_le_card_of_injOn (fun a => a₀⁻¹ * a) (fun a ha => ?_)
          fun a _ b _ hab => mul_left_cancel hab
        obtain ⟨-, w, hw, he⟩ := Finset.mem_filter.1 ha
        rw [SetLike.mem_coe, Set.Finite.mem_toFinset]
        refine ⟨w₀, ⟨w, hRsub hw, ?_⟩, (hRsub hw₀).1⟩
        rw [h.map_mul _ _ w (hBU hw), he, h.map_inv a₀ (hBU hw₀)]
    _ = _ := by rw [integral_const_mul]

/-- The series converges absolutely at each point. -/
theorem summable_pullback [Countable Γ] (h : IsTiling T U F) (hf : DifferentiableOn ℂ f U)
    (hi : IntegrableOn f U) {z : ℂ} (hz : z ∈ U) :
    Summable fun a => ‖pullback (T a) f z‖ := by
  obtain ⟨r, hr, -, u, hu, hle⟩ := h.exists_summable_bound hf hi hz
  exact hu.of_nonneg_of_le (fun a => norm_nonneg _) fun a => hle a z (mem_ball_self hr)

/-- **The theta series is holomorphic.** -/
theorem differentiableOn_thetaSeries [Countable Γ] (h : IsTiling T U F)
    (hf : DifferentiableOn ℂ f U) (hi : IntegrableOn f U) :
    DifferentiableOn ℂ (thetaSeries T f) U := fun c hc => by
  obtain ⟨r, hr, hsub, u, hu, hle⟩ := h.exists_summable_bound hf hi hc
  exact ((Complex.differentiableOn_tsum_of_summable_norm hu
    (fun a => (h.differentiableOn_pullback hf a).mono hsub) isOpen_ball
      hle).differentiableAt (ball_mem_nhds c hr)).differentiableWithinAt

/-- **The theta series is invariant.** -/
theorem pullback_thetaSeries (h : IsTiling T U F) (f : ℂ → ℂ) (b : Γ) {z : ℂ} (hz : z ∈ U) :
    pullback (T b) (thetaSeries T f) z = thetaSeries T f z := by
  rw [pullback, thetaSeries, thetaSeries, ← tsum_mul_right,
    ← (Equiv.mulRight b).tsum_eq (fun a => pullback (T a) f z)]
  exact tsum_congr fun a => h.pullback_pullback f a b hz

/-- The lower integrals of the pullbacks on the fundamental set have a finite sum. -/
theorem tsum_lintegral_fundamental_ne_top [Countable Γ] (h : IsTiling T U F)
    (hi : IntegrableOn f U) :
    ∑' a, ∫⁻ z in F, ‖pullback (T a) f z‖ₑ ≠ ⊤ := by
  have he : ∀ a, ∫⁻ z in F, ‖pullback (T a) f z‖ₑ = ENNReal.ofReal (mass (pullback (T a) f) F) :=
    fun a => by
    rw [mass, ofReal_integral_eq_lintegral_ofReal
      (h.integrableOn_norm_pullback hi a h.measurableSet h.subset)
      (ae_of_all _ fun _ => norm_nonneg _)]
    simp only [ofReal_norm]
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun a => mass (pullback (T a) f) F)
    (fun a => integral_nonneg fun _ => norm_nonneg _) (h.summable_mass_fundamental hi)]
  exact ENNReal.ofReal_ne_top

/-- **The theta series is integrable on the fundamental set.** -/
theorem integrableOn_thetaSeries [Countable Γ] (h : IsTiling T U F)
    (hf : DifferentiableOn ℂ f U) (hi : IntegrableOn f U) :
    IntegrableOn (thetaSeries T f) F := by
  refine ⟨((h.differentiableOn_thetaSeries hf hi).continuousOn.mono h.subset).aestronglyMeasurable
    h.measurableSet, ?_⟩
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 (h.tsum_lintegral_fundamental_ne_top hi))
  rw [← lintegral_tsum fun a => (((h.differentiableOn_pullback hf a).continuousOn.mono
    h.subset).aestronglyMeasurable h.measurableSet).enorm]
  refine setLIntegral_mono' h.measurableSet fun z hz => ?_
  have hsum := h.summable_pullback hf hi (h.subset hz)
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => norm_nonneg _) hsum]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsum)

/-- **An infinitesimally trivial coefficient annihilates integrable differentials**: a bounded
coefficient invariant under the action and orthogonal on the fundamental set to the invariant
holomorphic differentials integrable there is orthogonal on `U` to every integrable holomorphic
function. -/
theorem setIntegral_mul_eq_zero [Countable Γ] (h : IsTiling T U F)
    (hν : AEStronglyMeasurable ν volume) {B : ℝ} (hB : ∀ᵐ z, ‖ν z‖ ≤ B)
    (hinv : ∀ a, ∀ᵐ z, z ∈ U → ν (T a z) * conj (deriv (T a) z) = ν z * deriv (T a) z)
    (hperp : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ U → IntegrableOn ψ F →
      (∀ a, ∀ z ∈ U, pullback (T a) ψ z = ψ z) → ∫ z in F, ν z * ψ z = 0)
    (hf : DifferentiableOn ℂ f U) (hi : IntegrableOn f U) :
    ∫ z in U, ν z * f z = 0 := by
  have hsub : (⋃ a, T a '' F) ⊆ U :=
    iUnion_subset fun a => (image_mono h.subset).trans (h.mapsTo a).image_subset
  have hνf : IntegrableOn (fun z => ν z * f z) U :=
    hi.bdd_mul hν.restrict (ae_restrict_of_ae hB)
  rw [← setIntegral_congr_set ((LE.le.eventuallyLE hsub).antisymm h.cover),
    ← (hasSum_integral_iUnion_ae
      (fun a => (h.measurableSet_image a h.measurableSet h.subset).nullMeasurableSet) h.aedisjoint
      (hνf.mono_set hsub)).tsum_eq]
  have hterm : ∀ a, ∫ z in T a '' F, ν z * f z = ∫ z in F, ν z * pullback (T a) f z := fun a => by
    rw [setIntegral_image_complex h.isOpen (h.differentiableOn a) (h.injOn a) h.measurableSet
      h.subset]
    refine setIntegral_congr_ae h.measurableSet ?_
    filter_upwards [hinv a] with z hz hzF
    rw [pullback, Complex.normSq_eq_conj_mul_self]
    linear_combination (deriv (T a) z * f (T a z)) * hz (h.subset hzF)
  simp only [hterm]
  have hm : ∀ a, AEStronglyMeasurable (fun z => ν z * pullback (T a) f z) (volume.restrict F) :=
    fun a => hν.restrict.mul (((h.differentiableOn_pullback hf a).continuousOn.mono
      h.subset).aestronglyMeasurable h.measurableSet)
  have hfin : ∑' a, ∫⁻ z in F, ‖ν z * pullback (T a) f z‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := B))
      (h.tsum_lintegral_fundamental_ne_top hi)) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_of_ae hB).mono fun z hz => ?_)
    rw [enorm_mul, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hz) le_rfl
  rw [← integral_tsum hm hfin]
  simp only [tsum_mul_left]
  exact hperp _ (h.differentiableOn_thetaSeries hf hi) (h.integrableOn_thetaSeries hf hi)
    fun a z hz => h.pullback_thetaSeries f a hz

end IsTiling

end Kleinian.PoincareSeries
