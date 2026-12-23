/-
The Poincaré series over the cosets of a subgroup.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.FundamentalSet
import Canon.Lemmas.Kleinian.PoincareSeries.Theta

/-!
# The theta operator of a subgroup

Let `H` be a subgroup of `G` with fundamental set `D`, and `φ` an integrable automorphic form
of weight four of `H`.  Its translates by representatives of the cosets have, on any set with
disjoint translates under `G`, masses with sum at most the mass of `φ` on `D`.  So their sum
`cosetTheta φ` is automorphic for `G` and integrable on a fundamental set.

## Main results

* `Kleinian.PoincareSeries.cosetTheta`: the series.
* `Kleinian.PoincareSeries.AutomorphicData.pullback_theta`: it is automorphic.
* `Kleinian.PoincareSeries.AutomorphicData.integrableOn_theta`: it is integrable.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace Kleinian.PoincareSeries

variable {G : Type*} {ι : Type*}

/-- The series of the translates of `φ` by the representatives `s`. -/
def cosetTheta (T : G → ℂ → ℂ) (s : ι → G) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' i, pullback (T (s i)) φ z

variable [Group G]

/-- An integrable automorphic form for a subgroup `H` with representatives `s` of its cosets
and a fundamental set `D` outside whose translates it vanishes. -/
structure AutomorphicData (T : G → ℂ → ℂ) (Ω : Set ℂ) (H : Subgroup G) (s : ι → G) (D : Set ℂ)
    (φ : ℂ → ℂ) : Prop where
  action : IsHolomorphicAction T Ω
  bijective : Bijective fun p : H × ι => (p.1 : G) * s p.2
  measurableSet : MeasurableSet D
  subset : D ⊆ Ω
  isWandering : IsWandering (fun k : H => T k) D
  pullback_eq : ∀ k ∈ H, ∀ z ∈ Ω, pullback (T k) φ z = φ z
  support : ∀ᵐ z, z ∈ Ω → φ z ≠ 0 → z ∈ ⋃ k : H, T k '' D
  integrableOn : IntegrableOn φ D

variable {T : G → ℂ → ℂ} {Ω : Set ℂ}

/-- Pullbacks compose by the multiplication of the group. -/
theorem IsHolomorphicAction.pullback_pullback (hT : IsHolomorphicAction T Ω) (a b : G)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Ω) :
    pullback (T b) (pullback (T a) f) z = pullback (T (a * b)) f z := by
  simp only [pullback, hT.deriv_mul a b hz, hT.map_mul a b z hz]
  ring

/-- The action of a tiling is an action by holomorphic injections. -/
theorem IsTiling.isHolomorphicAction {F : Set ℂ} (h : IsTiling T Ω F) :
    IsHolomorphicAction T Ω where
  isOpen := h.isOpen
  isAutomorphy g := ⟨h.differentiableOn g, h.injOn g, h.mapsTo g⟩
  map_one := h.map_one
  map_mul := h.map_mul

/-- The fundamental set of a tiling has disjoint translates. -/
theorem IsTiling.isWandering {F : Set ℂ} (h : IsTiling T Ω F) : IsWandering T F := fun g hg => by
  have := h.aedisjoint hg
  simp only [Function.onFun, AEDisjoint, h.isHolomorphicAction.image_one h.subset] at this
  exact this

/-- The norm of a pullback is the invariant density of the form at the image. -/
theorem enorm_pullback (S f : ℂ → ℂ) (z : ℂ) :
    ‖pullback S f z‖ₑ = ENNReal.ofReal (Complex.normSq (deriv S z)) * ‖f (S z)‖ₑ := by
  rw [pullback, enorm_mul, mul_comm, Complex.normSq_eq_norm_sq, ← norm_pow, ofReal_norm]

/-- The phase of an automorphic form is an invariant line field. -/
theorem IsHolomorphicAction.phase_mul_conj_deriv (hT : IsHolomorphicAction T Ω) {f : ℂ → ℂ}
    {g : G} {z : ℂ} (hz : z ∈ Ω) (hf : pullback (T g) f z = f z) :
    conj (f (T g z) / (‖f (T g z)‖ : ℂ)) * conj (deriv (T g) z) =
      conj (f z / (‖f z‖ : ℂ)) * deriv (T g) z := by
  have hd := hT.deriv_ne_zero g hz
  rw [← hf, pullback, norm_mul, norm_pow]
  rcases eq_or_ne (f (T g z)) 0 with h0 | h0
  · simp [h0]
  have hn : (‖deriv (T g) z‖ : ℂ) ≠ 0 := by simpa using hd
  have hm : (‖f (T g z)‖ : ℂ) ≠ 0 := by simpa using h0
  push_cast
  rw [map_div₀, map_div₀, _root_.map_mul, map_pow, _root_.map_mul, map_pow, Complex.conj_ofReal,
    Complex.conj_ofReal]
  field_simp
  linear_combination -(conj (f (T g z)) * conj (deriv (T g) z)) * Complex.mul_conj' (deriv (T g) z)

namespace AutomorphicData

variable {H : Subgroup G} {s : ι → G} {D F : Set ℂ} {φ : ℂ → ℂ}
  (hd : AutomorphicData T Ω H s D φ)
include hd

/-- The norm of the form is a density invariant under the subgroup. -/
theorem density_invariant {k : G} (hk : k ∈ H) {z : ℂ} (hz : z ∈ Ω) :
    ENNReal.ofReal (Complex.normSq (deriv (T k) z)) * ‖φ (T k z)‖ₑ = ‖φ z‖ₑ := by
  rw [← enorm_pullback, hd.pullback_eq k hk z hz]

/-- The translates by the representatives are permuted by the group. -/
theorem exists_carries (g : G) :
    ∃ σ : Equiv.Perm ι, Carries Ω (T g) σ fun i => pullback (T (s i)) φ := by
  classical
  let e := Equiv.ofBijective _ hd.bijective
  have he : ∀ a : G, ((e.symm a).1 : G) * s (e.symm a).2 = a := e.apply_symm_apply
  have hidem : ∀ (k : H) i, (e.symm ((k : G) * s i)).2 = i := fun k i => by
    rw [show (k : G) * s i = e (k, i) from rfl, e.symm_apply_apply]
  have hinv : ∀ a b : G, a * b = 1 → ∀ i,
      (e.symm (s (e.symm (s i * a)).2 * b)).2 = i := fun a b hab i => by
    have h := he (s i * a)
    rw [show s (e.symm (s i * a)).2 * b =
      ((((e.symm (s i * a)).1)⁻¹ : H) : G) * s i by
        rw [Subgroup.coe_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_assoc, hab, mul_one]]
    exact hidem _ _
  refine ⟨⟨fun i => (e.symm (s i * g)).2, fun i => (e.symm (s i * g⁻¹)).2,
    hinv _ _ (mul_inv_cancel g), hinv _ _ (inv_mul_cancel g)⟩, fun i z hz => ?_⟩
  change pullback (T g) (pullback (T (s i)) φ) z = pullback (T (s (e.symm (s i * g)).2)) φ z
  rw [hd.action.pullback_pullback _ _ _ hz]
  conv_lhs => rw [← he (s i * g)]
  rw [← hd.action.pullback_pullback _ _ _ hz]
  simp only [pullback]
  congr 1
  exact hd.pullback_eq _ (e.symm (s i * g)).1.2 _ (hd.action.mapsTo _ hz)

/-- **The series is automorphic.** -/
theorem pullback_theta (g : G) {z : ℂ} (hz : z ∈ Ω) :
    pullback (T g) (cosetTheta T s φ) z = cosetTheta T s φ z := by
  obtain ⟨σ, hσ⟩ := hd.exists_carries g
  rw [pullback, cosetTheta, ← tsum_mul_right, cosetTheta, ← σ.tsum_eq fun i => pullback (T (s i)) φ z]
  exact tsum_congr fun i => hσ i z hz

variable (hF : MeasurableSet F) (hFΩ : F ⊆ Ω)
include hF hFΩ

theorem lintegral_term (i : ι) :
    ∫⁻ z in F, ‖pullback (T (s i)) φ z‖ₑ = ∫⁻ z in T (s i) '' F, ‖φ z‖ₑ := by
  rw [hd.action.setLIntegral_image _ hF hFΩ]
  exact lintegral_congr fun z => enorm_pullback _ _ z

theorem mass_term (i : ι) : mass (pullback (T (s i)) φ) F = mass φ (T (s i) '' F) := by
  rw [mass, mass, hd.action.setIntegral_image _ hF hFΩ]
  exact setIntegral_congr_fun hF fun z _ => by
    rw [pullback, norm_mul, norm_pow, Complex.normSq_eq_norm_sq, smul_eq_mul, mul_comm]

variable [Countable G] [Countable ι] (hw : IsWandering T F)
include hw

/-- The sum of the masses of the translates. -/
theorem tsum_lintegral_term : ∑' i, ∫⁻ z in F, ‖pullback (T (s i)) φ z‖ₑ =
    ∫⁻ z in D ∩ ⋃ g, T g '' F, ‖φ z‖ₑ := by
  rw [tsum_congr (hd.lintegral_term hF hFΩ)]
  refine hd.action.tsum_lintegral_translate hd.bijective hd.measurableSet hd.subset hd.isWandering
    hF hFΩ hw (fun k hk => ae_of_all _ fun z hz => hd.density_invariant hk hz) ?_
  filter_upwards [hd.support] with z hz hzΩ h0
  exact hz hzΩ (by simpa using h0)

theorem tsum_lintegral_term_lt_top :
    ∑' i, ∫⁻ z in F, ‖pullback (T (s i)) φ z‖ₑ < ⊤ := by
  rw [hd.tsum_lintegral_term hF hFΩ hw]
  exact (lintegral_mono_set inter_subset_left).trans_lt hd.integrableOn.2

variable (hφm : AEStronglyMeasurable φ (volume.restrict Ω))
include hφm

theorem integrableOn_image (i : ι) : IntegrableOn φ (T (s i) '' F) := by
  refine ⟨hφm.mono_set (hd.action.subset_image _ hFΩ), ?_⟩
  rw [hasFiniteIntegral_iff_enorm, ← hd.lintegral_term hF hFΩ]
  exact (ENNReal.le_tsum i).trans_lt (hd.tsum_lintegral_term_lt_top hF hFΩ hw)

theorem integrableOn_term (i : ι) : IntegrableOn (pullback (T (s i)) φ) F := by
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hF
    (f' := fun z =>
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv (T (s i)) z)).restrictScalars ℝ)
    (fun z hz => ((hd.action.differentiableAt _ (hFΩ hz)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) ((hd.action.isAutomorphy _).injOn.mono hFΩ) φ).1
    (hd.integrableOn_image hF hFΩ hw hφm i)
  have hm : AEStronglyMeasurable (pullback (T (s i)) φ) (volume.restrict F) := by
    have h1 : AEStronglyMeasurable (fun z => deriv (T (s i)) z) (volume.restrict F) :=
      (measurable_deriv _).aestronglyMeasurable
    have h2 : AEMeasurable (fun z => φ (T (s i) z)) (volume.restrict F) := by
      have h3 := (Complex.measurable_ofReal.comp
        (Complex.continuous_normSq.measurable.comp (measurable_deriv (T (s i))))).inv.aemeasurable
        (μ := volume.restrict F) |>.mul h.aemeasurable
      refine h3.congr ((ae_restrict_iff' hF).2 (ae_of_all _ fun z hz => ?_))
      have hn : Complex.normSq (deriv (T (s i)) z) ≠ 0 :=
        Complex.normSq_pos.2 (hd.action.deriv_ne_zero _ (hFΩ hz)) |>.ne'
      simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
        Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _), hn]
    exact h2.aestronglyMeasurable.mul (h1.pow 2)
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (ENNReal.le_tsum i).trans_lt (hd.tsum_lintegral_term_lt_top hF hFΩ hw)

/-- The masses of the translates sum to the mass of the covered part of `D`. -/
theorem hasSum_mass_term :
    HasSum (fun i => mass (pullback (T (s i)) φ) F) (mass φ (D ∩ ⋃ g, T g '' F)) := by
  simp_rw [hd.mass_term hF hFΩ]
  refine hd.action.hasSum_integral_translate hd.bijective hd.measurableSet hd.subset
    hd.isWandering hF hFΩ hw (fun k hk => ae_of_all _ fun z hz => ?_) ?_ hd.integrableOn.norm
    fun i => (hd.integrableOn_image hF hFΩ hw hφm i).norm
  · conv_rhs => rw [← hd.pullback_eq k hk z hz]
    rw [pullback, norm_mul, norm_pow, Complex.normSq_eq_norm_sq, smul_eq_mul, mul_comm]
  · filter_upwards [hd.support] with z hz hzΩ h0
    exact hz hzΩ (by simpa using h0)

theorem integrableOn_theta : IntegrableOn (cosetTheta T s φ) F := by
  have hm := fun i => (hd.integrableOn_term hF hFΩ hw hφm i).1
  refine ⟨(AEMeasurable.tsum fun i => (hm i).aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_mono fun z => enorm_tsum_le_tsum_enorm).trans_lt ?_
  rw [lintegral_tsum fun i => (hm i).enorm]
  exact hd.tsum_lintegral_term_lt_top hF hFΩ hw

end AutomorphicData

end Kleinian.PoincareSeries
