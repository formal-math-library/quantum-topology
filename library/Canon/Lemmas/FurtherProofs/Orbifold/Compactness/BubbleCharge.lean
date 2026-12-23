/-
The charge of connections over an orbifold near the points where their energy concentrates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.QuietCharge

/-!
# The charge near bubbles

Where the self-dual curvature of a connection is bounded, up to small multiples of the curvature,
the charge bounds the energy.  So such connections have some charge near the points at which their
energy concentrates.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.energyDensity_le_chargeDensity`: the bound.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_nhdsSet_le_charge`: the charge near the points.
-/

open scoped Topology ENNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T}

/-- **The charge bounds the energy** where the self-dual curvature is bounded, up to a small
multiple of the curvature. -/
theorem energyDensity_le_chargeDensity {A : M → FormSpace} {x : M} {Λ ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 5) (h : ∀ i, ‖F.selfDualCurvature A i x‖ ≤ Λ + ε * √(F.energyDensity A x)) :
    F.energyDensity A x ≤ 12 * Λ ^ 2 + 4 * F.chargeDensity A x := by
  have he := F.energyDensity_nonneg A x
  have h1 : (ε * √(F.energyDensity A x)) ^ 2 ≤ F.energyDensity A x / 25 := by
    rw [mul_pow, Real.sq_sqrt he]
    nlinarith [pow_le_pow_left₀ hε hε' 2]
  have h2 (i) := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  have h3 := F.energyDensity_eq A x
  rw [Fin.sum_univ_three] at h3
  nlinarith [h2 0, h2 1, h2 2, sq_nonneg (Λ - ε * √(F.energyDensity A x))]

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {ε₀ : ℝ} {ι : Type*} {l : Ultrafilter ι} {A : ι → M → FormSpace} {S : Set M} {x : M}

/-- **The charge near finitely many points**, if energy concentrates at one of them. -/
theorem exists_nhdsSet_le_charge (hA : ∀ n, F.IsConnection (A n)) (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + 1 / 5 * √(F.energyDensity (A n) y)) (hx : x ∈ S)
    (hε : 0 < ε₀) (hxA : ∀ V ∈ 𝓝 x, ∀ᶠ n in l, ENNReal.ofReal ε₀ <
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume) :
    ∃ N ∈ 𝓝ˢ S, ∀ V ∈ 𝓝ˢ S, V ⊆ N → MeasurableSet V → ∀ᶠ n in l,
      ε₀ / 8 ≤ ∫ x in V, F.chargeDensity (A n) x ∂T.volume := by
  obtain ⟨Λ, N, -, hN, ⟨L, hL, hNL⟩, hv, hn⟩ := exists_nhdsSet_norm_le hS ENNReal.zero_ne_top h
    (by positivity : 0 < ε₀ / 24)
  refine ⟨N, hN, fun V hV hVN hVm => ?_⟩
  filter_upwards [hn, hxA V (mem_nhdsSet_iff_forall.1 hV x hx)] with n h1 h2
  have hVL := hVN.trans hNL
  have hi : IntegrableOn (F.energyDensity (A n)) V T.volume :=
    ((continuous_energyDensity (hA n)).continuousOn.integrableOn_compact hL).mono_set hVL
  have hc : IntegrableOn (F.chargeDensity (A n)) V T.volume :=
    ((continuous_chargeDensity (hA n)).continuousOn.integrableOn_compact hL).mono_set hVL
  have hΛ : IntegrableOn (fun _ : M => 12 * Λ ^ 2) V T.volume :=
    integrableOn_const ((measure_mono hVL).trans_lt hL.measure_lt_top).ne
  have h3 : ε₀ < ∫ x in V, F.energyDensity (A n) x ∂T.volume := by
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 (h2.trans_eq ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (F.energyDensity_nonneg _))]
  have h4 : ∫ x in V, F.energyDensity (A n) x ∂T.volume ≤
      ∫ x in V, (12 * Λ ^ 2 + 4 * F.chargeDensity (A n) x) ∂T.volume :=
    setIntegral_mono_on hi (hΛ.add (hc.const_mul 4)) hVm fun x hx =>
      energyDensity_le_chargeDensity (by norm_num) le_rfl (h1 x (hVN hx))
  rw [integral_add hΛ (hc.const_mul 4), setIntegral_const, integral_const_mul, smul_eq_mul] at h4
  have h5 : Λ ^ 2 * T.volume.real V ≤ ε₀ / 24 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((mul_le_mul' le_rfl
      (measure_mono hVN)).trans hv)
    rwa [add_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (by positivity)] at h
  linarith

end FurtherProofs.Orbifold.QuaternionBundle
