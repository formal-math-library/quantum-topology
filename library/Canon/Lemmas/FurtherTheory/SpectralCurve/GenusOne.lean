/-
The first invariant of genus one of a spectral curve of genus zero.
-/
import Canon.Lemmas.TopologicalRecursion.Existence
import Canon.Lemmas.TopologicalRecursion.LaurentCoefficient

/-!
# The invariant `ω₁,₁` in genus zero

At a simple ramification point the residue that defines `ω₁,₁` is found from the first Taylor
coefficients of `dx` and `dy` alone.  The computation is one with Taylor polynomials of degree two.

## Main definitions

* `FurtherTheory.SpectralCurve.HasJet f a c₀ c₁ c₂`: the first three Taylor coefficients of `f`.

## Main results

* `FurtherTheory.SpectralCurve.hasJet_deckInvolution`: the conjugation of the sheets to order three.
* `FurtherTheory.SpectralCurve.hasResidue_kernel`: the residue at one ramification point.
* `FurtherTheory.SpectralCurve.apply_one_one`: `ω₁,₁` as a sum over the ramification points.
-/

noncomputable section

namespace FurtherTheory.SpectralCurve

open Filter TopologicalRecursion
open scoped Topology

variable {f g : ℂ → ℂ} {a c₀ c₁ c₂ d₀ d₁ d₂ : ℂ}

/-- `c₀`, `c₁`, `c₂` are the first three Taylor coefficients of `f` at `a`. -/
def HasJet (f : ℂ → ℂ) (a c₀ c₁ c₂ : ℂ) : Prop :=
  ∃ r : ℂ → ℂ, AnalyticAt ℂ r a ∧
    ∀ᶠ z in 𝓝 a, f z = c₀ + c₁ * (z - a) + c₂ * (z - a) ^ 2 + (z - a) ^ 3 * r z

theorem HasJet.congr (h : HasJet f a c₀ c₁ c₂) (he : ∀ᶠ z in 𝓝 a, g z = f z) :
    HasJet g a c₀ c₁ c₂ := by
  obtain ⟨r, hr, hf⟩ := h
  refine ⟨r, hr, ?_⟩
  filter_upwards [hf, he] with z h1 h2 using h2.trans h1

theorem HasJet.apply_eq (h : HasJet f a c₀ c₁ c₂) : f a = c₀ := by
  obtain ⟨r, -, hf⟩ := h
  simpa using hf.self_of_nhds

theorem HasJet.analyticAt (h : HasJet f a c₀ c₁ c₂) : AnalyticAt ℂ f a := by
  obtain ⟨r, hr, hf⟩ := h
  exact (show AnalyticAt ℂ (fun z => c₀ + c₁ * (z - a) + c₂ * (z - a) ^ 2 + (z - a) ^ 3 * r z) a by
    fun_prop).congr (hf.mono fun _ h => h.symm)

theorem hasJet_const (c : ℂ) : HasJet (fun _ => c) a c 0 0 :=
  ⟨0, analyticAt_const, Eventually.of_forall fun z => by simp⟩

/-- The jet of an affine function. -/
theorem hasJet_affine (c d : ℂ) : HasJet (fun z => c + d * (z - a)) a c d 0 :=
  ⟨0, analyticAt_const, Eventually.of_forall fun z => by simp⟩

/-- A function analytic at `a` has a Taylor polynomial. -/
theorem exists_hasJet (hf : AnalyticAt ℂ f a) : ∃ c₁ c₂, HasJet f a (f a) c₁ c₂ := by
  have hs : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g a → AnalyticAt ℂ (dslope g a) a := fun ⟨_, hp⟩ =>
    ⟨_, hp.has_fpower_series_dslope_fslope⟩
  refine ⟨dslope f a a, dslope (dslope f a) a a, dslope (dslope (dslope f a) a) a, hs (hs (hs hf)),
    Eventually.of_forall fun z => ?_⟩
  have e1 := sub_smul_dslope f a z
  have e2 := sub_smul_dslope (dslope f a) a z
  have e3 := sub_smul_dslope (dslope (dslope f a) a) a z
  simp only [smul_eq_mul] at e1 e2 e3
  linear_combination -e1 - (z - a) * e2 - (z - a) ^ 2 * e3

theorem HasJet.add (hf : HasJet f a c₀ c₁ c₂) (hg : HasJet g a d₀ d₁ d₂) :
    HasJet (fun z => f z + g z) a (c₀ + d₀) (c₁ + d₁) (c₂ + d₂) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨fun z => r z + s z, by fun_prop, ?_⟩
  filter_upwards [hf, hg] with z h1 h2
  rw [h1, h2]
  ring

theorem HasJet.mul (hf : HasJet f a c₀ c₁ c₂) (hg : HasJet g a d₀ d₁ d₂) :
    HasJet (fun z => f z * g z) a (c₀ * d₀) (c₀ * d₁ + c₁ * d₀) (c₀ * d₂ + c₁ * d₁ + c₂ * d₀) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨fun z => c₁ * d₂ + c₂ * d₁ + c₂ * d₂ * (z - a) +
    r z * (d₀ + d₁ * (z - a) + d₂ * (z - a) ^ 2) + s z * (c₀ + c₁ * (z - a) + c₂ * (z - a) ^ 2) +
      (z - a) ^ 3 * (r z * s z), by fun_prop, ?_⟩
  filter_upwards [hf, hg] with z h1 h2
  rw [h1, h2]
  ring

theorem HasJet.const_mul (hf : HasJet f a c₀ c₁ c₂) (c : ℂ) :
    HasJet (fun z => c * f z) a (c * c₀) (c * c₁) (c * c₂) := by
  simpa using (hasJet_const c).mul hf

theorem HasJet.sub (hf : HasJet f a c₀ c₁ c₂) (hg : HasJet g a d₀ d₁ d₂) :
    HasJet (fun z => f z - g z) a (c₀ - d₀) (c₁ - d₁) (c₂ - d₂) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem HasJet.inv (hf : HasJet f a c₀ c₁ c₂) (h0 : c₀ ≠ 0) :
    HasJet (fun z => (f z)⁻¹) a c₀⁻¹ (-c₁ / c₀ ^ 2) (c₁ ^ 2 / c₀ ^ 3 - c₂ / c₀ ^ 2) := by
  have hfa := hf.analyticAt
  have hf0 : f a ≠ 0 := by rwa [hf.apply_eq]
  obtain ⟨r, hr, hf⟩ := hf
  refine ⟨fun z => (-(c₁ * (c₁ ^ 2 / c₀ ^ 3 - c₂ / c₀ ^ 2) + c₂ * (-c₁ / c₀ ^ 2)) -
    c₂ * (c₁ ^ 2 / c₀ ^ 3 - c₂ / c₀ ^ 2) * (z - a) -
    r z * (c₀⁻¹ + (-c₁ / c₀ ^ 2) * (z - a) + (c₁ ^ 2 / c₀ ^ 3 - c₂ / c₀ ^ 2) * (z - a) ^ 2)) *
      (f z)⁻¹, ?_, ?_⟩
  · exact AnalyticAt.fun_mul (by fun_prop) (hfa.fun_inv hf0)
  · filter_upwards [hf, hfa.continuousAt.eventually_ne hf0] with z h1 h2
    refine mul_left_cancel₀ h2 ?_
    rw [mul_inv_cancel₀ h2, mul_add, mul_left_comm (f z), mul_left_comm (f z), mul_inv_cancel₀ h2,
      mul_one, h1]
    field_simp
    ring

/-- Taylor polynomials are unique. -/
theorem HasJet.unique (h : HasJet f a c₀ c₁ c₂) (h' : HasJet f a d₀ d₁ d₂) :
    c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  have key : ∀ F : ℂ → ℂ, ContinuousAt F a → (∀ᶠ z in 𝓝[≠] a, F z = 0) → F a = 0 := fun F hF h0 =>
    tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm))
  have hz := (h.and h').filter_mono (nhdsWithin_le_nhds (s := {a}ᶜ))
  have e0 : c₀ = d₀ := by simpa using h.self_of_nhds.symm.trans h'.self_of_nhds
  subst e0
  have hr' := hr.continuousAt
  have hs' := hs.continuousAt
  have e1 : c₁ = d₁ := by
    have := key (fun z => c₁ - d₁ + (c₂ - d₂) * (z - a) + (z - a) ^ 2 * (r z - s z))
      (by fun_prop) (by
        filter_upwards [hz, self_mem_nhdsWithin] with z hz (hza : z ≠ a)
        refine (mul_eq_zero.1 (?_ : (z - a) * _ = 0)).resolve_left (sub_ne_zero.2 hza)
        linear_combination hz.2 - hz.1)
    simpa [sub_eq_zero] using this
  subst e1
  refine ⟨rfl, rfl, ?_⟩
  have := key (fun z => c₂ - d₂ + (z - a) * (r z - s z)) (by fun_prop) (by
    filter_upwards [hz, self_mem_nhdsWithin] with z hz (hza : z ≠ a)
    refine (mul_eq_zero.1 (?_ : (z - a) ^ 2 * _ = 0)).resolve_left
      (pow_ne_zero 2 (sub_ne_zero.2 hza))
    linear_combination hz.2 - hz.1)
  simpa [sub_eq_zero] using this

/-- The residue of a triple pole. -/
theorem HasJet.hasResidue (h : HasJet g a c₀ c₁ c₂)
    (he : ∀ᶠ z in 𝓝[≠] a, f z = g z / (z - a) ^ 3) : HasResidue f a c₂ := by
  obtain ⟨r, hr, h⟩ := h
  refine hasResidue_of_eq_principal_add
    (c := fun k => if k = 0 then c₂ else if k = 1 then c₁ else c₀) 2 hr ?_
  filter_upwards [he, nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z h1 h2 (hza : z ≠ a)
  have : z - a ≠ 0 := sub_ne_zero.2 hza
  rw [h1, h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_true, one_ne_zero, if_false,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  field_simp
  ring

/-- The jet of a composition with a map fixing `a`. -/
theorem HasJet.comp {φ : ℂ → ℂ} (hf : HasJet f a c₀ c₁ c₂) (hg : HasJet g a d₀ d₁ d₂)
    (hφ : ∀ z, φ z = a + (z - a) * g z) :
    HasJet (fun z => f (φ z)) a c₀ (c₁ * d₀) (c₁ * d₁ + c₂ * d₀ ^ 2) := by
  have hga := hg.analyticAt
  have hφa : AnalyticAt ℂ φ a := by
    rw [funext hφ]
    fun_prop
  have hφ0 : φ a = a := by simp [hφ]
  have hlim : Tendsto φ (𝓝 a) (𝓝 a) := by simpa [hφ0] using hφa.continuousAt.tendsto
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  have hrφ : AnalyticAt ℂ (fun z => r (φ z)) a := AnalyticAt.fun_comp (by rwa [hφ0]) hφa
  refine ⟨fun z => c₁ * (d₂ + (z - a) * s z) +
    c₂ * (2 * d₀ * (d₁ + d₂ * (z - a) + (z - a) ^ 2 * s z) +
      (z - a) * (d₁ + d₂ * (z - a) + (z - a) ^ 2 * s z) ^ 2) + g z ^ 3 * r (φ z),
    AnalyticAt.fun_add (by fun_prop) ((hga.fun_pow 3).fun_mul hrφ), ?_⟩
  filter_upwards [hlim.eventually hf, hg] with z h1 h2
  rw [h1]
  generalize r (φ z) = R
  rw [hφ, h2]
  ring

/-- The derivative of `(z - a) g z`. -/
theorem HasJet.deriv_mul {φ : ℂ → ℂ} (hg : HasJet g a d₀ d₁ d₂)
    (hφ : ∀ z, φ z = a + (z - a) * g z) :
    HasJet (deriv φ) a d₀ (2 * d₁) (3 * d₂) := by
  have hga := hg.analyticAt
  obtain ⟨s, hs, hg⟩ := hg
  have hs' : AnalyticAt ℂ (deriv s) a := hs.deriv
  refine ⟨fun z => 4 * s z + (z - a) * deriv s z, by fun_prop, ?_⟩
  filter_upwards [hg.eventually_nhds, hs.eventually_analyticAt] with z h1 h2
  have h3 : HasDerivAt φ _ z := (((hasDerivAt_id' z).sub_const a).fun_mul
    ((((hasDerivAt_const z d₀).fun_add (((hasDerivAt_id' z).sub_const a).const_mul d₁)).fun_add
      ((((hasDerivAt_id' z).sub_const a).fun_pow 2).const_mul d₂)).fun_add
        ((((hasDerivAt_id' z).sub_const a).fun_pow 3).fun_mul
          h2.differentiableAt.hasDerivAt))).const_add a |>.congr_of_eventuallyEq (by
            filter_upwards [h1] with w hw
            rw [hφ, hw])
  rw [h3.deriv]
  push_cast
  ring

/-- The conjugation of the sheets to order three. -/
theorem hasJet_deckInvolution {dx σ H : ℂ → ℂ} {h₀ h₁ h₂ : ℂ} (hσ : IsDeckInvolution dx a σ)
    (hdx : ∀ᶠ z in 𝓝 a, dx z = (z - a) * H z) (hH : HasJet H a h₀ h₁ h₂) (h0 : h₀ ≠ 0) :
    ∃ g : ℂ → ℂ, (∀ z, σ z = a + (z - a) * g z) ∧
      HasJet g a (-1) (-(2 * h₁ / (3 * h₀))) (-(2 * h₁ / (3 * h₀)) ^ 2) := by
  obtain ⟨hσa, hσan, hσd, hσe, -⟩ := hσ
  have hφ : ∀ z, σ z = a + (z - a) * dslope σ a z := fun z => by
    have := sub_smul_dslope σ a z
    rw [hσa, smul_eq_mul] at this
    rw [this]
    ring
  have hg : AnalyticAt ℂ (dslope σ a) a := by
    obtain ⟨p, hp⟩ := hσan
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  obtain ⟨s₂, s₃, hs⟩ := exists_hasJet hg
  rw [dslope_same, hσd] at hs
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσan.continuousAt.tendsto
    rwa [hσa] at this
  have h1 := (hs.mul (hH.comp hs hφ)).mul (hs.deriv_mul hφ)
  obtain ⟨-, e1, e2⟩ := hH.unique (h1.congr (by
    filter_upwards [hσe, hdx, hlim.eventually hdx] with z e1 e2 e3
    rcases eq_or_ne z a with rfl | hza
    · simp [hσa, hσd]
    · refine mul_left_cancel₀ (sub_ne_zero.2 hza) ?_
      rw [← e2, ← e1, e3, hφ z]
      ring))
  have t2 : s₂ = -(2 * h₁ / (3 * h₀)) := by
    field_simp
    linear_combination e1
  have t3 : s₃ = -s₂ ^ 2 := by
    refine mul_left_cancel₀ h0 ?_
    linear_combination (1 / 4) * e2 + s₂ / 2 * e1
  refine ⟨_, hφ, ?_⟩
  rw [t3, t2] at hs
  convert hs using 1
  ring

/-- The difference of `y` at conjugate points to order three. -/
theorem exists_hasJet_valueDiff {dy σ g : ℂ → ℂ} {y₀ y₁ y₂ s : ℂ} (hdy : HasJet dy a y₀ y₁ y₂)
    (hφ : ∀ z, σ z = a + (z - a) * g z) (hg : HasJet g a (-1) s (-s ^ 2)) :
    ∃ A : ℂ → ℂ, HasJet A a (2 * y₀) (-(s * y₀)) (2 * y₂ / 3 + s * y₁ + s ^ 2 * y₀) ∧
      ∀ᶠ z in 𝓝 a, valueDiff dy z (σ z) = (z - a) * A z := by
  have hσan : AnalyticAt ℂ σ a := by
    have := hg.analyticAt
    rw [funext hφ]
    fun_prop
  have hσa : σ a = a := by simp [hφ]
  obtain ⟨G, hG, hG', hGe⟩ := exists_valueDiff_eq_sub hdy.analyticAt
  have hk : AnalyticAt ℂ (dslope G a) a := by
    obtain ⟨p, hp⟩ := hG
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hGk : ∀ z, G z - G a = (z - a) * dslope G a z := fun z => (sub_smul_dslope G a z).symm
  obtain ⟨k₁, k₂, hk⟩ := exists_hasJet hk
  have h1 := (hk.deriv_mul (φ := fun z => a + (z - a) * dslope G a z) fun _ => rfl).congr
    (g := deriv G) (by
      refine Eventually.of_forall fun z => ?_
      rw [← deriv_sub_const (f := G) (G a), funext hGk, deriv_const_add])
  obtain ⟨e0, e1, e2⟩ := hdy.unique (h1.congr (hG'.mono fun _ h => h.symm))
  have h2 := hk.sub (hg.mul (hk.comp hg hφ))
  rw [← e0] at h2
  refine ⟨_, by convert h2 using 1 <;> [ring; ring; linear_combination (2 / 3) * e2 + s * e1], ?_⟩
  have hlim : Tendsto (fun z => (z, σ z)) (𝓝 a) (𝓝 (a, a)) := by
    have := continuousAt_id.prodMk hσan.continuousAt
    simpa [ContinuousAt, hσa] using this
  filter_upwards [hlim.eventually hGe] with z hz
  rw [hz]
  have t1 := hGk (σ z)
  rw [hφ z, add_sub_cancel_left, ← hφ z] at t1
  linear_combination hGk z - t1

/-- **The residue at one ramification point.**  Near `a` let `dx = (z - a)(h₀ + h₁ (z - a) + …)`
and `dy = y₀ + y₁ (z - a) + …`. -/
theorem hasResidue_kernel {dx dy σ H F : ℂ → ℂ} {h₀ h₁ h₂ y₀ y₁ y₂ p : ℂ}
    (hσ : IsDeckInvolution dx a σ) (hdx : ∀ᶠ z in 𝓝 a, dx z = (z - a) * H z)
    (hH : HasJet H a h₀ h₁ h₂) (hdy : HasJet dy a y₀ y₁ y₂) (h0 : h₀ ≠ 0) (hy : y₀ ≠ 0)
    (hp : p ≠ a) (hF : ∀ᶠ z in 𝓝[≠] a,
      F z = kernel dx dy p z (σ z) * deriv σ z * (1 / (z - σ z) ^ 2)) :
    HasResidue F a (1 / (8 * h₀ * y₀) * (1 / (p - a) ^ 4 - 2 * h₁ / (3 * h₀) / (p - a) ^ 3 +
      (2 * h₁ ^ 2 / h₀ ^ 2 - 3 * h₂ / h₀ + h₁ * y₁ / (h₀ * y₀) - y₂ / y₀) / 3 / (p - a) ^ 2)) := by
  obtain ⟨g, hφ, hg⟩ := hasJet_deckInvolution hσ hdx hH h0
  set s := -(2 * h₁ / (3 * h₀)) with hs
  rw [show -(2 * h₁ / (3 * h₀)) ^ 2 = -s ^ 2 by rw [hs]; ring] at hg
  obtain ⟨A, hA, hAe⟩ := exists_hasJet_valueDiff hdy hφ hg
  have hP : p - a ≠ 0 := sub_ne_zero.2 hp
  have hw : HasJet (fun z => p - σ z) a (p - a) 1 (-s) := by
    have := (hasJet_const (a := a) (p - a)).sub ((hasJet_affine (a := a) 0 1).mul hg)
    refine HasJet.congr (by convert this using 1 <;> ring) (Eventually.of_forall fun z => ?_)
    rw [hφ]
    ring
  have hz : HasJet (fun z => p - z) a (p - a) (-1) 0 :=
    (hasJet_affine (p - a) (-1)).congr (Eventually.of_forall fun z => by ring)
  have hq := (hasJet_const (a := a) 1).sub hg
  have hN := ((hg.deriv_mul hφ).const_mul (-1)).mul
    (((hw.mul hz).mul ((hA.mul hH).mul hq)).const_mul 2 |>.inv
      (by simp [hP, hy, h0]))
  have hres := hN.hasResidue (f := F) (by
    have n1 : ∀ᶠ z in 𝓝 a, p - σ z ≠ 0 :=
      hw.analyticAt.continuousAt.eventually_ne (by rwa [hw.apply_eq])
    have n2 : ∀ᶠ z in 𝓝 a, p - z ≠ 0 :=
      hz.analyticAt.continuousAt.eventually_ne (by rwa [hz.apply_eq])
    have n3 : ∀ᶠ z in 𝓝 a, A z ≠ 0 :=
      hA.analyticAt.continuousAt.eventually_ne (by rw [hA.apply_eq]; simpa using hy)
    have n4 : ∀ᶠ z in 𝓝 a, H z ≠ 0 :=
      hH.analyticAt.continuousAt.eventually_ne (by rwa [hH.apply_eq])
    have n5 : ∀ᶠ z in 𝓝 a, 1 - g z ≠ 0 :=
      hq.analyticAt.continuousAt.eventually_ne (by rw [hq.apply_eq]; norm_num)
    filter_upwards [hF, nhdsWithin_le_nhds (n1.and (n2.and (n3.and (n4.and n5)))),
      nhdsWithin_le_nhds (hAe.and hdx), self_mem_nhdsWithin] with z e0 ⟨m1, m2, m3, m4, m5⟩ ⟨e1, e2⟩
        (hza : z ≠ a)
    have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
    have e3 : z - σ z = (z - a) * (1 - g z) := by rw [hφ]; ring
    have e4 : 1 / (p - σ z) - 1 / (p - z) = -((z - a) * (1 - g z)) / ((p - σ z) * (p - z)) := by
      rw [← e3]
      field_simp
      ring
    rw [e0, kernel, e1, e2, e3, e4]
    field_simp)
  convert hres using 1
  rw [hs]
  field_simp
  ring

/-- At `g = 1` with one point the bracket is the bidifferential at the two conjugate points. -/
theorem bracket_one_zero (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (p : Fin 0 → ℂ) (z w : ℂ) :
    bracket ω 1 p z w = ω 0 2 (Fin.cons z (Fin.cons w p)) := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [bracket, if_neg one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one, h,
    Finset.sum_singleton, Finset.sum_singleton, if_pos (Or.inl ⟨rfl, rfl⟩),
    if_pos (Or.inr ⟨rfl, rfl⟩)]
  simp

/-- The residue of the recursion for `ω₁,₁` at a ramification point `a`, where
`dx = (z - a)(h₀ + h₁ (z - a) + …)` and `dy = y₀ + y₁ (z - a) + …`. -/
theorem eq_of_hasResidue_one_one {dx dy H : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω) (ha : a ∈ R)
    {h₀ h₁ h₂ y₀ y₁ y₂ p v : ℂ} {q : Fin 0 → ℂ} (hdx : ∀ᶠ z in 𝓝 a, dx z = (z - a) * H z)
    (hH : HasJet H a h₀ h₁ h₂) (hdy : HasJet dy a y₀ y₁ y₂) (hp : p ≠ a)
    (hv : HasResidue (fun z => kernel dx dy p z (σ a z) * deriv (σ a) z *
      bracket ω 1 q z (σ a z)) a v) :
    v = 1 / (8 * h₀ * y₀) * (1 / (p - a) ^ 4 - 2 * h₁ / (3 * h₀) / (p - a) ^ 3 +
      (2 * h₁ ^ 2 / h₀ ^ 2 - 3 * h₂ / h₀ + h₁ * y₁ / (h₀ * y₀) - y₂ / y₀) / 3 / (p - a) ^ 2) := by
  have hσ := h.2.1 a ha
  have h0 : h₀ ≠ 0 := by
    have h1 : HasDerivAt (fun z => (z - a) * H z) _ a := ((hasDerivAt_id' a).sub_const a).fun_mul
      hH.analyticAt.differentiableAt.hasDerivAt
    have h2 := hσ.2.2.2.2.2.2
    rwa [(h1.congr_of_eventuallyEq hdx).deriv, sub_self, zero_mul, add_zero, one_mul,
      hH.apply_eq] at h2
  have hy : y₀ ≠ 0 := by
    rw [← hdy.apply_eq]
    exact (h.1.2.1 a ha).2
  refine hv.unique (hasResidue_kernel hσ hdx hH hdy h0 hy hp ?_)
  filter_upwards [hσ.eventually_ne] with z hz
  rw [bracket_one_zero, h.2.2.1 _ (by simpa using hz.1.symm)]
  simp

/-- **The invariant `ω₁,₁`**: at each ramification point `a` let `dx = (z - a)(h₀ + h₁ (z - a) + …)`
and `dy = y₀ + y₁ (z - a) + …`. -/
theorem apply_one_one {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ H : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω)
    {h₀ h₁ h₂ y₀ y₁ y₂ : ℂ → ℂ} (hdx : ∀ a ∈ R, ∀ᶠ z in 𝓝 a, dx z = (z - a) * H a z)
    (hH : ∀ a ∈ R, HasJet (H a) a (h₀ a) (h₁ a) (h₂ a))
    (hdy : ∀ a ∈ R, HasJet dy a (y₀ a) (y₁ a) (y₂ a)) {p : ℂ} (hp : p ∉ R) :
    ω 1 1 (fun _ => p) = ∑ a ∈ R, 1 / (8 * h₀ a * y₀ a) * (1 / (p - a) ^ 4 -
      2 * h₁ a / (3 * h₀ a) / (p - a) ^ 3 + (2 * h₁ a ^ 2 / h₀ a ^ 2 - 3 * h₂ a / h₀ a +
        h₁ a * y₁ a / (h₀ a * y₀ a) - y₂ a / y₀ a) / 3 / (p - a) ^ 2) := by
  obtain ⟨v, hv, hval⟩ := h.2.2.2 1 0 (by norm_num) (fun _ => p) (by simpa using hp)
  rw [hval]
  exact Finset.sum_congr rfl fun a ha => eq_of_hasResidue_one_one h ha (hdx a ha) (hH a ha)
    (hdy a ha) (fun e => hp (e ▸ ha)) (hv a ha)

end FurtherTheory.SpectralCurve
