/-
Transport of the real spheres of quadrics.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Quadric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real spheres of quadrics

For a conjugation `J` and `r > 0` the points fixed by `J` on the quadric `⟪J y, y⟫ = r` form a
sphere.  Transport along quadrics with positive real values only rescales these spheres, and
over quadrics shrinking to the cone they are the vanishing cycles of the origin.

## Main results

* `KhovanovStudies.SymplecticKhovanov.IsConjugation.eq_smul_of_isTransportLine`.
* `KhovanovStudies.SymplecticKhovanov.IsConjugation.vanishingSet_eq_realSphere`.
-/

open Set Filter EmbeddedKahler
open scoped InnerProductSpace Topology ComplexConjugate

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {J : E →L[ℝ] E}

/-- The fixed points of the conjugation on the quadric of a real value. -/
def realSphere (J : E →L[ℝ] E) (r : ℝ) : Set E :=
  {y | J y = y ∧ quad J y = r}

omit [FiniteDimensional ℂ E] in
/-- A Liouville line is a transport line of the constant family, for the rescaling `-1`. -/
theorem isTransportLine_of_isLiouvilleLine {Y : Set E} {u : ℝ → E} {I : Set ℝ}
    (h : IsLiouvilleLine Y u I) : IsTransportLine (fun _ => Y) (-1) u I := fun s hs => by
  obtain ⟨hm, V, -, hV, ho⟩ := h s hs
  refine ⟨hm, V, hV, fun w hw => ?_⟩
  rw [show (((-1 : ℝ) / 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) by push_cast; ring, neg_smul,
    ← sub_eq_add_neg]
  exact ho w hw

namespace IsConjugation

variable (hJ : IsConjugation J)
include hJ

omit [FiniteDimensional ℂ E] in
theorem map_real_smul (t : ℝ) (v : E) : J ((t : ℂ) • v) = (t : ℂ) • J v := by
  rw [hJ.map_smul, Complex.conj_ofReal]

omit hJ [FiniteDimensional ℂ E] in
/-- The norm of a fixed point on a quadric is given by the value. -/
theorem norm_sq_of_mem_realSphere {r : ℝ} {y : E} (hy : y ∈ realSphere J r) : ‖y‖ ^ 2 = r := by
  have h := hy.2
  rw [quad, hy.1, inner_self_eq] at h
  exact_mod_cast h

/-- A vector orthogonal to the tangent space of a quadric is a multiple of the conjugate point. -/
theorem eq_smul_of_orthogonal {r : ℂ} (hr : r ≠ 0) {y : E} (hy : y ∈ quadric J r) {W : E}
    (h : ∀ w ∈ tangent (quadric J r) y, ⟪W, w⟫_ℂ = 0) :
    W = (⟪J y, W⟫_ℂ / ((‖y‖ ^ 2 : ℝ) : ℂ)) • J y := by
  have hy0 : y ≠ 0 := fun e => hr (by simpa [quad, e] using hy.symm)
  have hN : ((‖y‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 hy0))
  set m : ℂ := ⟪J y, W⟫_ℂ / ((‖y‖ ^ 2 : ℝ) : ℂ) with hm
  have hmem : W - m • J y ∈ tangent (quadric J r) y := by
    refine (hJ.mem_tangent_quadric_iff hr hy).2 ?_
    rw [inner_sub_right, inner_smul_right, inner_self_eq (E := E) (J y), hJ.norm_map, hm,
      div_mul_cancel₀ _ hN, sub_self]
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
  rw [inner_sub_left, h _ hmem, inner_smul_left,
    (hJ.mem_tangent_quadric_iff hr hy).1 hmem, mul_zero, sub_zero]

variable {F : ℝ → Set E} {σ : ℝ} {u : ℝ → E} {I : Set ℝ} {ρ ρ' : ℝ → ℝ}

/-- Over quadrics with positive real values the velocity of a transport line is, up to the
rescaling, a real multiple of the conjugate point. -/
theorem velocity_of_isTransportLine (hu : IsTransportLine F σ u I)
    (hF : ∀ s ∈ I, F s = quadric J (ρ s)) (hρ : ∀ s ∈ I, HasDerivWithinAt ρ (ρ' s) I s)
    (hI : UniqueDiffOn ℝ I) {s : ℝ} (hs : s ∈ I) (hpos : 0 < ρ s) :
    HasDerivWithinAt u ((((ρ' s + σ * ρ s) / (2 * ‖u s‖ ^ 2) : ℝ) : ℂ) • J (u s) -
      ((σ / 2 : ℝ) : ℂ) • u s) I s := by
  obtain ⟨hm, V, hV, ho⟩ := hu s hs
  rw [hF s hs] at hm ho
  have hq : quad J (u s) = ρ s := hm
  have h2 : HasDerivWithinAt (fun r => quad J (u r)) ((ρ' s : ℝ) : ℂ) I s := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s (hρ s hs)).congr
      (fun r hr => ?_) (by simpa using hq)
    have := (hu r hr).1
    rw [hF r hr] at this
    simpa [quadric] using this
  have h3 := (hI s hs).eq_deriv _ (hJ.hasDerivWithinAt_quad hV) h2
  have hW := hJ.eq_smul_of_orthogonal (Complex.ofReal_ne_zero.2 hpos.ne') hm ho
  rw [inner_add_right, inner_smul_right, show ⟪J (u s), u s⟫_ℂ = ρ s from hq] at hW
  refine hV.congr_deriv ?_
  rw [eq_sub_iff_add_eq]
  refine hW.trans ?_
  congr 1
  push_cast
  linear_combination (1 / (2 * ((‖u s‖ : ℂ) ^ 2))) * h3

/-- The anti-fixed part of a transport line grows by a real factor. -/
theorem hasDerivWithinAt_sub_map (hu : IsTransportLine F σ u I)
    (hF : ∀ s ∈ I, F s = quadric J (ρ s)) (hρ : ∀ s ∈ I, HasDerivWithinAt ρ (ρ' s) I s)
    (hI : UniqueDiffOn ℝ I) {s : ℝ} (hs : s ∈ I) (hpos : 0 < ρ s) :
    HasDerivWithinAt (fun r => u r - J (u r))
      ((-((ρ' s + σ * ρ s) / (2 * ‖u s‖ ^ 2) + σ / 2)) • (u s - J (u s))) I s := by
  have h := hJ.velocity_of_isTransportLine hu hF hρ hI hs hpos
  refine (h.sub (J.hasFDerivAt.comp_hasDerivWithinAt s h)).congr_deriv ?_
  simp only [map_sub, hJ.map_real_smul, hJ.apply_apply, ← Complex.coe_smul]
  push_cast
  module

/-- Transport of a fixed point along quadrics with positive real values rescales it. -/
theorem eq_smul_of_isTransportLine {a b : ℝ} (hu : IsTransportLine F σ u (Icc a b)) (hab : a < b)
    (hF : ∀ s ∈ Icc a b, F s = quadric J (ρ s))
    (hρ : ∀ s ∈ Icc a b, HasDerivWithinAt ρ (ρ' s) (Icc a b) s)
    (hρ' : ContinuousOn ρ' (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < ρ s) (h0 : J (u a) = u a) :
    ∀ s ∈ Icc a b, u s = ((√(ρ s / ρ a) : ℝ) : ℂ) • u a := by
  have hI := uniqueDiffOn_Icc hab
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hq : ∀ s ∈ Icc a b, quad J (u s) = ρ s := fun s hs => by
    simpa [hF s hs, quadric] using (hu s hs).1
  have hne : ∀ s ∈ Icc a b, u s ≠ 0 := fun s hs e => (hpos s hs).ne'
    (Complex.ofReal_eq_zero.1 (by simpa [quad, e] using (hq s hs).symm))
  have huc : ContinuousOn u (Icc a b) := fun s hs =>
    (hJ.velocity_of_isTransportLine hu hF hρ hI hs (hpos s hs)).continuousWithinAt
  have hρc : ContinuousOn ρ (Icc a b) := fun s hs => (hρ s hs).continuousWithinAt
  -- the anti-fixed part vanishes
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s => -((ρ' s + σ * ρ s) / (2 * ‖u s‖ ^ 2) + σ / 2))
    (((hρ'.add (continuousOn_const.mul hρc)).div (continuousOn_const.mul (huc.norm.pow 2))
      fun s hs => mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hne s hs)))).add
      continuousOn_const).neg
  have hD : ∀ s ∈ Icc a b, J (u s) = u s := fun s hs => by
    have hle := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := 0)
      (f := fun r => u r - J (u r)) (huc.sub (J.continuous.comp_continuousOn huc))
      (fun r hr => (hJ.hasDerivWithinAt_sub_map hu hF hρ hI (Ico_subset_Icc_self hr)
        (hpos r (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hr))
      (by simp [h0]) (fun r hr => by
        rw [norm_smul, add_zero]
        exact mul_le_mul_of_nonneg_right (hK r (Ico_subset_Icc_self hr)) (norm_nonneg _)) s hs
    rw [gronwallBound_ε0_δ0] at hle
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 hle)).symm
  -- the rescaled point stays
  intro s hs
  have hd : ∀ r ∈ Icc a b, HasDerivWithinAt
      (fun r => (√(ρ r))⁻¹ • u r) 0 (Icc a b) r := fun r hr => by
    have hn : ‖u r‖ ^ 2 = ρ r := IsConjugation.norm_sq_of_mem_realSphere ⟨hD r hr, hq r hr⟩
    have hv := hJ.velocity_of_isTransportLine hu hF hρ hI hr (hpos r hr)
    rw [hD r hr, ← sub_smul, ← Complex.ofReal_sub, hn, Complex.coe_smul] at hv
    have hs0 : √(ρ r) ≠ 0 := (Real.sqrt_pos.2 (hpos r hr)).ne'
    refine ((HasDerivWithinAt.inv (HasDerivWithinAt.sqrt (hρ r hr) (hpos r hr).ne') hs0).smul
      hv).congr_deriv ?_
    rw [smul_smul, ← add_smul]
    convert zero_smul ℝ (u r)
    have := (hpos r hr).ne'
    rw [Pi.inv_apply]
    field_simp
    rw [Real.sq_sqrt (hpos r hr).le]
    ring
  have hconst := constant_of_derivWithin_zero (fun r hr => (hd r hr).differentiableWithinAt)
    (fun r hr => ((hd r (Ico_subset_Icc_self hr)).derivWithin (hI r (Ico_subset_Icc_self hr)))) s hs
  have hs0 : √(ρ s) ≠ 0 := (Real.sqrt_pos.2 (hpos s hs)).ne'
  rw [Complex.coe_smul, Real.sqrt_div (hpos s hs).le, div_eq_mul_inv, mul_smul, ← hconst,
    smul_smul, mul_inv_cancel₀ hs0, one_smul]

/-- The multiples of a fixed point form transport lines of every rescaling. -/
theorem isTransportLine_smul {r : ℝ} {y : E} (hy : y ∈ realSphere J r) {f f' : ℝ → ℂ}
    (hf : ∀ s ∈ I, HasDerivWithinAt f (f' s) I s) (hne : ∀ s ∈ I, f s ≠ 0) (hr : r ≠ 0)
    (hF : ∀ s ∈ I, F s = quadric J (f s ^ 2 * r)) (σ : ℝ) :
    IsTransportLine F σ (fun s => f s • y) I := fun s hs => by
  have hm : f s • y ∈ quadric J (f s ^ 2 * r) := (hJ.quad_smul _ y).trans (by rw [hy.2])
  refine ⟨(hF s hs).ge hm, _, (hf s hs).smul_const y, fun w hw => ?_⟩
  rw [hF s hs] at hw
  have h0 := (hJ.mem_tangent_quadric_iff
    (mul_ne_zero (pow_ne_zero _ (hne s hs)) (Complex.ofReal_ne_zero.2 hr)) hm).1 hw
  rw [hJ.map_smul, hy.1, inner_smul_left, starRingEnd_self_apply] at h0
  have h1 : ⟪y, w⟫_ℂ = 0 := (mul_eq_zero.1 h0).resolve_left (hne s hs)
  simp [-Complex.coe_smul, inner_add_left, inner_smul_left, h1]

/-- A fixed point of a quadric is a constant Liouville line. -/
theorem isLiouvilleLine_const {r : ℝ} {y : E} (hy : y ∈ realSphere J r) (hr : r ≠ 0)
    (I : Set ℝ) : IsLiouvilleLine (quadric J (r : ℂ)) (fun _ => y) I := fun s _ => by
  refine ⟨hy.2, 0, Submodule.zero_mem _, hasDerivWithinAt_const s I y, fun w hw => ?_⟩
  have h0 := (hJ.mem_tangent_quadric_iff (Complex.ofReal_ne_zero.2 hr) hy.2).1 hw
  rw [hy.1] at h0
  simp [inner_smul_left, h0]

/-- Over quadrics shrinking to the cone, the real spheres are the vanishing cycles of the
origin. -/
theorem vanishingSet_eq_realSphere {r : ℝ} (hr : 0 < r) {s₀ : ℝ} (hs₀ : s₀ < 1)
    (hF : ∀ s < 1, F s = quadric J (((1 - s) ^ 2 * r : ℝ) : ℂ)) :
    vanishingSet F {0} s₀ = realSphere J ((1 - s₀) ^ 2 * r) := by
  ext y
  constructor
  · rintro ⟨u, rfl, hu, k, rfl, hk⟩
    have hs0 : s₀ ∈ Ico s₀ 1 := left_mem_Ico.2 hs₀
    refine ⟨?_, by simpa [hF s₀ hs₀, quadric] using (hu s₀ hs0).1⟩
    have hF' : ∀ s ∈ Ico s₀ 1, F s = quadric J (((1 - s) ^ 2 * r : ℝ) : ℂ) := fun s hs =>
      hF s hs.2
    have hρ : ∀ s ∈ Ico s₀ 1, HasDerivWithinAt (fun s => (1 - s) ^ 2 * r)
        (-(2 * (1 - s) * r)) (Ico s₀ 1) s := fun s _ =>
      (((((hasDerivAt_id s).const_sub 1).pow 2).mul_const r).congr_deriv (by
        simp)).hasDerivWithinAt
    let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    have hder := fun s (hs : s ∈ Ico s₀ 1) => (hJ.hasDerivWithinAt_sub_map hu hF' hρ
      (uniqueDiffOn_Ico s₀ 1) hs (mul_pos (pow_pos (sub_pos.2 hs.2) 2) hr)).norm_sq
    have hmono : MonotoneOn (fun s => ‖u s - J (u s)‖ ^ 2) (Ico s₀ 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico s₀ 1)
        (fun s hs => (hder s hs).continuousWithinAt)
        (fun s hs => (hder s (interior_subset hs)).mono interior_subset) fun s hs => ?_
      have hs' := interior_subset hs
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      refine mul_nonneg two_pos.le (mul_nonneg ?_ (sq_nonneg _))
      have h1 : 0 < 1 - s := sub_pos.2 hs'.2
      simp only [zero_mul, add_zero, zero_div, neg_div, neg_neg]
      positivity
    have hlim : Tendsto (fun s => ‖u s - J (u s)‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have := ((hk.sub ((J.continuous.tendsto 0).comp hk)).norm).pow 2
      simpa using this
    have hle : ‖u s₀ - J (u s₀)‖ ^ 2 ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT hs₀] with s hs
      exact hmono hs0 (Ioo_subset_Ico_self hs) hs.1.le)
    exact (sub_eq_zero.1 (norm_eq_zero.1
      (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))))).symm
  · intro hy
    have h1 : 0 < 1 - s₀ := sub_pos.2 hs₀
    refine ⟨fun s => (((1 - s) / (1 - s₀) : ℝ) : ℂ) • y, by simp [h1.ne'],
      hJ.isTransportLine_smul hy
        (fun s _ => (((hasDerivAt_id s).const_sub 1).div_const _).ofReal_comp.hasDerivWithinAt)
        (fun s hs => Complex.ofReal_ne_zero.2 (div_pos (sub_pos.2 hs.2) h1).ne')
        (mul_pos (pow_pos h1 2) hr).ne' (fun s hs => ?_) 0, 0, rfl, ?_⟩
    · rw [hF s hs.2, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 2
      simp only [id]
      field_simp
    · have : Continuous fun s : ℝ => (((1 - s) / (1 - s₀) : ℝ) : ℂ) • y := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds

end IsConjugation

end KhovanovStudies.SymplecticKhovanov

end
