/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Interior
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.ClosedCase.Normalise
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The endpoints of the lifts of closed geodesics

Fock and Goncharov lift the closed geodesics of a hyperbolic surface to the hyperbolic plane, its
universal covering, and take their endpoints on the absolute.  The set `geodesicEndpoints` consists
of the attracting points of the deck transformations; these are the same points.

## Main definition and statements

* `FockGoncharov.EndsAt`: a curve of the upper half plane ends at a point of the absolute.
* `FockGoncharov.mem_geodesicEndpoints_iff_exists_isometry`: the points are the ends of the lifts of
  the closed geodesics.
* `FurtherNotions.IsHyperbolicHolonomy.exists_forall_mem_geodesicEndpoints_iff`: the same for a compact
  surface.
-/

open Filter Matrix Projectivization Topology UpperHalfPlane GarsideBaxter.HigherTeichmuller
  GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace FockGoncharov

/-- The curve `c` of the upper half plane **ends at** the point `x` of its boundary, the real
projective line in the Riemann sphere. -/
def EndsAt (c : ℝ → ℍ) (x : ℙ ℝ (Fin 2 → ℝ)) : Prop :=
  Tendsto (fun t => ((c t : ℂ) : OnePoint ℂ)) atTop
    (𝓝 (((OnePoint.equivProjectivization ℝ).symm x).map Complex.ofReal))

/-- A curve has at most one end. -/
theorem EndsAt.unique {c : ℝ → ℍ} {x y : ℙ ℝ (Fin 2 → ℝ)} (hx : EndsAt c x) (hy : EndsAt c y) :
    x = y := by
  have h : ((OnePoint.equivProjectivization ℝ).symm x).map Complex.ofReal =
    ((OnePoint.equivProjectivization ℝ).symm y).map Complex.ofReal := tendsto_nhds_unique hx hy
  exact (OnePoint.equivProjectivization ℝ).symm.injective
    (Option.map_injective Complex.ofReal_injective h)

/-- The points of the imaginary axis. -/
theorem coe_imAxis_eq (t : ℝ) : (imAxis t : ℂ) = Real.exp t * Complex.I :=
  Complex.ext (by simp) (by simp only [coe_imAxis, Complex.im_ofReal_mul, Complex.I_im, mul_one])

/-- The points of a moved imaginary axis. -/
theorem coe_smul_imAxis (P : SL(2, ℝ)) (t : ℝ) : ((P • imAxis t : ℍ) : ℂ) =
    (P 0 0 * (Real.exp t * Complex.I) + P 0 1) / (P 1 0 * (Real.exp t * Complex.I) + P 1 1) := by
  rw [coe_specialLinearGroup_apply, coe_imAxis_eq]
  rfl

/-- A moved imaginary axis ends at the point at infinity of the frame. -/
theorem endsAt_smul_imAxis (P : SL(2, ℝ)) : EndsAt (fun t => P • imAxis t) (frameInfty P) := by
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by rw [← det_fin_two]; exact P.2
  have hv (i) : ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0]) i = P i 0 := by
    simp [Matrix.mulVec, dotProduct]
  unfold EndsAt
  simp only [coe_smul_imAxis]
  rw [frameInfty, slopeInfty, smul_mk_eq, OnePoint.equivProjectivization_symm_apply_mk, hv, hv]
  split_ifs with h
  · refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have h11 : 0 < P 0 0 / P 1 1 := by
      rw [h, mul_zero, sub_zero] at hdet
      have h1 : P 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
      rw [eq_div_of_mul_eq h1 hdet, div_div]
      exact div_pos one_pos (mul_self_pos.2 h1)
    refine tendsto_atTop_mono (fun t => ?_) (Real.tendsto_exp_atTop.const_mul_atTop h11)
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    rw [h, Complex.ofReal_zero, zero_mul, zero_add, Complex.div_ofReal_im, Complex.add_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, Complex.ofReal_im]
    ring
  · refine (OnePoint.continuous_coe.tendsto _).comp ?_
    have hw : Tendsto (fun t : ℝ => (Real.exp t * Complex.I)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [← Real.exp_neg] using Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 := ((hw.const_mul (P 0 1 : ℂ)).const_add (P 0 0 : ℂ)).div
      ((hw.const_mul (P 1 1 : ℂ)).const_add (P 1 0 : ℂ)) (by simpa using h)
    rw [mul_zero, mul_zero, add_zero, add_zero] at h1
    refine (h1.congr fun t => ?_).trans_eq ?_
    · have ht : (Real.exp t * Complex.I : ℂ) ≠ 0 := by simp
      rw [Pi.div_apply, ← mul_div_mul_right _ _ ht, add_mul, add_mul, inv_mul_cancel_right₀ ht,
        inv_mul_cancel_right₀ ht]
    · simp [div_eq_inv_mul]

/-- A matrix that moves two points of the imaginary axis up by `ℓ` is diagonal. -/
theorem exists_diagonal_of_smul_imAxis {D : SL(2, ℝ)} {s t ℓ : ℝ} (hst : s ≠ t) (hℓ : 0 < ℓ)
    (hs : D • imAxis s = imAxis (s + ℓ)) (ht : D • imAxis t = imAxis (t + ℓ)) :
    ∃ l : ℝ, 1 < |l| ∧ (D : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, 1 / l] := by
  have hdet : D 0 0 * D 1 1 - D 0 1 * D 1 0 = 1 := by rw [← det_fin_two]; exact D.2
  have key : ∀ {u : ℝ}, D • imAxis u = imAxis (u + ℓ) →
      D 0 1 = -(D 1 0 * Real.exp u ^ 2 * Real.exp ℓ) ∧ D 0 0 = D 1 1 * Real.exp ℓ := by
    intro u hu
    have h := (coe_smul_imAxis D u).symm.trans (congrArg UpperHalfPlane.coe hu)
    have h0 : (D 1 0 : ℂ) * (Real.exp u * Complex.I) + D 1 1 ≠ 0 := fun h0 =>
      (imAxis (u + ℓ)).ne_zero (by rw [← h, h0, div_zero])
    rw [div_eq_iff h0, coe_imAxis, Complex.ext_iff] at h
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
    rw [Real.exp_add] at h
    have hu := Real.exp_pos u
    constructor
    · linear_combination h.1
    · refine mul_right_cancel₀ hu.ne' ?_
      linear_combination h.2
  obtain ⟨h1, h2⟩ := key hs
  obtain ⟨h3, -⟩ := key ht
  have h10 : D 1 0 = 0 := by
    by_contra h
    refine hst (Real.exp_injective ?_)
    have := Real.exp_pos s
    have := Real.exp_pos t
    have := Real.exp_pos ℓ
    have h4 : D 1 0 * Real.exp ℓ * (Real.exp s ^ 2 - Real.exp t ^ 2) = 0 := by
      linear_combination h1 - h3
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero h (Real.exp_pos ℓ).ne')
    nlinarith
  have h01 : D 0 1 = 0 := by rw [h1, h10]; ring
  rw [h10, mul_zero, sub_zero] at hdet
  have h00 : D 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  refine ⟨D 0 0, (one_lt_sq_iff_one_lt_abs _).1 ?_, ?_⟩
  · have h5 : D 0 0 ^ 2 = Real.exp ℓ := by linear_combination D 0 0 * h2 + Real.exp ℓ * hdet
    rw [h5]
    exact Real.one_lt_exp_iff.2 hℓ
  · rw [← eq_div_of_mul_eq h00 (mul_comm (D 0 0) _ ▸ hdet)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h01]

variable {Γ S : Type*} [Group Γ] [TopologicalSpace S] {ρ₀ : Γ →* PSL(2, ℝ)}
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {x : ℙ ℝ (Fin 2 → ℝ)}

/-- **The endpoints of the lifts of the closed geodesics.**  Let `p` be the universal covering of a
hyperbolic surface and `ρ₀` a homomorphism whose image is the group of deck transformations.  The
points of `G_∞(S)` are the ends of the geodesic lines `c` of the hyperbolic plane that cover a
closed geodesic, `p ∘ c` being periodic. -/
theorem mem_geodesicEndpoints_iff_exists_isometry (hp : Teichmuller.IsUniformization Δ p)
    (hρ : ρ₀.range = Δ.map (QuotientGroup.mk' _)) :
    x ∈ geodesicEndpoints ρ₀ ↔ ∃ (c : ℝ → ℍ) (ℓ : ℝ), Isometry c ∧ 0 < ℓ ∧
      (∀ t, p (c (t + ℓ)) = p (c t)) ∧ EndsAt c x := by
  constructor
  · intro hx
    obtain ⟨γ, -, hx⟩ := mem_geodesicEndpoints_iff.1 hx
    obtain ⟨M, hMΔ, hM⟩ : ρ₀ γ ∈ Δ.map (QuotientGroup.mk' _) := hρ ▸ ⟨γ, rfl⟩
    obtain ⟨P, l, hl, rfl, hD⟩ := hx.exists_frame hM
    refine ⟨fun t => P • imAxis t, 2 * Real.log |l|, (isometry_smul ℍ P).comp isometry_imAxis,
      mul_pos two_pos (Real.log_pos hl), fun t => ?_, endsAt_smul_imAxis P⟩
    refine ((hp.2.2.2 _ _).2 ⟨M, hMΔ, ?_⟩).symm
    show M • P • imAxis t = P • imAxis (t + _)
    rw [← LowDimensionalTopology.Lerf.smul_imAxis_of_diagonal (abs_pos.1 (one_pos.trans hl))
      (hD.trans (by rw [one_div])), mul_smul, mul_smul, smul_inv_smul]
  · rintro ⟨c, ℓ, hc, hℓ, hper, hx⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : SL(2, ℝ), ∀ t, c t = Q • imAxis t := by
      obtain ⟨Q, τ, hτ, hQ⟩ := LowDimensionalTopology.Lerf.exists_eq_smul_imAxis fun s t => by
        rw [hc.dist_eq, Real.dist_eq]
      rcases sq_eq_one_iff.1 hτ with rfl | rfl
      · exact ⟨Q, fun t => by rw [hQ, one_mul]⟩
      · exact ⟨Q * slHalfTurn, fun t => by rw [hQ, mul_smul, slHalfTurn_smul_imAxis, neg_one_mul]⟩
    choose N hNΔ hN using fun t => (hp.2.2.2 _ _).1 (hper t).symm
    have := hp.countable
    obtain ⟨s, t, hst, h⟩ : ∃ s t, s ≠ t ∧ N s = N t := by
      by_contra! h
      have hinj : Function.Injective fun t => (⟨N t, hNΔ t⟩ : Δ) := fun s t hst =>
        by_contra fun hne => h s t hne (congrArg Subtype.val hst)
      exact not_countable hinj.countable
    have key : ∀ u, N u = N s → (Q⁻¹ * N s * Q) • imAxis u = imAxis (u + ℓ) := fun u hu => by
      rw [mul_smul, mul_smul, ← hQ, ← hu, hN, hQ, inv_smul_smul]
    obtain ⟨l, hl, hD⟩ := exists_diagonal_of_smul_imAxis hst hℓ (key s rfl) (key t h.symm)
    obtain ⟨γ, hγ⟩ : (N s : PSL(2, ℝ)) ∈ ρ₀.range := hρ ▸ ⟨N s, hNΔ s, rfl⟩
    have hx' : x = frameInfty Q := hx.unique ((funext hQ : c = _) ▸ endsAt_smul_imAxis Q)
    refine mem_geodesicEndpoints_iff.2 ⟨γ, ?_, hx' ▸ isAttracting_frameInfty hl hγ.symm hD⟩
    rintro rfl
    rw [map_one] at hγ
    have h1 : |l| = 1 := by
      have h2 := congrFun (congrFun hD 0) 0
      rcases eq_or_eq_neg_of_coe_eq (M := 1) hγ with h3 | h3 <;> rw [h3] at h2 <;> simp at h2 <;>
        simp [← h2]
    exact hl.ne' h1

/-- For the holonomy `ρ₀` of a hyperbolic structure of a compact surface, with boundary or not, the
set `geodesicEndpoints ρ₀` consists of the ends of the lifts of the closed geodesics. -/
theorem _root_.FurtherNotions.IsHyperbolicHolonomy.exists_forall_mem_geodesicEndpoints_iff
    [CompactSpace S] (hS : TopManifold.IsTopologicalManifold 2 S) {x₀ : S}
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h : FurtherNotions.IsHyperbolicHolonomy ρ₀) :
    ∃ p : C(ℍ, ↥(TopManifold.boundary 2 S)ᶜ), Teichmuller.IsFiniteAreaUniformization p ∧
      ∀ x, x ∈ geodesicEndpoints ρ₀ ↔ ∃ (c : ℝ → ℍ) (ℓ : ℝ), Isometry c ∧ 0 < ℓ ∧
        (∀ t, p (c (t + ℓ)) = p (c t)) ∧ EndsAt c x := by
  obtain ⟨-, p, Δ, -, -, hp, hΔ, hρ, -⟩ := h.exists_deck hS
  exact ⟨p, hp, fun x => mem_geodesicEndpoints_iff_exists_isometry hΔ hρ⟩

end FockGoncharov

end
