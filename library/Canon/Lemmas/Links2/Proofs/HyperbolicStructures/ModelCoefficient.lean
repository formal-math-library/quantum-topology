/-
Dehn surgery coefficients of ends that develop by the model deformation of a cusp.
-/
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.ModelEnd

/-!
# Coefficients of ends with the model deformation as developing map

If a hyperbolic structure develops near a cusp by the model deformation with a parameter `w`, after
a change of coordinates that turns the generators of the cusp into the translations by `u` and `v`,
then the generators have the complex lengths `w u` and `w v`, unique up to a common sign.  These
determine the generalized Dehn surgery coefficient of the end.

## Main statements

* `Published2.Links.HyperbolicStructures.IsModelEnd.not_isCuspEnd`
* `Published2.Links.HyperbolicStructures.IsModelEnd.eq_or_eq_neg_of_isTubeEnd`
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace Published2.Links.HyperbolicStructures

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g k : SL(2, ℂ)} {w u v a b : ℂ} {c : ℝ}
  {ψ : UpperHalfSpace → UpperHalfSpace}

/-- Of two translations in linearly independent directions one is not turned into the identity. -/
theorem exp_ne_one_or (hw : w ≠ 0) (h : LinearIndependent ℝ ![u, v]) :
    Complex.exp (w * u) ≠ 1 ∨ Complex.exp (w * v) ≠ 1 := by
  by_contra! hc
  obtain ⟨x, hx⟩ := Complex.exp_eq_one_iff.1 hc.1
  obtain ⟨y, hy⟩ := Complex.exp_eq_one_iff.1 hc.2
  have h1 : (y : ℂ) * u + -(x : ℂ) * v = 0 :=
    (mul_eq_zero.1 (by linear_combination (y : ℂ) * hx - x * hy :
      w * ((y : ℂ) * u + -(x : ℂ) * v) = 0)).resolve_left hw
  have h2 := LinearIndependent.pair_iff.1 h y (-x) (by simpa [Complex.real_smul] using h1)
  rw [Int.cast_eq_zero.1 (neg_eq_zero.1 h2.2), Int.cast_zero, zero_mul] at hx
  exact h.ne_zero 0 ((mul_eq_zero.1 hx).resolve_left hw)

/-- The model developing map is periodic. -/
theorem cuspDev_shift_eq (hw : w ≠ 0) {x : ℂ} (hx : Complex.exp (w * x) = 1) (p : UpperHalfSpace) :
    cuspDev w (shift x p) = cuspDev w p := by
  have he : Complex.exp (w * (shift x p).z) = Complex.exp (w * p.z) := by
    show Complex.exp (w * (p.z + x)) = _
    rw [mul_add, Complex.exp_add, hx, mul_one]
  refine UpperHalfSpace.ext (mul_left_cancel₀ hw (add_right_cancel (b := 1) ?_)) ?_
  · rw [mul_cuspDev_z_add_one, mul_cuspDev_z_add_one, he]
    rfl
  · rw [cuspDev_t, cuspDev_t, he]
    rfl

namespace IsModelEnd

variable (h : IsModelEnd P m l g k w c u v ψ) (hg : IsCuspFrame m l g a b)

include h hg

/-- The holonomies of the generators are not both trivial if the parameter is not zero. -/
theorem hol_ne_one (hw : w ≠ 0) : P.hol m ≠ 1 ∨ P.hol l ≠ 1 := by
  obtain ⟨-, -, g', -, -, -, -, -, -, -, -, -, hax, -⟩ := h.isTubeEnd hg hw
  have key : ∀ {γ : S.Γ} {L : ℂ}, P.hol γ (g' • UpperHalfSpace.mk 1 1 one_pos) =
      g' • axial L (UpperHalfSpace.mk 1 1 one_pos) → P.hol γ = 1 → Complex.exp L = 1 := by
    intro γ L hγ h1
    rw [h1] at hγ
    have h2 := congrArg UpperHalfSpace.z (smul_left_cancel g' hγ)
    simpa [axial] using h2.symm
  exact (exp_ne_one_or hw h.linearIndependent).imp (mt (key (hax _).1)) (mt (key (hax _).2))

/-- The high points are mapped into every neighbourhood of the cusp. -/
theorem exists_forall_mem {g₁ g₂ : SL(2, ℂ)} {N : Set UpperHalfSpace} (h2 : horoball g₂ ⊆ N)
    (h1 : N ⊆ horoball g₁) (hN : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N) :
    ∃ t ≥ c, ∀ p, t < p.t → ψ p ∈ N := by
  obtain ⟨T, -, hT⟩ := exists_forall_lt_t_smul_mem_horoball (hg.linearIndependent.ne_zero 0)
    hg.apply_fst h2 h1 hN
  obtain ⟨t, ht, htT⟩ := h.exists_forall_lt hg T
  refine ⟨t, ht, fun p hp => ?_⟩
  have := h2 (hT _ (htT p hp))
  rwa [smul_inv_smul] at this

/-- The end is not a cusp if the parameter is not zero. -/
theorem not_isCuspEnd (hw : w ≠ 0) : ¬ P.IsCuspEnd m l := by
  rintro ⟨g₁, g₂, g', N, h2, h1, hN, -, hinj, -⟩
  obtain ⟨t, ht, htN⟩ := h.exists_forall_mem hg h2 h1 hN
  set p := UpperHalfSpace.mk 0 (t + 1) (by linarith [h.pos])
  set q := shift (2 * Real.pi * Complex.I / w) p with hq
  have hp : t < p.t := lt_add_one t
  have hdev : P.dev (ψ q) = P.dev (ψ p) := by
    rw [h.dev_apply q (ht.trans_lt hp), h.dev_apply p (ht.trans_lt hp), hq, cuspDev_shift_eq hw]
    rw [mul_div_cancel₀ _ hw, Complex.exp_two_pi_mul_I]
  have hqp : q = p := h.injOn hg (show c < q.t from ht.trans_lt hp) (ht.trans_lt hp)
    (hinj (htN q hp) (htN p hp) hdev)
  have h3 : p.z + 2 * Real.pi * Complex.I / w = p.z := congrArg UpperHalfSpace.z hqp
  rw [add_eq_left, div_eq_zero_iff] at h3
  exact h3.elim Complex.two_pi_I_ne_zero hw

/-- **The complex lengths of the end are unique** up to a common sign. -/
theorem eq_or_eq_neg_of_isTubeEnd (hw : w ≠ 0) {L₁ L₂ : ℂ} (hL : P.IsTubeEnd m l L₁ L₂) :
    (L₁ = w * u ∧ L₂ = w * v) ∨ (L₁ = -(w * u) ∧ L₂ = -(w * v)) := by
  obtain ⟨g₁, g₂, g', r, N, ζ, h2, h1, hNm, -, -, -, hax, hζ, hζe, hζs⟩ := hL
  obtain ⟨t, ht, htN⟩ := h.exists_forall_mem hg h2 h1 hNm
  have ht0 : 0 < t := h.pos.trans_le ht
  have hB : horoball (dilationMatrix t ht0) = {p : UpperHalfSpace | t < p.t} := by
    have := horoball_mul_dilationMatrix 1 t ht0
    simpa using this
  have key : ∀ {γ : S.Γ} {x L : ℂ}, (∀ p, P.hol γ (g' • p) = g' • axial L p) →
      P.hol γ = moebius (k * cuspHolMatrix w x * k⁻¹) → ∀ p,
        moebius (cuspHolMatrix w x) ((k⁻¹ * g') • p) = (k⁻¹ * g') • axial L p := by
    intro γ x L h3 h4 p
    rw [mul_smul, mul_smul, ← h3, h4, moebius_apply, moebius_apply, mul_smul, mul_smul,
      inv_smul_smul]
  refine eq_or_eq_neg_of_continuousOn_log_cuspDev hw (h.linearIndependent.ne_zero 0)
    (exp_ne_one_or hw h.linearIndependent) (g := k⁻¹ * g') (N := {p | t < p.t}) (ζ := ζ ∘ ψ)
    hB.subset hB.superset (fun p hp => hp)
    (fun p => ⟨key (fun p => (hax p).1) (h.hol_eq h.apply_fst) p,
      key (fun p => (hax p).2) (h.hol_eq h.apply_snd) p⟩)
    (hζ.comp (h.continuousOn.mono fun p hp => ht.trans_lt hp) htN) (fun p hp => ?_) fun p hp => ?_
  · rw [mul_inv_rev, inv_inv, mul_smul, ← h.dev_apply p (ht.trans_lt hp)]
    exact hζe _ (htN p hp)
  · obtain ⟨h3, h4⟩ := hζs _ (htN p hp)
    rw [← h.apply_fst p (ht.trans_lt hp)] at h3
    rw [← h.apply_snd p (ht.trans_lt hp)] at h4
    exact ⟨h3, h4⟩

end IsModelEnd

end Published2.Links.HyperbolicStructures
