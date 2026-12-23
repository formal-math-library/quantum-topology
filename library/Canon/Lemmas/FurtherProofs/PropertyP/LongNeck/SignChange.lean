/-
Gauge transformations which change the sign on some components of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of sign on an end

The slice of a product end need not be connected.  A gauge transformation which is `1` before the
end can be `1` on some components of the slices far out and `-1` on the others, if the twisted
bundle has a section without zeros over the slice: it turns from `1` to `-1` in the direction of
that section.  Over a covering by square roots there is such a section.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_signChange`: the gauge transformations.
* `FurtherProofs.PropertyP.RootData.exists_isTwisted`: the sections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The number `1`, turned by the angle `t` towards `n`. -/
def turnTowards (n : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] := Real.cos t • 1 + Real.sin t • n

/-- The turned number has norm one. -/
theorem norm_turnTowards {n : ℍ[ℝ]} (h0 : n.re = 0) (h1 : ‖n‖ = 1) (t : ℝ) :
    ‖turnTowards n t‖ = 1 := by
  have h2 : n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = 1 := by
    have h3 := Quaternion.normSq_eq_norm_mul_self n
    rw [h1, Quaternion.normSq_def', h0] at h3
    linarith
  have h3 : ‖turnTowards n t‖ * ‖turnTowards n t‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [turnTowards, Quaternion.re_add, Quaternion.re_one, Quaternion.re_smul, h0,
      Quaternion.imI_add, Quaternion.imI_one, Quaternion.imI_smul, Quaternion.imJ_add,
      Quaternion.imJ_one, Quaternion.imJ_smul, Quaternion.imK_add, Quaternion.imK_one,
      Quaternion.imK_smul, smul_eq_mul]
    linear_combination Real.sin t ^ 2 * h2 + Real.sin_sq_add_cos_sq t
  exact (mul_self_eq_one_iff.1 h3).resolve_right fun h => by
    linarith [norm_nonneg (turnTowards n t)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {q : G → ℍ[ℝ]}

/-- **Changes of sign on an end.**  A gauge transformation is `1` before the end and `±1` on each
component of the slices far out, with given signs. -/
theorem IsProductEnd.exists_signChange (h : IsProductEnd G f e τ R j) (ht : IsTwist e q)
    (hτ : Continuous τ) (hτg : ∀ (g : G) x, τ (g • x) = τ x) {n : N → ℍ[ℝ]}
    (hn : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hnq : IsTwisted q n) (hn0 : ∀ y, (n y).re = 0)
    (hn1 : ∀ y, ‖n y‖ = 1) {m : N → ℤ} (hm : IsLocallyConstant m)
    (hmg : ∀ (g : G) y, m (g • y) = m y) :
    ∃ g ∈ gaugeGroup I q, (∀ t y, 1 ≤ t → g (j (t, y)) = (-1) ^ m y) ∧ ∀ x, τ x ≤ 0 → g x = 1 := by
  classical
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1) with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hφ0 : ∀ {t}, t ≤ 1 / 2 → φ t = 0 := fun {t} ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ1 : ∀ {t}, 1 ≤ t → φ t = 1 := fun {t} ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set w : ℝ × N → ℍ[ℝ] := fun p => turnTowards (n p.2) (m p.2 * Real.pi * φ p.1) with hw
  have hws : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ w := fun p => by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞
        fun p' : ℝ × N => (m p.2 : ℝ) * Real.pi * φ p'.1 :=
      (contDiff_const.mul hφs).contMDiff.comp contMDiff_fst
    have h2 := ((Real.contDiff_cos.comp_contMDiff h1).smul (contMDiff_const (c := (1 : ℍ[ℝ])))).add
      ((Real.contDiff_sin.comp_contMDiff h1).smul (hn.comp contMDiff_snd))
    refine (h2 p).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hm.eventually_eq p.2)] with p' hp'
    simp [hw, turnTowards, hp']
  have hw0 : ∀ {p : ℝ × N}, p.1 ≤ 1 / 2 → w p = 1 := fun {p} hp => by
    simp [hw, turnTowards, hφ0 hp]
  set u : M → ℍ[ℝ] := fun x => if 0 < τ x then w (j.symm x) else 1 with hu
  have hu1 : ∀ {x}, 0 < τ x → u x = w (j.symm x) := fun hx => if_pos hx
  have hu0 : ∀ {x}, τ x ≤ 1 / 2 → u x = 1 := fun {x} hx => by
    by_cases h0 : 0 < τ x
    · rw [hu1 h0]
      exact hw0 (by rwa [h.isProductPart.symm_fst h0])
    · exact if_neg h0
  refine ⟨u, ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩, fun t y ht => ?_,
    fun x hx => hu0 (by linarith)⟩
  · rcases lt_or_ge 0 (τ x) with h0 | h0
    · have hx : x ∈ j.target := h.target_eq.superset h0
      refine ((hws _).comp x (h.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds h0] with y hy using hu1 hy
    · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds
        (show τ x < 1 / 2 by linarith)] with y hy using hu0 (le_of_lt hy)
  · by_cases h0 : 0 < τ x
    · rw [hu1 h0]
      exact norm_turnTowards (hn0 _) (hn1 _) _
    · rw [show u x = 1 from if_neg h0, norm_one]
  · by_cases h0 : 0 < τ x
    · have hx : x ∈ j.target := h.target_eq.superset h0
      have h1 : g • x = j (τ x, g • (j.symm x).2) := by
        rw [h.smul g _ _ h0, ← h.isProductPart.symm_fst h0, j.right_inv hx]
      have h2 : j.symm (g • x) = (τ x, g • (j.symm x).2) := by
        rw [h1, j.left_inv (h.isProductPart.mem_source (p := (τ x, _)) h0)]
      have hq : q g ≠ 0 := norm_ne_zero_iff.1 (by rw [ht.norm_eq_one]; exact one_ne_zero)
      rw [hu1 h0, hu1 (by rwa [hτg]), h2]
      simp only [hw, hmg, hnq g, turnTowards, h.isProductPart.symm_fst h0]
      rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul,
        mul_one, inv_mul_cancel_right₀ hq]
    · rw [show u x = 1 from if_neg h0, show u (g • x) = 1 from if_neg (by rwa [hτg]), one_mul,
        mul_one]
  · have h0 : 0 < t := by linarith
    rw [hu1 (by rwa [h.height (t, y) h0]), j.left_inv (h.isProductPart.mem_source (p := (t, y)) h0)]
    simp only [hw, turnTowards, hφ1 ht, mul_one, Real.cos_int_mul_pi, Real.sin_int_mul_pi,
      zero_smul, add_zero]
    rw [← Algebra.algebraMap_eq_smul_one, map_zpow₀, map_neg, map_one]

/-- Two functions without zeros which change their signs give a twisted imaginary function of norm
one. -/
theorem exists_isTwisted_pairTwist [MulAction (Fin 2 → ℤˣ) N] {z : Fin 2 → N → ℂ}
    (hz : ∀ i, ContMDiff J 𝓘(ℝ, ℂ) ∞ (z i)) (h0 : ∀ i y, z i y ≠ 0)
    (hg : ∀ (g : Fin 2 → ℤˣ) i y, z i (g • y) = (g i : ℤ) * z i y) :
    ∃ n : N → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ n ∧ IsTwisted pairTwist n ∧
      ∀ y, (n y).re = 0 ∧ ‖n y‖ = 1 := by
  set v : N → ℍ[ℝ] := fun y => (z 1 y).re • unitI + (z 0 y).re • unitJ +
    ((z 0 y).im * (z 1 y).im) • (unitI * unitJ) with hv
  have hvs : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ v := by
    have hre : ∀ i, ContMDiff J 𝓘(ℝ) ∞ fun y => (z i y).re := fun i =>
      Complex.reCLM.contDiff.comp_contMDiff (hz i)
    have him : ∀ i, ContMDiff J 𝓘(ℝ) ∞ fun y => (z i y).im := fun i =>
      Complex.imCLM.contDiff.comp_contMDiff (hz i)
    exact (((hre 1).smul contMDiff_const).add ((hre 0).smul contMDiff_const)).add
      (((him 0).mul (him 1)).smul contMDiff_const)
  have hv' : ∀ y, (v y).re = 0 ∧ (v y).imI = (z 1 y).re ∧ (v y).imJ = (z 0 y).re ∧
      (v y).imK = (z 0 y).im * (z 1 y).im := fun y => by
    simp only [hv, Quaternion.re_add, Quaternion.re_smul, Quaternion.imI_add, Quaternion.imI_smul,
      Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imK_add, Quaternion.imK_smul,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    simp [unitI, unitJ]
  have hv0 : ∀ y, v y ≠ 0 := fun y hy => by
    obtain ⟨-, h1, h2, h3⟩ := hv' y
    rw [hy] at h1 h2 h3
    rcases mul_eq_zero.1 h3.symm with h4 | h4
    · exact h0 0 y (Complex.ext h2.symm h4)
    · exact h0 1 y (Complex.ext h1.symm h4)
  have hvg : ∀ (g : Fin 2 → ℤˣ) y, v (g • y) * pairTwist g = pairTwist g * v y := fun g y => by
    obtain ⟨h1, h2, h3, h4⟩ := hv' y
    obtain ⟨h1', h2', h3', h4'⟩ := hv' (g • y)
    rw [hg, hg] at h4'
    rw [hg] at h2' h3'
    rcases Int.units_eq_one_or (g 0) with h5 | h5 <;>
      rcases Int.units_eq_one_or (g 1) with h6 | h6 <;>
      ext <;> simp only [pairTwist, h5, h6, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, h1, h2, h3, h4, h1', h2', h3', h4'] <;>
      simp [unitI, unitJ]
  have hvn : ∀ (g : Fin 2 → ℤˣ) y, ‖v (g • y)‖ = ‖v y‖ := fun g y => by
    simpa [norm_pairTwist] using congrArg norm (hvg g y)
  have hq : ∀ g, pairTwist g ≠ 0 := fun g =>
    norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)
  refine ⟨fun y => ‖v y‖⁻¹ • v y, fun y => ?_, fun g y => ?_, fun y => ⟨?_, ?_⟩⟩
  · have h1 : ContDiffAt ℝ ∞ (fun a : ℍ[ℝ] => ‖a‖⁻¹ • a) (v y) :=
      ((contDiffAt_norm ℝ (hv0 y)).inv (norm_ne_zero_iff.2 (hv0 y))).smul contDiffAt_id
    exact h1.comp_contMDiffAt (hvs y)
  · show ‖v (g • y)‖⁻¹ • v (g • y) = pairTwist g * ‖v y‖⁻¹ • v y * (pairTwist g)⁻¹
    rw [hvn, mul_smul_comm, smul_mul_assoc, ← hvg, mul_inv_cancel_right₀ (hq g)]
  · rw [Quaternion.re_smul, (hv' y).1, smul_zero]
  · exact norm_smul_inv_norm (𝕜 := ℝ) (hv0 y)

/-- **Sections without zeros** on the covering of two functions. -/
theorem RootData.exists_isTwisted {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
    [IsManifold J ∞ W] (a : RootData (Fin 2) W) (ha : ∀ i, ContMDiff J 𝓘(ℝ, ℂ) ∞ (a.toFun i)) :
    ∃ n : a.Cover → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ n ∧ IsTwisted pairTwist n ∧
      ∀ y, (n y).re = 0 ∧ ‖n y‖ = 1 :=
  exists_isTwisted_pairTwist (fun i => RootData.contMDiff_root (ha i)) RootData.root_ne_zero
    fun _ _ _ => rfl

end FurtherProofs.PropertyP
