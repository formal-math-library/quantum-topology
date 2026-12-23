/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.BridgeArc.Patch
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lifting an arc of a knot over its projection, with stalls

Let the projection of an arc `[s, t]` of a knot `K` of `ℝ³` to the plane of the coordinates `0`
and `2` be injective and regular and miss the projection of the rest of the knot.  Then the arc
may be moved freely over its projection: for a non-decreasing change of parameter `φ` of the arc
and a lift `h` in the direction of the coordinate `1`, both trivial near the ends of the arc,
the knot is isotopic to the knot whose arc is `τ ↦ K (φ τ) + h τ • e₁`, provided the lift moves
wherever the change of parameter stalls (`Knot.BridgeArc.exists_isotopic_lift`).  The stalls
produce vertical collars.

The isotopy is the family `τ ↦ K ((1 - u) τ + u φ τ) + u h τ • e₁` of arcs, through
`Knot.BridgeArc.exists_isotopic_patch`: its projection is that of the arc of `K`, run through
by a change of parameter which is strictly increasing for `u < 1`.
-/

open Set

open scoped Manifold ContDiff

namespace Knot

namespace BridgeArc

/-- **Lift with stalls.**  An arc `[s, t]` of a knot whose projection to the plane of the
coordinates `0` and `2` is injective, regular and misses the projection of the rest of the knot
is replaced by `τ ↦ K (φ τ) + h τ • e₁`: `φ` is a non-decreasing change of parameter of the
arc, the identity near both ends, the lift `h` vanishes near both ends, and where `φ` stalls the
lift has non-zero derivative. -/
theorem exists_isotopic_lift
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {s t : ℝ}
    (hst : s < t) (hts : t < s + 2 * Real.pi)
    (hinj : ∀ σ ∈ Icc s t, ∀ σ' ∈ Icc s t, K 0 σ 0 = K 0 σ' 0 → K 0 σ 2 = K 0 σ' 2 → σ = σ')
    (hreg : ∀ σ ∈ Icc s t, deriv (fun τ => K 0 τ 0) σ = 0 → deriv (fun τ => K 0 τ 2) σ ≠ 0)
    (hrest : ∀ σ ∈ Icc s t, ∀ τ ∈ Ioo t (s + 2 * Real.pi), K 0 σ 0 = K 0 τ 0 →
      K 0 σ 2 ≠ K 0 τ 2)
    {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h)
    (hφmono : ∀ τ ∈ Icc s t, 0 ≤ deriv φ τ) {η : ℝ} (hη : 0 < η)
    (hφs : ∀ τ ∈ Ico s (s + η), φ τ = τ) (hφt : ∀ τ ∈ Ioc (t - η) t, φ τ = τ)
    (hhs : ∀ τ ∈ Ico s (s + η), h τ = 0) (hht : ∀ τ ∈ Ioc (t - η) t, h τ = 0)
    (hstall : ∀ τ ∈ Icc s t, deriv φ τ = 0 → deriv h τ ≠ 0) :
    ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧
      (∀ τ ∈ Icc s t, K' 0 τ = K 0 (φ τ) + h τ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∧
      ∀ τ ∈ Icc t (s + 2 * Real.pi), K' 0 τ = K 0 τ := by
  have hK : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  -- the change of parameter keeps the arc
  have hmonoOn : MonotoneOn φ (Icc s t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s t) hφ.continuous.continuousOn
      (hφ.differentiable (by simp)).differentiableOn
      (fun x hx => hφmono x (interior_subset hx))
  have hφs' : φ s = s := hφs s ⟨le_rfl, by linarith⟩
  have hφt' : φ t = t := hφt t ⟨by linarith, le_rfl⟩
  have hφmem : ∀ τ ∈ Icc s t, φ τ ∈ Icc s t := by
    intro τ hτ
    constructor
    · rw [← hφs']
      exact hmonoOn ⟨le_rfl, hst.le⟩ hτ hτ.1
    · rw [← hφt']
      exact hmonoOn hτ ⟨hst.le, le_rfl⟩ hτ.2
  set p : ℝ → ℝ → ℝ := fun u τ => (1 - u) * τ + u * φ τ with hpdef
  have hpmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc s t, p u τ ∈ Icc s t := by
    intro u hu τ hτ
    have h1 := hφmem τ hτ
    simp only [hpdef]
    constructor
    · nlinarith [hu.1, hu.2, hτ.1, h1.1]
    · nlinarith [hu.1, hu.2, hτ.2, h1.2]
  set A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u τ =>
    K 0 (p u τ) + (u * h τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hAdef
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2 := by
    simp only [hAdef, hpdef]
    fun_prop
  have hA0 : ∀ u τ, A u τ 0 = K 0 (p u τ) 0 := by
    intro u τ
    simp [hAdef]
  have hA2 : ∀ u τ, A u τ 2 = K 0 (p u τ) 2 := by
    intro u τ
    simp [hAdef]
  have hA1 : ∀ u τ, A u τ 1 = K 0 (p u τ) 1 + u * h τ := by
    intro u τ
    simp [hAdef]
  -- two parameters of the arc with the same point
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc s t, ∀ τ' ∈ Icc s t, τ < τ' → A u τ ≠ A u τ' := by
    intro u hu τ hτ τ' hτ' hlt he
    have e0 : K 0 (p u τ) 0 = K 0 (p u τ') 0 := by rw [← hA0, ← hA0, he]
    have e2 : K 0 (p u τ) 2 = K 0 (p u τ') 2 := by rw [← hA2, ← hA2, he]
    have hp := hinj _ (hpmem u hu τ hτ) _ (hpmem u hu τ' hτ') e0 e2
    have hle : φ τ ≤ φ τ' := hmonoOn hτ hτ' hlt.le
    have hsum : (1 - u) * (τ' - τ) + u * (φ τ' - φ τ) = 0 := by
      simp only [hpdef] at hp
      linarith
    have h1 : 0 ≤ (1 - u) * (τ' - τ) := mul_nonneg (by linarith [hu.2]) (by linarith)
    have h2 : 0 ≤ u * (φ τ' - φ τ) := mul_nonneg hu.1 (by linarith)
    have h3 : (1 - u) * (τ' - τ) = 0 := by linarith
    have hu1 : u = 1 := by
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · linarith
    have hφeq : φ τ' = φ τ := by
      have h4 : u * (φ τ' - φ τ) = 0 := by linarith
      rw [hu1, one_mul] at h4
      linarith
    have e1 : h τ = h τ' := by
      have e := hA1 u τ
      rw [he, hA1 u τ', hp, hu1, one_mul, one_mul] at e
      linarith
    obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hlt hh.continuous.continuousOn e1
    have hξmem : ξ ∈ Icc s t := ⟨by linarith [hτ.1, hξ.1], by linarith [hτ'.2, hξ.2]⟩
    refine hstall ξ hξmem ?_ hξ0
    have hev : φ =ᶠ[nhds ξ] fun _ => φ τ := by
      filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with σ hσ
      have hσmem : σ ∈ Icc s t := ⟨by linarith [hτ.1, hσ.1], by linarith [hτ'.2, hσ.2]⟩
      have h5 : φ τ ≤ φ σ := hmonoOn hτ hσmem hσ.1.le
      have h6 : φ σ ≤ φ τ' := hmonoOn hσmem hτ' hσ.2.le
      linarith
    rw [hev.deriv_eq, deriv_const]
  refine exists_isotopic_patch K hst hts A hA hη (fun u τ hτ => ?_) (fun u τ hτ => ?_)
    (fun τ _ => ?_) (fun u hu τ hτ hd0 => ?_) (fun u hu τ hτ τ' hτ' he => ?_)
    (fun u hu τ hτ τ' hτ' he => ?_) |>.imp fun K' hK' => ⟨hK'.1, fun τ hτ => ?_, hK'.2.2⟩
  · simp only [hAdef, hpdef, hφs τ hτ, hhs τ hτ, mul_zero, zero_smul, add_zero]
    congr 1
    ring
  · simp only [hAdef, hpdef, hφt τ hτ, hht τ hτ, mul_zero, zero_smul, add_zero]
    congr 1
    ring
  · simp [hAdef, hpdef]
  · -- regularity
    have hKd : HasDerivAt (K 0) (deriv (K 0) (p u τ)) (p u τ) :=
      (hK.differentiable (by simp) _).hasDerivAt
    have hφd : HasDerivAt φ (deriv φ τ) τ := (hφ.differentiable (by simp) τ).hasDerivAt
    have hhd : HasDerivAt h (deriv h τ) τ := (hh.differentiable (by simp) τ).hasDerivAt
    have hpd : HasDerivAt (p u) ((1 - u) * 1 + u * deriv φ τ) τ :=
      ((hasDerivAt_id τ).const_mul (1 - u)).add (hφd.const_mul u)
    have hAd : HasDerivAt (A u) (((1 - u) * 1 + u * deriv φ τ) • deriv (K 0) (p u τ) +
        (u * deriv h τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) τ :=
      (hKd.scomp τ hpd).add ((hhd.const_mul u).smul_const _)
    rw [hAd.deriv] at hd0
    have hc := hasDerivAt_euclidean_iff.1 hKd
    have c0 : ((1 - u) * 1 + u * deriv φ τ) * deriv (fun x => K 0 x 0) (p u τ) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hd0
      simpa [(hc 0).deriv] using this
    have c2 : ((1 - u) * 1 + u * deriv φ τ) * deriv (fun x => K 0 x 2) (p u τ) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hd0
      simpa [(hc 2).deriv] using this
    have c1 : ((1 - u) * 1 + u * deriv φ τ) * deriv (fun x => K 0 x 1) (p u τ) +
        u * deriv h τ = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hd0
      simpa [(hc 1).deriv] using this
    by_cases hp0 : (1 - u) * 1 + u * deriv φ τ = 0
    · have h1 : 0 ≤ u * deriv φ τ := mul_nonneg hu.1 (hφmono τ hτ)
      have hu1 : u = 1 := by linarith [hu.2]
      have hφ0 : deriv φ τ = 0 := by
        rw [hu1] at hp0
        linarith
      rw [hp0, zero_mul, zero_add, hu1, one_mul] at c1
      exact hstall τ hτ hφ0 c1
    · exact hreg _ (hpmem u hu τ hτ) ((mul_eq_zero.1 c0).resolve_left hp0)
        ((mul_eq_zero.1 c2).resolve_left hp0)
  · -- injectivity
    rcases lt_trichotomy τ τ' with hlt | heq | hlt
    · exact absurd he (key u hu τ hτ τ' hτ' hlt)
    · exact heq
    · exact absurd he.symm (key u hu τ' hτ' τ hτ hlt)
  · -- the rest of the knot
    have e0 : K 0 (p u τ) 0 = K 0 τ' 0 := by rw [← hA0, he]
    have e2 : K 0 (p u τ) 2 = K 0 τ' 2 := by rw [← hA2, he]
    exact hrest _ (hpmem u hu τ hτ) τ' hτ' e0 e2
  · rw [hK'.2.1 τ hτ]
    simp [hAdef, hpdef]

end BridgeArc

end Knot
