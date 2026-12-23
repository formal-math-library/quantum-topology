/-
Isotopies of links in the 3-sphere from families of curves in four-space that avoid the origin.
-/
import Canon.Lemmas.Knot.SphereCurveFamily

/-!
# Isotopies in the 3-sphere from families of rays

A closed curve in `ℝ⁴` that avoids the origin projects radially to a closed curve on the unit
sphere.  The projection has non-zero velocity where the velocity of the curve is not a multiple of
its position, and two points have the same projection exactly when one is a positive multiple of
the other.  So a jointly smooth family of such curves gives an isotopy of links of the 3-sphere
without any computation with the norms.

## Main results

* `Knot.Link.exists_isotopic_of_rayFamily`: a jointly smooth family of closed curves in `ℝ⁴`
  whose members for parameters in `[0, 1]` avoid the origin, are nowhere tangent to the rays from
  the origin, and meet each ray at most once gives an isotopy from a link that is the radial
  projection of the member at `0` to the link that is the radial projection of the member at
  `1`.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- A jointly smooth family `v u` of closed curves in `ℝ⁴` carries the link `L`, given by
positive multiples of the curves at `u = 0`, by an isotopy to the link of the 3-sphere that is
the radial projection of the curves at `u = 1`, provided that for every `u` in `[0, 1]` the
curves avoid the origin, are periodic, have at no point a velocity that is a multiple of the
position (so no coordinatewise equation `v' = μ v` holds), and two points of the curves are
positive multiples of each other only if they are the same point of the same curve. -/
theorem exists_isotopic_of_rayFamily
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (v : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 4))
    (hv : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => v p.1 i p.2)
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, v u i t ≠ 0)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (v u i) (2 * Real.pi))
    (hvel : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t (μ : ℝ),
      ∃ k, deriv (fun τ => v u i τ k) t ≠ μ * v u i t k)
    (hself : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i s t (c : ℝ), 0 < c → v u i s = c • v u i t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i < j → ∀ s t (c : ℝ), 0 < c →
      v u i s ≠ c • v u j t)
    (h0 : ∀ i t, ∃ c : ℝ, 0 < c ∧ (L i t : EuclideanSpace ℝ (Fin 4)) = c • v 0 i t) :
    ∃ L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      (∀ i t, (L' i t : EuclideanSpace ℝ (Fin 4)) = ‖v 1 i t‖⁻¹ • v 1 i t) ∧ L.IsotopicB L' := by
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set w : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 4) := fun u => v (Real.smoothTransition u)
    with hw
  have hwne : ∀ u i t, w u i t ≠ 0 := fun u i t => hne _ (hφ u) i t
  have hnorm : ∀ u i t, 0 < ‖w u i t‖ := fun u i t => norm_pos_iff.2 (hwne u i t)
  have hwj : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 i p.2 := by
    intro i
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hv i).comp h
  have hwc : ∀ u i, ContDiff ℝ ∞ (w u i) := by
    intro u i
    have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    exact (hwj i).comp h
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 4) := fun u i t => ‖w u i t‖⁻¹ • w u i t
    with hΓ
  have hΓj : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := fun i =>
    (((hwj i).norm ℝ fun p => hwne p.1 i p.2).inv fun p => (hnorm p.1 i p.2).ne').smul (hwj i)
  have hΓc : ∀ u i, ContDiff ℝ ∞ (Γ u i) := fun u i =>
    (((hwc u i).norm ℝ fun τ => hwne u i τ).inv fun τ => (hnorm u i τ).ne').smul (hwc u i)
  have hΓmem : ∀ u i t, Γ u i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro u i t
    show ‖w u i t‖⁻¹ • w u i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hnorm u i t).ne']
  have hΓper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := by
    intro u i t
    have h : w u i (t + 2 * Real.pi) = w u i t := hper _ (hφ u) i t
    show ‖w u i (t + 2 * Real.pi)‖⁻¹ • w u i (t + 2 * Real.pi) = ‖w u i t‖⁻¹ • w u i t
    rw [h]
  have hΓderiv : ∀ u i t, deriv (Γ u i) t ≠ 0 := by
    intro u i t e
    have hd : HasDerivAt (w u i) (deriv (w u i) t) t :=
      ((hwc u i).differentiable (by simp) t).hasDerivAt
    have hn : HasDerivAt (fun τ => ‖w u i τ‖⁻¹) (deriv (fun τ => ‖w u i τ‖⁻¹) t) t := by
      have h : ContDiff ℝ ∞ fun τ => ‖w u i τ‖⁻¹ :=
        ((hwc u i).norm ℝ fun τ => hwne u i τ).inv fun τ => (hnorm u i τ).ne'
      exact (h.differentiable (by simp) t).hasDerivAt
    have hs : HasDerivAt (Γ u i)
        (‖w u i t‖⁻¹ • deriv (w u i) t + deriv (fun τ => ‖w u i τ‖⁻¹) t • w u i t) t :=
      hn.smul hd
    rw [hs.deriv] at e
    set d := deriv (fun τ => ‖w u i τ‖⁻¹) t with hd'
    have e' : deriv (w u i) t = (-(d * ‖w u i t‖)) • w u i t := by
      have h2 : ‖w u i t‖⁻¹ • deriv (w u i) t = -(d • w u i t) := eq_neg_of_add_eq_zero_left e
      have h3 := congrArg (fun x => ‖w u i t‖ • x) h2
      simp only [smul_smul, mul_inv_cancel₀ (hnorm u i t).ne', one_smul, smul_neg] at h3
      rw [h3, neg_smul, mul_comm]
    obtain ⟨k, hk⟩ := hvel _ (hφ u) i t (-(d * ‖w u i t‖))
    apply hk
    have hk' : HasDerivAt (fun τ => w u i τ k) (deriv (w u i) t k) t :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
    rw [show (fun τ => v (Real.smoothTransition u) i τ k) = fun τ => w u i τ k from rfl,
      hk'.deriv, e']
    rfl
  have hΓinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u i j s t e
    obtain ⟨c, hc, e'⟩ : ∃ c : ℝ, 0 < c ∧ w u i s = c • w u j t := by
      refine ⟨‖w u i s‖ * ‖w u j t‖⁻¹, mul_pos (hnorm u i s) (inv_pos.2 (hnorm u j t)), ?_⟩
      have e₀ : ‖w u i s‖⁻¹ • w u i s = ‖w u j t‖⁻¹ • w u j t := e
      have h3 := congrArg (fun x => ‖w u i s‖ • x) e₀
      simp only [smul_smul, mul_inv_cancel₀ (hnorm u i s).ne', one_smul] at h3
      exact h3
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd e' (hdisj _ (hφ u) i j hij s t _ hc)
    · subst hij
      exact ⟨rfl, hself _ (hφ u) i s t _ hc e'⟩
    · have e'' : w u j t = c⁻¹ • w u i s := by
        rw [e', smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      exact absurd e'' (hdisj _ (hφ u) j i hij t s _ (inv_pos.2 hc))
  refine ⟨ofSphereCurve (Γ 1) (hΓc 1) (hΓmem 1) (hΓper 1) (hΓderiv 1) (hΓinj 1), fun i t => ?_,
    isotopic_of_sphereCurveFamily L _ Γ hΓj (fun u _ => hΓmem u) (fun u _ => hΓper u)
      (fun u _ => hΓderiv u) (fun u _ => hΓinj u) (fun i t => ?_) fun i t => rfl⟩
  · show ‖v (Real.smoothTransition 1) i t‖⁻¹ • v (Real.smoothTransition 1) i t = _
    rw [Real.smoothTransition.one]
  · obtain ⟨c, hc, e⟩ := h0 i t
    show ‖v (Real.smoothTransition 0) i t‖⁻¹ • v (Real.smoothTransition 0) i t = _
    rw [Real.smoothTransition.zero]
    have hy : ‖(L i t : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 (L i t).2
    have hx : v 0 i t ≠ 0 := by
      intro h
      rw [e, h, smul_zero, norm_zero] at hy
      exact zero_ne_one hy
    have h : c * ‖v 0 i t‖ = 1 := by
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hy
      exact hy
    rw [e, eq_inv_of_mul_eq_one_left h]

end Link

end Knot
