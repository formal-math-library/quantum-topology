import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.StructuredValues
import Canon.Geometry.Manifold.EmbeddedSubmanifold.Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The tangent planes of families of submanifolds

The proofs give the tangent plane of a member of a family of submanifolds of a Euclidean space as
the orthogonal projection onto the span of the tangent cone. The official tangent plane is the span
of the velocities of the smooth curves in the submanifold. They are the same plane.

## Main results

* `Published2.Links.Submanifold.tangentPlane_eq_span_tangentConeAt`: the velocities span the same
  space as the tangent cone.
* `Published2.Links.Submanifold.toSubmodule_tangentPlane`: the tangent plane of the proofs is the
  official one.
-/

open Set Manifold
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.Submanifold

open Canon.Bordism

variable {d : ℕ} {P : Type} [TopologicalSpace P]

/-- A smooth curve in a set has its velocity in the tangent cone. -/
theorem tangentPlane_le_span_tangentConeAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Set E) (e : E) :
    (Manifold.tangentPlane 𝓘(ℝ, E) F e : Submodule ℝ E) ≤
      Submodule.span ℝ (tangentConeAt ℝ F e) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨γ, hγ, rfl, hF, rfl⟩
  have h : HasFDerivWithinAt γ (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ 0) univ 0 := by
    rw [mfderiv_eq_fderiv]
    exact (hγ.contDiff.differentiable (by simp) 0).hasFDerivAt.hasFDerivWithinAt
  refine tangentConeAt_mono ?_ (h.mapsTo_tangent_cone (x := (0 : ℝ)) (by simp : (1 : ℝ) ∈ _))
  rintro _ ⟨t, -, rfl⟩
  exact hF t

/-- The velocities of the curves in a member of a family of submanifolds span its tangent space. -/
theorem tangentPlane_eq_span_tangentConeAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set (E × P)} (hS : IsFibrewiseSubmanifold d S) {p : E × P}
    (hp : p ∈ S) :
    (Manifold.tangentPlane 𝓘(ℝ, E) {e | (e, p.2) ∈ S} p.1 : Submodule ℝ E) =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) := by
  refine le_antisymm (tangentPlane_le_span_tangentConeAt _ _) ?_
  obtain ⟨Φ, L, hpΦ, -, hsnd, hs, hs', hmem⟩ := hS p hp
  rw [(span_tangentConeAt_eq_map hp hpΦ hsnd hs hs' hmem).1]
  rintro _ ⟨v, hv, rfl⟩
  set y₀ := (Φ p).1
  set ψ : E → E := fun y ↦ (Φ.symm (y, p.2)).1
  have hΦp : Φ p = (y₀, p.2) := Prod.ext rfl (hsnd p hpΦ)
  have hopen : IsOpen {y | (y, p.2) ∈ Φ.target} :=
    Φ.open_target.preimage (Continuous.prodMk_left p.2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen y₀
    (show (y₀, p.2) ∈ Φ.target from hΦp ▸ Φ.map_source hpΦ)
  -- a curve in the chart, of bounded length
  set δ : ℝ := r / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := by positivity
  let c : ℝ → E := fun t ↦ y₀ + (δ * Real.arctan t) • v
  have hc : ContDiff ℝ ∞ c :=
    contDiff_const.add ((contDiff_const.mul Real.contDiff_arctan).smul contDiff_const)
  have hct : ∀ t, (c t, p.2) ∈ Φ.target := fun t ↦ hball <| by
    have h₁ : |Real.arctan t| < 2 := abs_lt.2 ⟨by
      linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four], by
      linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul,
      Real.norm_of_nonneg hδ.le, Real.norm_eq_abs]
    calc δ * |Real.arctan t| * ‖v‖ ≤ δ * 2 * ‖v‖ := by gcongr
      _ < δ * 2 * (‖v‖ + 1) := by gcongr; linarith
      _ = r := by simp only [δ]; field_simp
  have hcL : ∀ t, c t ∈ L := fun t ↦ L.add_mem ((hmem p hpΦ).1 hp) (L.smul_mem _ hv)
  have hψ : ∀ t, Φ.symm (c t, p.2) = (ψ (c t), p.2) := fun t ↦
    Prod.ext rfl (by rw [← hsnd _ (Φ.map_target (hct t)), Φ.right_inv (hct t)])
  have hc0 : c 0 = y₀ := by simp [c]
  have hψ0 : ψ (c 0) = p.1 := by
    simp only [ψ, hc0]
    rw [← hΦp, Φ.left_inv hpΦ]
  have hB : HasFDerivAt ψ (fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p)) (c 0) := by
    rw [hΦp, ← hc0]
    exact hs'.hasFDerivAt (hct 0)
  have hd : HasDerivAt c (δ • v) 0 := by
    have h := (((Real.hasDerivAt_arctan 0).const_mul δ).smul_const v).const_add y₀
    rwa [zero_pow two_ne_zero, add_zero, div_one, mul_one] at h
  refine (Submodule.smul_mem_iff _ hδ.ne').1 (Submodule.subset_span
    ⟨ψ ∘ c, ?_, hψ0, fun t ↦ ?_, ?_⟩)
  · exact (contDiff_iff_contDiffAt.2 fun t ↦
      (hs'.1 (c t, p.2) (hct t)).comp t hc.contDiffAt).contMDiff
  · refine (hmem (ψ (c t), p.2) ?_).2 ?_
    · rw [← hψ]
      exact Φ.map_target (hct t)
    · rw [← hψ, Φ.right_inv (hct t)]
      exact hcL t
  · have h : fderiv ℝ (ψ ∘ c) 0 1 = δ • fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p) v := by
      rw [fderiv_apply_one_eq_deriv, (hB.comp_hasDerivAt 0 hd).deriv, map_smul]
    rw [mfderiv_eq_fderiv]
    exact h

/-- **The tangent plane of a member of a family of submanifolds, as the proofs use it, is the
official tangent plane** of this submanifold of the Euclidean space. -/
theorem toSubmodule_tangentPlane {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set (E × P)} (hS : IsFibrewiseSubmanifold d S) (p : S) :
    (CobordismProgram.Smoothing.tangentPlane hS p).toSubmodule =
      Manifold.tangentPlane 𝓘(ℝ, E) {e | (e, p.1.2) ∈ S} p.1.1 :=
  (CobordismProgram.Smoothing.toSubmodule_tangentPlane hS p).trans
    (tangentPlane_eq_span_tangentConeAt hS p.2).symm

end Published2.Links.Submanifold
