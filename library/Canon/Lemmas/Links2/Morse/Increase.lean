/-
The function of a gradient-like vector field along its trajectories.
-/
import Canon.Lemmas.Links2.Morse.Trajectory
import Canon.Published2.Morse.GradientLike
import Canon.Published2.Morse.StableManifold
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Functions along the trajectories of a gradient-like field

The function of a gradient-like field grows along its trajectories. So a point of the stable
manifold of `q` has a smaller value than `q`, unless it is `q`, and a trajectory that comes from `p`
and goes to another point `q` leads to a greater value.
-/

open Filter Set Manifold
open scoped Manifold ContDiff Topology

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : M → ℝ} {ξ : ∀ x : M, TangentSpace I x} {x p q : M}

/-- A gradient-like field vanishes at the critical points of its function. -/
theorem IsGradientLike.eq_zero (h : IsGradientLike I f ξ) (hp : IsCriticalPoint I f p) :
    ξ p = 0 := by
  obtain ⟨n, k, φ, -, hφ⟩ := h.exists_chart p hp
  have hd : φ.MDifferentiable I (𝓡 n) :=
    ⟨hφ.contMDiffOn.mdifferentiableOn (by simp), hφ.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  refine hd.mfderiv_injective hφ.mem_source (((hφ.mfderiv_apply p hφ.mem_source).trans ?_).trans
    (map_zero (mfderiv I (𝓡 n) φ p)).symm)
  rw [hφ.apply_eq_zero]
  exact PiLp.ext fun i => (by simp [standardField] :
    standardField k (0 : EuclideanSpace ℝ (Fin n)) i = (0 : EuclideanSpace ℝ (Fin n)) i)

/-- The derivative of the function along its gradient-like field is nowhere negative. -/
theorem IsGradientLike.nonneg (h : IsGradientLike I f ξ) (x : M) :
    (0 : ℝ) ≤ mfderiv I 𝓘(ℝ, ℝ) f x (ξ x) := by
  by_cases hx : IsCriticalPoint I f x
  · rw [hx.2]
    exact le_rfl
  · exact (h.pos x hx).le

/-- The derivative of the function along an integral curve of its gradient-like field. -/
theorem IsGradientLike.hasDerivWithinAt (h : IsGradientLike I f ξ) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hγ : IsMIntegralCurveOn γ ξ s) (ht : t ∈ s) :
    HasDerivWithinAt (fun t => f (γ t)) (mfderiv I 𝓘(ℝ, ℝ) f (γ t) (ξ (γ t))) s t := by
  have h₁ := (h.contMDiff.mdifferentiableAt (by simp) (x := γ t)).hasMFDerivAt.comp_hasMFDerivWithinAt
    t (hγ t ht)
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℝ, L = (mfderiv I 𝓘(ℝ, ℝ) f (γ t)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (γ t))) := ⟨_, rfl⟩
  have h₂ : HasFDerivWithinAt (fun t => f (γ t)) L s t :=
    hL ▸ hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h₁
  refine h₂.hasDerivWithinAt.congr_deriv ?_
  rw [hL]
  exact congrArg (mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (one_smul ℝ (ξ (γ t)))

/-- The function does not decrease along the integral curves of its gradient-like field. -/
theorem IsGradientLike.monotoneOn (h : IsGradientLike I f ξ) {γ : ℝ → M} {s : Set ℝ}
    (hs : Convex ℝ s) (hγ : IsMIntegralCurveOn γ ξ s) : MonotoneOn (fun t => f (γ t)) s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs
    (fun _ ht => (h.hasDerivWithinAt hγ ht).continuousWithinAt)
    (fun _ ht => (h.hasDerivWithinAt hγ (interior_subset ht)).mono interior_subset)
    fun _ _ => h.nonneg _

/-- The value at a point of the stable manifold of `q` is at most the value at `q`. -/
theorem IsGradientLike.le_of_mem_stableManifold (h : IsGradientLike I f ξ)
    (hx : x ∈ stableManifold ξ q) : f x ≤ f q := by
  obtain ⟨γ, rfl, hγ, hq⟩ := hx
  exact ge_of_tendsto ((h.contMDiff.continuous.tendsto q).comp hq)
    ((eventually_ge_atTop 0).mono fun t ht =>
      h.monotoneOn (convex_Ici 0) hγ self_mem_Ici ht ht)

/-- The value at a point of the unstable manifold of `p` is at least the value at `p`. -/
theorem IsGradientLike.le_of_mem_unstableManifold (h : IsGradientLike I f ξ)
    (hx : x ∈ unstableManifold ξ p) : f p ≤ f x := by
  obtain ⟨γ, rfl, hγ, hp⟩ := hx
  exact le_of_tendsto ((h.contMDiff.continuous.tendsto p).comp hp)
    ((eventually_le_atBot 0).mono fun t ht =>
      h.monotoneOn (convex_Iic 0) hγ ht self_mem_Iic ht)

section Boundaryless

variable [CompleteSpace E] [BoundarylessManifold I M] [T2Space M]

/-- The only point of the stable manifold of `q` at which the field vanishes is `q`. -/
theorem eq_of_mem_stableManifold
    (hξ : ContMDiff I I.tangent 1 fun x => (⟨x, ξ x⟩ : TangentBundle I M)) (h0 : ξ x = 0)
    (hx : x ∈ stableManifold ξ q) : x = q := by
  obtain ⟨γ, rfl, hγ, hq⟩ := hx
  have h := eqOn_Ici_of_isMIntegralCurveOn hξ hγ ((isMIntegralCurve_const h0).isMIntegralCurveOn _)
    rfl
  have h' : Tendsto γ atTop (𝓝 (γ 0)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (h ht).symm)
  exact tendsto_nhds_unique h' hq

/-- The only point of the unstable manifold of `p` at which the field vanishes is `p`. -/
theorem eq_of_mem_unstableManifold
    (hξ : ContMDiff I I.tangent 1 fun x => (⟨x, ξ x⟩ : TangentBundle I M)) (h0 : ξ x = 0)
    (hx : x ∈ unstableManifold ξ p) : x = p := by
  obtain ⟨γ, hγ0, hγ, hp⟩ := hx
  refine eq_of_mem_stableManifold (ξ := -ξ) hξ.neg_section
    (by rw [Pi.neg_apply, h0, neg_zero]) ⟨γ ∘ (· * (-1)), by simpa using hγ0, ?_, hp.comp ?_⟩
  · have h := hγ.comp_mul (-1)
    rw [neg_smul, one_smul] at h
    exact h.mono fun t ht => by simpa using ht
  · simpa using tendsto_neg_atTop_atBot

/-- A trajectory that comes from `p` and goes to a point `q` at which the function is not greater is
constant. -/
theorem IsGradientLike.eq_of_le (h : IsGradientLike I f ξ) (hp : x ∈ unstableManifold ξ p)
    (hq : x ∈ stableManifold ξ q) (hle : f q ≤ f p) : x = p ∧ x = q := by
  have hξ := h.contMDiff_field.of_le (m := 1) (by norm_cast)
  have hpx := h.le_of_mem_unstableManifold hp
  have hx : ξ x = 0 := by
    refine h.eq_zero (not_not.1 fun hx => ?_)
    obtain ⟨γ, rfl, hγ, hlim⟩ := hq
    have hc : EqOn (fun t => f (γ t)) (fun _ => f (γ 0)) (Ici 0) := fun t ht =>
      le_antisymm ((ge_of_tendsto ((h.contMDiff.continuous.tendsto q).comp hlim)
        ((eventually_ge_atTop t).mono fun s hs => h.monotoneOn (convex_Ici 0) hγ ht
          ((mem_Ici.1 ht).trans hs) hs)).trans (hle.trans hpx))
        (h.monotoneOn (convex_Ici 0) hγ self_mem_Ici ht ht)
    have h₁ := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
      (h.hasDerivWithinAt hγ self_mem_Ici)
      ((hasDerivWithinAt_const 0 (Ici 0) (f (γ 0))).congr hc rfl)
    exact (h.pos _ hx).ne' h₁
  exact ⟨eq_of_mem_unstableManifold hξ hx hp, eq_of_mem_stableManifold hξ hx hq⟩

/-- If a trajectory of a gradient-like field comes from `p` and goes to another point `q`, then the
function is greater at `q` than at `p`. -/
theorem IsGradientLike.lt_of_mem (h : IsGradientLike I f ξ) (hp : x ∈ unstableManifold ξ p)
    (hq : x ∈ stableManifold ξ q) (hpq : p ≠ q) : f p < f q :=
  not_le.1 fun hle => hpq ((h.eq_of_le hp hq hle).1.symm.trans (h.eq_of_le hp hq hle).2)

end Boundaryless

end Published2.Morse
