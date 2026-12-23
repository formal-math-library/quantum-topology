/-
Square roots of functions which differ by a factor.
-/
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Lemmas.Manifold.EquationSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots

/-!
# Changes of the equation

Two complex functions which differ by a smooth factor without zeros, or by such a factor and complex
conjugation, have the same branched double covers.

## Main results

* `FurtherProofs.Orbifold.exists_sqrt`: square roots of functions without zeros.
* `FurtherProofs.Orbifold.IsRootAt.exists_of_isConformalAt`: where one has a square root, so has
  the other one.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  {p : N → M} {f g : M → ℂ} {w : N → ℂ} {y : N} {x : M}

/-- Smooth functions without zeros have smooth square roots. -/
theorem exists_sqrt {a : M → ℂ} (ha : ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ a z)
    (h0 : a x ≠ 0) : ∃ b : M → ℂ, (∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ b z) ∧ b x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, b z ^ 2 = a z := by
  have h1 : ∀ᶠ z in 𝓝 x, a z / a x ∈ Complex.slitPlane := by
    refine (ha.self_of_nhds.continuousAt.div_const (a x)).eventually
      (Complex.isOpen_slitPlane.mem_nhds ?_)
    exact (congrArg (· ∈ Complex.slitPlane) (div_self h0)).mpr Complex.one_mem_slitPlane
  refine ⟨fun z => Complex.exp ((Complex.log (a x) + Complex.log (a z / a x)) / 2), ?_,
    Complex.exp_ne_zero _, ?_⟩
  · filter_upwards [ha, h1] with z h2 h3
    have h4 : ContDiffAt ℂ ∞
        (fun u : ℂ => Complex.exp ((Complex.log (a x) + Complex.log (u / a x)) / 2)) (a z) :=
      ((contDiffAt_const.add ((Complex.contDiffAt_log h3).comp (a z)
        (contDiffAt_id.div_const _))).div_const 2).cexp
    exact (h4.restrict_scalars ℝ).contMDiffAt.comp z h2
  · filter_upwards [h1] with z h3
    have h4 : a z / a x ≠ 0 := Complex.slitPlane_ne_zero h3
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_add,
      Complex.exp_log h0, Complex.exp_log h4, mul_div_cancel₀ _ h0]

/-- Local diffeomorphisms are branched double covers off the zeros. -/
theorem exists_isRootAt_of_ne_zero (hp : IsLocalDiffeomorphAt I J ∞ p y)
    (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x) (h0 : f (p y) ≠ 0) :
    ∃ w, IsRootAt I J p f w y := by
  obtain ⟨b, hb, -, hbf⟩ := exists_sqrt hf h0
  have h1 := eventually_contMDiffAt_of_isLocalDiffeomorphAt hp
  have hc := hp.contMDiffAt.continuousAt
  refine ⟨b ∘ p, h1, ?_, hc.eventually hbf, fun v hv _ =>
    (hp.mfderivToContinuousLinearEquiv (by simp)).injective (hv.trans (map_zero _).symm)⟩
  filter_upwards [h1, hc.eventually hb] with u h2 h3 using h3.comp u h2

/-- A square root of `f ∘ p` gives one of `g ∘ p`, up to a linear map of the plane. -/
private theorem IsRootAt.mul (h : IsRootAt I J p f w y) {b : M → ℂ}
    (hb : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ b x) (hb0 : b (p y) ≠ 0) (A : ℂ ≃L[ℝ] ℂ)
    (hg : ∀ᶠ z in 𝓝 y, (b (p z) * A (w z)) ^ 2 = g (p z)) :
    IsRootAt I J p g (fun z => b (p z) * A (w z)) y where
  eventually_contMDiffAt_proj := h.eventually_contMDiffAt_proj
  eventually_contMDiffAt := by
    have h1 := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.eventually hb
    filter_upwards [h1, h.eventually_contMDiffAt_proj, h.eventually_contMDiffAt] with z h2 h3 h4
    exact contDiff_mul.contMDiff.contMDiffAt.comp z
      ((h2.comp z h3).prodMk_space (A.contDiff.contMDiff.contMDiffAt.comp z h4))
  eventually_sq := hg
  eq_zero v hv hv' := by
    refine h.eq_zero v hv ?_
    have hp := h.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
    have h1 := (hb.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.comp y hp.hasMFDerivAt
    have h2 : HasMFDerivAt I 𝓘(ℝ, ℂ) (A ∘ w) y _ := A.hasFDerivAt.hasMFDerivAt.comp y
      (h.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (congrArg (fun D : E →L[ℝ] ℂ => D v) (h1.mul h2).mfderiv).symm.trans hv'
    obtain ⟨c, hc⟩ : ∃ c : ℂ, mfderiv I 𝓘(ℝ, ℂ) w y v = c := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : ℂ, mfderiv J 𝓘(ℝ, ℂ) b (p y) (mfderiv I J p y v) = d := ⟨_, rfl⟩
    have h4 : d = 0 :=
      hd.symm.trans ((congrArg (mfderiv J 𝓘(ℝ, ℂ) b (p y)) hv).trans (map_zero _))
    have h5 : b (p y) * A c + A (w y) * d = 0 := by
      rw [← hd, ← hc]
      exact h3
    rw [h4, mul_zero, add_zero] at h5
    rw [hc]
    exact A.injective (((mul_eq_zero.1 h5).resolve_left hb0).trans (map_zero A).symm)

/-- **Functions which differ by a factor** have square roots on the same double covers. -/
theorem IsRootAt.exists_of_isConformalAt (h : IsRootAt I J p f w y)
    (hgf : IsConformalAt J g f (p y)) : ∃ w', IsRootAt I J p g w' y := by
  obtain ⟨a, ha, ha0, hg⟩ := hgf
  obtain ⟨b, hb, hb0, hba⟩ := exists_sqrt ha ha0
  have hp := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt
  obtain hg | hg := hg
  · refine ⟨_, h.mul hb hb0 (.refl ℝ ℂ) ?_⟩
    filter_upwards [h.eventually_sq, hp.eventually hg, hp.eventually hba] with z h1 h2 h3
    rw [mul_pow, h2, h3, ← h1]
    rfl
  · refine ⟨_, h.mul hb hb0 Complex.conjCLE ?_⟩
    filter_upwards [h.eventually_sq, hp.eventually hg, hp.eventually hba] with z h1 h2 h3
    rw [mul_pow, h2, h3, ← h1, map_pow]
    rfl

end FurtherProofs.Orbifold
