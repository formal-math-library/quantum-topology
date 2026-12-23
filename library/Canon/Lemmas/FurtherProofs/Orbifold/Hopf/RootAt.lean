/-
The branched double cover of one of the two functions of a Hopf map.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Regular

/-!
# The square root of one of two functions

Where one of the functions of a Hopf map does not vanish, the orbifold is the double cover which is
branched along the zeros of the other one.

## Main result

* `FurtherProofs.Orbifold.IsHopfSpace.exists_isRootAt_of_ne_zero`
-/

open scoped Manifold ContDiff
open Function

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [OrbifoldSpace I M] {ψ : M → ℂ × ℂ}

/-- Where one of the functions is not zero, the root of the other one is a coordinate. -/
theorem IsHopfSpace.exists_isRootAt_of_ne_zero (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ)
    {c c' : ℂ × ℂ →L[ℝ] ℂ} (hc : ∀ p : ℂ × ℂ, c (p.1 ^ 2, p.2 ^ 2) = c p ^ 2)
    (hc' : ∀ p : ℂ × ℂ, c' (p.1 ^ 2, p.2 ^ 2) = c' p ^ 2)
    (hm : ∀ p q : ℂ × ℂ, c' (2 * p.1 * q.1, 2 * p.2 * q.2) = 2 * c' p * c' q)
    (h0 : ∀ p, c p = 0 → c' p = 0 → p = 0) {y : Cover I M} (hy : c' (ψ (proj y)) ≠ 0) :
    ∃ r, IsRootAt I I proj (fun x => c (ψ x)) r y := by
  obtain ⟨W, r, hyW, hr, hi⟩ := h.exists_isRoot y
  have hs {z} (hz : z ∈ W) : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ r z :=
    hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz)
  refine ⟨fun z => c (r z), .of_forall h.contMDiff_proj, ?_, ?_, fun v hv hv' => ?_⟩
  · filter_upwards [hr.isOpen.mem_nhds hyW] with z hz
    exact c.contDiff.contMDiff.contMDiffAt.comp z (hs hz)
  · filter_upwards [hr.isOpen.mem_nhds hyW] with z hz
    rw [← hr.sq_eq hz, hc]
  · have hp := h.contMDiff_proj.mdifferentiableAt (x := y) (by simp)
    have hd := (hs hyW).mdifferentiableAt (by simp)
    have h1 := hr.mfderiv_mul hyW v
    rw [mfderiv_comp y (hψ.contMDiff.mdifferentiableAt (by simp)) hp,
      ContinuousLinearMap.comp_apply, hv, map_zero] at h1
    have h2 : c' (r y) ≠ 0 := fun h3 => hy (by rw [← hr.sq_eq hyW, hc', h3, zero_pow two_ne_zero])
    have h3 : c (mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v) = 0 :=
      (DFunLike.congr_fun (c.hasFDerivAt.hasMFDerivAt.comp y hd.hasMFDerivAt).mfderiv v).symm.trans
        hv'
    have h4 : c' (mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v) = 0 :=
      (mul_eq_zero.1 ((hm _ _).symm.trans ((congrArg c' h1).trans (map_zero c')))).resolve_left
        (mul_ne_zero two_ne_zero h2)
    refine (injective_iff_map_eq_zero _).1 (hi y hyW) v ?_
    exact (congrArg (fun L : E →L[ℝ] E × ℂ × ℂ => L v) (mfderiv_prodMk hp hd)).trans
      (Prod.ext hv (h0 _ h3 h4))

end FurtherProofs.Orbifold
