/-
The regular part of the orbifold of two complex functions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space

/-!
# The regular part of the orbifold of a Hopf map

The orbifold of two complex functions on a manifold is this manifold, with the square roots of the
functions as further smooth functions.  Where the functions are not zero, nothing has changed.

## Main results

* `FurtherProofs.Orbifold.IsRoot.mfderiv_mul`: the derivative of the square roots.
* `FurtherProofs.Orbifold.IsHopfSpace.contMDiff_val`,
  `FurtherProofs.Orbifold.IsHopfSpace.injective_mfderiv_val`: the regular part is immersed in the
  manifold.
-/

open scoped Manifold ContDiff Topology
open Function Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {ψ : M → ℂ × ℂ} {W : Set (Cover I M)} {r : Cover I M → ℂ × ℂ}
  {y : Cover I M}

/-- **The derivative of the square roots.** -/
theorem IsRoot.mfderiv_mul (hr : IsRoot I ψ W r) (hy : y ∈ W) (v : TangentSpace I y) :
    (2 * (r y).1 * (mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v).1, 2 * (r y).2 * (mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v).2) =
      mfderiv I 𝓘(ℝ, ℂ × ℂ) (ψ ∘ proj) y v := by
  have h0 : HasFDerivAt (𝕜 := ℝ) (fun p : ℂ × ℂ => (p.1 ^ 2, p.2 ^ 2))
      (((2 * (r y).1) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((2 * (r y).2) • ContinuousLinearMap.snd ℝ ℂ ℂ)) (r y) := by
    simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (p := r y)).pow 2).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := r y)).pow 2)
  have h1 := h0.hasMFDerivAt.comp y ((hr.contMDiffOn.contMDiffAt
    (hr.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℂ × ℂ => L v) (h1.congr_of_eventuallyEq
    (eventually_of_mem (hr.isOpen.mem_nhds hy) fun z hz => (hr.sq_eq hz).symm)).mfderiv.symm

variable [ChartedSpace H M]

/-- Near the regular points the projection is a local diffeomorphism. -/
theorem IsHopfSpace.injective_mfderiv_proj (h : IsHopfSpace I ψ)
    (hψ : ContMDiff I 𝓘(ℝ, ℂ × ℂ) ∞ ψ) (hy : y ∈ regular) :
    Injective (mfderiv I I (proj : Cover I M → M) y) := by
  obtain ⟨W, r, hyW, hr, hi⟩ := h.exists_isRoot y
  have hp := h.contMDiff_proj.mdifferentiableAt (x := y) (by simp)
  have hd := (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hyW)).mdifferentiableAt (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => hi y hyW ?_
  have h1 := hr.mfderiv_mul hyW v
  rw [mfderiv_comp y (hψ.mdifferentiableAt (by simp)) hp, ContinuousLinearMap.comp_apply, hv,
    map_zero] at h1
  have h2 := h.mem_regular_iff.1 hy
  rw [← hr.sq_eq hyW] at h2
  have h3 : mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v = 0 := Prod.ext
    ((mul_eq_zero.1 (congrArg Prod.fst h1)).resolve_left (by simpa using h2.1))
    ((mul_eq_zero.1 (congrArg Prod.snd h1)).resolve_left (by simpa using h2.2))
  exact (congrArg (fun L : E →L[ℝ] E × ℂ × ℂ => L v) (mfderiv_prodMk hp hd)).trans
    ((Prod.ext hv h3).trans (map_zero _).symm)

/-- The inclusion of the regular part is smooth. -/
theorem IsHopfSpace.contMDiff_val (h : IsHopfSpace I ψ) :
    ContMDiff I I ∞ (val : RegularPart I M → M) := fun x => by
  have hx := mem_source_sheetAt x
  refine ((h.contMDiff_proj _).comp x ((isSheet_sheetAt x).contMDiffOn.contMDiffAt
    ((sheetAt x).open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
  filter_upwards [(sheetAt x).open_source.mem_nhds hx] with z hz
  exact (isSheet_sheetAt x z hz).symm

/-- The derivative of the inclusion of the regular part. -/
theorem IsHopfSpace.mfderiv_val (h : IsHopfSpace I ψ) (x : RegularPart I M) (v : TangentSpace I x) :
    mfderiv I I val x v = mfderiv I I (proj : Cover I M → M) (lift x.1) v := by
  have hx := mem_source_sheetAt x
  have h1 : (val : RegularPart I M → M) =ᶠ[𝓝 x] proj ∘ sheetAt x :=
    eventually_of_mem ((sheetAt x).open_source.mem_nhds hx)
      fun z hz => (isSheet_sheetAt x z hz).symm
  rw [h1.mfderiv_eq, mfderiv_comp x (h.contMDiff_proj.mdifferentiableAt (by simp))
    (((isSheet_sheetAt x).contMDiffOn.contMDiffAt
      ((sheetAt x).open_source.mem_nhds hx)).mdifferentiableAt (by simp)), sheetAt_self]
  exact congrArg (mfderiv I I (proj : Cover I M → M) (lift x.1)) (mfderiv_sheetAt x v)

/-- The inclusion of the regular part is a local diffeomorphism. -/
theorem IsHopfSpace.injective_mfderiv_val (h : IsHopfSpace I ψ) (hψ : ContMDiff I 𝓘(ℝ, ℂ × ℂ) ∞ ψ)
    (x : RegularPart I M) : Injective (mfderiv I I (val : RegularPart I M → M) x) :=
  fun v w hvw => h.injective_mfderiv_proj hψ x.2
    ((h.mfderiv_val x v).symm.trans (hvw.trans (h.mfderiv_val x w)))

end FurtherProofs.Orbifold
