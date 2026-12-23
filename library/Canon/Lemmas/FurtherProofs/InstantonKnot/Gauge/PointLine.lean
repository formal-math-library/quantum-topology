/-
Complex lines over a surface which are dual to finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Lines which are dual to points

Finitely many points of a surface are the simple poles of a function.  Its graph is a field of
complex lines which is dual to these points.

## Main result

* `FurtherProofs.InstantonKnot.exists_isLineOf_finset`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

private theorem contMDiffAt_mul {f g : M → ℂ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y * g y) x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt (hf.prodMk_space hg)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] (L : E ≃L[ℝ] ℂ)
include L

/-- A function with one simple pole. -/
private theorem exists_pole (x : M) : ∃ f z : M → ℂ, (∀ y ≠ x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) ∧
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ z x ∧ z x = 0 ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) z x) ∧
      ∀ᶠ y in 𝓝 x, y ≠ x → z y ≠ 0 ∧ f y = (z y)⁻¹ := by
  let χ : SmoothBumpFunction I x := Classical.arbitrary _
  have hL : ContDiff ℝ ∞ fun v => L (v - extChartAt I x x) :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  let z (y : M) : ℂ := L (extChartAt I x y - extChartAt I x x)
  have hz {y} (hy : y ∈ (chartAt H x).source) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ z y :=
    hL.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy)
  have hz0 {y} (hy : y ∈ (chartAt H x).source) (hxy : y ≠ x) : z y ≠ 0 := fun h =>
    hxy ((extChartAt I x).injOn (by rwa [extChartAt_source]) (mem_extChartAt_source x)
      (sub_eq_zero.1 (L.map_eq_zero_iff.1 h)))
  refine ⟨fun y => (χ y : ℂ) * (z y)⁻¹, z, fun y hy => ?_, hz (mem_chart_source H x), by simp [z],
    ?_, ?_⟩
  · by_cases h : y ∈ (chartAt H x).source
    · exact contMDiffAt_mul (Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff).contMDiffAt
        ((contDiffAt_inv ℝ (hz0 h hy)).contMDiffAt.comp y (hz h))
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
        fun h' => h (χ.tsupport_subset_chartAt_source h')] with y' hy'
      simp [image_eq_zero_of_notMem_tsupport hy']
  · have h1 : HasMFDerivAt I 𝓘(ℝ, ℂ) z x ((L : E →L[ℝ] ℂ).comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x)) :=
      (L.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).hasMFDerivAt.comp x
        (mdifferentiableAt_extChartAt (mem_chart_source H x)).hasMFDerivAt
    rw [h1.mfderiv, mfderiv_extChartAt_self]
    exact L.surjective
  · filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x), χ.eventuallyEq_one]
      with y hy h1 hxy
    exact ⟨hz0 hy hxy, by simp [h1]⟩

/-- **Dual lines of points** of a surface. -/
theorem exists_isLineOf_finset (P : Finset M) :
    ∃ Q : M → Matrix (Fin 2) (Fin 2) ℂ, IsLineOf I (P : Set M) Q := by
  classical
  choose f z hf hz hz0 hzs hfz using exists_pole (I := I) (M := M) L
  have hsum {s : Finset M} {y : M} (hy : y ∉ s) :
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => ∑ x ∈ s, f x y) y :=
    contMDiffAt_finsetSum fun x hx => hf x y fun h => hy (h ▸ hx)
  have hP {s : Finset M} {y : M} (hy : y ∉ s) : ∀ᶠ y' in 𝓝 y, y' ∉ s :=
    s.finite_toSet.isClosed.isOpen_compl.mem_nhds hy
  refine ⟨fun y => if y ∈ P then pairLine (0, 1) else pairLine (1, ∑ x ∈ P, f x y),
    isLineOf_of_eventuallyEq (fun y hy => ⟨_, hsum hy, (hP hy).mono fun y' h => if_neg h⟩)
      fun x hx => ?_⟩
  have hx : x ∈ P := hx
  let r (y : M) : ℂ := ∑ x ∈ P.erase x, f x y
  have hr : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ r x := hsum (Finset.notMem_erase x P)
  have h1 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => 1 + z x y * r y) x :=
    contMDiffAt_const.add (contMDiffAt_mul (hz x) hr)
  have h2 : 1 + z x x * r x ≠ 0 := by simp [hz0]
  have h3 := (contDiffAt_inv ℝ h2).contMDiffAt.comp x h1
  refine ⟨fun y => z x y * (1 + z x y * r y)⁻¹, contMDiffAt_mul (hz x) h3, by simp [hz0],
    surjective_mfderiv_mul ((hz x).mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))
      (hz0 x) (inv_ne_zero h2) (hzs x), ?_⟩
  filter_upwards [hP (Finset.notMem_erase x P), hfz x, h1.continuousAt.eventually_ne h2]
    with y hy hfy hy0
  rcases eq_or_ne y x with rfl | hxy
  · simp [hx, hz0]
  · obtain ⟨h4, h5⟩ := hfy hxy
    have h6 : y ∉ P := fun h => hy (Finset.mem_erase.2 ⟨hxy, h⟩)
    rw [if_neg h6, ← Finset.add_sum_erase P _ hx, h5,
      ← pairLine_smul (mul_ne_zero h4 (inv_ne_zero hy0)) (1, _)]
    refine congrArg pairLine (Prod.ext (mul_one _) ?_)
    show z x y * (1 + z x y * r y)⁻¹ * ((z x y)⁻¹ + r y) = 1
    field_simp

end FurtherProofs.InstantonKnot
