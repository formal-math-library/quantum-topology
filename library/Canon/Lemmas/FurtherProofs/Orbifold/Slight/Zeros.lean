/-
The zeros of a function with two or more components which is not critical there.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Regular zeros

The zeros of a function with at least two real components have codimension two in a manifold, if the
derivative is onto at each of them.

## Main results

* `FurtherProofs.Orbifold.IsSlight.of_equations`: sets with local equations.
* `FurtherProofs.Orbifold.isSlight_zeros`: the zeros of one function.
-/

open Set Module
open scoped Manifold Topology NNReal

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The dimension of the zeros near a zero where the derivative is onto. -/
private theorem exists_dimH_add_le {f : E → F} {L : E →L[ℝ] F} {x : E}
    (hf : HasStrictFDerivAt f L x) (hL : Function.Surjective L) :
    ∃ U ∈ 𝓝 x, dimH (U ∩ f ⁻¹' {0}) + finrank ℝ F ≤ finrank ℝ E := by
  obtain ⟨P, hP⟩ := L.ker.subtype.exists_leftInverse_of_injective L.ker.ker_subtype
  let P' : E →L[ℝ] L.ker := P.toContinuousLinearMap
  obtain ⟨K, hK, hQ⟩ := (L.prod P' : E →ₗ[ℝ] F × L.ker).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun z hz => by
      have h1 : L z = 0 := congrArg Prod.fst hz
      have h2 : P (L.ker.subtype ⟨z, h1⟩) = 0 := congrArg Prod.snd hz
      exact congrArg Subtype.val ((LinearMap.congr_fun hP ⟨z, h1⟩).symm.trans h2))
  obtain ⟨U, hU, h1⟩ := (hf.prodMk P'.hasStrictFDerivAt).approximates_deriv_on_nhds
    (c := K⁻¹ / 2) (.inr (by positivity))
  refine ⟨U, hU, ?_⟩
  set S := U ∩ f ⁻¹' {0}
  have h2 := (hQ.domRestrict S).add_lipschitzWith (h1.mono_set inter_subset_left).lipschitz_sub
    (NNReal.half_lt_self (by positivity))
  have h3 : dimH S ≤ finrank ℝ L.ker := by
    rw [← Subtype.coe_image_univ S, isometry_subtype_coe.dimH_image]
    refine ((h2.le_dimH_image univ).trans (dimH_mono ?_)).trans
      (ContinuousLinearMap.inr ℝ F L.ker).contDiff.dimH_range_le
    rintro _ ⟨⟨z, hz⟩, -, rfl⟩
    exact ⟨P z, by simpa [P'] using hz.2.symm⟩
  refine (add_le_add_left h3 _).trans (le_of_eq ?_)
  rw [← L.toLinearMap.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hL, finrank_top,
    add_comm]
  push_cast
  rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Regular zeros of local functions** with two components or more have codimension two. -/
theorem IsSlight.of_equations {S : Set M} (hS : IsClosed S) (hE : 2 ≤ finrank ℝ E)
    (hF : 2 ≤ finrank ℝ F) (h : ∀ x ∈ S, ∃ f : M → F, ContMDiffAt I 𝓘(ℝ, F) 1 f x ∧
      Function.Surjective (mfderiv I 𝓘(ℝ, F) f x) ∧ ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) :
    IsSlight I S := by
  refine .of_forall hS hE fun x hx => ?_
  obtain ⟨f, hf, hs, h0⟩ := h x hx
  have h1 := (contMDiffAt_iff.1 hf).2
  have h2 : fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) =
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
    rw [I.range_eq_univ, fderivWithin_univ]
  rw [I.range_eq_univ, contDiffWithinAt_univ] at h1
  obtain ⟨U, hU, h3⟩ := exists_dimH_add_le (ContDiffAt.hasStrictFDerivAt
    (f := f ∘ (extChartAt I x).symm) h1 one_ne_zero)
    ((hf.mdifferentiableAt one_ne_zero).mfderiv.trans h2 ▸ hs)
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' U ∩ {y | y ∈ S → f y = 0},
    Filter.inter_mem (Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds hU)) h0, (extChartAt I x).target,
    (extChartAt I x).target ∩ (U ∩ (f ∘ (extChartAt I x).symm) ⁻¹' {0}), (extChartAt I x).symm,
    isOpen_extChartAt_target x, inter_subset_left, contMDiffOn_extChartAt_symm x, ?_, ?_⟩
  · rintro y ⟨⟨⟨hyx, hyU⟩, hy⟩, hyS⟩
    have h4 := (extChartAt I x).left_inv hyx
    exact ⟨_, ⟨(extChartAt I x).map_source hyx, hyU,
      by rw [mem_preimage, Function.comp_apply, h4]; exact hy hyS⟩, h4⟩
  · exact (add_le_add (dimH_mono inter_subset_right) (by exact_mod_cast hF)).trans h3

/-- **Regular zeros** of a function with two components or more have codimension two. -/
theorem isSlight_zeros (hE : 2 ≤ finrank ℝ E) (hF : 2 ≤ finrank ℝ F) {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    (h : ∀ x, f x = 0 → Function.Surjective (mfderiv I 𝓘(ℝ, F) f x)) : IsSlight I (f ⁻¹' {0}) :=
  .of_equations (isClosed_singleton.preimage hf.continuous) hE hF fun x hx =>
    ⟨f, hf x, h x hx, .of_forall fun _ hy => hy⟩

end FurtherProofs.Orbifold
