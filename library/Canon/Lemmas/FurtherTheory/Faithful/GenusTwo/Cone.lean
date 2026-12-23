/-
Functions given along a local parametrisation of a complex vector space.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Holomorphy along a parametrisation

Let `G` be a differentiable map of a real vector space to a complex one with invertible differential
at a point.  A function `f` on the complex vector space is holomorphic at the image of the point
when `f ∘ G` is differentiable and its differential is complex linear for the complex structure
that `G` induces.

## Main results

* `FurtherTheory.Faithful.differentiableAt_of_comp`
* `FurtherTheory.Faithful.hasStrictFDerivAt_extChartAt_symm`: the differential of a map on a
  manifold in a chart.
-/

open Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

section Parametrisation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] {G : X → Y} {G' : X →L[ℝ] Y}
  {x₀ : X}

/-- An injective linear map between spaces of one dimension is an isomorphism. -/
theorem exists_equiv_of_injective (hinj : Function.Injective G')
    (hdim : finrank ℝ X = 2 * finrank ℂ Y) : ∃ e : X ≃L[ℝ] Y, (e : X →L[ℝ] Y) = G' := by
  have : FiniteDimensional ℝ Y := FiniteDimensional.trans ℝ ℂ Y
  have hdim' : finrank ℝ X = finrank ℝ Y := by
    rw [hdim, ← finrank_mul_finrank ℝ ℂ Y, Complex.finrank_real_complex]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq G'.toLinearMap hinj hdim').toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- A map with injective differential between spaces of one dimension sends neighbourhoods to
neighbourhoods. -/
theorem map_nhds_of_injective (hG : HasStrictFDerivAt G G' x₀) (hinj : Function.Injective G')
    (hdim : finrank ℝ X = 2 * finrank ℂ Y) : map G (𝓝 x₀) = 𝓝 (G x₀) := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_injective hinj hdim
  have := FiniteDimensional.complete ℝ X
  exact hG.map_nhds_eq_of_equiv

/-- **Holomorphy along a parametrisation.** -/
theorem differentiableAt_of_comp (hG : HasStrictFDerivAt G G' x₀) (hinj : Function.Injective G')
    (hdim : finrank ℝ X = 2 * finrank ℂ Y) {F : X → ℂ} {F' : X →L[ℝ] ℂ} (hF : HasFDerivAt F F' x₀)
    {f : Y → ℂ} (hf : ∀ᶠ x in 𝓝 x₀, f (G x) = F x)
    (hI : ∀ x, ∃ x', G' x' = Complex.I • G' x ∧ F' x' = Complex.I * F' x) :
    DifferentiableAt ℂ f (G x₀) := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_injective hinj hdim
  have := FiniteDimensional.complete ℝ X
  have hloc := hG.to_localInverse
  have hx₀ : hG.localInverse G e x₀ (G x₀) = x₀ := hG.localInverse_apply_image
  have hL : HasFDerivAt f (F'.comp (e.symm : Y →L[ℝ] X)) (G x₀) := by
    refine ((hx₀.symm ▸ hF : HasFDerivAt F F' (hG.localInverse G e x₀ (G x₀))).comp (G x₀)
      hloc.hasFDerivAt).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 (G x₀), G (hG.localInverse G e x₀ y) = y := hG.eventually_right_inverse
    have h2 : Tendsto (hG.localInverse G e x₀) (𝓝 (G x₀)) (𝓝 x₀) := by
      simpa only [hx₀] using hloc.continuousAt.tendsto
    filter_upwards [h1, h2.eventually hf] with y hy hy'
    rw [Function.comp_apply, ← hy', hy]
  have hlin : ∀ y, F' (e.symm (Complex.I • y)) = Complex.I * F' (e.symm y) := by
    intro y
    obtain ⟨x', h1, h2⟩ := hI (e.symm y)
    have h3 : e x' = Complex.I • y := by simpa using h1
    rw [← h3, e.symm_apply_apply, h2]
  let L : Y →ₗ[ℂ] ℂ :=
    { toFun := fun y => F' (e.symm y)
      map_add' := fun y y' => by simp
      map_smul' := fun a y => by
        have h : a • y = a.re • y + a.im • (Complex.I • y) := by
          conv_lhs => rw [← Complex.re_add_im a, add_smul, mul_smul]
          rfl
        rw [h, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hlin, RingHom.id_apply,
          smul_eq_mul]
        conv_rhs => rw [← Complex.re_add_im a]
        simp only [Complex.real_smul]
        ring }
  exact (hasFDerivAt_of_restrictScalars ℝ hL (f' := LinearMap.toContinuousLinearMap L)
    (ContinuousLinearMap.ext fun _ => rfl)).differentiableAt

/-- The differential of the multiples of the values of a map. -/
theorem hasStrictFDerivAt_smul_snd {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {f' : E →L[ℝ] V} {x : E}
    (hf : HasStrictFDerivAt f f' x) : HasStrictFDerivAt (fun q : ℝ × E => q.1 • f q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (f x) +
        f'.comp (ContinuousLinearMap.snd ℝ ℝ E)) (1, x) := by
  have h1 : HasStrictFDerivAt (fun q : ℝ × E => f q.2)
      (f'.comp (ContinuousLinearMap.snd ℝ ℝ E)) (1, x) :=
    HasStrictFDerivAt.comp (1, x) (show HasStrictFDerivAt f f' ((1, x) : ℝ × E).2 from hf)
      hasStrictFDerivAt_snd
  refine (hasStrictFDerivAt_fst.smul h1).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  simp [add_comm]

/-- The differential of the products with powers of a real variable. -/
theorem hasFDerivAt_pow_mul_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    {f' : E →L[ℝ] ℂ} {x : E} (hf : HasFDerivAt f f' x) (k : ℕ) :
    ∃ F' : ℝ × E →L[ℝ] ℂ, HasFDerivAt (fun q : ℝ × E => (q.1 : ℂ) ^ k * f q.2) F' (1, x) ∧
      ∀ q, F' q = k * q.1 * f x + f' q.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × E => f q.2) (f'.comp (ContinuousLinearMap.snd ℝ ℝ E)) (1, x) :=
    HasFDerivAt.comp (1, x) (show HasFDerivAt f f' ((1, x) : ℝ × E).2 from hf) hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℝ × E => (q.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ E)) (1, x) :=
    Complex.ofRealCLM.hasFDerivAt.comp (1, x) hasFDerivAt_fst
  refine ⟨_, (h2.pow k).mul h1, fun q => ?_⟩
  simp
  ring

end Parametrisation

section Proper

variable {T V : Type*} [TopologicalSpace T] [CompactSpace T] [NormedAddCommGroup V] {Z : T → V}

/-- On a compact space a function without zeros stays away from zero. -/
theorem exists_le_norm (hZ : Continuous Z) (h0 : ∀ p, Z p ≠ 0) : ∃ δ > 0, ∀ p, δ ≤ ‖Z p‖ := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨1, one_pos, fun p => hT.elim p⟩
  · obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hZ.norm.continuousOn
    exact ⟨‖Z p₀‖, norm_pos_iff.2 (h0 p₀), fun p => hp₀ (Set.mem_univ p)⟩

/-- The multiples of the values of a function without zeros on a compact space form a closed
cone. -/
theorem isClosedMap_smul [NormedSpace ℂ V] [FiniteDimensional ℂ V] (hZ : Continuous Z)
    (h0 : ∀ p, Z p ≠ 0) : IsClosedMap fun q : ℂ × T => q.1 • Z q.2 := by
  have hc : Continuous fun q : ℂ × T => q.1 • Z q.2 := by fun_prop
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨δ, hδ, hδZ⟩ := exists_le_norm hZ h0
  refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ((isCompact_closedBall (0 : ℂ) (R / δ)).prod isCompact_univ).of_isClosed_subset
    (hK.isClosed.preimage hc) fun q hq => ⟨?_, Set.mem_univ _⟩
  have h1 : ‖q.1 • Z q.2‖ ≤ R := hR _ hq
  rw [norm_smul] at h1
  rw [mem_closedBall_zero_iff, le_div_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_left (hδZ _) (norm_nonneg _)).trans h1

end Proper

section Chart

variable {d : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin d)) P]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The differential of a map on a manifold, in a chart. -/
theorem hasStrictFDerivAt_extChartAt_symm {f : P → Y} {p : P}
    (hf : ContMDiffAt (𝓡 d) 𝓘(ℝ, Y) ∞ f p) :
    HasStrictFDerivAt (f ∘ (extChartAt (𝓡 d) p).symm)
      (mfderiv (𝓡 d) 𝓘(ℝ, Y) f p : EuclideanSpace ℝ (Fin d) →L[ℝ] Y) (extChartAt (𝓡 d) p p) := by
  have h := (contMDiffAt_iff.1 hf).2
  simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  have e : (mfderiv (𝓡 d) 𝓘(ℝ, Y) f p : EuclideanSpace ℝ (Fin d) →L[ℝ] Y) =
      fderiv ℝ (f ∘ (extChartAt (𝓡 d) p).symm) (extChartAt (𝓡 d) p p) := by
    refine (hf.mdifferentiableAt (by simp)).mfderiv.trans ?_
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  rw [e]
  exact ContDiffAt.hasStrictFDerivAt h (by simp)

end Chart

end FurtherTheory.Faithful

end
