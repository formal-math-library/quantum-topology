/-
Paths of monopole fields as smooth functions on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame

/-!
# Smooth functions on slabs

## Main results

* `FurtherProofs.MonopoleKnot.contMDiff_slabField`: smooth paths are smooth functions on the
  cylinder.
* `FurtherProofs.MonopoleKnot.contMDiff_phaseTime`: the time components of gauge transformations
  are smooth.
* `FurtherProofs.MonopoleKnot.sobolevSize_congr_of_subset`: the Sobolev norm over a set depends on
  the values near it.
* `FurtherProofs.MonopoleKnot.fieldNorm_zero_turnField`: the norm of order zero is gauge invariant.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The norm over a set depends on the values near the set. -/
theorem sobolevSize_congr_of_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : ι → (x : M) → TangentSpace I x}
    {K U : Set M} {f g : M → V} (hK : MeasurableSet K) (hU : IsOpen U) (hKU : K ⊆ U)
    (h : EqOn f g U) (k : ℕ) : sobolevSize e K k f = sobolevSize e K k g := by
  induction k generalizing f g with
  | zero =>
    exact eLpNorm_congr_ae ((ae_restrict_iff' hK).2 (ae_of_all _ fun x hx => h (hKU hx)))
  | succ k ih =>
    refine congrArg₂ (· + ·) (ih h) (Finset.sum_congr rfl fun i _ => ih fun x hx => ?_)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x))
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h).mfderiv_eq

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {c θ : ℝ → Y → ℝ} {w : ℝ → MonopoleFloer.Field Y}

/-- Smooth paths are smooth functions on the cylinder. -/
theorem contMDiff_slabField
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (hw : IsSmoothFamily w) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ (slabField c w) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 4 → ℝ) ∞ fun p : ℝ × Y =>
      (Fin.cons (c p.1 p.2) ((w p.1).1 p.2) : Fin 4 → ℝ) :=
    contMDiff_pi_space.2 fun i => Fin.cases hc (fun i => contMDiff_pi_space.1 hw.1 i) i
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞ fun p : ℝ × Y =>
      (WithLp.toLp 2 (Fin.cons (c p.1 p.2) ((w p.1).1 p.2)) : PiLp 2 fun _ : Fin 4 => ℝ) :=
    (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp h1
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ)
    ℍ[ℝ]).symm.contDiff.contMDiff.comp (h2.prodMk_space hw.2)

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- The time components of gauge transformations are smooth. -/
theorem contMDiff_phaseTime
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => phaseTime θ p.1 p.2 := by
  refine (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
    (isLocalFrameOn_cylinderFrame he) 0) hθ).neg.congr fun p => ?_
  rw [PropertyP.frameDeriv_cylinderFrame_zero (hθ.mdifferentiableAt (by simp))]
  rfl

omit he in
/-- The norm of order zero of a field is gauge invariant. -/
theorem fieldNorm_zero_turnField [MeasurableSpace Y] [BorelSpace Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : ∀ x, u x ≠ 0) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (x : MonopoleFloer.Field Y) : fieldNorm e 0 (turnField he u g x) = fieldNorm e 0 x := by
  have h (y : Y) : ‖spinorSMul (direction he u y) (g y) (x.2 y)‖ = ‖x.2 y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)) (hg.2 y),
      real_inner_self_eq_norm_sq]
  simp [fieldNorm, derivNormSq, turnField, h]

end FurtherProofs.MonopoleKnot
