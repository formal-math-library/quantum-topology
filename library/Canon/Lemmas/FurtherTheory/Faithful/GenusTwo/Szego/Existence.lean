/-
The existence of the Szegő kernel of a flat bundle of rank two without spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Factor

/-!
# The Szegő kernel exists

A flat bundle of rank two without spinors on a closed surface has a Szegő kernel.  It is the kernel
of `∂̄` for the factor of automorphy of spinors.

## Main results

* `FurtherTheory.Faithful.HasNoSpinor.exists_isSzegoKernel`
* `FurtherTheory.Faithful.IsSzegoKernel.isDbarKernel` and
  `FurtherTheory.Faithful.IsDbarKernel.isSzegoKernel`: the Szegő kernels are the kernels of `∂̄`.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- A bundle without spinors has an acyclic factor of automorphy. -/
theorem HasNoSpinor.isAcyclicFactor (h0 : HasNoSpinor ι ρ) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    IsAcyclicFactor ι (spinorFactor ι ρ) where
  isFactor := isFactor_spinorFactor
  differentiableOn := differentiableOn_spinorFactor
  isProperCocompact := h
  eq_one_of_fixed := hfree
  hasNoForm := h0.hasNoForm
  hasNoDualForm := h0.hasNoDualForm

/-- The entries of a matrix as linear functions. -/
def entryCLM (i k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (columnCLM k)

/-- A matrix-valued function with holomorphic entries is holomorphic. -/
theorem differentiableAt_of_entries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → Matrix (Fin 2) (Fin 2) ℂ} {x : X}
    (hf : ∀ i k, DifferentiableAt ℂ (fun x => f x i k) x) : DifferentiableAt ℂ f x := by
  have h1 : f = fun x => ∑ i, ∑ k, f x i k • Matrix.single i k (1 : ℂ) := funext fun x => by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single (f x)
  rw [h1]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun k _ =>
    (hf i k).smul_const _

/-- A Szegő kernel is a kernel of `∂̄` for the factor of spinors. -/
theorem IsSzegoKernel.isDbarKernel (hS : IsSzegoKernel ι ρ S) :
    IsDbarKernel ι (spinorFactor ι ρ) S where
  isPoleForm w hw := by
    refine ⟨fun γ z hz => (spinorFactor_mul_eq_iff hz).2 (hS.left γ z hz w hw), fun z hz hne => ?_,
      ?_⟩
    · exact differentiableAt_of_entries fun i k => (hS.differentiableAt z hz w hw hne i k).comp z
        (f := fun z : ℂ => (z, w)) (by fun_prop)
    · obtain ⟨B, hB, hSB⟩ := hS.pole w hw
      have t : Tendsto (fun z : ℂ => (z, w)) (𝓝 w) (𝓝 (w, w)) := Continuous.tendsto (by fun_prop) w
      refine ⟨fun z => B z w, analyticAt_iff_eventually_differentiableAt.2 ?_, ?_⟩
      · filter_upwards [t.eventually (eventually_all.2 fun i => eventually_all.2 (hB i))] with z hz
        exact differentiableAt_of_entries fun i k => (hz i k).comp z
          (f := fun z : ℂ => (z, w)) (by fun_prop)
      · filter_upwards [(t.eventually hSB).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with z hz hzw using hz hzw
  orbit := hS.orbit

/-- A kernel of `∂̄` for the factor of spinors is a Szegő kernel. -/
theorem IsDbarKernel.isSzegoKernel (hS : IsDbarKernel ι (spinorFactor ι ρ) S)
    (h : IsAcyclicFactor ι (spinorFactor ι ρ)) : IsSzegoKernel ι ρ S where
  differentiableAt z hz w hw hne i k := by
    have := FiniteDimensional.proper ℂ (Matrix (Fin 2) (Fin 2) ℂ)
    exact (entryCLM i k).differentiableAt.comp (z, w) (hS.differentiableAt h hz hw hne)
  pole x hx := by
    have := FiniteDimensional.proper ℂ (Matrix (Fin 2) (Fin 2) ℂ)
    obtain ⟨B, hB, hSB⟩ := hS.exists_differentiableAt h hx
    exact ⟨fun z w => B (z, w), fun i k => hB.mono fun p hp =>
      (entryCLM i k).differentiableAt.comp p hp, hSB⟩
  left γ z hz w hw := (spinorFactor_mul_eq_iff hz).1 ((hS.isPoleForm w hw).isAutomorphic γ z hz)
  right γ z hz w hw := by
    rw [hS.moebius_right h γ hz hw, deriv_moebius_eq _ hw, spinorFactor, mul_smul_comm, smul_smul,
      inv_inv, sq, mul_assoc, mul_inv_cancel₀ (automorphyFactor_ne_zero _ hw), mul_one]
  orbit := hS.orbit

/-- **The Szegő kernel exists.** -/
theorem HasNoSpinor.exists_isSzegoKernel (h0 : HasNoSpinor ι ρ) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    ∃ S, IsSzegoKernel ι ρ S := by
  have := FiniteDimensional.proper ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨S, hS⟩ := (h0.isAcyclicFactor h hfree).exists_isDbarKernel
  exact ⟨S, hS.isSzegoKernel (h0.isAcyclicFactor h hfree)⟩

end FurtherTheory.Faithful

end
