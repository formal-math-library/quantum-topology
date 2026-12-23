/-
The curvature formula for a frame of connection forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.GramMatrix
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelForm

/-!
# The curvature formula for connection forms

The constant term of the kernel that inverts `∂̄` on the adjoint bundles of a family of
representations, integrated against the adjoints of the twisted forms, is a one-form on the space of
parameters.  Its derivative is the sum of a multiple of the Gram matrix of the forms and the second
derivatives of the logarithm of the determinant of this matrix.

## Main result

* `FurtherTheory.Faithful.IsConnectionFrame.dHol_kernelForm`
-/

open Complex MeasureTheory Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups InnerProduct Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}

namespace IsConnectionFrame

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {F : (Fin m → ℂ) → IrreducibleRep g n d}
  {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hB : IsConnectionFrame h F U B) {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ} {s : Fin m → ℂ}
  {N : (Fin m → ℂ) → ℂ → ℂ → MatrixVec n →L[ℂ] MatrixVec n}

include hB

/-- The variations of the frame are the commutators with the forms. -/
theorem variation_formFrame (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (a : Fin m)
    (hs : s ∈ U) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (hB.formFrame hι).variation a (s, z) = bracketCLM n (form B a (s, z)) :=
  ((hB.formFrame hι).variation_eq a hs hz).trans
    (cderiv_clm (bracketCLM n) ((hB.contDiffAt a ⟨hs, hz⟩).differentiableAt (by simp)))

/-- **The curvature formula** for connection forms. -/
theorem dHol_kernelForm (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hp : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hN : (hB.formFrame hι).IsPoleKernel χ N) (a c : Fin m) (hs : s ∈ U) :
    dHol (Pi.single a 1)
        (fun r => kernelForm χ (fun z => N r z z) fun z => form B c (r, z)) s =
      2 * n / Real.pi * formGram B χ s a c +
        levi (fun r => Real.log (formGram B χ r).det.re) s a c := by
  have hoff : ∀ z ∉ upperHalfPlaneSet, χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)
  have hU := hB.isOpen.mem_nhds hs
  have key := FormFrame.IsPoleKernel.cderiv_integral_trace _ hN hp hχ a c hs
  have e1 : cderiv (holVector (Pi.single a 1))
      (fun r => kernelForm χ (fun z => N r z z) fun z => form B c (r, z)) s =
        cderiv (holVector (Pi.single a 1)) (fun r => ∫ z, χ z • traceCLM (MatrixVec n)
          (N r z z ∘L ((hB.formFrame hι).variation c (r, z))†)) s :=
    cderiv_congr (eventually_of_mem hU fun r hr => integral_congr_ae
      (Eventually.of_forall fun z => by
        by_cases hz : z ∈ upperHalfPlaneSet
        · beta_reduce
          rw [hB.variation_formFrame hι c hr hz, bracketCLM_adjoint]
        · simp [hoff z hz]))
  have e2 : ∫ z, χ z • traceCLM (MatrixVec n) ((hB.formFrame hι).variation a (s, z) ∘L
      ((hB.formFrame hι).variation c (s, z))†) = 2 * n * formGram B χ s a c := by
    rw [formGram, Matrix.of_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · have h0 : (form B a (s, z)).trace = 0 :=
        (hB.isAdjointDifferential_form a hs).2.1 ⟨z, hz⟩
      beta_reduce
      rw [hB.variation_formFrame hι a hs hz, hB.variation_formFrame hι c hs hz, bracketCLM_adjoint,
        traceCLM_bracketCLM_comp, h0, zero_mul, sub_zero, mul_assoc, mul_smul_comm, mul_smul_comm]
    · simp [hoff z hz]
  have hd := (((hB.formFrame hι).contDiffOn_christoffel hp hχ a).contDiffAt hU).differentiableAt
    (by simp)
  have e3 : levi (fun r => Real.log (formGram B χ r).det.re) s a c =
      traceCLM _ (cderiv (conjVector (holVector (Pi.single c 1)))
        ((hB.formFrame hι).christoffel χ a) s) := by
    rw [← cderiv_clm _ hd, levi, Matrix.of_apply, ← (cderiv_holVector _ _ _).2]
    exact cderiv_congr (eventually_of_mem hU fun r hr =>
      (hB.traceCLM_christoffel hι hp hχ a hr).symm)
  rw [← (cderiv_holVector _ _ _).1, e1, e3]
  refine key.trans ?_
  rw [e2]
  exact congrArg₂ (· + ·) (by ring) rfl

end IsConnectionFrame

end FurtherTheory.Faithful
