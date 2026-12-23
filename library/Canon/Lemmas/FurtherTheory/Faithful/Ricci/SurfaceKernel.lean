/-
The Cauchy kernels of families of representations of a surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConnectionFrame
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.FrameKernel
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.TraceFree
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover

/-!
# Cauchy kernels of the adjoint representations

The group of a surface of genus at least two acts freely on the half-plane, and the matrices of
trace zero that are invariant under an irreducible representation are zero.  So the adjoint
representations of a smooth family have Cauchy kernels on these matrices.

## Main results

* `FurtherTheory.Faithful.isKernelFamily_adjointRep`: the adjoint representations of a family.
* `FurtherTheory.Faithful.IsConnectionFrame.exists_isPoleKernel`: the kernels over complex
  coordinates.
-/

open Complex Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}

/-- The projection to the matrices of trace zero commutes with the adjoint representation. -/
theorem traceFreeCLM_adjointRep (ρ : IrreducibleRep g n d) (γ : RelatorGroup g) (v : MatrixVec n) :
    traceFreeCLM n (adjointRep ρ γ v) = adjointRep ρ γ (traceFreeCLM n v) := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  have h1 := ρ.holonomy_mul_star w
  rw [adjointRep_mk, traceFreeCLM_toVec, traceFreeCLM_toVec, adjointRep_mk,
    Matrix.trace_mul_cycle, mul_eq_one_comm.1 h1, one_mul, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, h1]

/-- **The adjoint representations of a smooth family** of irreducible representations and markings
of a surface. -/
theorem isKernelFamily_adjointRep (hg : 2 ≤ g) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : P → RelatorGroup g →* SL(2, ℝ)} {F : P → IrreducibleRep g n d} {G : Set P}
    (hG : IsOpen G) (h : ∀ q ∈ G, IsProperCocompact (ι q))
    (hι : ∀ q ∈ G, ∀ γ i j, ContDiffAt ℝ ∞ (fun q => (ι q γ).1 i j) q)
    (hF : ∀ q ∈ G, IsSmoothFamilyAt 𝓘(ℝ, P) F q) :
    IsKernelFamily ι (fun q => adjointRep (F q)) (traceFreeCLM n) (starVec n) G where
  isOpen := hG
  isProperCocompact := h
  eq_one_of_fixed := fun q hq γ z hz =>
    eq_one_of_moebius_eq_self (h q hq) (fun _ => isOfFinOrder_relatorGroup hg) hz
  contDiffAt_entry := hι
  contDiffAt_rep := fun q hq γ => (hF q hq).contDiffAt_repMap γ
  proj_comp := by
    ext1 v
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [ContinuousLinearMap.comp_apply, traceFreeCLM_toVec]
    change traceFreeCLM n (toVec (traceFree Y)) = toVec (traceFree Y)
    rw [traceFreeCLM_toVec, trace_traceFree, zero_div, zero_smul, sub_zero]
  proj_rep := fun q γ v => traceFreeCLM_adjointRep _ _ _
  proj_eq_zero := fun q hq v hv => by
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    have ht : traceFreeCLM n (toVec Y) ∈ traceFreeSpace n := by
      rw [mem_traceFreeSpace, traceFreeCLM_toVec]
      exact trace_traceFree Y
    exact eq_zero_of_adjointRep (F q) ht fun γ =>
      (traceFreeCLM_adjointRep _ _ _).symm.trans (congrArg _ (hv γ))
  conj_smul := fun c v => by
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [← map_smul, starVec_toVec, starVec_toVec, star_smul, map_smul]
    rfl
  conj_conj := fun v => by
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [starVec_toVec, starVec_toVec, star_star]
  conj_rep := fun q hq γ v => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [adjointRep_mk, starVec_toVec, starVec_toVec, adjointRep_mk, star_mul, star_mul, star_star,
      mul_assoc]
  conj_proj := fun v => by
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [traceFreeCLM_toVec, starVec_toVec, starVec_toVec, traceFreeCLM_toVec]
    exact congrArg _ (star_traceFree Y)

/-- **The Cauchy kernels over complex coordinates** exist. -/
theorem IsConnectionFrame.exists_isPoleKernel (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {F : (Fin m → ℂ) → IrreducibleRep g n d}
    {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : IsConnectionFrame h F U B) {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) : ∃ N, (hB.formFrame hι).IsPoleKernel χ N := by
  have hF := isKernelFamily_adjointRep hg hB.isOpen (ι := fun _ => ι) (fun _ _ => hp)
    (fun _ _ _ _ _ => contDiffAt_const) hB.isSmoothFamilyAt
  obtain ⟨K, B', hK⟩ := hF.exists_isCauchyFamily
  exact ⟨K, (hB.formFrame hι).isPoleKernel hp hχ hF hK⟩

end FurtherTheory.Faithful
