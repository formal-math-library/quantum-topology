/-
Meromorphic automorphic functions with one pole and a given residue.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Kernel

/-!
# Automorphic functions with a given residue

A vector is the residue of a meromorphic automorphic function with one simple pole if all
holomorphic forms of the dual factor vanish at it.

## Main results

* `FurtherTheory.Faithful.exists_isMeromorphicData_of_residue`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {q : ℂ}

/-- The vectors at which all holomorphic forms of the dual factor vanish. -/
def residueSpace (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (q : ℂ) : Submodule ℂ A where
  carrier := {c | ∀ φ, IsDualForm ι j φ → φ q c = 0}
  add_mem' hc hd φ hφ := by rw [map_add, hc φ hφ, hd φ hφ, add_zero]
  zero_mem' φ _ := map_zero _
  smul_mem' a c hc φ hφ := by rw [map_smul, hc φ hφ, smul_zero]

/-- **The existence of a meromorphic automorphic function with a given residue.** -/
theorem exists_isMeromorphicData_of_residue (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hq : q ∈ upperHalfPlaneSet)
    (hdual : ∀ φ, IsDualForm ι j φ → φ q = 0 → ∀ z ∈ upperHalfPlaneSet, φ z = 0) {c : A}
    (hc : c ∈ residueSpace ι j q) :
    ∃ V, IsMeromorphicData ι j V (fun _ : Unit => q) fun _ => c := by
  have := FiniteDimensional.proper ℂ A
  have := FiniteDimensional.complete ℂ A
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (residueSpace ι j q)
  set b := Module.finBasis ℂ C
  have hb : ∀ φ, IsDualForm ι j φ → (∀ k, φ q (b k) = 0) → ∀ z ∈ upperHalfPlaneSet, φ z = 0 :=
    fun φ hφ hk => hdual φ hφ (ContinuousLinearMap.ext fun a => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top (x := a))
      have h1 : ((φ q : A →ₗ[ℂ] ℂ).comp C.subtype) = 0 := b.ext hk
      rw [map_add, hx φ hφ, show φ q y = 0 from LinearMap.congr_fun h1 ⟨y, hy⟩, add_zero]
      rfl)
  have hV : IsPoleFamily (0 : ℝ) (fun _ _ => (0 : A)) (fun (_ : Unit) _ => q) fun _ _ => c :=
    ⟨fun y => contDiffAt_const, ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩,
      fun _ => contDiffAt_const, fun _ => hq, fun _ => contDiffAt_const⟩
  obtain ⟨V, e, -, hdata, -⟩ := (hj.isFactorFamily hjh h).exists_isMeromorphicData
    (q := fun _ => q) (b := fun k => (b k : A)) (fun _ => hq) hb hV
    (Eventually.of_forall fun _ => contDiff_const)
  have hd := hdata.self_of_nhdsWithin (mem_univ 0)
  have h0 : ∑ k, e k 0 • (b k : A) = 0 := by
    refine (Submodule.mem_bot ℂ).1 (hC.disjoint.le_bot ⟨fun φ hφ => ?_, ?_⟩)
    · have h1 := hd.sum_residue_eq_zero hφ hj hjh h
      simpa [Fintype.sum_sum_type, hc φ hφ] using h1
    · exact C.sum_mem fun k _ => C.smul_mem _ (b k).2
  refine ⟨V 0, hd.isTestFunction, fun _ => hq, fun z hz => ?_⟩
  rw [← hd.average_eq_zero z hz]
  congr 1
  funext y
  simp [poleFunctionBar, Fintype.sum_sum_type, ← Finset.smul_sum, h0]

end FurtherTheory.Faithful

end
