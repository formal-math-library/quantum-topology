import Canon.Lemmas.Links2.Proofs.Subfactor.TraceConjugation
import Canon.Other.Proofs.Lemmas.Subfactor.RightFrame
import Canon.Published2.CouplingConstant

/-!
# Right frames of a subfactor

A right frame of a subfactor `N` of `M` in the proofs is a family of maps from `L²(N)` to `L²(M)`
that commute with the right actions of `N`. Conjugated with the antiunitary operators
that extend `x ↦ x⋆`, the maps commute with the left actions, and then a right frame is the same
thing as an official basis of the module `L²(M)` over `N` whose coupling constant is
finite.

## Main results

* `Published2.Links.Subfactor.rightFrameEquiv N`: the equivalence.
-/

open ContinuousLinearMap
open scoped InnerProductSpace

universe u

namespace Published2.Links.Subfactor

open Canon.FiniteVonNeumannAlgebra Canon.Subfactor

/-- The antiunitary operator from the Hilbert space of the trace in the proofs to the official one
that sends the vector of `x` to the vector of `x⋆`. -/
noncomputable def antiL2 (M : Type u) [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] :
    L2 M ≃ₛₗᵢ[starRingEnd ℂ] (traceState M).L2 :=
  (l2Equiv M).trans (traceState M).conjugation

section

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M]

theorem antiL2_toL2 (x : M) : antiL2 M (toL2 x) = (traceState M).toL2 (star x) := by
  simp [antiL2]

/-- The antiunitary operator exchanges right and left multiplication. -/
theorem antiL2_rightMul (a : M) (ξ : L2 M) :
    antiL2 M (rightMul a ξ) = (traceState M).leftMul (star a) (antiL2 M ξ) := by
  show (traceState M).conjugation (l2Equiv M _) =
    (traceState M).leftMul _ ((traceState M).conjugation (l2Equiv M _))
  rw [← l2Equiv_conjL2, ← l2Equiv_conjL2, conjL2_rightMul, l2Equiv_leftMul]

/-- An antiunitary operator exchanges the arguments of the inner product. -/
theorem inner_antiL2 (ξ η : L2 M) : ⟪antiL2 M ξ, antiL2 M η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  show ⟪(traceState M).conjugation (l2Equiv M _), (traceState M).conjugation (l2Equiv M _)⟫_ℂ = _
  rw [← l2Equiv_conjL2, ← l2Equiv_conjL2, LinearIsometryEquiv.inner_map_map, inner_conjL2]

end

/-- Operators between the Hilbert spaces of two traces in the proofs, conjugated with the
antiunitary operators to the official ones. -/
noncomputable def conjOp (M N : Type u) [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M]
    [CStarAlgebra N] [Canon.FiniteVonNeumannAlgebra N] :
    (L2 N →L[ℂ] L2 M) ≃ ((traceState N).L2 →L[ℂ] (traceState M).L2) :=
  ((antiL2 N).toContinuousLinearEquiv.arrowCongrSL (antiL2 M).toContinuousLinearEquiv).toEquiv

section

variable {M N : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [CStarAlgebra N]
  [Canon.FiniteVonNeumannAlgebra N]

theorem conjOp_antiL2 (R : L2 N →L[ℂ] L2 M) (ξ : L2 N) :
    conjOp M N R (antiL2 N ξ) = antiL2 M (R ξ) :=
  congrArg (fun x => antiL2 M (R x)) ((antiL2 N).symm_apply_apply ξ)

theorem norm_conjOp_toL2_one (R : L2 N →L[ℂ] L2 M) :
    ‖conjOp M N R ((traceState N).toL2 1)‖ = ‖R (toL2 1)‖ := by
  rw [← star_one, ← antiL2_toL2, conjOp_antiL2, LinearIsometryEquiv.norm_map, star_one]

theorem adjoint_conjOp_antiL2 (R : L2 N →L[ℂ] L2 M) (η : L2 M) :
    adjoint (conjOp M N R) (antiL2 M η) = antiL2 N (adjoint R η) := by
  refine ext_inner_left ℂ fun ζ => ?_
  obtain ⟨ζ, rfl⟩ := (antiL2 N).surjective ζ
  rw [adjoint_inner_right, conjOp_antiL2, inner_antiL2, inner_antiL2, adjoint_inner_left]

end

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  (N : Canon.Subfactor M)

/-- Maps from `L²(N)` to `L²(M)` commute with the right actions of `N` and resolve the identity
exactly if their conjugates are an official basis of the left module `L²(M)`. -/
theorem isModuleBasis_conjOp_iff {ι : Type u} (R : ι → L2 N →L[ℂ] L2 M) :
    (traceState N).IsModuleBasis ((traceState M).leftMul.comp N.toStarSubalgebra.subtype)
        (fun i => conjOp M N (R i)) ↔
      (∀ i (a : N), R i ∘L rightMul a = rightMul (a : M) ∘L R i) ∧
        ∀ η, HasSum (fun i => R i (adjoint (R i) η)) η := by
  have hsum : ∀ η, HasSum (fun i => conjOp M N (R i) (adjoint (conjOp M N (R i)) (antiL2 M η)))
      (antiL2 M η) ↔ HasSum (fun i => R i (adjoint (R i) η)) η := fun η => by
    simp only [adjoint_conjOp_antiL2, conjOp_antiL2]
    refine ⟨fun h => ?_, fun h => h.map (antiL2 M) (antiL2 M).continuous⟩
    have h' := h.map (antiL2 M).symm (antiL2 M).symm.continuous
    simpa [Function.comp_def] using h'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i a => ContinuousLinearMap.ext fun ξ => (antiL2 M).injective ?_,
      fun η => (hsum η).1 (h2 _)⟩
    have h := h1 i (star a) (antiL2 N ξ)
    rw [← antiL2_rightMul, conjOp_antiL2, conjOp_antiL2] at h
    exact h.trans (antiL2_rightMul (a : M) _).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun i a ξ => ?_, fun η => ?_⟩
    · obtain ⟨ξ, rfl⟩ := (antiL2 N).surjective ξ
      have h := congrArg (antiL2 M) (DFunLike.congr_fun (h1 i (star a)) ξ)
      rw [comp_apply, comp_apply, ← conjOp_antiL2, antiL2_rightMul, antiL2_rightMul,
        ← conjOp_antiL2, star_star, StarMemClass.coe_star, star_star] at h
      exact h
    · obtain ⟨η, rfl⟩ := (antiL2 M).surjective η
      exact (hsum η).2 (h2 η)

/-- **Right frames.** The right frames of a subfactor `N` of `M` in the proofs correspond to the
official bases of the left module `L²(M)` over `N` with a finite sum of the numbers
`‖L i 1‖²`, the coupling constant. The operators correspond by conjugation with the antiunitary
operators that extend `x ↦ x⋆`. -/
noncomputable def rightFrameEquiv : N.RightFrame ≃ (ι : Type u) ×
    {L : ι → (traceState N).L2 →L[ℂ] (traceState M).L2 //
      (traceState N).IsModuleBasis ((traceState M).leftMul.comp N.toStarSubalgebra.subtype) L ∧
        Summable fun i => ‖L i ((traceState N).toL2 1)‖ ^ 2} where
  toFun F := ⟨F.ι, fun i => conjOp M N (F.map i),
    (isModuleBasis_conjOp_iff N _).2 ⟨F.comm, F.hasSum⟩,
    F.summable.congr fun i => by rw [norm_conjOp_toL2_one]⟩
  invFun L :=
    { ι := L.1
      map := fun i => (conjOp M N).symm (L.2.1 i)
      comm := ((isModuleBasis_conjOp_iff N _).1 (by simpa using L.2.2.1)).1
      hasSum := ((isModuleBasis_conjOp_iff N _).1 (by simpa using L.2.2.1)).2
      summable := L.2.2.2.congr fun i => by
        rw [← norm_conjOp_toL2_one, Equiv.apply_symm_apply] }
  left_inv F := by simp
  right_inv L := by simp

end Published2.Links.Subfactor
