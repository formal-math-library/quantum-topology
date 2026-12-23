import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.Links2.Proofs.Subfactor.Realisation
import Canon.Lemmas.Links2.Proofs.Subfactor.StandardLattice
import Canon.Lemmas.Links2.Proofs.Subfactor.TraceExpectation
import Canon.Lemmas.Subfactor.CouplingConstantIndex

/-!
# Invariants of subfactors in the proofs and officially

A subfactor `N` of a II₁ factor `M` of the proofs is the same thing as the official inclusion
`onL2 N ≤ onL2 (self M)` of von Neumann algebras on `L²(M)`.  Conjugacy, the index, the standard
invariant and the trace-preserving conditional expectation are the official ones of this inclusion.

## Main results

* `exists_areConjugate_onL2`: every official inclusion of factors of type II₁ arises in this way.
* `areConjugate_iff`: conjugacy agrees.
* `hasFiniteIndex_iff`, `index_eq`: the Jones index agrees, finite or not.
* `isStandardInvariant_iff`: the standard invariants agree.
* `isTraceExpectation_iff`: the conditional expectations agree.
-/

universe u v

namespace Published2.Links.Subfactor

open Canon.FiniteVonNeumannAlgebra (tr tr_mul_comm tr_star_mul_self_pos)
open Canon.Subfactor (self)
open StandardLattice (ofOther)
open SharedLemmasB

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]

/-- Every official inclusion of factors of type II₁ is conjugate to the inclusion of left
multiplications by a subfactor of the proofs. -/
theorem exists_areConjugate_onL2 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) :
    ∃ (M' : Type u) (_ : CStarAlgebra M') (_ : Canon.FiniteVonNeumannAlgebra M')
      (_ : Canon.IIOneFactor M') (P : Canon.Subfactor M'),
      Subfactor.AreConjugate (onL2 P) (onL2 (self M')) N M := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨M', _, _, _, θ, P, -, hP⟩ := VonNeumannAlgebra.exists_other_model hN hM hNM hτ
  refine ⟨M', _, _, _, P, (SubfactorModels.areConjugate_iff (onL2Equiv M')
    (fun _ => leftMul_mem_onL2_iff) θ hP).1 ⟨StarAlgEquiv.refl ℂ M', Set.image_id _⟩⟩

/-- Two subfactors of the proofs are conjugate exactly when the official inclusions that they are
on the Hilbert spaces `L²(M)` and `L²(Q)` are conjugate. -/
theorem areConjugate_iff {Q : Type v} [CStarAlgebra Q] [Canon.FiniteVonNeumannAlgebra Q]
    [Canon.IIOneFactor Q] (N : Canon.Subfactor M) (P : Canon.Subfactor Q) :
    N.AreConjugate P ↔
      Subfactor.AreConjugate (onL2 N) (onL2 (self M)) (onL2 P) (onL2 (self Q)) :=
  SubfactorModels.areConjugate_iff (onL2Equiv M) (fun _ => leftMul_mem_onL2_iff) (onL2Equiv Q)
    fun _ => leftMul_mem_onL2_iff

/-- A subfactor of the proofs has finite index exactly when the inclusion that it is on `L²(M)` has
finite index. -/
theorem hasFiniteIndex_iff (N : Canon.Subfactor M) :
    N.HasFiniteIndex ↔ VonNeumannAlgebra.jonesIndex (onL2 N) (onL2 (self M)) ≠ ⊤ :=
  (jonesIndex_ne_top_iff_hasFiniteIndex (isIIOneFactor_onL2 N) (isIIOneFactor_onL2 _) onL2_le_self
    isTrace_onL2 (θ := onL2Equiv M) tr_eq_inner fun _ => leftMul_mem_onL2_iff).symm

/-- The Jones index of a subfactor of the proofs is the official Jones index of the inclusion that
it is on `L²(M)`, for all subfactors, of finite index or not. -/
theorem index_eq (N : Canon.Subfactor M) :
    N.index = VonNeumannAlgebra.subfactorIndex (onL2 N) (onL2 (self M)) := by
  have hN := isIIOneFactor_onL2 N
  have hM := isIIOneFactor_onL2 (self M)
  rw [VonNeumannAlgebra.subfactorIndex_eq_jonesIndex_of_isFactor hN.1 hM.1 isTrace_onL2
    onL2_le_self]
  by_cases h : N.HasFiniteIndex
  · obtain ⟨T⟩ := N.nonempty_jonesTower h
    obtain ⟨V, Γ, hΓ⟩ := Subfactor.exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM
      onL2_le_self ((hasFiniteIndex_iff N).1 h)
    exact (jonesIndex_eq_and_graphNorm_eq hN hM onL2_le_self isTrace_onL2 (θ := onL2Equiv M)
      tr_eq_inner (fun _ => leftMul_mem_onL2_iff) T hΓ).1.symm
  · exact (not_ne_iff.1 h).trans (not_ne_iff.1 (mt (hasFiniteIndex_iff N).2 h)).symm

/-- A standard λ-lattice is a standard invariant of a subfactor in the sense of the proofs exactly
when it is an official standard invariant of the inclusion that the subfactor is on `L²(M)`. -/
theorem isStandardInvariant_iff (N : Canon.Subfactor M)
    (L : Canon.Subfactor.StandardLambdaLattice) :
    N.IsStandardInvariant L ↔ Subfactor.IsStandardInvariant (onL2 N) (onL2 (self M))
      (ofOther L).toLambdaLattice.toCommutingSquareLattice := by
  have h (hN : N.HasFiniteIndex) := SubfactorModels.isStandardInvariant_iff
    (ofOther L).toLambdaLattice (isIIOneFactor_onL2 N) (isIIOneFactor_onL2 _) onL2_le_self
    isTrace_onL2 ((hasFiniteIndex_iff N).1 hN) (onL2Equiv M) tr_eq_inner
    (fun _ => leftMul_mem_onL2_iff) (ofOther L).isStandard
  rw [StandardLattice.toOther_ofOther] at h
  refine ⟨fun hL => (h ?_).1 hL, fun hL => (h ?_).2 hL⟩
  · obtain ⟨T, -⟩ := hL
    exact T.hasFiniteIndex
  · obtain ⟨-, B, _, _, _, _, T, e, t, hT, -⟩ := hL
    exact (hasFiniteIndex_iff N).2 hT.2.2.2.1

/-- The official trace-preserving conditional expectations of `M` onto a subfactor `N` are the one
map of the proofs. -/
theorem isTraceExpectation_iff (N : Canon.Subfactor M) (E : M → M) :
    Subfactor.IsTraceExpectation (tr (M := M)) N.toStarSubalgebra ⊤ E ↔
      ∀ x, E x = N.condExp x := by
  have h : Subfactor.IsTraceExpectation (tr (M := M)) N.toStarSubalgebra ⊤
      fun x => N.condExp x :=
    ⟨le_top, fun x _ => ⟨(N.condExp x).2, fun z hz => N.trace_mul_condExp ⟨z, hz⟩ x⟩,
      fun a _ b _ => tr_mul_comm a b, fun y _ hy => by
        obtain ⟨h, h'⟩ := Complex.pos_iff.1 (tr_star_mul_self_pos y hy)
        exact ⟨_, h, Complex.ext rfl h'.symm⟩⟩
  rw [TraceExpectation.isTraceExpectation_iff_eqOn h]
  exact ⟨fun h x => h StarSubalgebra.mem_top, fun h x _ => h x⟩

end Published2.Links.Subfactor
