/-
Families over orbifolds which are constant along a face of their parameters.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RegularParameters
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Complete

/-!
# Constant faces

A family of equations over a four-orbifold gets one more parameter, on which the equations do not
depend.  Then the dimensions of the solutions are larger by one.  So the new family looks complete
everywhere if the old one is regular up to the dimension zero.

## Main result

* `FurtherProofs.Orbifold.Family.IsAlmostComplete.isCompleteAlong_comp`
-/

open scoped ContDiff
open Filter Module

namespace FurtherProofs.Orbifold.Family

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ Λ' : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] {P : Family F Λ'}

/-- **Constant faces**: with one more parameter, on which the equations do not depend, the family
looks complete. -/
theorem IsAlmostComplete.isCompleteAlong_comp {ν : ℕ} (h : P.IsAlmostComplete W)
    (hM : HasIndexStep ν I M) (hN : ∀ k, (N k).IsMorse) (hP : P.IsCylindrical W)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (e : (Λ' × ℝ) ≃L[ℝ] Λ) {f : Λ → Λ'} (hf : ContDiff ℝ ∞ f) (hfe : ∀ l, f l = (e.symm l).1)
    (ℱ : Filter Λ) : (P.comp hf).IsCompleteAlong W ℱ := by
  have (k : κ) := (hN k).connectedSpace
  have h0 : finrank ℝ Λ = finrank ℝ Λ' + 1 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_prod, finrank_self]
  refine ⟨.of_forall fun l x => ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun l' : Λ' => e (l', (e.symm l).2) := by fun_prop
    have h2 := isRegularTo_of_comp (fun k => (hN k).isRegular) (P := P.comp hf) (k := 0)
      ⟨fun l => hP.isStraight (f l), hP.isAdapted, hP.exists_isLocalOver⟩ h1 (l := f l) <|
        (coincides (P' := (P.comp hf).comp h1) (P := P) fun l' =>
          ⟨congrArg P.metric (by simp [hfe]), fun A _ => congrArg (P.term · A)
            (by simp [hfe])⟩).isRegularTo_iff.2 fun z hz => h.isRegularTo x z ⟨hz.1, hz.2.1⟩
    rw [show e (f l, (e.symm l).2) = l by simp [hfe], h0] at h2
    convert h2 using 1
    push_cast
    ring
  · have h1 := (h.hasDimensionsAlong_top hM hN hP hW).comp hf (𝒢 := ℱ) tendsto_top
    convert h1 using 1
    rw [h0]
    push_cast
    ring

end FurtherProofs.Orbifold.Family
