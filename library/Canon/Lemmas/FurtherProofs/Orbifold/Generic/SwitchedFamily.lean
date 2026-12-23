/-
Families of equations over orbifolds whose terms are switched off.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTerm

/-!
# Families of equations whose terms are switched off

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.exists_switched`: the terms of a family are
  multiplied with a function of the parameter, and a late term is added.
-/

open scoped Manifold ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {R : ℝ} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- **The terms of a family are switched off** by a function of the parameter.  A late term is
added, which does not change. -/
theorem Family.IsCylindrical.exists_switched (hP : P.IsCylindrical W)
    (h0 : ∀ A x, P.fixedTerm.toFun A x = 0)
    (hPR : ∀ l, (P.metric l, P.term l) ∈ W.continuationData R) (hQ : W.IsLateTerm Q R) {χ : Λ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : ∃ P' : Family F Λ, P'.IsIn W Q (W.continuationData R) ∧
      P'.metric = P.metric ∧ ∀ l A x, P'.term l A x = χ l • P.term l A x + Q.toFun A x := by
  let P' : Family F Λ :=
    { P with
      fixedTerm := Q
      coefficient := fun m l => χ l * P.coefficient m l
      contDiff_coefficient := fun m => hχ.mul (P.contDiff_coefficient m) }
  have h1 (l A x) : P'.term l A x = χ l • P.term l A x + Q.toFun A x := by
    have h2 : P'.term l A x = Q.toFun A x + ∑ m, (χ l * P.coefficient m l) •
      (P.localTerm m).toFun A x := rfl
    have h3 : P.term l A x = P.fixedTerm.toFun A x + ∑ m, P.coefficient m l •
      (P.localTerm m).toFun A x := rfl
    rw [h2, h3, h0, zero_add, Finset.smul_sum, add_comm]
    simp only [mul_smul]
  obtain ⟨r, h2, h3⟩ := hP.exists_isLocalOver
  have hW : Continuous W.time := W.isEndSystem.contMDiff.continuous
  refine ⟨P', ⟨⟨⟨hP.isStraight, hQ.exists_isSliceTermAfter, r, ?_, h3⟩, rfl, fun l x hx => ?_⟩,
    fun l => ?_⟩, rfl, h1⟩
  · exact hQ.isLocalOver.mono fun x y h => by rw [h]
  · obtain ⟨r', -, h4, h5⟩ := (hPR l).1
    have h6 : R ≤ W.time x := closure_minimal hQ.le_time (isClosed_le continuous_const hW) hx
    filter_upwards [(isOpen_lt continuous_const hW).mem_nhds (h4.trans_le h6)] with y hy
    exact h5 y hy
  · exact QuaternionBundle.Ends.mem_continuationData_add (hPR l) hQ.isLate (h1 l)

end FurtherProofs.Orbifold
