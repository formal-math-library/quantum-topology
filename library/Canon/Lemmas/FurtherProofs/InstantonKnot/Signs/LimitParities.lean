/-
Parities of the linearised equations with given limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GlueingParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineMoved

/-!
# Parities of the linearised equations with given limits

The operators over a four-manifold with ends, or over a cylinder, which have given limits have
indices of one parity.  If one of them moves in time, its limits stay the same.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.hasParity_limitLines`: **the parities over a cylinder**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.hasParity_limitClass`: **the parities over a
  manifold with ends**.
* `FurtherProofs.InstantonKnot.SliceDatum.comp_comp_mem_limitLines`: moves in time.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {B C : {B // N.term.IsCritical B}}

/-- **The parities** of the operators over a cylinder are the sums of the degrees of the limits. -/
theorem hasParity_limitLines (hN : N.term.IsRegular) {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    (B C : {B // N.term.IsCritical B}) : HasParity (N.limitLines 1 B C) (d ⟦B⟧ + d ⟦C⟧) := by
  obtain ⟨A, hA, h₁, h₂, h⟩ := N.cylinder.exists_operator_mem_limitLines (Λ := Unit) (.inr 0) B C
  obtain ⟨_, h3⟩ := ((N.cylinder.hasCylinder (.inr 0) hN).isGlueing B B C).exists
  have h4 := mem_near_of_forall hA.1 (B := B) (C := C) (R := 1)
    (fun t y ht => h₁ t y (show (1 : ℝ) * t < -1 by linarith))
      fun t y ht => h₂ t y (show 1 < (1 : ℝ) * t by linarith)
  exact h3.second.hasParity_of_mem (h ()) fun R hR hi =>
    hd (z := ((), A)) (N.cylinder.near_subset _ h4) hR hi

/-- Operators which are moved in time have the same limits. -/
theorem comp_comp_mem_limitLines {T : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hT : T ∈ N.limitLines 1 B C) (c : ℝ) :
    (((N.frame.isIdentification_translate c).lpEquiv (ImaginaryForm 4) rfl rfl).symm :
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume →L[ℝ] _) ∘L T ∘L
        ((MetricBundle.IsIdentification.jetEquiv (F := N.bundle.cylinder.imaginaryForms)
          (F' := N.bundle.cylinder.imaginaryForms)
          ((N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) rfl rfl :
            N.bundle.cylinder.imaginaryForms.jets ≃ₗᵢ[ℝ] N.bundle.cylinder.imaginaryForms.jets) :
              N.bundle.cylinder.imaginaryForms.jets →L[ℝ] _) ∈ N.limitLines 1 B C := by
  exact MetricBundle.moveLp_symm_comp_mem_lineOperators (Ψ := (N.cylinder.toEnd (.inr 0)).toEnd)
    (F := N.bundle.imaginaryPairs) (F' := N.bundle.cylinder.imaginaryForms)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) hT c

end SliceDatum

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {W : F.Ends N ε} {l : Λ}

/-- **The parities** of the operators with given limits. -/
theorem hasParity_limitClass (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : ∀ x, ((P.metric l).toFun x).PosDef) {a : (∀ k, (N k).CriticalClass) → ZMod 2}
    (ha : W.HasParity P a) (B : ∀ k, {B // (N k).term.IsCritical B}) :
    InstantonKnot.HasParity (W.limitClass P l B) (a fun k => ⟦B k⟧) := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  have h1 := W.near_subset B (constant_subset_near hA)
  exact ((hasEnds hN hP hl).isOperatorClass B).hasParity_of_mem (operator_mem_limitClass (l := l) hP
    (isField_of_mem_constant hA) (constant_subset_near hA)) fun R hR hi => ha (z := (l, A)) h1 hR hi

/-- **A change of a limit** changes the parity by the degrees of the limits. -/
theorem parity_update_add (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (hl : ∀ x, ((P.metric l).toFun x).PosDef) {a : (∀ k, (N k).CriticalClass) → ZMod 2}
    (ha : W.HasParity P a) {d : ∀ k, (N k).CriticalClass → ZMod 2}
    (hd : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      d k (x (.inl 0)) + d k (x (.inr 0))) (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ)
    (C : {B // (N k).term.IsCritical B}) :
    (a fun j => ⟦update B k C j⟧) + (a fun j => ⟦B j⟧) = d k ⟦B k⟧ + d k ⟦C⟧ := by
  have h := hasEnds hN hP hl
  have h1 := hasParity_limitClass hP hN hl ha
  have h2 : InstantonKnot.HasParity ((N k).limitLines (ε k) (B k) C) (d k ⟦B k⟧ + d k ⟦C⟧) := by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk <;> rw [hk]
    · exact SliceDatum.hasParity_limitLines (hN k) (hd k) _ _
    · rw [SliceDatum.limitLines_neg_one, add_comm (d k _)]
      exact SliceDatum.hasParity_limitLines (hN k) (hd k) _ _
  rw [(h1 (update B k C)).unique ((h.isGlueing B k C).hasParity (h1 B) h2) (h.isOperatorClass _),
    add_right_comm, CharTwo.add_self_eq_zero, zero_add]

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
