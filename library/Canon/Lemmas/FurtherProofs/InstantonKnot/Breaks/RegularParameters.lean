/-
Regular solutions of families whose parameters depend on others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Composite

/-!
# Regular solutions and more parameters

The metrics and perturbations of a family over a four-manifold with cylindrical ends may be
restricted to parameters which are smooth functions of others.  If a solution is regular for the
restricted family, it is so for the whole one, where its dimension is larger.

## Main result

* `FurtherProofs.InstantonKnot.Family.isRegularTo_of_comp`
-/

open scoped Manifold ContDiff
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {Λ Λ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']

/-- **Solutions which are regular for some of the parameters** are regular. -/
theorem Family.isRegularTo_of_comp (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hN : ∀ k, (N k).term.IsRegular) {P : Family F Λ} (hP : P.IsCylindrical W) {f : Λ' → Λ}
    (hf : ContDiff ℝ ∞ f) {l : Λ'} {x : ∀ k, (N k).CriticalClass} {k : ℤ}
    (h : ((P.comp hf).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 = l} k) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 = f l}
      (k + finrank ℝ Λ - finrank ℝ Λ') := by
  rintro ⟨m, A⟩ ⟨hz, hx, hm⟩ L hL hF hd
  obtain rfl : m = f l := hm
  obtain ⟨_, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨c, -, hc, -⟩ := W.exists_hasIndices hE hE' hN hP.isAdapted
    fun k => ((N k).isCylindricalAfter_family (Λ := Unit)).isCylindrical.isAdapted
  obtain ⟨d₁, h1, h2⟩ := hc.exists_hasDimension hN hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()) (hP.posDef _) hz.isField
      hz.equation_eq_zero hx
  obtain ⟨d₂, ⟨L', hL', hF', rfl⟩, h4⟩ := Ends.HasIndices.exists_hasDimension (P := P.comp hf)
    hN hc hP.isAdapted
    (F.theory.isCondition_of_subsingleton fun (_ : Λ') _ => ()) (z := (l, A)) (hP.posDef _)
      hz.isField hz.equation_eq_zero hx
  have h5 : (L.toLinearMap.index : ℝ) - finrank ℝ Λ = L'.toLinearMap.index - finrank ℝ Λ' := by
    rw [← Ends.hasDimension_eq h1 ⟨L, hL, hF, rfl⟩, h2, h4]
    ring
  have h6 : L.toLinearMap.index - finrank ℝ Λ = L'.toLinearMap.index - finrank ℝ Λ' := by
    exact_mod_cast h5
  have h7 := h (l, A) ⟨⟨hz.isField, hz.equation_eq_zero, rfl⟩, hx, rfl⟩ L' hL' hF' (by omega)
  rw [hL'.eq (Family.isLinearization_comp (F.imaginaryForms.isEmbedded hS) hf hz hL)] at h7
  exact .of_comp h7

end FurtherProofs.InstantonKnot
