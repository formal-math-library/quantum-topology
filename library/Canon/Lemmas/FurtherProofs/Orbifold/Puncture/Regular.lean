/-
Families of perturbations which are regular on a four-orbifold without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedDimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.UniversalCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Filled
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.SmoothSolutions

/-!
# Regular families without finitely many points

A family of perturbations on a four-orbifold which does not change near some points is regular on
all bundles which are the same near a closed set.  Then it is so without these points, too.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.isRegularTo`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.isRegularBelow`
-/

open scoped Manifold ContDiff Quaternion
open Set Function
open FurtherProofs.InstantonKnot (isOntoOver_top)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M']
  [OrbifoldSpace I M'] [T2Space M'] [SigmaCompactSpace M'] [MeasurableSpace M'] [BorelSpace M']
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type} [Finite κ] [Finite ι]
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice]
  [∀ i, ConnectedSpace (N₀ i).Slice] {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K C : Set M}

namespace IsPulled

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {P' : Family F' Λ} {p : Puncture W' W j q K} (hP : p.IsPulled P' P)
  (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0) (hN : ∀ k, (N k).term.IsRegular)
  (hN' : ∀ i, (N₀ i).term.IsRegular)
  (ht : ∀ i, Subsingleton ((N₀ i).Orbit (N₀ i).bundle.automorphisms))
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hPc : P.IsCylindrical W)
  (hPc' : P'.IsCylindrical W') (hCK : Disjoint C K)
include hP h0 hN hN' ht hW hPc hPc' hCK

/-- **Regular solutions** without the points come from solutions on related bundles. -/
theorem isRegularTo {L : Set Λ} {k : ℤ} (h : P.IsRegularBelow W C L k) (x) :
    (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ L} k := by
  rintro ⟨l, A'⟩ ⟨hz, hx, hl⟩ L' hL' hF hi
  obtain ⟨T₁, F₁, h₁, p₁, A, hq, hA, hAx, hg⟩ :=
    hP.exists_isSolution h0 hN hN' ht hPc' h.isClosed h.mem hCK h.isWithin hz hx
  have hc := hPc.carry_of_isRelative h₁ h.isClosed h.isWithin h.mem
  have hB := (hq.isSolution_iff hA.isField.1).2 hA
  have hI := P'.isGaugeInvariant_problem (F'.theory.isCondition_of_subsingleton fun _ _ => ())
  obtain ⟨L₁', hL₁', hF₁', hi₁'⟩ :=
    Problem.HasDimension.of_isGaugeEquivalent hI hz.isField hB.isField hg.symm ⟨L', hL', hF, rfl⟩
  obtain ⟨L₁, hL₁, hF₁, hi₁⟩ := (hq.hasDimension_iff h0 hN hN' hW hc hPc' (f := fun _ => ())
    contDiff_const hA hAx).1 ⟨L₁', hL₁', hF₁', rfl⟩
  have h1 := h.isRegularTo h₁ _ (l, A) ⟨hA, hAx, hl⟩ L₁ hL₁ hF₁ (by omega)
  exact isOntoOver_top.1 (hL₁'.isOntoOver hI hB.isField hz.isField hg hL' (isOntoOver_top.2
    ((hq.surjective_iff h0 hN hN' hW hc hPc' (f := fun _ => ()) contDiff_const hA hAx hL₁ hL₁').2
      h1)))

/-- **Regular families** are regular without the points. -/
theorem isRegularBelow (hPC : ∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S) {L : Set Λ} {k : ℤ}
    (h : P.IsRegularBelow W C L k) : P'.IsRegularBelow W' (p.outer C) L k where
  isClosed := p.isClosed_outer h.isClosed
  mem := p.mem_outer h.mem
  isWithin := hPC _ subset_union_left
  isRegularTo h' x := by
    obtain ⟨T₁, F₁, h₁, ⟨p₁⟩⟩ := p.exists_isRelative_of h.isClosed h.mem h'
    exact (hP.carryFamily h.isClosed hCK h.isWithin (p.isClosed_outer h.isClosed) subset_union_left
      hPC h₁ h' p₁).isRegularTo h0 hN hN' ht hW
        (hPc.carry_of_isRelative h₁ h.isClosed h.isWithin h.mem)
        (hPc'.carry_of_isRelative h' _ _ _) hCK (h.carryFamily h₁) x

end IsPulled

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
