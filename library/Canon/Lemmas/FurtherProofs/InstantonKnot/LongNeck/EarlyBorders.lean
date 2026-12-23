/-
Linearised equations which become invertible before a given time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ConstantNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CompactBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitClasses

/-!
# Further unknowns and equations before a given time

The linearised equation at a connection over a manifold with ends becomes invertible with finitely
many further unknowns and equations.  They live in a compact set, so before some time.

## Main definition

* `FurtherProofs.InstantonKnot.Family.HasBorder P W B ρ`: further unknowns and equations which
  live before the time `ρ`, at a connection with the limits `B`.

## Main result

* `FurtherProofs.InstantonKnot.Family.IsCylindrical.eventually_hasBorder`: **they exist**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {B : ∀ k, {B // (N k).term.IsCritical B}} {P : Family F Unit}

variable (P W B) in
/-- The linearised equation at a connection which is constant on the ends, with the limits `B`, has
further unknowns and equations which live before the time `ρ` and make it invertible. -/
def HasBorder (ρ : ℝ) : Prop :=
  ∃ (A : M → FormSpace) (p q : ℕ) (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)), W.IsConstant B A ∧
      corner S = P.operator () A ∧ S.IsInvertible ∧ LivesIn {x | W.time x ≤ ρ} S

/-- **Late times** after which nothing is added exist for all limits. -/
theorem IsCylindrical.eventually_hasBorder [J.Boundaryless] [Finite κ] (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) (B : ∀ k, {B // (N k).term.IsCritical B}) :
    ∀ᶠ ρ in atTop, P.HasBorder W B ρ := by
  have := Fintype.ofFinite κ
  obtain ⟨A, hA⟩ := W.exists_isConstant B
  have h1 : A ∈ W.constant B := ⟨hA.isConnection, 1, hA.apply_map⟩
  obtain ⟨p, q, S, hS, hi⟩ := exists_corner_eq <| QuaternionBundle.Ends.isFredholm_operator
    (l := ()) hP hN (hP.posDef ()) (QuaternionBundle.Ends.isField_of_mem_constant h1) hA.mem_near
  obtain ⟨K, S', hK, hS', hi', hl⟩ := exists_livesIn hi
  obtain ⟨ρ, hρ⟩ := (hK.image W.isEndSystem.contMDiff.continuous).bddAbove
  filter_upwards [eventually_ge_atTop ρ] with R hR
  exact ⟨A, p, q, S', hA, hS'.trans hS, hi', hl.mono fun x hx =>
    (hρ (mem_image_of_mem _ hx)).trans hR⟩

end FurtherProofs.InstantonKnot.Family
