/-
Flat connections on the halves have the index zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SumNumbers

/-!
# The index of flat connections on the halves

If the slice of a half is flat and its anti-self-dual connections are regular, then its flat
connections have the index zero.  So their slices determine the charge and the index of closed sums.

## Main result

* `FurtherProofs.InstantonKnot.Half.hasFlatSlice`: the theorem.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X] {K : SliceDatum J} {ε : ℝ}
  {L : Half I X K ε}

/-- **Flat connections on a half** have the index zero. -/
theorem Half.hasFlatSlice (hL : ∀ d, L.ends.IsRegularUpTo 0 d) (hK : K.frame.IsParallel)
    {a : {a // K.term.IsCritical a}} {ι : Type*} [Nonempty ι] {A : ι → X → FormSpace}
    (hA : (L.ends.endAt (.inl ())).IsFlatSystem a.1 A) : L.HasFlatSlice a.1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨κ, hT⟩ := L.exists_hasPlaneFactor
  have hc (k : Unit ⊕ Empty) : (L.ends.toEnd k).IsConstantAfter (A i) (singleLimit ⟦a⟧ k) 0 := by
    rcases k with ⟨⟩ | ⟨⟨⟩⟩
    exact ⟨a, rfl, hA.apply_map i⟩
  have hb := L.ends.exists_norm_le (hA.isConnection i) hc
  exact ⟨A i, hA.isConnection i, hA.curvature_eq_zero i, hA.apply_map i,
    (L.ends.isRegular_of_curvature_eq_zero hT (by rintro (_ | ⟨⟨⟩⟩); exact hK) hL
      ⟨hA.isConnection i, hb⟩ ⟨A i, 0, hA.isConnection i, .of_isNear (.refl _ _), hc⟩
        (hA.curvature_eq_zero i)).2.hasDimension⟩

end FurtherProofs.InstantonKnot
