/-
Families of equations on four-orbifolds whose ends begin later.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Cylindrical families on later ends

The ends of a four-orbifold may begin later.  The families of equations which are given by the
slices far out are so for the later ends.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.late`
-/

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {R : ℝ} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- **Cylindrical families** are so for later ends. -/
theorem Family.IsCylindrical.late (h : P.IsCylindrical W) (hR : 0 ≤ R) :
    P.IsCylindrical (W.late hR) := by
  obtain ⟨r, h⟩ := h.eventually.exists
  have h0 (x : M) : max r ((W.late hR).time x) = max r (max r (W.time x) - R) := by
    rw [W.time_late, ← max_sub_sub_right, ← max_assoc, max_eq_left (sub_le_self r hR)]
  have h1 (x y : M) (hxy : max r (W.time y) = max r (W.time x)) :
      max r ((W.late hR).time y) = max r ((W.late hR).time x) := by
    rw [h0, h0, hxy]
  refine ⟨h.isStraight, ⟨r, fun k A hA t y ht => ?_⟩, r, h.isLocalOver.mono h1,
    fun m => (h.isLocalOver_localTerm m).mono h1⟩
  refine h.isSliceTermAfter k A hA (t + ε k * R) y ?_
  change r < ε k * (t + ε k * R)
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  exact lt_add_of_lt_of_nonneg ht hR

end FurtherProofs.Orbifold
