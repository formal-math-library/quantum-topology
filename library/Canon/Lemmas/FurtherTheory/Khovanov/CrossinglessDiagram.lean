/-
The Khovanov complex and homology of a diagram without crossings.
-/
import Canon.Khovanov.KhovanovComplex
import Canon.Khovanov.KhovanovHomology
import Canon.Lemmas.Khovanov.ReducedUnknot

/-!
# Diagrams without crossings

The Khovanov complex of a diagram without crossings lives in homological degree `0`, where its
homology is free on the labellings of the circles.

* `FurtherTheory.Crossingless.subsingleton_khovanovComplex`: the other terms of the complex vanish.
* `FurtherTheory.Crossingless.khovanovHomology_linearEquiv`: the homology.
-/

open Diagram KhovanovB

namespace FurtherTheory.Crossingless

/-- The Khovanov complex of a diagram without crossings lives in homological degree `0`. -/
theorem subsingleton_khovanovComplex {D : PD} (hD : D.numCrossings = 0)
    (o : D.Orientation) (j : ℤ) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton ((khovanovComplex D o j).X i) := by
  have hempty := isEmpty_crossing hD
  refine subsingleton_bracketPiece_of_degrees ℤ D _ _ fun x hx => hi ?_
  have h := hx.1
  rw [height_of_numCrossings_eq_zero hD, Finset.card_eq_zero.2
    (Finset.eq_empty_of_forall_notMem fun c _ => (hempty.false c).elim)] at h
  simpa using h.symm

/-- The Khovanov homology of a diagram without crossings vanishes outside homological degree `0`,
where its part of degree `m` is free on the labellings of the circles by `1` and `x` of degree
`m`. -/
theorem khovanovHomology_linearEquiv {D : PD} (hD : D.numCrossings = 0)
    (o : D.Orientation) (r m : ℤ) :
    (r ≠ 0 → Subsingleton (khovanovHomology D o r m)) ∧
      Nonempty (khovanovHomology D o 0 m ≃ₗ[ℤ]
        ({c : Fin D.loops → Bool // ∑ i, (if c i then (-1 : ℤ) else 1) = m} → ℤ)) := by
  have hempty := isEmpty_crossing hD
  have hfil : ∀ s : Finset D.Crossing, s.card = 0 := fun s =>
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c _ => (hempty.false c).elim)
  have key : ∀ i j i' j' : ℤ, i' = i → j' = j → Nonempty (bracketHomology ℤ D i' j' ≃ₗ[ℤ]
      ({x : EnhancedState D // x.height = i ∧ x.qDegree = j} → ℤ)) := by
    rintro i j _ _ rfl rfl
    exact nonempty_bracketHomology_linearEquiv_of_differential_eq_zero ℤ
      (differential_eq_zero_of_crossingless ℤ hD) _ _
  have key' : ∀ i : ℤ, Nonempty (khovanovHomology D o i m ≃ₗ[ℤ]
      ({x : EnhancedState D // x.height = i ∧ x.qDegree = m} → ℤ)) := fun i =>
    key i m _ _ (by simp [hfil]) (by simp [hfil])
  refine ⟨fun hr => ?_, ?_⟩
  · obtain ⟨e⟩ := key' r
    have : IsEmpty {x : EnhancedState D // x.height = r ∧ x.qDegree = m} :=
      ⟨fun x => hr (by rw [← x.2.1, height_of_numCrossings_eq_zero hD])⟩
    exact e.toEquiv.subsingleton
  · obtain ⟨e⟩ := key' 0
    exact ⟨e.trans (LinearEquiv.funCongrLeft ℤ ℤ
      ((enhancedStateEquivOfCrossingless hD).subtypeEquiv fun x => by
        rw [height_of_numCrossings_eq_zero hD, qDegree_of_numCrossings_eq_zero hD]
        simp)).symm⟩

end FurtherTheory.Crossingless
