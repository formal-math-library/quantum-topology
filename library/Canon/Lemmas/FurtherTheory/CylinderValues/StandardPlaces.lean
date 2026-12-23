/-
Framed tangles with standard ends and their diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.MoveValues

/-!
# Standard ends

In a diagram of a framed tangle with standard ends the arcs start and end at the standard places.
The standard ends are fixed by the size of the box, and a rescaling puts the tangle into a box of
any size.

## Main definitions

* `FurtherTheory.CylinderValues.HasStandardPlaces`: a diagram whose arcs have their standard places.

## Main results

* `FurtherTheory.CylinderValues.hasStandardPlaces_of_presents`.
* `FurtherTheory.CylinderValues.endPoint_eq_of_hasStandardEnds`.
* `FurtherTheory.CylinderValues.exists_standardEnds_box`.
-/

open Set TangleB FiniteTypeFoundations

noncomputable section

namespace FurtherTheory.CylinderValues

variable {g f k k' : ℕ}

/-- The arcs of a diagram start and end at the standard places, and its other components are
circles. -/
structure HasStandardPlaces (D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)) : Prop where
  /-- The components that stand for arcs are arcs, and the others are circles. -/
  closed : ∀ x, D.closed x = x.isRight
  /-- Every arc starts at its first place. -/
  entry : ∀ i, D.entryPlace (.inl i) = endPlace i false
  /-- Every arc ends at its last place. -/
  exit : ∀ i, D.exitPlace (.inl i) = endPlace i true

/-- **A diagram of a tangle with standard ends** has the standard places. -/
theorem hasStandardPlaces_of_presents {S : FramedTangleB (g + f) k} (hS : HasStandardEnds S)
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S) :
    HasStandardPlaces D :=
  ⟨fun x => (hD.closed_eq x).trans (by rcases x with x | x <;> rfl),
    fun i => hS.entryPlace_eq hD (a := i) rfl, fun i => hS.exitPlace_eq hD (a := i) rfl⟩

/-- Framed tangles with standard ends in boxes of the same size have the same ends. -/
theorem endPoint_eq_of_hasStandardEnds {T : FramedTangleB (g + f) k} {T' : FramedTangleB (g + f) k'}
    (h : HasStandardEnds T) (h' : HasStandardEnds T') (hw : T.width = T'.width)
    (hh : T.height = T'.height) (d : Fin (g + f) × Bool) :
    T'.toTangleB.endPoint d = T.toTangleB.endPoint d := by
  obtain ⟨i, b⟩ := d
  obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := g) (n := f)).surjective i
  have e := (h' a b).trans (h a b).symm
  have e0 := congrArg (fun q : Space => q 0) e
  have e1 := congrArg (fun q : Space => q 1) e
  have e2 := congrArg (fun q : Space => q 2) e
  simp only [boxToCube, PiLp.toLp_apply, Matrix.cons_val, hw, hh] at e0 e1 e2
  have hW := T'.width_pos
  have hH := T'.height_pos
  refine Prod.ext ?_ (Prod.ext e1 ?_)
  · field_simp at e0
    linarith
  · field_simp at e2
    linarith

/-- **Framed tangles with standard ends** can be put into a box of any size. -/
theorem exists_standardEnds_box {T : FramedTangleB (g + f) k} (h : HasStandardEnds T) {W H : ℝ}
    (hW : 0 < W) (hH : 0 < H) : ∃ T' : FramedTangleB (g + f) k, T.IsotopicB T' ∧
      HasStandardEnds T' ∧ T'.width = W ∧ T'.height = H := by
  have hw := T.width_pos
  have hh := T.height_pos
  refine ⟨T.rescale (fun x => W / T.width * x) (fun z => H / T.height * z)
    (FramedTangleB.isIncrDiffeo_const_mul (by positivity))
    (FramedTangleB.isIncrDiffeo_const_mul (by positivity)) (mul_zero _) (mul_zero _),
    FramedTangleB.isotopic_rescale T _ _ _ _, fun a b => ?_, ?_, ?_⟩
  · have e : ∀ {c w x : ℝ}, 0 < c → 0 < w → 2 * (c * x) / (c * w) - 1 = 2 * x / w - 1 :=
      fun hc hw => by field_simp
    refine Eq.trans ?_ (h a b)
    have e1 := e (x := (T.endPoint (finSumFinEquiv a, b)).1) (div_pos hW hw) hw
    have e2 := e (x := (T.endPoint (finSumFinEquiv a, b)).2.2) (div_pos hH hh) hh
    simp only [boxToCube]
    rw [← e1, ← e2]
    rfl
  · exact div_mul_cancel₀ _ hw.ne'
  · exact div_mul_cancel₀ _ hh.ne'

end FurtherTheory.CylinderValues

end
