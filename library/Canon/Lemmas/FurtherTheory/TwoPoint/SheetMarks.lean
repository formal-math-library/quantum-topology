/-
The marks on the doubles of the two-point sheets.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.FurtherTheory.TwoPoint.ArcBallColours

/-!
# Marks and colours over two-point sheets

The double of a two-point sphere has over the north pole the marks of the first field, on the
upper sheet with its left and on the lower sheet with its right object, and likewise over the south
pole; that of a two-point disc has at the top the mark of the first field.  So the colours of
balls with arcs read by the coordinates are forced.

## Main results

* `FurtherTheory.TwoPoint.sphere_colour`, `FurtherTheory.TwoPoint.disc_colour`: the marks.
* `FurtherTheory.TwoPoint.colour_unique_sphere`, `FurtherTheory.TwoPoint.colour_unique_disc`: the
  colours of arc balls.
-/

open CategoryTheory MonoidalCategory MonObj DGGPR Set
open DefectTQFT DefectTQFT.FRS
open scoped Manifold

noncomputable section

universe w v u

namespace FurtherTheory.TwoPoint

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

section Sphere

variable {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  {T : TwoPointSphere A i j i' j' φ φ'} {D : Double T.sheet}
  {coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)}

/-- **Marks over a two-point sphere**: at the pole `b` of sphere `n` there is a mark, coloured by
the left object of the field there if `n = 0` and by the right one if `n = 1`. -/
theorem sphere_colour (hco : IsSphereDoubleCoord T D coord) (n : Fin 2) (b : Bool) :
    ∃ q ∈ D.surface.marks, coord q.pt = (n, pole b) ∧
      q.colour = if n = 0 then (bif b then i else i') else (bif b then j else j') := by
  set x := T.sheet.bulkPt (T.bulkEquiv b)
  obtain ⟨q, hq, hpt, -, hcol, -⟩ := D.marks_bulk (T.bulkEquiv b) (decide (n = 0))
  have hpos : 0 < Real.sqrt (D.height x) := by
    refine Real.sqrt_pos.2 ((D.isBoundaryDefining.nonneg x).lt_of_ne fun h0 => ?_)
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
      (T.sheet.bulkPt_interior _) ((D.isBoundaryDefining.eq_zero_iff x).1 h0.symm)
  have hc : T.coord (D.incl q.pt).1 = pole b := by
    rw [hpt]
    exact (T.bulk_pole b).1
  have hl : T.sheet.bulkLeft (T.bulkEquiv b) = bif b then i else i' := by
    cases b
    exacts [T.lower_field.1, T.upper_field.1]
  have hr : T.sheet.bulkRight (T.bulkEquiv b) = bif b then j else j' := by
    cases b
    exacts [T.lower_field.2.1, T.upper_field.2.1]
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hco q.pt]
    fin_cases n
    · refine (if_pos ?_).trans (Prod.ext rfl hc)
      simpa [hpt] using hpos
    · refine (if_neg ?_).trans (Prod.ext rfl ?_)
      · simp [hpt]
      · rw [hc]
        simp [pole]
  · fin_cases n
    · simpa [hl] using hcol
    · simpa [hr] using hcol

variable [RightRigidCategory C] {colour : Fin 2 → Bool → C}
  {coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ}
  {B : DecoratedCobordism DecoratedSurface.empty D.surface}

/-- **The sheet assignment is forced**: arc balls over the double of a two-point sphere have `i`
and `i'` on the upper, `j` and `j'` on the lower sheet, at north and south. -/
theorem colour_unique_sphere (hco : IsSphereDoubleCoord T D coord)
    (hB : IsArcBalls coord colour coupon B) (n : Fin 2) (b : Bool) :
    colour n b = if n = 0 then (bif b then i else i') else (bif b then j else j') := by
  obtain ⟨q, hq, hpt, hcol⟩ := sphere_colour hco n b
  obtain ⟨n', b', r, hr, hpt', hcol'⟩ := exists_pole_colour hB hq
  have h := hpt.symm.trans hpt'
  obtain rfl : n = n' := congrArg Prod.fst h
  have hz : (if b then (1 : ℝ) else -1) = side b' * r :=
    congrArg (fun p : Fin 2 × (ℝ × ℝ × ℝ) => p.2.2.2) h
  obtain rfl : b' = b := by
    have hr0 := hr.1
    cases b <;> cases b' <;> first | rfl | (simp [side] at hz; linarith)
  exact hcol'.symm.trans hcol

end Sphere

section Disc

variable {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {T : TwoPointDisc A M N U U' ψ ψ'} {D : Double T.sheet}
  {coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ)}

/-- **Marks over a two-point disc**: the mark at the north pole is coloured `U`, that at the south
pole `U'`. -/
theorem disc_colour (hco : IsDiscDoubleCoord T D coord) (b : Bool) :
    ∃ q ∈ D.surface.marks, coord q.pt = (0, pole b) ∧ q.colour = bif b then U else U' := by
  obtain ⟨q, hq, hpt, -, hcol, -⟩ := D.marks_bdry (T.bdryEquiv b)
  have hc : T.coord (D.incl q.pt).1 = (0, side b) := by
    rw [hpt]
    exact (T.bdry_pole b).1
  refine ⟨q, hq, ?_, hcol.trans ?_⟩
  · rw [hco q.pt]
    simp only [hc]
    cases b <;> simp [pole, side]
  · cases b
    exacts [T.lower_field.1, T.upper_field.1]

variable [RightRigidCategory C] {colour : Fin 1 → Bool → C}
  {coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ}
  {B : DecoratedCobordism DecoratedSurface.empty D.surface}

/-- **The insertion points are forced**: a ball with an arc over the double of a two-point disc
has the colour `U` of the field at the top at the north pole and `U'` at the south pole. -/
theorem colour_unique_disc (hco : IsDiscDoubleCoord T D coord)
    (hB : IsArcBalls coord colour coupon B) (b : Bool) :
    colour 0 b = bif b then U else U' := by
  obtain ⟨q, hq, hpt, hcol⟩ := disc_colour hco b
  obtain ⟨n, b', r, hr, hpt', hcol'⟩ := exists_pole_colour hB hq
  have h := hpt.symm.trans hpt'
  obtain rfl : n = 0 := Subsingleton.elim _ _
  have hz : (if b then (1 : ℝ) else -1) = side b' * r :=
    congrArg (fun p : Fin 1 × (ℝ × ℝ × ℝ) => p.2.2.2) h
  obtain rfl : b' = b := by
    have hr0 := hr.1
    cases b <;> cases b' <;> first | rfl | (simp [side] at hz; linarith)
  exact hcol'.symm.trans hcol

end Disc

end FurtherTheory.TwoPoint

end
