import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Comparison
import Canon.CobordismLow.Framed.Examples

/-!
# The positively framed point as a two-dimensional bordism

`CobordismLow.DimensionTwo.Framed.framesPoint` is the vertex of the higher bordism category given
by the positively framed point `CobordismLow.FramedPoints.positive`: its manifold is the product of
this point with the open unit square of times, with the two vectors of the point at every place.

## Main results

* `Published3.Links.PositivelyFramedPoint.eq_framesPoint_iff`: the characterisation of `framesPoint`
  by the framed point.
-/

open CategoryTheory Simplicial Set Canon.Bordism CobordismLow
open CobordismLow.FramedPoints (positive)
open CobordismLow.DimensionTwo.Framed (framesPoint)

noncomputable section

namespace Published3.Links.PositivelyFramedPoint

/-- The points of `framesPoint` lie over the point of `positive`. -/
theorem mem_total_framesPoint (p : Point 2 0) : p ∈ (BordismFamily.point 2 0).total ↔
    (∃ x ∈ positive.carrier, p.1.1 = x) ∧ ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1 := by
  rw [BordismFamily.total_point]
  refine and_congr_left' ?_
  simp only [positive, FramedPoints.singleton, Finset.mem_singleton, exists_eq_left]
  rfl

/-- The vectors of `positive` are the standard basis vectors. -/
theorem frame_positive {x : CobordismLow.Ambient} (hx : x ∈ positive.carrier) (i : Fin 2) :
    ![(positive.frame x i).1, (positive.frame x i).2] = Pi.single i 1 := by
  obtain rfl : x = 0 := Finset.mem_singleton.1 hx
  simp only [positive, FramedPoints.singleton, if_pos]
  fin_cases i <;> ext j <;> fin_cases j <;> simp

/-- **`framesPoint` is the product of the positively framed point with the open unit square**: it is
the bordism with two vectors whose intervals of times are the unit intervals, whose points are those
over the point of `positive` with both times in `(0, 1)`, and whose vectors are those of
`positive`. -/
theorem eq_framesPoint_iff
    (σ : StructuredFamily (fieldStructure (frameType 2 2)) 1 (fun _ ↦ 0) ⦋0⦌) :
    σ = framesPoint ↔ σ.family.intervals = unitGrid _ _ ∧
      (∀ p, p ∈ σ.family.total ↔
        (∃ x ∈ positive.carrier, p.1.1 = x) ∧ ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ p, ∀ x ∈ positive.carrier, ∀ i, Opens.value σ p i =
        (0, ![(positive.frame x i).1, (positive.frame x i).2]) := by
  constructor
  · rintro rfl
    exact ⟨rfl, mem_total_framesPoint, fun p x hx i ↦
      congrArg (Prod.mk 0) (frame_positive hx i).symm⟩
  · rintro ⟨hi, ht, hv⟩
    have htotal : σ.family.total = (BordismFamily.point 2 0).total :=
      Set.ext fun p ↦ (ht p).trans (mem_total_framesPoint p).symm
    have hpart {τ : BordismFamily 2 1 (fun _ ↦ 0) 0} : τ.total = τ.part 0 :=
      iSup_unique τ.part
    refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hi (funext fun β ↦ ?_))
      fun p hp hp' ↦ funext fun i ↦ ?_
    · rw [Subsingleton.elim β 0, ← hpart, htotal, hpart]
      rfl
    · exact (hv ⟨p, hp⟩ 0 (Finset.mem_singleton_self 0) i).trans
        (congrArg (Prod.mk 0) (frame_positive (Finset.mem_singleton_self 0) i))

end Published3.Links.PositivelyFramedPoint
