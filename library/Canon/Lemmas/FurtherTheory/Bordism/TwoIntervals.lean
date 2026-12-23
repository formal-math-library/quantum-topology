/-
Two intervals of length one, glued end to end, make one of length two.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.IntervalBordism

/-!
# Two intervals one after the other

The gluing of the interval `[0, 1]` with itself is a segment of length two.  The distance from its
incoming end is `s` at the point `s` of the first interval and `1 + s` at the point `s` of the
second; it is a homeomorphism of the gluing, which is compact, with `[0, 2]`.

## Main definitions

* `FurtherTheory.distanceFromStart`: the distance of a point of the gluing from the incoming end.

## Main results

* `FurtherTheory.outCollar_interval_eq_one_iff`, `FurtherTheory.inCollar_interval_eq_zero_iff`: the
  ends of the interval.
* `FurtherTheory.continuous_distanceFromStart`, `FurtherTheory.bijOn_distanceFromStart`: the
  distance is continuous and takes each value in `[0, 2]` once.
-/

open BordismB Set Manifold

noncomputable section

namespace FurtherTheory

/-- A point of the incoming collar of the interval is the end `0` only at height zero. -/
theorem inCollar_interval_eq_zero_iff (q : EuclideanHalfSpace 1 × point.carrier) :
    ((show Icc (0 : ℝ) 1 from interval.inCollar q) : ℝ) = 0 ↔ halfLineCoord q.1 = 0 :=
  cylinderInCollar_fst_eq_zero_iff (X := EuclideanSpace ℝ (Fin 0)) q

/-- A point of the outgoing collar of the interval is the end `1` only at height zero. -/
theorem outCollar_interval_eq_one_iff (q : EuclideanHalfSpace 1 × point.carrier) :
    ((show Icc (0 : ℝ) 1 from interval.outCollar q) : ℝ) = 1 ↔ halfLineCoord q.1 = 0 :=
  cylinderOutCollar_fst_eq_one_iff (X := EuclideanSpace ℝ (Fin 0)) q

/-- At the seam of two intervals of length one the distances from the incoming end agree: the first
interval ends at `1`, and the second begins there. -/
theorem seam_eq (y : point.carrier) :
    ((show Icc (0 : ℝ) 1 from interval.outCollar (halfLineMk 0, y)) : ℝ) =
      1 + ((show Icc (0 : ℝ) 1 from interval.inCollar (halfLineMk 0, y)) : ℝ) := by
  have h : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  rw [(outCollar_interval_eq_one_iff _).2 h, (inCollar_interval_eq_zero_iff _).2 h, add_zero]

/-- The distance of a point of two intervals of length one, glued end to end, from the incoming
end. -/
def distanceFromStart : (glue interval interval).carrier → ℝ :=
  GluedSpace.desc (fun s : Icc (0 : ℝ) 1 => (s : ℝ)) (fun s : Icc (0 : ℝ) 1 => 1 + (s : ℝ)) seam_eq

/-- The distance from the incoming end of two intervals, glued end to end, is continuous. -/
theorem continuous_distanceFromStart : Continuous distanceFromStart :=
  GluedSpace.continuous_desc (A := Icc (0 : ℝ) 1) (B := Icc (0 : ℝ) 1) seam_eq
    continuous_subtype_val (continuous_const.add continuous_subtype_val)

/-- The gluing of two intervals of length one is an interval of length two: the distance from its
incoming end takes each value in `[0, 2]` once. -/
theorem bijOn_distanceFromStart : BijOn distanceFromStart univ (Icc 0 2) := by
  refine ⟨fun x _ => ?_, Function.Injective.injOn (GluedSpace.desc_injective (A := Icc (0 : ℝ) 1)
    (B := Icc (0 : ℝ) 1) seam_eq Subtype.val_injective
    (fun s t h => Subtype.ext (add_left_cancel h)) fun s t h => ?_), fun r hr => ?_⟩
  · obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ :=
      GluedSpace.exists_inl_or_inr (A := Icc (0 : ℝ) 1) (B := Icc (0 : ℝ) 1) x
    · exact ⟨s.2.1, s.2.2.trans one_le_two⟩
    · exact ⟨add_nonneg zero_le_one s.2.1, (add_le_add_right s.2.2 1).trans_eq one_add_one_eq_two⟩
  · have hs : (s : ℝ) = 1 := le_antisymm s.2.2 (h.symm ▸ le_add_of_nonneg_right t.2.1)
    have ht : (t : ℝ) = 0 := by linarith
    have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
    exact ⟨(0 : EuclideanSpace ℝ (Fin 0)),
      Subtype.ext (hs.trans ((outCollar_interval_eq_one_iff (halfLineMk 0, _)).2 h0).symm),
      Subtype.ext (ht.trans ((inCollar_interval_eq_zero_iff (halfLineMk 0, _)).2 h0).symm)⟩
  · rcases le_total r 1 with h | h
    · exact ⟨glueInl interval interval (⟨r, hr.1, h⟩ : Icc (0 : ℝ) 1), trivial, rfl⟩
    · exact ⟨glueInr interval interval (⟨r - 1, by linarith, by linarith [hr.2]⟩ : Icc (0 : ℝ) 1),
        trivial, add_sub_cancel 1 r⟩

end FurtherTheory
