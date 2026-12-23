/-
The hyperbolic distance in Klein coordinates.
-/
import Canon.Lemmas.Hyperbolic.Borromean.KleinCoord
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# The hyperbolic distance in Klein coordinates

The coordinates `Hyperbolic.IsBorromeanStructure.kleinCoord` are those of the projective model: the
hyperbolic distance of two points with coordinates `k` and `l` is the distance of the Klein model,
with hyperbolic cosine `(1 - ∑ k l) / √((1 - ∑ k²) (1 - ∑ l²))`.

## Main results

* `Hyperbolic.IsBorromeanStructure.cosh_dist_kleinCoord`
-/

noncomputable section

namespace Hyperbolic.IsBorromeanStructure

open Complex

/-- **The distance of the Klein model.** -/
theorem cosh_dist_kleinCoord (p q : UpperHalfSpace) :
    Real.cosh (dist p q) = (1 - ∑ j, kleinCoord p j * kleinCoord q j) /
      √((1 - ∑ j, kleinCoord p j ^ 2) * (1 - ∑ j, kleinCoord q j ^ 2)) := by
  have hp := normSq_add_sq_pos p
  have hq := normSq_add_sq_pos q
  have hpt := p.t_pos
  have hqt := q.t_pos
  rw [one_sub_sum_sq_kleinCoord, one_sub_sum_sq_kleinCoord,
    show 4 * p.t ^ 2 / (normSq p.z + p.t ^ 2 + 1) ^ 2 *
        (4 * q.t ^ 2 / (normSq q.z + q.t ^ 2 + 1) ^ 2) =
      (4 * p.t * q.t / ((normSq p.z + p.t ^ 2 + 1) * (normSq q.z + q.t ^ 2 + 1))) ^ 2 by
      field_simp, Real.sqrt_sq (by positivity), UpperHalfSpace.cosh_dist, Fin.sum_univ_three,
    kleinCoord_zero, kleinCoord_one, kleinCoord_two, kleinCoord_zero, kleinCoord_one,
    kleinCoord_two]
  have hn : normSq (p.z - q.z) =
      normSq p.z + normSq q.z - 2 * (p.z.re * q.z.re + p.z.im * q.z.im) := by
    simp only [normSq_apply, sub_re, sub_im]
    ring
  rw [hn]
  field_simp
  ring

end Hyperbolic.IsBorromeanStructure

end
