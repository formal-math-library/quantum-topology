/-
The isotopy class of the cable of a knot.
-/
import Canon.Knot.Cable
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeCurve

/-!
# The cable of a knot

## Main results

* `Knot.exists_forall_isCable_iff`: the `(p, q)`-cable of a knot exists for coprime `p` and `q` and
  is unique up to isotopy.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

/-- **The `(p, q)`-cable of a knot.**  Let `K` be a knot in the 3-sphere.  There is a knot such that
the `(p, q)`-cables of `K` are the knots isotopic to it, if and only if `p` and `q` are coprime. -/
theorem exists_forall_isCable_iff (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {p q : ℤ} : (∃ C, ∀ D, IsCable p q K D ↔ D.IsotopicB C) ↔ IsCoprime p q := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨T, -, -, D, hD, -⟩ := (hC C).2 (Link.IsotopicB.refl C)
    by_contra h
    exact T.not_torus_of_not_isCoprime 0 1 h D fun t => (hD t).trans (by rw [one_mul])
  · intro h
    obtain ⟨T, hT, hT', -⟩ :=
      Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
    have hC : T.IsTorusCurve p q (T.torusKnot 0 p q 1 one_ne_zero h) := fun t => by
      rw [T.torusKnot_apply, one_mul]
    refine ⟨_, fun D => ⟨?_, fun hD => ⟨T, hT, hT', _, hC, hD⟩⟩⟩
    rintro ⟨S, hS, hS', D', hD', hD⟩
    refine hD.trans (T.isotopic_of_parallelHomology_eq_one_of_preservesOrientation S 0 (hT 0)
      (hS 0) hT' hS' (c := fun t => (q * t, Complex.exp ((p * t : ℝ) * Complex.I))) ?_ hD' hC)
    exact (contDiff_const.mul contDiff_id).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

end Knot
