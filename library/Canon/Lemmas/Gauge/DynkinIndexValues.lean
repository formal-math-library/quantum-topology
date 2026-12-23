/-
Two values of the Dynkin index of a matrix group.
-/
import Canon.Gauge.DynkinIndex
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.Sl2Examples
import Canon.Lemmas.Gauge.Sl2Span

/-!
# Two values of the Dynkin index

The Dynkin index `Gauge.dynkinIndex G` is half the infimum of the numbers `tr (h * h)` over the
`sl₂`-triples `(h, e, f)` in the complexified Lie algebra of `G`.

* `Gauge.dynkinIndex_unitaryGroup_fin_one`: the circle group `U(1)`, whose Lie algebra contains
  no `sl₂`-triple, has index `0`.
* `Gauge.dynkinIndex_map_specialOrthogonalGroup_three`: the rotation group `SO(3)`, as a group
  of complex matrices, has index `4`: every `sl₂`-triple in its complexified Lie algebra has
  `tr (h * h) = 8`.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Gauge

/-- The Dynkin index is half the infimum of the numbers `tr (h * h)` over the `sl₂`-triples
`(h, e, f)` in the complexified Lie algebra. -/
theorem dynkinIndex_eq_sInf_sl2Traces_div {n : Type*} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℂ)) :
    dynkinIndex G =
      sInf (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))) / 2 := by
  show sInf {r : ℝ | 2 * r ∈ sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))} = _
  exact sInf_setOf_mul_mem _ two_pos

/-- The Dynkin index of the circle group `U(1)` is `0`: its Lie algebra is abelian, so that its
complex span contains no `sl₂`-triple. -/
theorem dynkinIndex_unitaryGroup_fin_one : dynkinIndex (unitaryGroup (Fin 1) ℂ) = 0 := by
  rw [dynkinIndex_eq_sInf_sl2Traces_div, sl2Traces_eq_empty_of_commute]
  · simp
  · intro X _ Y _
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    simp [Matrix.mul_apply, mul_comm, hi, hj]

/-- The Dynkin index of the rotation group `SO(3)`, the image of the real special orthogonal
`3 × 3` matrices in the complex matrices, is `4`: every `sl₂`-triple `(h, e, f)` in its
complexified Lie algebra has `tr (h * h) = 8`. -/
theorem dynkinIndex_map_specialOrthogonalGroup_three :
    dynkinIndex ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) =
        4 := by
  have hset : sl2Traces (Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) = {8} := by
    ext t
    constructor
    · rintro ⟨h, hh, e, he, f, -, hs, ht⟩
      rw [trace_mul_self_of_isSl2Triple_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three
        hh he hs] at ht
      exact_mod_cast ht.symm
    · rintro rfl
      obtain ⟨h, hh, e, he, f, hf, hs⟩ :=
        exists_isSl2Triple_span_lieAlgebra_map_specialOrthogonalGroup_three
      refine ⟨h, hh, e, he, f, hf, hs, ?_⟩
      rw [trace_mul_self_of_isSl2Triple_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three
        hh he hs]
      norm_num
  rw [dynkinIndex_eq_sInf_sl2Traces_div, hset, csInf_singleton]
  norm_num

end Gauge
