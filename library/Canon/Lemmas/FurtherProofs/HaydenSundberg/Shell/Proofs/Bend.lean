/-
Increasing homeomorphisms of the unit interval that carry one point to another.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Bend
import Mathlib.Topology.UnitInterval

/-!
# Bending the unit interval

The increasing bijections of the line that rest outside the unit interval are homeomorphisms of the
unit interval.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.isBend_of_mem_Ioo`: the bijection that carries `a` to `b`.
* `FurtherProofs.HaydenSundberg.IsBend.homeomorph`: the homeomorphism of the interval.
-/

open Set

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- A point inside the interval can be carried to every other one. -/
theorem isBend_of_mem_Ioo {l m a b : ℝ} (ha : a ∈ Ioo l m) (hb : b ∈ Ioo l m) :
    IsBend l m a a b b :=
  ⟨ha.1, le_rfl, ha.2, hb.1, le_rfl, hb.2, iff_of_true rfl rfl⟩

namespace IsBend

variable {u v r s : ℝ}

private theorem mem_Icc (h : IsBend 0 1 u v r s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bend 0 1 u v r s t ∈ Icc (0 : ℝ) 1 :=
  ⟨(h.apply_of_le le_rfl).symm.trans_le (h.monotone ht.1),
    (h.monotone ht.2).trans_eq (h.apply_of_ge le_rfl)⟩

/-- The bijection as a homeomorphism of the unit interval. -/
def homeomorph (h : IsBend 0 1 u v r s) : unitInterval ≃ₜ unitInterval where
  toFun t := ⟨bend 0 1 u v r s t, h.mem_Icc t.2⟩
  invFun t := ⟨bend 0 1 r s u v t, h.symm.mem_Icc t.2⟩
  left_inv t := Subtype.ext (h.bend_bend t)
  right_inv t := Subtype.ext (h.symm.bend_bend t)
  continuous_toFun := continuous_induced_rng.2 <| continuous_bend continuous_const
    continuous_const continuous_const continuous_const continuous_subtype_val fun _ => h
  continuous_invFun := continuous_induced_rng.2 <| continuous_bend continuous_const
    continuous_const continuous_const continuous_const continuous_subtype_val fun _ => h.symm

theorem homeomorph_zero (h : IsBend 0 1 u v r s) : h.homeomorph 0 = 0 :=
  Subtype.ext (h.apply_of_le le_rfl)

theorem homeomorph_one (h : IsBend 0 1 u v r s) : h.homeomorph 1 = 1 :=
  Subtype.ext (h.apply_of_ge le_rfl)

end IsBend

end FurtherProofs.HaydenSundberg
