/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.IteratedCable
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Plane
import Canon.Lemmas.Homfly.SpaceValue.Functional

/-!
# An evaluation at the unknot at generic parameters

The value of bands of three-space is a linear form on its framed skein with the value `1` on the
empty link, so an evaluation at the unknot exists wherever `s - s⁻¹` is invertible; it is the
only one, the empty link spanning the skein of three-space.

## Main results

* `Homfly.FramedAnnulus.exists_isUnknotEvaluation`: the existence.
* `Homfly.FramedAnnulus.existsUnique_isUnknotEvaluation`: existence and uniqueness.
-/

noncomputable section

namespace Homfly.FramedAnnulus

variable {K : Type*} [Field K] {v s : Kˣ}

/-- An evaluation at the unknot exists where `s² ≠ 1`. -/
theorem exists_isUnknotEvaluation (hs : (s : K) ^ 2 ≠ 1) : ∃ ev, IsUnknotEvaluation v s ev := by
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := fun h => hs (by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 h]
    exact Units.mul_inv s)
  have hδ : ((s : K) - ↑s⁻¹) * (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) = (↑v⁻¹ : K) - v :=
    mul_div_cancel₀ _ hz
  exact ⟨_, hs, spaceValue v (isUnit_iff_ne_zero.2 hz) hδ, spaceValue_empty v _ hδ _ _, rfl⟩

/-- There is at most one evaluation at the unknot. -/
theorem IsUnknotEvaluation.eq {ev ev' : AnnulusAlgebra v s →ₗ[K] K}
    (h : IsUnknotEvaluation v s ev) (h' : IsUnknotEvaluation v s ev') : ev = ev' := by
  obtain ⟨-, e, he, rfl⟩ := h
  obtain ⟨-, e', he', rfl⟩ := h'
  congr 1
  refine FramedSkein.hom_ext fun n b hb => ?_
  obtain ⟨c, hc⟩ := FramedSkein.exists_mk_eq_smul_empty v⁻¹.isUnit hb
  rw [hc, map_smul, map_smul, he, he']

/-- **The evaluation at the unknot exists and is unique** where `s² ≠ 1`. -/
theorem existsUnique_isUnknotEvaluation (hs : (s : K) ^ 2 ≠ 1) :
    ∃! ev, IsUnknotEvaluation v s ev :=
  have ⟨ev, h⟩ := exists_isUnknotEvaluation (v := v) hs
  ⟨ev, h, fun _ h' => h'.eq h⟩

end Homfly.FramedAnnulus
