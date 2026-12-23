/-
A vertical segment is slid along an arc in the bottom face.
-/
import Mathlib.Topology.Path
import Mathlib.Analysis.Complex.Basic

/-!
# Parallels of a vertical string

A vertical string over the end of an arc of the plane is slid along the arc to the vertical
segment over its start; the loop through that segment stays over the start of the arc.

## Main results

* `DiscStringLink.exists_verticalSlide`: the slide and the loop, in a set containing the vertical
  segments over the arc short of its end.
-/

open Set unitInterval

noncomputable section

namespace DiscStringLink

/-- The slide of the vertical string over `a 1` to the one over `a 0`, and the loop that runs up
and down the latter, in a set `S` containing the vertical segments over the other points of `a`. -/
theorem exists_verticalSlide (a : C(I, ℂ)) {S : Set (ℂ × ℝ)} (x : S)
    (hx : (x : ℂ × ℝ) = (a 0, 0)) (hS : ∀ v : I, v ≠ 1 → ∀ s : I, (a v, (s : ℝ)) ∈ S) :
    ∃ (K : C(I × I, ℂ × ℝ)) (l : Path x x), (∀ s : I, K (0, s) = (a 1, (s : ℝ))) ∧
      (∀ u : I, ∃ v : I, (v : ℝ) = 1 - u * (1 - ((0 : I) : ℝ)) ∧
        K (u, 0) = (a v, 0) ∧ K (u, 1) = (a v, 1)) ∧
      (∀ u s : I, u ≠ 0 → K (u, s) ∈ S) ∧ (∀ t : I, (l t : ℂ × ℝ).1 = a 0) ∧
      ∀ t : I, (l t : ℂ × ℝ) =
        if (t : ℝ) ≤ 1 / 4 then (a (projIcc 0 1 zero_le_one (4 * t * ((0 : I) : ℝ))), 0)
        else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
        else if (t : ℝ) ≤ 3 / 4 then
          (a (projIcc 0 1 zero_le_one ((3 - 4 * t) * ((0 : I) : ℝ))), 1)
        else (a 0, 4 * (1 - t)) := by
  have h01 : (0 : I) ≠ 1 := zero_ne_one
  let h : I → I := fun t => projIcc 0 1 zero_le_one (min (4 * (t : ℝ) - 1) (4 * (1 - t)))
  let l : Path x x :=
    { toFun := fun t => ⟨(a 0, (h t : ℝ)), hS 0 h01 _⟩
      continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk (continuous_subtype_val.comp
        (continuous_projIcc.comp (by fun_prop)))) _
      source' := Subtype.ext (by rw [hx]; simp [h, projIcc_of_le_left])
      target' := Subtype.ext (by rw [hx]; simp [h, projIcc_of_le_left]) }
  refine ⟨⟨fun q => (a (σ q.1), (q.2 : ℝ)), by fun_prop⟩, l, fun s => by simp, fun u => ?_,
    fun u s hu => hS _ (fun e => hu (symm_bijective.injective (e.trans symm_zero.symm))) s,
    fun t => rfl, fun t => ?_⟩
  · exact ⟨σ u, by simp [coe_symm_eq], by simp, by simp⟩
  · show (a 0, (h t : ℝ)) = _
    simp only [h, Icc.coe_zero, mul_zero, projIcc_left, ContinuousMap.coe_mk, symm_one]
    split_ifs with h1 h2 h3
    · rw [projIcc_of_le_left _ ((min_le_left _ _).trans (by linarith))]; rfl
    · rw [min_eq_left (by linarith)]
    · rw [projIcc_of_right_le _ (le_min (by linarith) (by linarith))]; rfl
    · rw [min_eq_right (by linarith), projIcc_of_mem _ ⟨by linarith [t.2.2], by linarith⟩]

end DiscStringLink

end
