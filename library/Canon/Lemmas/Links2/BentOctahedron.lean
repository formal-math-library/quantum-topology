/-
A homeomorphism of the regular ideal octahedron that bends its edges.
-/
import Canon.Lemmas.Links2.KleinOctahedron

/-!
# A homeomorphism of the octahedron that bends its edges

The regular ideal octahedron has homeomorphisms to itself that do not carry faces to faces.  In
Klein coordinates the one given here adds the smaller one of `|k₁|` and `|k₂|` to `k₀` and scales
the result, so that `|k₀| + |k₁| + |k₂|` stays.

## Main definitions

* `Published2.KleinOctahedron.bendOctahedron`
-/

open Hyperbolic Hyperbolic.IsBorromeanStructure Topology

namespace Published2.KleinOctahedron

/-- The first coordinate is moved by the smaller one of the two others. -/
noncomputable def shear (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0 + c * min |v 1| |v 2|, v 1, v 2]

/-- A shear and its reverse. -/
theorem shear_neg_shear (c : ℝ) (v : Fin 3 → ℝ) : shear (-c) (shear c v) = v := by
  funext j
  fin_cases j <;> simp [shear]

/-- A shear of a multiple of a vector. -/
theorem shear_smul (c : ℝ) (v : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    shear c (t • v) = t • shear c v := by
  funext j
  fin_cases j <;> simp [shear, abs_mul, abs_of_nonneg ht, ← mul_min_of_nonneg _ _ ht]
  ring

/-- A shear is continuous. -/
theorem continuous_shear (c : ℝ) : Continuous (shear c) := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp [shear] <;> fun_prop

/-- The size of a multiple of a vector. -/
theorem sum_abs_smul (t : ℝ) (v : Fin 3 → ℝ) : ∑ j, |(t • v) j| = |t| * ∑ j, |v j| := by
  simp [abs_mul, Finset.mul_sum]

/-- The size of a vector other than zero is positive. -/
theorem sum_abs_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < ∑ j, |v j| := by
  refine (Finset.sum_nonneg fun j _ => abs_nonneg _).lt_of_ne' fun h => hv (funext fun j => ?_)
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).1 h j
    (Finset.mem_univ j))

/-- A shear of a vector other than zero is not zero. -/
theorem shear_ne_zero (c : ℝ) {v : Fin 3 → ℝ} (hv : v ≠ 0) : shear c v ≠ 0 := fun h => hv <| by
  rw [← shear_neg_shear c v, h]
  funext j
  fin_cases j <;> simp [shear]

/-- A shear, scaled so that the vectors keep their size. -/
noncomputable def bend (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((∑ j, |v j|) / ∑ j, |shear c v j|) • shear c v

/-- The origin stays. -/
theorem bend_zero (c : ℝ) : bend c 0 = 0 := by simp [bend]

/-- The vectors keep their size. -/
theorem sum_abs_bend (c : ℝ) (v : Fin 3 → ℝ) : ∑ j, |bend c v j| = ∑ j, |v j| := by
  by_cases hv : v = 0
  · rw [hv, bend_zero]
  · have h := sum_abs_pos (shear_ne_zero c hv)
    rw [bend, sum_abs_smul, abs_of_pos (div_pos (sum_abs_pos hv) h), div_mul_cancel₀ _ h.ne']

/-- The map and its reverse. -/
theorem bend_neg_bend (c : ℝ) (v : Fin 3 → ℝ) : bend (-c) (bend c v) = v := by
  by_cases hv : v = 0
  · rw [hv, bend_zero, bend_zero]
  · have h := sum_abs_pos hv
    set t := (∑ j, |v j|) / ∑ j, |shear c v j| with ht
    have ht0 : 0 < t := div_pos h (sum_abs_pos (shear_ne_zero c hv))
    have h2 : shear (-c) (bend c v) = t • v := by
      rw [bend, shear_smul _ _ ht0.le, shear_neg_shear]
    have h3 : (∑ j, |v j|) / (t * ∑ j, |v j|) * t = 1 := by field_simp
    rw [bend, sum_abs_bend, h2, sum_abs_smul, abs_of_pos ht0, smul_smul, h3, one_smul]

/-- The map is continuous. -/
theorem continuous_bend (c : ℝ) : Continuous (bend c) := by
  have hs : Continuous fun v : Fin 3 → ℝ => ∑ j, |v j| := by fun_prop
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, bend_zero]
    refine tendsto_pi_nhds.2 fun j => squeeze_zero_norm (fun v => ?_) (by simpa using hs.tendsto 0)
    rw [← sum_abs_bend c v]
    exact Finset.single_le_sum (f := fun j => |bend c v j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
  · exact (hs.continuousAt.div (hs.comp (continuous_shear c)).continuousAt
      (sum_abs_pos (shear_ne_zero c hv)).ne').smul (continuous_shear c).continuousAt

/-- The octahedron without its vertices goes to itself. -/
theorem bend_mem {c : ℝ} {k : Fin 3 → ℝ} (hk : k ∈ kleinOctahedron) :
    bend c k ∈ kleinOctahedron := by
  have h1 := sum_abs_bend c k
  refine ⟨h1.trans_le hk.1, fun j => ?_⟩
  by_contra! h
  have h2 : ∀ i, i ≠ j → bend c k i = 0 := fun i hi => by
    by_contra h3
    have h4 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, i})
      (f := fun j => |bend c k j|) fun _ _ _ => abs_nonneg _
    rw [Finset.sum_pair hi.symm] at h4
    linarith [abs_pos.2 h3, hk.1]
  have h3 : min |bend c k 1| |bend c k 2| = 0 := by
    have h4 : bend c k 1 = 0 ∨ bend c k 2 = 0 := by
      by_cases hj : j = 1
      · exact .inr (h2 2 (by simp [hj]))
      · exact .inl (h2 1 (Ne.symm hj))
    rcases h4 with h4 | h4 <;> simp [h4]
  have h4 : shear (-c) (bend c k) = bend c k := by
    funext i
    fin_cases i <;> simp [shear, h3]
  have h5 : bend c k = k := by
    have h6 := bend_neg_bend c k
    rw [bend, h4, div_self, one_smul] at h6
    · exact h6
    · exact fun h7 => absurd (Finset.single_le_sum (f := fun j => |bend c k j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j)) (by rw [h7]; linarith)
  exact (hk.2 j).not_ge (h5 ▸ h)

/-- The map as a homeomorphism of the octahedron without its vertices. -/
noncomputable def bendHomeomorph : ↥kleinOctahedron ≃ₜ ↥kleinOctahedron where
  toFun k := ⟨bend 1 k, bend_mem k.2⟩
  invFun k := ⟨bend (-1) k, bend_mem k.2⟩
  left_inv k := Subtype.ext (bend_neg_bend 1 k)
  right_inv k := Subtype.ext (by simpa using bend_neg_bend (-1) k)
  continuous_toFun := ((continuous_bend 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_bend (-1)).comp continuous_subtype_val).subtype_mk _

/-- A homeomorphism of the regular ideal octahedron to itself that does not carry faces to faces. -/
noncomputable def bendOctahedron : ↥idealOctahedron ≃ₜ ↥idealOctahedron :=
  (kleinHomeomorph.trans bendHomeomorph).trans kleinHomeomorph.symm

/-- The Klein coordinates of the image of a point. -/
theorem kleinCoord_bendOctahedron (x : ↥idealOctahedron) :
    kleinCoord (bendOctahedron x) = bend 1 (kleinCoord x) :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply (bendHomeomorph (kleinHomeomorph x)))

end Published2.KleinOctahedron
