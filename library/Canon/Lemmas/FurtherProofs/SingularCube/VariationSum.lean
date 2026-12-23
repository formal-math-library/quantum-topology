/-
The variation of a linear combination of functions of connections on the sphere.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# The variation of a linear combination

## Main result

* `FurtherProofs.SingularCube.variation_smul_add_smul`
-/

open SingularInstanton Metric MeasureTheory
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.SingularCube

variable {U V : Set ℍ[ℝ]} {f f' : Form → ℝ} {B : Form}

/-- The products of the forms in the definition of a variation are integrable. -/
private theorem integrable_sum_inner (hU : IsOpen U) {ν b : Form}
    (hν : ∀ a, SmoothOn (ν a) (U ∩ sphere 0 1)) (hb : ∀ a, SmoothOn (b a) (sphere 0 1))
    (hb0 : ∃ K ⊆ U ∩ sphere 0 1, IsCompact K ∧ ∀ a x, x ∉ K → b a x = 0) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ∑ a, ⟪ν a (toQuaternion p), b a (toQuaternion p)⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
  obtain ⟨K, hKV, hK, hK0⟩ := hb0
  refine integrable_comp_toQuaternion (F := fun x => ∑ a, ⟪ν a x, b a x⟫)
    (continuousOn_finsetSum _ fun a _ x hx => ?_)
  by_cases hxU : x ∈ U
  · exact ((continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU))).1
      (((hν a).continuousOn Set.inter_subset_right).mono (Set.inter_comm _ _).subset x
        ⟨hx, hxU⟩)).inner ((hb a).continuousOn subset_rfl x hx)
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h =>
        hxU (hKV h).1)] with y hy
      rw [hK0 a y hy, inner_zero_right]
    · rw [hK0 a x fun h => hxU (hKV h).1, inner_zero_right]

/-- **The variation of a linear combination.** -/
theorem variation_smul_add_smul (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (h : ∃ ν, IsVariation V f B ν) (h' : ∃ ν, IsVariation V f' B ν) (r s : ℝ) :
    variation V (fun B => r * f B + s * f' B) B = r • variation V f B + s • variation V f' B := by
  obtain ⟨ν, h⟩ := h
  obtain ⟨ν', h'⟩ := h'
  rw [h.variation_eq hU hV, h'.variation_eq hU hV]
  subst hV
  refine IsVariation.variation_eq hU rfl ⟨fun a => ?_, fun a x => ?_, fun a x hx => ?_,
    fun b hb hre hb0 => ?_⟩
  · exact ((h.1 a).const_smul r).add ((h'.1 a).const_smul s)
  · simp [h.2.1 a x, h'.2.1 a x]
  · simp [h.2.2.1 a x hx, h'.2.2.1 a x hx]
  · refine (((h.2.2.2 b hb hre hb0).const_mul r).add
      ((h'.2.2.2 b hb hre hb0).const_mul s)).congr_deriv ?_
    rw [sphereIntegral, sphereIntegral, ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_sum_inner hU h.1 hb hb0).const_mul r)
      ((integrable_sum_inner hU h'.1 hb hb0).const_mul s)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left, Finset.mul_sum,
      Finset.sum_add_distrib]

end FurtherProofs.SingularCube
