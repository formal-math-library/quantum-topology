import Canon.FloerAnalysis.Juxtaposition
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# Juxtaposition of Whitney disks

The proofs on Heegaard Floer homology splice two Whitney disks by composing the paths of arcs that
they give (`HeegaardFloer.WhitneyPath.splice`). The spliced disk is the disk that the official
juxtaposition `FloerAnalysis.juxtapose` takes as representative.
-/

open HeegaardFloer HeegaardFloer.WhitneyPath Metric Set

open scoped Real unitInterval

namespace Published3.Links

/-- In the square over the disk, the map of the lower half disk onto the disk doubles the height. -/
theorem lowerHalf_strip (t s t' : I) (ht : (t' : ℝ) = 2 * t) :
    FloerAnalysis.lowerHalf (strip (t, s)) = strip (t', s) := by
  have e : π * (2 * (t : ℝ) - 1 / 2) = 2 * (π * (t - 1 / 2)) + π / 2 := by ring
  have h := Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))
  refine Subtype.ext ?_
  rw [FloerAnalysis.coe_lowerHalf, coe_strip, coe_strip]
  simp only [ht, e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_two_mul,
    Real.cos_two_mul']
  generalize Real.sin (π * ((t : ℝ) - 1 / 2)) = a, Real.cos (π * ((t : ℝ) - 1 / 2)) = b at h ⊢
  apply Complex.ext <;> simp
  · ring
  · linear_combination -h

/-- In the square over the disk, the map of the upper half disk onto the disk doubles the height,
counted from the real diameter. -/
theorem upperHalf_strip (t s t' : I) (ht : (t' : ℝ) = 2 * t - 1) :
    FloerAnalysis.upperHalf (strip (t, s)) = strip (t', s) := by
  have e : π * (2 * (t : ℝ) - 1 - 1 / 2) = 2 * (π * (t - 1 / 2)) - π / 2 := by ring
  have h := Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))
  refine Subtype.ext ?_
  rw [FloerAnalysis.coe_upperHalf, coe_strip, coe_strip]
  simp only [ht, e, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_two_mul,
    Real.cos_two_mul']
  generalize Real.sin (π * ((t : ℝ) - 1 / 2)) = a, Real.cos (π * ((t : ℝ) - 1 / 2)) = b at h ⊢
  apply Complex.ext <;> simp
  · ring
  · linear_combination h

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y z : X}

/-- The spliced disk is the juxtaposed disk. -/
theorem splice_eq_juxtaposeDisk
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ) :
    (splice u v hx hy hz).1 = FloerAnalysis.juxtaposeDisk u v := by
  refine ContinuousMap.ext fun w => ?_
  obtain ⟨⟨t, s⟩, rfl⟩ := surjective_strip w
  show _ = if (strip (t, s) : ℂ).im ≤ 0 then u.1 (FloerAnalysis.lowerHalf (strip (t, s)))
    else v.1 (FloerAnalysis.upperHalf (strip (t, s)))
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · have him : (strip (t, s) : ℂ).im ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, t.2.1])
    let t' : I := ⟨2 * t, by linarith [t.2.1], by linarith⟩
    rw [if_pos him, lowerHalf_strip t s t' rfl, splice_lower u v t s t' rfl]
  · have him : 0 < (strip (t, s) : ℂ).im := Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, t.2.2])
    let t' : I := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩
    rw [if_neg him.not_ge, upperHalf_strip t s t' rfl, splice_upper u v t s t' rfl]

/-- **Juxtaposition.** Between intersection points of the two subsets, the official juxtaposition of
the classes of two Whitney disks is the class of the spliced disk. -/
theorem juxtapose_agreement
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ) :
    FloerAnalysis.juxtapose (Quot.mk _ u) (Quot.mk _ v) = Quot.mk _ (splice u v hx hy hz) :=
  congrArg (Quot.mk _) (Subtype.ext (splice_eq_juxtaposeDisk u v hx hy hz).symm)

end Published3.Links
