import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.Braid.SphereMotion.Generation

/-!
# The half twists of the sphere with marked points

`Braid.SphereMotion.letterSphere` turns the sphere with the marked points `0, …, n - 1` and `∞` by a
half turn about the midpoint of two neighbouring marked points.  It is isotopic, with the marked
points kept in place, to the official half twist of the punctured disc: the disc is moved so that
its punctures become `0, …, n - 1`, and the half twist is extended by the identity.

## Main results

* `Published3.Links.SphereHalfTwist.exists_letterSphere_isotopic_halfTwist`.
-/

open OnePoint Braid Braid.SphereMotion
open scoped unitInterval

namespace Published3.Links.SphereHalfTwist

variable {n : ℕ}

/-- The twist of the plane about `c` with radius `1`, on the sphere. -/
noncomputable def rotateSphere (c : ℂ) (a : ℝ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  ({ toFun := DiscTwist.rotate c 1 a
     invFun := DiscTwist.rotate c 1 (-a)
     left_inv := fun z => by rw [DiscTwist.rotate_rotate, neg_add_cancel, DiscTwist.rotate_zero]
     right_inv := fun z => by rw [DiscTwist.rotate_rotate, add_neg_cancel, DiscTwist.rotate_zero]
     continuous_toFun := DiscTwist.continuous_rotate c 1 a
     continuous_invFun := DiscTwist.continuous_rotate c 1 (-a) } : ℂ ≃ₜ ℂ).onePointCongr

/-- The two kinds of twists agree near the centre and far from it. -/
theorem twist_eq_rotate {c p : ℂ} (a : ℝ) (h : ‖p - c‖ ≤ 1 / 2 ∨ 1 ≤ ‖p - c‖) :
    Straighten.twist c a p = DiscTwist.rotate c 1 a p := by
  rcases h with h | h
  · rw [Straighten.twist_of_ge _ (by linarith), DiscTwist.rotate_of_le_half one_pos _ h, mul_comm]
  · rw [Straighten.twist_of_le _ (by linarith), DiscTwist.rotate_of_le one_pos _ h]

/-- The affine map that carries the standard punctures to `0, …, n - 1` carries the twist of the
disc to the twist of radius `1`. -/
theorem toNat_rotate (i : ℕ) (a : ℝ) (z : ℂ) :
    toNat n (DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) a z) =
      DiscTwist.rotate ((i : ℂ) + 1 / 2) 1 a (toNat n z) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hT : ∀ w, toNat n w = ((n : ℂ) + 1) / 2 * w + ((n : ℂ) - 1) / 2 := fun w => by
    rw [toNat, MarkedSurface.affineHomeomorph_apply]
  have hsub : toNat n z - ((i : ℂ) + 1 / 2) = ((n : ℂ) + 1) / 2 * (z - standardMid n i) := by
    rw [hT, standardMid]
    push_cast
    field_simp
    ring
  have hnorm : ‖toNat n z - ((i : ℂ) + 1 / 2)‖ = ((n : ℝ) + 1) / 2 * ‖z - standardMid n i‖ := by
    rw [hsub, norm_mul]
    congr 1
    rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast]
    norm_num
  have hprof : DiscTwist.profile 1 ‖toNat n z - ((i : ℂ) + 1 / 2)‖ =
      DiscTwist.profile (2 / ((n : ℝ) + 1)) ‖z - standardMid n i‖ := by
    rw [hnorm, DiscTwist.profile, DiscTwist.profile]
    congr 2
    field_simp
  rw [DiscTwist.rotate, DiscTwist.rotate, hprof, hsub, hT, standardMid]
  push_cast
  field_simp
  ring

/-- The marked points lie near the centre of a half twist or far from it. -/
theorem norm_natCast_sub_centre (i j : ℕ) :
    ‖(j : ℂ) - ((i : ℂ) + 1 / 2)‖ ≤ 1 / 2 ∨ 1 ≤ ‖(j : ℂ) - ((i : ℂ) + 1 / 2)‖ := by
  have h : (j : ℂ) - ((i : ℂ) + 1 / 2) = (((j : ℝ) - i - 1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact Or.inr (le_abs.2 (Or.inr (by linarith)))
  · exact Or.inl (by norm_num)
  · rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Or.inl (by push_cast; norm_num)
    · have h' : (i : ℝ) + 1 + 1 ≤ j := by exact_mod_cast h
      exact Or.inr (le_abs.2 (Or.inl (by linarith)))

/-- Twists on the sphere depend continuously on the angle and the point. -/
theorem continuous_rotateSphere (c : ℂ) {T : Type*} [TopologicalSpace T] {a : T → ℝ}
    (ha : Continuous a) : Continuous fun p : T × OnePoint ℂ => rotateSphere c (a p.1) p.2 := by
  refine continuous_map_of_norm_sub_le (G := fun p : T × ℂ => DiscTwist.rotate c 1 (a p.1) p.2)
    (C := 2) (DiscTwist.continuous_rotate_comp c continuous_const (ha.comp continuous_fst)
      continuous_snd fun _ => one_ne_zero) fun p => ?_
  rcases le_total 1 ‖p.2 - c‖ with h | h
  · rw [DiscTwist.rotate_of_le one_pos _ h, sub_self, norm_zero]
    exact zero_le_two
  · have h1 := norm_sub_le (DiscTwist.rotate c 1 (a p.1) p.2 - c) (p.2 - c)
    rw [sub_sub_sub_cancel_right, DiscTwist.norm_rotate_sub] at h1
    linarith

/-- **The half twists of the sphere are the official half twists.**  Let the unit disc with its `n`
standard punctures be moved so that the punctures become `0, …, n - 1`, and extend the official half
twist, or its inverse for the letters with `b = true`, by the identity to a homeomorphism `H` of the
sphere.  Then the half twist of the letter is isotopic to `H` through homeomorphisms that fix `∞`
and permute `0, …, n - 1`. -/
theorem exists_letterSphere_isotopic_halfTwist (i : Fin (n - 1)) (b : Bool) :
    ∃ H : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ z : Metric.closedBall (0 : ℂ) 1, H (toNat n z : ℂ) =
        (toNat n ((bif b then (halfTwist n i)⁻¹ else halfTwist n i).1 z) : ℂ)) ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ → H (toNat n z : ℂ) = (toNat n z : ℂ)) ∧
      Homeomorph.IsotopicThrough (planeGroup (natPoints n)) (letterSphere (i, b)) H := by
  have hn : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  set a : ℝ := bif !b then Real.pi else -Real.pi with ha
  have hz : ∀ z : ℂ, rotateSphere ((i.val : ℂ) + 1 / 2) a (toNat n z : ℂ) =
      (toNat n (DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) a z) : ℂ) := fun z =>
    congrArg ((↑) : ℂ → OnePoint ℂ) (toNat_rotate i a z).symm
  refine ⟨rotateSphere ((i.val : ℂ) + 1 / 2) a, fun z => (hz z).trans ?_,
    fun z h => (hz z).trans ?_, ?_⟩
  · cases b <;> rfl
  · rw [DiscTwist.rotate_of_le hn]
    have h1 := norm_standardMid_add_le i.isLt (two_div_le_three_div n)
    have h2 := norm_sub_norm_le z (standardMid n i)
    linarith
  have hA := follows_rotPath i (!b) 1
  have hB : Follows (fun t : I => rotateSphere ((i.val : ℂ) + 1 / 2) (a * (t : ℝ)))
      ((rotPath n i (!b) 1).map (toPlane n).continuous) := by
    refine ⟨continuous_rotateSphere _ (a := fun t : I => a * (t : ℝ)) (by fun_prop), ?_,
      fun _ => rfl, fun t k => ?_⟩
    · ext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe p => exact congrArg _ ((congrArg (DiscTwist.rotate _ 1 · p) (mul_zero a)).trans
          (DiscTwist.rotate_zero _ _ p))
    · refine Eq.trans (congrArg ((↑) : ℂ → OnePoint ℂ) ?_) (hA.apply t k)
      show DiscTwist.rotate _ 1 _ ((natConf 1).1 k) = Straighten.twist _ _ ((natConf 1).1 k)
      rw [natConf_apply]
      exact (twist_eq_rotate _ (norm_natCast_sub_centre _ _)).symm
  have h := hB.isotopicThrough hA (range_natConf 1) (range_natConf (BraidGroup.adjSwap n i * 1))
  rw [twistSphere_one, Bool.not_not] at h
  simpa using h

end Published3.Links.SphereHalfTwist
