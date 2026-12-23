/-
A Conway mutation of links in the 3-sphere as a turned pair.
-/
import Canon.Knot.ConwayMutation
import Canon.Lemmas.Khovanov.Mutation.SphereBall

/-!
# A Conway mutation as a turned pair

The coordinates, the four radial segments and the rule for the directions of a mutation in the
3-sphere are the hypotheses of the normal form for a turned ball.

## Main result

* `Knot.Link.IsMutationAlong.exists_turnedPair`.
-/

open scoped Manifold ContDiff Topology EuclideanSpace
open Set Function Metric

noncomputable section

namespace Knot

namespace Link

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The half turn of a mutation is the turn about that axis. -/
theorem halfTurn_eq_axisTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    halfTurn a x = axisTurn a x := by
  ext j
  simp [halfTurn, axisTurn_apply]

/-- The four wall points are the points of a mutation. -/
theorem range_wallPoint : range wallPoint = mutationPoints := by
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) two_ne_zero, one_mul,
      Real.mul_self_sqrt zero_le_two]
  have hp : 0 ≤ Real.sqrt 2 / 2 := by positivity
  ext x
  simp only [mutationPoints, mem_range, mem_ofPred_eq, hs]
  constructor
  · rintro ⟨k, rfl⟩
    simp only [wallPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, by simp⟩ <;> split_ifs <;> simp [abs_of_nonneg hp]
  · rintro ⟨h0, h1, h2⟩
    rw [abs_eq hp] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact ⟨0, by ext j; fin_cases j <;> simp +decide [wallPoint, h0, h1, h2]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp +decide [wallPoint, h0, h1, h2]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp +decide [wallPoint, h0, h1, h2]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp +decide [wallPoint, h0, h1, h2]⟩

variable {n : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The velocity in `ℝ⁴` of a component is the image of its velocity in the sphere. -/
theorem deriv_coe_eq_velocity (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i : Fin n) (t : ℝ) :
    deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (L i t) (L.velocity i t) := by
  have h := mfderiv_comp t (g := (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp))
    (((L.contMDiff i).mdifferentiable (by simp)) t)
  rw [mfderiv_eq_fderiv] at h
  rw [← fderiv_apply_one_eq_deriv]
  exact congrArg (fun f => f (1 : ℝ)) h

/-- **A mutation is a turned pair.**  The two links of a Conway mutation in the 3-sphere are
isotopic to the images of the two links of a turned pair in `ℝ³`, with their directions. -/
theorem IsMutationAlong.exists_turnedPair
    {φ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a : Fin 3}
    (h : L.IsMutationAlong L' φ a) :
    ∃ M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB (M.map stereoInv contMDiff_stereoInv stereoInv_injective
        mfderiv_stereoInv_injective) ∧
      L'.IsotopicB (M'.map stereoInv contMDiff_stereoInv stereoInv_injective
        mfderiv_stereoInv_injective) ∧
      Nonempty (TurnedPair M M') := by
  have hsurj : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x =>
    ⟨h.mfderiv_injective x, (LinearMap.injective_iff_surjective
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 3) (𝓡 3) φ x).toLinearMap)).1 (h.mfderiv_injective x)⟩
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  obtain ⟨M, M', e, h1, h2, h3, h4⟩ := exists_turnedPair_of_sphereBall (L := L) (L' := L')
    (φ := φ) (a := a) isOpen_univ (subset_univ _) h.contMDiff.contMDiffOn h.injective.injOn
    (fun x _ => hsurj x)
    ⟨δ / 2, half_pos hδ, fun x hx => by
      rw [hrad x (lt_of_le_of_lt hx (half_lt_self hδ)), ← range_wallPoint, exists_range_iff]⟩
    (fun x hx => by
      have hT : axisTurn a x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_closedBall_zero_iff, norm_axisTurn]
        exact hx.le
      have := h.carrier_inside (axisTurn a x) hT
      rwa [halfTurn_eq_axisTurn, axisTurn_axisTurn] at this)
    h.carrier_outside
  refine ⟨M, M', h1, h2, ?_⟩
  have hd : ∀ x v, fderiv ℝ (fun y => (φ y : EuclideanSpace ℝ (Fin 4))) x v =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (φ x)
        (mfderiv (𝓡 3) (𝓡 3) φ x v) := fun x v => by
    have hc := mfderiv_comp x (g := (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
      ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp))
      ((h.contMDiff.mdifferentiable (by simp)) x)
    rw [mfderiv_eq_fderiv] at hc
    exact congrArg (fun f => f v) hc
  obtain ⟨ε, hε⟩ := h.direction_inside
  have he : ∀ j, e j = false := h4 ⟨fun i s j u hji hs => by
    obtain ⟨c, hc, hv⟩ := h.direction_outside i s j u hji
      fun hb => hs (image_mono ball_subset_closedBall hb)
    refine ⟨c, hc, ?_⟩
    rw [deriv_coe_eq_velocity, deriv_coe_eq_velocity, hv, hji]
    exact map_smul _ c _, decide (ε = -1), fun i s j u x hx hi hj => by
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i s := (hsurj x).2 (L.velocity i s)
    obtain ⟨c, hc, hv⟩ := hε x (mem_closedBall_zero_iff.2 hx.le) i s j u w hi
      (by rw [halfTurn_eq_axisTurn]; exact hj) hw
    simp only [halfTurn_eq_axisTurn] at hv
    refine ⟨w, c, hc, ?_, ?_⟩
    · rw [deriv_coe_eq_velocity, hi, ← hw]
      exact (hd x w).symm
    · rw [deriv_coe_eq_velocity, hj, hv,
        show (if decide (ε = -1) = true then -c else c) = ((ε : ℤ) : ℝ) * c by
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp, hd]
      exact map_smul _ _ _⟩
  have : M'.reorient e = M' := by
    ext i t
    simp [reorient_apply, he, flip]
  rwa [this] at h3

end Link

end Knot
