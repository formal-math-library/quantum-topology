/-
The standard height function of the three-sphere.
-/
import Canon.Published2.ThinPosition

/-!
# The standard height function of the three-sphere

The critical points of the height on the three-sphere are its two poles.  So a knot is in general
position with respect to it when it misses the poles and the height is a Morse function on it with
different critical values.

## Main results

* `Published2.ThinPosition.isCriticalPoint_sphereHeight_iff`
* `Published2.ThinPosition.isGeneric_sphereHeight_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.ThinPosition

/-- The critical points of the height on the three-sphere are its two poles. -/
theorem isCriticalPoint_sphereHeight_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold.IsCriticalPoint (𝓡 3) sphereHeight x ↔
      (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 ∨
        (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 (-1) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
  have hval : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) (x : EuclideanSpace ℝ (Fin 4)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).mdifferentiableAt
  have hd : ∀ w : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) sphereHeight x w =
      (mvfderiv (𝓡 3) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) x w) 3 := by
    intro w
    have hcomp := mfderiv_comp x hproj hval
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hcomp
    exact congrArg (fun f => f w) hcomp
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere x
  have hx2 : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
    rw [hx, Fin.sum_univ_four] at h
    linarith
  have hrange := range_mvfderiv_subtypeVal (n := 3) x
  constructor
  · rintro ⟨-, h0⟩
    have hmem : EuclideanSpace.single 3 1 - (x : EuclideanSpace ℝ (Fin 4)) 3 •
        (x : EuclideanSpace ℝ (Fin 4)) ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hx]
      simp [EuclideanSpace.inner_single_right]
    rw [← hrange] at hmem
    obtain ⟨w, hw⟩ := hmem
    have h1 : 1 - (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 0 := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hw
      have h3 := (hd w).symm.trans (congrArg (fun f => f w) h0)
      have h4 := h2.symm.trans h3
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at h4
      rw [← show (1 : ℝ) - _ * _ = 0 from h4]
      ring
    have h5 : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 0),
        sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 1), sq_nonneg ((x : EuclideanSpace ℝ (Fin 4)) 2)]
    rcases mul_self_eq_one_iff.1 (by linarith : (x : EuclideanSpace ℝ (Fin 4)) 3 * (x :
        EuclideanSpace ℝ (Fin 4)) 3 = 1) with h | h
    · left
      ext i
      fin_cases i <;> simp [h, h5]
    · right
      ext i
      fin_cases i <;> simp [h, h5]
  · intro h
    refine ⟨sphereHeight.contMDiff.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun w => ?_⟩
    refine (hd w).trans ?_
    have hw : (mvfderiv (𝓡 3) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) x w) ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ := by
      rw [← hrange]
      exact ⟨w, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
    change (_ : ℝ) = 0
    rcases h with h | h <;> simpa [h, EuclideanSpace.inner_single_left] using hw

/-- A knot in the three-sphere is in general position with respect to the height exactly when it
misses the two poles, the critical points of the height on it are non-degenerate, and different ones
have different heights. -/
theorem isGeneric_sphereHeight_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsGeneric K sphereHeight ↔
      (∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 ∧ (K 0 t : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1) ∧
        (∀ t, deriv (fun s => (K 0 s : EuclideanSpace ℝ (Fin 4)) 3) t = 0 →
          deriv (deriv fun s => (K 0 s : EuclideanSpace ℝ (Fin 4)) 3) t ≠ 0) ∧
          ∀ s t, deriv (fun r => (K 0 r : EuclideanSpace ℝ (Fin 4)) 3) s = 0 →
            deriv (fun r => (K 0 r : EuclideanSpace ℝ (Fin 4)) 3) t = 0 →
              (K 0 s : EuclideanSpace ℝ (Fin 4)) 3 = (K 0 t : EuclideanSpace ℝ (Fin 4)) 3 →
                K 0 s = K 0 t := by
  have hpole : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (e : ℝ), e ^ 2 = 1 →
      ((x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 e ↔
        (x : EuclideanSpace ℝ (Fin 4)) 3 = e) := fun x e he => by
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    have hx := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere x, Fin.sum_univ_four, h, he] at hx
    have h0 : (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by nlinarith
    have h1 : (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by nlinarith
    have h2 : (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [h0, h1, h2, h]
  have hcrit : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ¬ Manifold.IsCriticalPoint (𝓡 3) sphereHeight x ↔
        (x : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1 := fun x => by
    rw [isCriticalPoint_sphereHeight_iff, hpole x 1 (by norm_num), hpole x (-1) (by norm_num),
      not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun t => (hcrit _).1 (h1 t), h2, fun s t hs ht h => h3 ⟨s, rfl, hs⟩ ⟨t, rfl, ht⟩ h⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t => (hcrit _).2 (h1 t), h2, ?_⟩
    rintro _ ⟨s, rfl, hs⟩ _ ⟨t, rfl, ht⟩ h
    exact h3 s t hs ht h

end Published2.ThinPosition
