/-
Bases of Euclidean space of the same orientation are joined by paths.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.FurtherTheorems.NormalTangle.MapCoord

/-!
# Paths of bases

## Main definitions

* `FurtherTheorems.frameDet v`: the determinant of `k` vectors of `ℝ^k`.

## Main results

* `FurtherTheorems.exists_framePath`: bases of the same orientation are joined by a path of bases.
* `FurtherTheorems.frameDet_mul_pos`: the orientation is constant along a path of bases.
-/

noncomputable section

namespace FurtherTheorems

variable {k : ℕ} {v w : Fin k → EuclideanSpace ℝ (Fin k)}

/-- The determinant of `k` vectors of `ℝ^k`. -/
def frameDet (v : Fin k → EuclideanSpace ℝ (Fin k)) : ℝ :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det v

theorem frameDet_eq_det (v : Fin k → EuclideanSpace ℝ (Fin k)) :
    frameDet v = (Matrix.of fun a b => v b a).det := by
  rw [frameDet, Module.Basis.det_apply]
  congr 1

theorem linearIndependent_iff_frameDet : LinearIndependent ℝ v ↔ frameDet v ≠ 0 := by
  rw [← isUnit_iff_ne_zero, frameDet, ← Module.Basis.is_basis_iff_det]
  exact ⟨fun h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp)⟩, And.left⟩

theorem continuous_frameDet : Continuous (frameDet (k := k)) := by
  simp only [funext frameDet_eq_det]
  fun_prop

theorem frameDet_basisFun : frameDet (EuclideanSpace.basisFun (Fin k) ℝ) = 1 := by
  simpa [frameDet] using (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det_self

theorem frameDet_coordReflection (i : Fin k) (v : Fin k → EuclideanSpace ℝ (Fin k)) :
    frameDet (fun j => coordReflection i (v j)) = -frameDet v := by
  refine (Module.Basis.det_comp _ ((coordReflection i).toLinearEquiv :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] _) v).trans ?_
  rw [det_coordReflection, neg_one_mul]
  rfl

/-- Bases of the same orientation are joined by a path of bases. -/
theorem exists_framePath (h : 0 < frameDet v * frameDet w) :
    ∃ γ : Path v w, ∀ t, LinearIndependent ℝ (γ t) := by
  have key : ∀ {v w : Fin k → EuclideanSpace ℝ (Fin k)}, 0 < frameDet v → 0 < frameDet w →
      ∃ γ : Path v w, ∀ t, LinearIndependent ℝ (γ t) := by
    intro v w hv hw
    rw [frameDet_eq_det] at hv hw
    obtain ⟨γ, hγ⟩ := Matrix.isPathConnected_detPos.joinedIn _ hv _ hw
    refine ⟨⟨⟨fun t a => WithLp.toLp 2 fun b => γ t b a, ?_⟩, ?_, ?_⟩, fun t => ?_⟩
    · fun_prop
    · simp
    · simp
    · rw [linearIndependent_iff_frameDet, frameDet_eq_det]
      exact ne_of_gt (hγ t)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · exact key hv hw
  · obtain _ | k := k
    · exact absurd hv (by simp [frameDet_eq_det])
    · obtain ⟨γ, hγ⟩ := key (v := fun j => coordReflection 0 (v j))
        (w := fun j => coordReflection 0 (w j)) (by rw [frameDet_coordReflection]; linarith)
        (by rw [frameDet_coordReflection]; linarith)
      refine ⟨(γ.map (f := fun u j => coordReflection 0 (u j)) (by fun_prop)).cast
        (by simp [coordReflection_coordReflection]) (by simp [coordReflection_coordReflection]),
        fun t => ?_⟩
      rw [linearIndependent_iff_frameDet]
      change frameDet (fun j => coordReflection 0 (γ t j)) ≠ 0
      rw [frameDet_coordReflection, neg_ne_zero]
      exact linearIndependent_iff_frameDet.1 (hγ t)

/-- A continuous function without zeros on the unit interval has the same sign at both ends. -/
theorem mul_pos_of_continuous {g : unitInterval → ℝ} (hg : Continuous g) (h : ∀ t, g t ≠ 0) :
    0 < g 0 * g 1 := by
  by_contra hn
  rcases mul_nonpos_iff.1 (not_lt.1 hn) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact (mem_range_of_exists_le_of_exists_ge hg ⟨1, h1⟩ ⟨0, h0⟩).elim h
  · exact (mem_range_of_exists_le_of_exists_ge hg ⟨0, h0⟩ ⟨1, h1⟩).elim h

/-- The orientation is constant along a path of bases. -/
theorem frameDet_mul_pos (γ : Path v w) (h : ∀ t, LinearIndependent ℝ (γ t)) :
    0 < frameDet v * frameDet w := by
  simpa using mul_pos_of_continuous (continuous_frameDet.comp γ.continuous)
    fun t => linearIndependent_iff_frameDet.1 (h t)

end FurtherTheorems
