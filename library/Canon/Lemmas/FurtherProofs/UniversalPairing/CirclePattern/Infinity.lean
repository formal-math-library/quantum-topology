/-
Moving the planes of a circle pattern so that infinity lies beyond one of them.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Recognition
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.CentreTriangles

/-!
# Infinity in a given cap

The perpendicular from a point to a plane ends beyond the plane, on the positive side of every plane
that has the point on its positive side and is orthogonal to the first one or disjoint from it.  An
isometry moves the end to infinity.

## Main results

* `Canon.CirclePattern.exists_a_neg_and_pos`: the isometry.
* `Canon.CirclePattern.IsPattern.exists_move`: the moved circle pattern.
-/

open Hyperbolic
open scoped OnePoint

noncomputable section

namespace Canon.CirclePattern

/-- **Infinity beyond one plane**: after an isometry the first coefficient of a plane is negative,
and positive for all orthogonal or disjoint planes that are positive at a given point. -/
theorem exists_a_neg_and_pos (u : Wall) {o : UpperHalfSpace} (ho : 0 < u.value o) :
    ∃ g ∈ orientationPreserving, ∀ v v' : Wall, (∀ p, v'.value (g p) = v.value p) →
      (v = u → v'.a < 0) ∧ (u.inner v ≤ 0 → 0 < v.value o → 0 < v'.a) := by
  obtain ⟨q, hq, k, hk, hv⟩ := u.exists_value_eq_zero o
  obtain ⟨w, l, hl, hw⟩ := u.exists_idealValue_of_value_eq_zero hq
  obtain ⟨A, hA⟩ : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, moebiusAtInfinity A w = ∞ := by
    induction w using OnePoint.rec with
    | infty => exact ⟨1, by simp [moebiusAtInfinity]⟩
    | coe z =>
      exact ⟨⟨!![0, -1; 1, -z], by simp⟩, OnePoint.smul_some_eq_ite.trans
        (if_pos (by simp [Matrix.SpecialLinearGroup.toGL]))⟩
  have hsign : ∀ {v v' : Wall}, (∀ p, v'.value (moebius A p) = v.value p) →
      (0 ≤ v'.a ↔ 0 ≤ v.idealValue w) := fun {v v'} h => by
    have := Wall.idealValue_sphereMap_nonneg_iff h w
    rwa [sphereMap_moebius, hA] at this
  refine ⟨moebius A, ⟨A, rfl⟩, fun v v' h => ⟨fun e => not_le.1 fun h0 => ?_,
    fun huv hvo => not_le.1 fun h0 => ?_⟩⟩
  · have := (hsign h).1 h0
    rw [e, hw, hq, u.inner_self] at this
    exact absurd this (not_le.2 (mul_neg_of_pos_of_neg hl (by norm_num)))
  · have h1 := (hsign (v := v.neg) (v' := v'.neg) fun p => by
      rw [Wall.value_neg, Wall.value_neg, h]).1 (neg_nonneg.2 h0)
    rw [Wall.idealValue_neg, hw, hv] at h1
    refine absurd h1 (not_le.2 (neg_neg_of_pos (mul_pos hl ?_)))
    have := mul_nonneg (neg_nonneg.2 huv) ho.le
    nlinarith [mul_pos hk hvo, mul_nonneg hk.le this]

/-- **A circle pattern with infinity beyond one plane only.** -/
theorem IsPattern.exists_move {F : Type*} {D : SimpleGraph F} {κ : F → Bool} {wall : F → Wall}
    (h : IsPattern D κ wall) {o : UpperHalfSpace} (ho : ∀ u, 0 < (wall u).value o) (v₀ : F) :
    ∃ g ∈ orientationPreserving, ∃ wall' : F → Wall,
      (∀ u p, (wall' u).value (g p) = (wall u).value p) ∧ IsPattern D κ wall' ∧
        (wall' v₀).a < 0 ∧ ∀ u, u ≠ v₀ → 0 < (wall' u).a := by
  obtain ⟨g, hg, hsign⟩ := exists_a_neg_and_pos (wall v₀) (ho v₀)
  choose wall' hwall' using fun u => Wall.exists_value_apply_eq g (wall u)
  have hinner : ∀ u v, (wall' u).inner (wall' v) = (wall u).inner (wall v) := fun u v =>
    Wall.inner_eq_of_value_apply_eq (hwall' u) (hwall' v)
  refine ⟨g, hg, wall', hwall', { h with
    inner_eq_zero := fun huv => (hinner _ _).trans (h.inner_eq_zero huv)
    inner_le := fun huv hadj => (hinner _ _).trans_le (h.inner_le huv hadj) },
    (hsign _ _ (hwall' v₀)).1 rfl, fun u hu => (hsign _ _ (hwall' u)).2 ?_ (ho u)⟩
  by_cases hadj : D.Adj v₀ u
  · exact (h.inner_eq_zero hadj).le
  · exact (h.inner_le hu.symm hadj).trans (by norm_num)

end Canon.CirclePattern

end
