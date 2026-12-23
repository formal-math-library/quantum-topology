import Canon.Lemmas.Manifold.DiscTheoremIsotopy
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold.Orientation.Sphere

/-!
# Straightening a map on a cap of the 3-sphere

An embedding of a cap of the 3-sphere that preserves orientation becomes the identity on a smaller
cap after an isotopy of the 3-sphere.

## Main results

* `GukovManolescu.TrefoilSum.exists_isSmoothlyIsotopicRefl_eq_self`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Metric Manifold Module

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- The height of a point of the ball chart. -/
theorem inner_sphereBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪(v : E), sphereBall v x⟫ = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  rw [sphereBall_coe, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 ((stereoIso v).symm x).2,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  ring

/-- **Straightening on a cap.** -/
theorem exists_isSmoothlyIsotopicRefl_eq_self (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫ < b →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x ∧ (sphereOrientation 3).PreservesAt (sphereOrientation 3) g x)
    (hi : Set.InjOn g {x | ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫ < b}) :
    ∃ Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl Ψ ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫ ≤ a → Ψ (g x) = x := by
  have := connectedSpace_sphere 3
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hsq : ∀ c : ℝ, -1 < c → c < 1 → 0 < (1 + c) / (1 - c) := fun c h h' =>
    div_pos (by linarith) (by linarith)
  obtain ⟨φ, hφ, hφi, hφo, hφb, hφr⟩ := exists_isLocalDiffeomorph_smul (n := 3)
    (r := √((1 + a) / (1 - a))) (b := √((1 + b) / (1 - b)))
    (Real.sqrt_pos.2 (hsq a ha (hab.trans hb))) (Real.sqrt_lt_sqrt (hsq a ha (hab.trans hb)).le (by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith))
  -- the cap as a ball
  let i := fun w => sphereBall v (φ w)
  have hil : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i := fun w => (hφ w).comp _ _
    (isLocalDiffeomorph_sphereBall v _)
  have hii : Function.Injective i := (injective_sphereBall v).comp hφi
  have hib : ∀ w, ⟪(v : EuclideanSpace ℝ (Fin 4)), i w⟫ < b := fun w => by
    have h := mem_ball_zero_iff.1 (hφb w)
    rw [Real.lt_sqrt (norm_nonneg _), lt_div_iff₀ (by linarith)] at h
    rw [inner_sphereBall, div_lt_iff₀ (by positivity)]
    linarith
  have hia : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫ ≤ a → ∃ w ∈ closedBall 0 1, i w = x := fun x hx => by
    have hxv : x ≠ v := by
      rintro rfl
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at hx
      linarith
    obtain ⟨y, rfl⟩ : x ∈ Set.range (sphereBall (n := 3) v) := by rwa [range_sphereBall]
    rw [inner_sphereBall, div_le_iff₀ (by positivity)] at hx
    have hr : 0 < √((1 + a) / (1 - a)) := Real.sqrt_pos.2 (hsq a ha (hab.trans hb))
    have hw : (√((1 + a) / (1 - a)))⁻¹ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_iff₀ hr, mul_one]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact ⟨_, hw, by simp only [i, hφr _ hw, smul_inv_smul₀ hr.ne']⟩
  have hcomp : ∀ {o₀ : Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))},
      o₀.Preserves (sphereOrientation 3) i → o₀.Preserves (sphereOrientation 3) (g ∘ i) :=
    fun h w => (hg _ (hib w)).2.comp (h w) ((hg _ (hib w)).1.mdifferentiableAt (by simp))
      ((hil w).contMDiffAt.mdifferentiableAt (by simp))
  have hgs : ContMDiff (𝓡 3) (𝓡 3) ∞ (g ∘ i) := fun w =>
    (hg _ (hib w)).1.comp w (hil w).contMDiffAt
  have hgi : Function.Injective (g ∘ i) := fun w w' h => hii (hi (hib w) (hib w') h)
  obtain ⟨Ψ, hΨ, h⟩ : ∃ Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl Ψ ∧
      ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Ψ ((g ∘ i) w) = i w := by
    rcases (Orientation.euclidean 3).forall_preservesAt_or_forall_neg (sphereOrientation 3)
      (n := ∞) (by simp) isPreconnected_univ fun w _ => hil w with h | h
    · have h' : (Orientation.euclidean 3).Preserves (sphereOrientation 3) i := fun w => h w trivial
      exact exists_isSmoothlyIsotopicRefl_eqOn_ball ((hcomp h').isLocalDiffeomorph hgs) hgi
        (hcomp h') hil hii h'
    · have h' : (Orientation.euclidean 3).Preserves (-sphereOrientation 3) i := fun w => h w trivial
      have h'' := hcomp (Orientation.neg_preserves_iff.2 h')
      exact exists_isSmoothlyIsotopicRefl_eqOn_ball (h''.isLocalDiffeomorph hgs) hgi
        (Orientation.neg_preserves_iff.1 h'') hil hii h'
  refine ⟨Ψ, hΨ, fun x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hia x hx
  exact h w hw

end GukovManolescu.TrefoilSum

end
