/-
Lifts of circle-valued maps, and the boundary of a hollow ball.
-/
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Surface.Circle

/-!
# Lifts of circle-valued maps near hollow balls

* `HandleCalculus.exists_lift_of_contraction`, `HandleCalculus.exists_lift_discs`: lifts along contractions.
* `HandleCalculus.overDisc_one_mem_hollowSphere`, `HandleCalculus.isPreconnected_hollowSphere`: the boundary of a
  hollow ball has a section over the disc with holes and is connected.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A map to the circle lifts along a homotopy that ends at the identity and starts at a map
through which it has a lift; the lift is unchanged at the points that do not move. -/
theorem exists_lift_of_contraction {A : Type*} [TopologicalSpace A] (K : C(unitInterval × A, A))
    (f : C(A, Circle)) (h1 : ∀ a, K (1, a) = a) (l : C(A, ℝ))
    (hl : ∀ a, Circle.exp (l a) = f (K (0, a))) :
    ∃ Γ : C(A, ℝ), (∀ a, Circle.exp (Γ a) = f a) ∧
      ∀ a, (∀ s, K (s, a) = K (0, a)) → Γ a = l a := by
  let Λ := Circle.isCoveringMap_exp.liftHomotopy (f.comp K) l fun a => (hl a).symm
  have hΛ : ∀ s a, Circle.exp (Λ (s, a)) = f (K (s, a)) := fun s a =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts (f.comp K) l fun a => (hl a).symm) (s, a)
  have hΛ0 : ∀ a, Λ (0, a) = l a := fun a => Circle.isCoveringMap_exp.liftHomotopy_zero _ _ _ a
  refine ⟨⟨fun a => Λ (1, a), by fun_prop⟩, fun a => (hΛ 1 a).trans (congrArg f (h1 a)),
    fun a ha => ?_⟩
  have := Circle.isCoveringMap_exp.eq_of_comp_eq (A := unitInterval) (g₁ := fun s => Λ (s, a))
    (g₂ := fun _ => l a) (by fun_prop) continuous_const
    (funext fun s => (hΛ s a).trans ((congrArg f (ha s)).trans (hl a).symm)) 0 (hΛ0 a)
  exact congr_fun this 1

/-- The squared norm of a point over the disc. -/
theorem sq_norm_overDisc (z : ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖overDisc (z, w)‖ ^ 2 = (1 - ‖w‖ ^ 2) * ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [DottedCircle.norm_sq_eq, show secondCoord (overDisc (z, w)) = w from rfl]
  show (√(1 - ‖w‖ ^ 2) * z.re) ^ 2 + (√(1 - ‖w‖ ^ 2) * z.im) ^ 2 + ‖w‖ ^ 2 = _
  rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg w]), Complex.sq_norm z,
    Complex.normSq_apply]
  ring

/-- The closed ball about `0` is carried into itself by the factors in the unit interval. -/
theorem smul_mem_closedBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : unitInterval) (x : closedBall (0 : V) 1) : (s : ℝ) • (x : V) ∈ closedBall (0 : V) 1 :=
  mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2))

/-- A map to the circle of a product of two closed balls about `0` lifts, with a given value at
the centre. -/
theorem exists_lift_discs {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (f : C(closedBall (0 : V) 1 × closedBall (0 : V') 1, Circle)) :
    ∃ Γ : C(closedBall (0 : V) 1 × closedBall (0 : V') 1, ℝ), ∀ a, Circle.exp (Γ a) = f a := by
  let K : C(unitInterval × (closedBall (0 : V) 1 × closedBall (0 : V') 1),
      closedBall (0 : V) 1 × closedBall (0 : V') 1) :=
    ⟨fun q => (⟨_, smul_mem_closedBall q.1 q.2.1⟩, ⟨_, smul_mem_closedBall q.1 q.2.2⟩), by fun_prop⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (f (⟨0, by simp⟩, ⟨0, by simp⟩))
  obtain ⟨Γ, hΓ, -⟩ := exists_lift_of_contraction K f (fun a => by ext <;> simp [K])
    (ContinuousMap.const _ θ) (fun a => hθ.trans (congrArg f (by ext <;> simp [K])))
  exact ⟨Γ, hΓ⟩

/-- The section of the hollow sphere over the disc with holes. -/
theorem overDisc_one_mem_hollowSphere {S : Set ℂ} {ε : ℝ} {w : ℂ}
    (hw : w ∈ hollowDisc S ε) : overDisc (1, w) ∈ hollowSphere S ε := by
  have hmem : overDisc (1, w) ∈ hollowBall S ε := by
    rw [hollowBall_eq_image]
    exact ⟨(1, w), ⟨by simp, hw⟩, rfl⟩
  refine ⟨hmem, Or.inl ?_⟩
  have h1 : ‖overDisc (1, w)‖ ^ 2 = 1 := by rw [sq_norm_overDisc 1 hw.1, norm_one]; ring
  nlinarith [norm_nonneg (overDisc (1, w))]

/-- The boundary of a hollow ball is connected. -/
theorem isPreconnected_hollowSphere {S : Set ℂ} {ε : ℝ} (hS : IsDotConfiguration S ε) :
    IsPreconnected (hollowSphere S ε) := by
  have hD : IsPreconnected ((fun w => overDisc (1, w)) '' hollowDisc S ε) :=
    hS.isPreconnected_hollowDisc.image _
      (continuous_overDisc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hw₀ : (1 : ℂ) ∈ hollowDisc S ε := ⟨by simp, fun a ha => by
    have := norm_sub_norm_le (1 : ℂ) a
    rw [norm_one] at this
    linarith [hS.2.2.1 a ha]⟩
  refine isPreconnected_of_forall (overDisc (1, 1)) fun x hx => ?_
  obtain ⟨⟨ζ, w⟩, ⟨hζ, hw⟩, hxe⟩ := (hollowBall_eq_image S ε).subset hx.1
  subst hxe
  -- the fibre over `w` inside the boundary
  obtain ⟨F, hF, h1F, hζF, hFS⟩ : ∃ F : Set ℂ, IsPreconnected F ∧ (1 : ℂ) ∈ F ∧
      overDisc (ζ, w) ∈ (fun z => overDisc (z, w)) '' F ∧
      ∀ z ∈ F, overDisc (z, w) ∈ hollowSphere S ε := by
    by_cases hr : ∃ a ∈ S, ‖w - a‖ = ε
    · refine ⟨closedBall 0 1, (convex_closedBall 0 1).isPreconnected, by simp, ⟨ζ, hζ, rfl⟩,
        fun z hz => ⟨(hollowBall_eq_image S ε).symm.subset ⟨(z, w), ⟨hz, hw⟩, rfl⟩,
          Or.inr hr⟩⟩
    · have hnorm : ‖overDisc (ζ, w)‖ = 1 := hx.2.resolve_right hr
      by_cases hw1 : ‖w‖ = 1
      · refine ⟨{1}, isPreconnected_singleton, rfl, ⟨1, rfl, ?_⟩,
          fun z hz => hz ▸ overDisc_one_mem_hollowSphere hw⟩
        have : √(1 - ‖w‖ ^ 2) = 0 := by rw [hw1]; simp
        simp [overDisc, this]
      · have hlt : ‖w‖ < 1 := lt_of_le_of_ne hw.1 hw1
        have hone : ∀ z : ℂ, ‖overDisc (z, w)‖ ^ 2 = (1 - ‖w‖ ^ 2) * ‖z‖ ^ 2 + ‖w‖ ^ 2 := fun z =>
          sq_norm_overDisc z hw.1
        have hζ1 : ‖ζ‖ = 1 := by
          have h2 := hone ζ
          rw [hnorm] at h2
          have h3 : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg w]
          have h4 : ‖ζ‖ ^ 2 = 1 := mul_left_cancel₀ h3 (by linarith)
          exact (sq_eq_one_iff.1 h4).resolve_right fun h => by linarith [norm_nonneg ζ]
        refine ⟨sphere 0 1, (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact_mod_cast one_lt_two (α := ℕ)) (0 : ℂ) 1),
          by simp, ⟨ζ, mem_sphere_zero_iff_norm.2 hζ1, rfl⟩, fun z hz => ?_⟩
        have hz1 := mem_sphere_zero_iff_norm.1 hz
        refine ⟨(hollowBall_eq_image S ε).symm.subset
          ⟨(z, w), ⟨mem_closedBall_zero_iff.2 hz1.le, hw⟩, rfl⟩, Or.inl ?_⟩
        have h2 := hone z
        rw [hz1] at h2
        nlinarith [norm_nonneg (overDisc (z, w))]
  refine ⟨(fun v => overDisc (1, v)) '' hollowDisc S ε ∪ (fun z => overDisc (z, w)) '' F, ?_,
    Or.inl ⟨1, hw₀, rfl⟩, Or.inr hζF, ?_⟩
  · rintro _ (⟨v, hv, rfl⟩ | ⟨z, hz, rfl⟩)
    exacts [overDisc_one_mem_hollowSphere hv, hFS z hz]
  · exact IsPreconnected.union (overDisc (1, w)) ⟨w, hw, rfl⟩ ⟨1, h1F, rfl⟩ hD
      (hF.image _ (continuous_overDisc.comp (continuous_id.prodMk continuous_const)).continuousOn)

end HandleCalculus
