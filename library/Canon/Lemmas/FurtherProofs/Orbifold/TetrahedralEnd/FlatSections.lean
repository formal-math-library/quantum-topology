/-
Sections which are parallel between flat connections over quotients by three signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Eightfold

/-!
# Parallel sections over quotients by three signs

Over the quotient of a simply connected manifold by three signs, flat connections have parallel
sections between them, which are given by their values at one point.  At a point which four of the
signs keep, one of these sections has the value one.  It is unique, and so the signs keep it or take
it to its negative.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold.exists_parallel`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsEightfold

open OrbifoldSpace
open MetricBundle (alongMap exists_eval isSmooth_parallel)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {m : ℤˣ × ℤˣ × ℤˣ → Move I X} {t : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover I X}
  (h : F.IsEightfold m t v w) {K : MetricBundle T ℍ[ℝ]}
  (hK : ∀ φ, K.cover.IsSmooth φ → F.cover.IsSmooth φ)
include h hK

/-- The signs act on parallel sections by conjugations. -/
private theorem turn_alongMap (g : ℤˣ × ℤˣ × ℤˣ) (σ : K.parallelSections) (y : Cover I X) :
    t y ((alongMap (h.subset_source g) σ).1 y) =
      signTurn g.2.1 g.2.2 (t (move (m g) y) (σ.1 (move (m g) y))) := by
  have h1 (σ : K.parallelSections) := h.continuous (hK _ (isSmooth_parallel σ))
  refine congrFun (Continuous.ext_on dense_regular (h1 _) ((signTurn g.2.1 g.2.2).continuous.comp
    ((h1 σ).comp (h.continuous_move g))) fun y hy => ?_) y
  rw [MetricBundle.alongMap_apply _ _ hy, Function.comp_apply, Function.comp_apply,
    h.turn_move g _ hy, signTurn_signTurn]
  simp [signTurn_one]

variable (hK0 : ∀ i j x, K.curvatureMap i j x = 0)
include hK0

/-- **The parallel section** which is `1` at the vertex. -/
theorem exists_parallel : ∃ σ : K.parallelSections, t v (σ.1 v) = 1 ∧ (∀ y, ‖σ.1 y‖ = 1) ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ (g : ℤˣ × ℤˣ × ℤˣ) y, t (move (m g) y) (σ.1 (move (m g) y)) =
      (if g.1 = 1 then 1 else ε) • signTurn g.2.1 g.2.2 (t y (σ.1 y)) := by
  have := h.simplyConnectedSpace
  obtain ⟨L, hL⟩ := exists_eval hK0 v
  have h1 {σ τ : K.parallelSections} (e : t v (σ.1 v) = t v (τ.1 v)) : σ = τ :=
    L.injective ((hL σ).trans (((t v).injective e).trans (hL τ).symm))
  obtain ⟨σ, hσ⟩ := L.surjective ((t v).symm 1)
  have hσ1 : t v (σ.1 v) = 1 := by rw [← hL, hσ, LinearIsometryEquiv.apply_symm_apply]
  have hn (y : Cover I X) : ‖σ.1 y‖ = 1 := by
    rw [← norm_one (α := ℍ[ℝ]), ← hσ1, LinearIsometryEquiv.norm_map]
    exact InstantonKnot.MetricBundle.norm_eq_of_deriv_eq_zero isOpen_univ isPreconnected_univ
      (fun z _ => (σ.2 z).1.isDiffAt) (fun z _ i =>
        congrArg (fun p : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i) (σ.2 z).2) (mem_univ y) (mem_univ v)
  have h2 (g : ℤˣ × ℤˣ × ℤˣ) (y : Cover I X) (ε : ℝ)
      (hg : signTurn g.2.1 g.2.2 (t (move (m g) v) (σ.1 (move (m g) v))) = ε) :
      t (move (m g) y) (σ.1 (move (m g) y)) = ε • signTurn g.2.1 g.2.2 (t y (σ.1 y)) := by
    have h3 : alongMap (h.subset_source g) σ = ε • σ := h1 <| by
      rw [h.turn_alongMap hK g, hg]
      show _ = t v (ε • σ.1 v)
      rw [map_smul, hσ1, ← Quaternion.coe_mul_eq_smul, mul_one]
    have h4 := h.turn_alongMap hK g σ y
    rw [h3] at h4
    have h5 : t y ((ε • σ).1 y) = ε • t y (σ.1 y) := map_smul (t y) ε (σ.1 y)
    rw [← map_smul, ← h5, h4, signTurn_signTurn]
    simp [signTurn_one]
  set c : ℤˣ × ℤˣ × ℤˣ := (-1, 1, 1)
  set r := t (move (m c) v) (σ.1 (move (m c) v))
  have h3 (a b : ℤˣ) : signTurn a b r = r := by
    have h3 := h2 (1, a, b) (move (m c) v) 1 (by
      rw [h.move_left, hσ1]
      ext <;> simp [signTurn_apply])
    rw [← h.move_mul, mul_comm, h.move_mul, h.move_left, one_smul] at h3
    exact h3.symm
  obtain ⟨ε, hε, hr⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ r = ε := by
    have h4 := eq_coe_re_of_signTurn h3
    refine ⟨r.re, ?_, h4⟩
    have h5 : ‖r‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans (hn _)
    rw [h4, Quaternion.norm_coe, Real.norm_eq_abs] at h5
    exact eq_or_eq_neg_of_abs_eq h5
  refine ⟨σ, hσ1, hn, ε, hε, fun g y => h2 g y _ ?_⟩
  obtain ⟨a, b, b'⟩ := g
  obtain rfl | rfl := Int.units_eq_one_or a
  · rw [h.move_left, hσ1]
    ext <;> simp [signTurn_apply]
  · have h4 : move (m (-1, b, b')) v = move (m c) v := by
      rw [show ((-1, b, b') : ℤˣ × ℤˣ × ℤˣ) = c * (1, b, b') by simp [c], h.move_mul, h.move_left]
    rw [h4]
    exact (h3 b b').trans (hr.trans (by simp))

end FurtherProofs.Orbifold.QuaternionBundle.IsEightfold
