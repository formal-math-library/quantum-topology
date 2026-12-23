/-
The directions in which a closed curve crosses a fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces

/-!
# Directions of a closed curve

A closed curve that crosses a fibre of a map to the circle transversely crosses it in certain
directions.  Run through backwards it crosses the fibre of the conjugate map in the same ones.

## Main results

* `FurtherProofs.InstantonKnot.exists_hasDirection_conj`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {θ : N → ℂ}

/-- The speed at which the map `θ` to the circle turns along the curve `γ`. -/
def turningSpeed (θ : N → ℂ) (γ : ℝ → N) (t : ℝ) : ℝ :=
  Manifold.angularForm (𝓡 3) θ (γ t) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)

theorem turningSpeed_comp {γ : ℝ → N} {τ : ℝ → ℝ} {t a : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ (τ t)) (hτ : HasDerivAt τ a t) :
    turningSpeed θ (γ ∘ τ) t = a * turningSpeed θ γ (τ t) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (γ (τ t))
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 3), (2 * Real.pi)⁻¹ * (conj (θ (γ (τ t))) * L (a • v)).im =
      a * ((2 * Real.pi)⁻¹ * (conj (θ (γ (τ t))) * L v).im) := fun v => by
    rw [L.map_smul, mul_smul_comm, smul_im, smul_eq_mul]
    ring
  rw [turningSpeed, mfderiv_comp_one hγ hτ]
  exact h1 _

/-- The conjugate map turns backwards. -/
theorem turningSpeed_conj (hθ : IsCircleMap θ) (γ : ℝ → N) (t : ℝ) :
    turningSpeed (fun y => conj (θ y)) γ t = -turningSpeed θ γ t := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (γ t)
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => conj (θ y)) (γ t) =
      (conjCLE : ℂ →L[ℝ] ℂ).comp L := by
    have h2 := mfderiv_comp (γ t) (conjCLE : ℂ →L[ℝ] ℂ).mdifferentiableAt
      (hθ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) θ (γ t))
    rw [ContinuousLinearMap.mfderiv_eq] at h2
    exact h2
  have h3 : ∀ v : EuclideanSpace ℝ (Fin 3), (2 * Real.pi)⁻¹ * (conj (conj (θ (γ t))) *
      (conjCLE : ℂ →L[ℝ] ℂ).comp L v).im = -((2 * Real.pi)⁻¹ * (conj (θ (γ t)) * L v).im) :=
    fun v => by
      rw [show (conjCLE : ℂ →L[ℝ] ℂ).comp L v = conj (L v) from rfl, ← map_mul, conj_im, mul_neg]
  rw [turningSpeed, Manifold.angularForm, h1]
  exact h3 _

/-- **The directions in which a closed curve crosses a fibre.** -/
theorem exists_hasDirection_conj [IsManifold (𝓡 3) ∞ N] {w β : Set N} (hθ : IsCircleMap θ)
    (h : IsTransverseCurve (𝓡 3) θ w) {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}
    (hβ : IsCircles β c) (hd : Disjoint w β) (h1 : ∀ y ∈ β, θ y ≠ 1) :
    ∃ ε : N → ℝ, HasDirection w θ ε ∧ HasDirection (w ∪ β) (fun y => conj (θ y)) ε := by
  obtain ⟨m, c₀, h2, h3, h4, h5⟩ := h
  have hc : IsCircles w c₀ := ⟨h2, h3, h4, fun k t => (h5 k t).1⟩
  let γ (k : Fin m) (t : ℝ) : N := c₀ k (Circle.exp t)
  have hγ : ∀ k t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (γ k) t := fun k =>
    ((c₀ k).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp)
  have hi : Injective fun p : Fin m × Circle => c₀ p.1 p.2 := fun p p' h => by
    have h6 : p.1 = p'.1 := by_contra fun hk => disjoint_left.1 (h3 hk) ⟨p.2, rfl⟩ ⟨p'.2, h.symm⟩
    exact Prod.ext h6 ((h2 p.1).injective (h.trans (by rw [h6])))
  -- the speed at a point
  let ε : N → ℝ := Function.extend (fun p : Fin m × Circle => c₀ p.1 p.2)
    (fun p => turningSpeed θ (γ p.1) (arg p.2)) 0
  have hε : ∀ k t, ε (γ k t) = turningSpeed θ (γ k) t := fun k t => by
    have h6 : ε (c₀ k (Circle.exp t)) = turningSpeed θ (γ k) (arg (Circle.exp t)) :=
      hi.extend_apply _ _ (k, Circle.exp t)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    have h7 : γ k ∘ (fun t => t + m * (2 * Real.pi)) = γ k := funext fun t =>
      congrArg (c₀ k) (Circle.exp_eq_exp.2 ⟨m, rfl⟩)
    have h8 := turningSpeed_comp (θ := θ) (γ := γ k) (t := t) (hγ k _)
      ((hasDerivAt_id t).add_const (m * (2 * Real.pi)))
    rw [show γ k t = c₀ k (Circle.exp t) from rfl, h6, hm]
    exact (one_mul _).symm.trans (h8.symm.trans (congrArg (turningSpeed θ · t) h7))
  refine ⟨ε, ⟨m, c₀, hc, fun k t h => ?_⟩, _, _, hc.reverse.union hβ hd, ?_⟩
  · rw [show ε (c₀ k (Circle.exp t)) = _ from hε k t]
    exact mul_self_pos.2 ((h5 k t).2 h)
  · let P (c : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) : Prop := ∀ t : ℝ, conj (θ (c (Circle.exp t))) = 1 →
      0 < ε (c (Circle.exp t)) * turningSpeed (fun y => conj (θ y)) (fun s => c (Circle.exp s)) t
    intro k
    show P (Fin.append (fun k => reverseCircle (c₀ k)) c k)
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      intro t ht
      have h6 := turningSpeed_comp (θ := θ) (hγ k (-t)) (hasDerivAt_neg t)
      have h7 : reverseCircle (c₀ k) (Circle.exp t) = γ k (-t) := congrFun (reverseCircle_exp _) t
      rw [turningSpeed_conj hθ, reverseCircle_exp, h6, neg_one_mul, neg_neg, h7, hε]
      rw [h7] at ht
      exact mul_self_pos.2 ((h5 k (-t)).2 ((map_eq_one_iff _ (RingHom.injective _)).1 ht))
    | right k =>
      rw [Fin.append_right]
      exact fun t ht => (h1 _ (hβ.mem k _) ((map_eq_one_iff _ (RingHom.injective _)).1 ht)).elim

end FurtherProofs.InstantonKnot

end
