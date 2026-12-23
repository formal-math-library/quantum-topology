import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Turns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Value

/-!
# Reversed circles

Reversing some circles of a family keeps the arcs and positions read at the signed angles; the
velocities, the classes and the turns against a section change sign.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.position_orient`: the positions.
* `FloerTheory.AbsoluteGrading.circleClass_comp_inv`: the classes.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.circleTurning_orient`: the turns.
-/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- The sign of an orientation. -/
def signOf (b : Bool) : ℤ := if b then 1 else -1

/-- It squares to one. -/
theorem signOf_mul_self (b : Bool) : signOf b * signOf b = 1 := by cases b <;> rfl

section Chains

variable {S : Type*} {n : ℕ} (ε : Fin n → Bool) (g : Fin n → Circle → S)

/-- Arcs read at the signed angles do not change. -/
theorem arc_orient (p q : Fin n → ℝ) (k : Fin n) :
    arc (orient ε g k) (signAngle ε p k) (signAngle ε q k) = arc (g k) (p k) (q k) := by
  funext t
  cases h : ε k
  · simp only [arc, orient, signAngle, h, Bool.false_eq_true, if_false, ← Circle.exp_neg]
    congr 2
    ring
  · simp [arc, orient, signAngle, h]

/-- Chains of arcs do not change. -/
theorem arcs_orient (p q : Fin n → ℝ) :
    arcs (orient ε g) (signAngle ε p) (signAngle ε q) = arcs g p q := by
  simp only [arcs, arc_orient]

/-- Positions do not change. -/
theorem position_orient (b : Fin n → ℝ) (P : Chain S) (θ : Fin n → ℝ) :
    position ⟨signAngle ε b, P⟩ (orient ε g) (signAngle ε θ) = position ⟨b, P⟩ g θ := by
  simp only [position, arcs_orient]

/-- Whole turns of the angles are signed whole turns of the signed ones. -/
theorem signAngle_add_turns (θ : Fin n → ℝ) (m : Fin n → ℤ) :
    signAngle ε (fun k => θ k + m k * (2 * π)) =
      fun k => signAngle ε θ k + ((signOf (ε k) * m k : ℤ) : ℝ) * (2 * π) := by
  funext k
  cases h : ε k <;> simp [signAngle, signOf, h]
  ring

end Chains

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {ε : Fin n → Bool} {g : Fin n → Circle → S}

/-- The velocity of a reversed circle. -/
theorem velocity_comp_inv {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (t : Circle) :
    velocity (fun u => c u⁻¹) t = -velocity c t⁻¹ := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  have hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => (fun u => c u⁻¹) (Circle.exp φ) := by
    simpa only [← Circle.exp_neg, Function.comp_def] using hc.comp contDiff_neg.contMDiff
  have h := hasDerivAt_velocity (c := fun u => c u⁻¹) hc' θ
  have h' := (hasDerivAt_velocity hc (-θ)).scomp θ (hasDerivAt_neg θ)
  simp only [← Circle.exp_neg, Function.comp_def, neg_smul, one_smul] at h h' ⊢
  exact h.unique h'

/-- The velocities of oriented circles. -/
theorem velocity_orient (hg : IsCurveFamily g) (k : Fin n) (t : Circle) :
    velocity (orient ε g k) t = signOf (ε k) * velocity (g k) (if ε k then t else t⁻¹) := by
  cases h : ε k
  · rw [show orient ε g k = fun u => g k u⁻¹ from funext fun u => by simp [orient, h],
      velocity_comp_inv (hg.contMDiff k)]
    simp [signOf]
  · rw [show orient ε g k = g k from funext fun u => by simp [orient, h]]
    simp [signOf]

/-- Oriented circles are a curve family. -/
theorem isCurveFamily_orient (hg : IsCurveFamily g) (ε : Fin n → Bool) :
    IsCurveFamily (orient ε g) := by
  refine ⟨fun k => ?_, fun i j hij => ?_, fun k => ?_, fun k t => ?_⟩
  · cases h : ε k
    · exact fun a b e => inv_injective (hg.injective k (by simpa [orient, h] using e))
    · exact fun a b e => hg.injective k (by simpa [orient, h] using e)
  · simpa only [onFun, comp_apply, range_orient] using hg.disjoint hij
  · cases h : ε k
    · simpa only [orient, h, Bool.false_eq_true, if_false, ← Circle.exp_neg, comp_def] using
        (hg.contMDiff k).comp contDiff_neg.contMDiff
    · simpa only [orient, h, if_true] using hg.contMDiff k
  · rw [velocity_orient hg]
    refine mul_ne_zero ?_ (hg.velocity_ne_zero k _)
    cases ε k <;> simp [signOf]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The class of a reversed circle. -/
theorem circleClass_comp_inv (c : C(Circle, S)) :
    circleClass ℚ (c.comp ⟨fun u => u⁻¹, continuous_inv⟩) = -circleClass ℚ c := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := cls_surjective x
  rw [LinearMap.neg_apply, circleClass_apply, circleClass_apply, Bruschlinsky.degree_cls,
    Bruschlinsky.degree_cls,
    show u.comp (c.comp ⟨fun u => u⁻¹, continuous_inv⟩) =
      (u.comp c).comp (Circle.invMap.comp (ContinuousMap.id Circle)) from rfl,
    Circle.degree_comp, Circle.degree_invMap_comp, Circle.degree_id]
  simp

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- **The classes of oriented circles**: the circle read from a base angle. -/
theorem chainClass_circleChain_orient (hg : ∀ k, Continuous (g k)) (b : Fin n → ℝ) (P : Chain S)
    (ε : Fin n → Bool) (m : Fin n → ℤ) :
    chainClass (circleChain ⟨b, P⟩ (orient ε g) m) =
      ∑ k, ((signOf (ε k) * m k : ℤ) : ℚ) • circleClass ℚ (⟨g k, hg k⟩ : C(Circle, S)) := by
  have hc : ∀ k, Continuous (orient ε g k) := fun k => by
    cases h : ε k
    · rw [show orient ε g k = fun u => g k u⁻¹ from funext fun u => by simp [orient, h]]
      exact (hg k).comp continuous_inv
    · rw [show orient ε g k = g k from funext fun u => by simp [orient, h]]
      exact hg k
  have hcyc : ∀ k (q : ℚ), IsCycle (Finsupp.single (arc (orient ε g k) (b k) (b k + 2 * π)) q) :=
    fun k q => isCycle_single ((hc k).comp (Circle.exp.continuous.comp (by fun_prop)))
      (by simp [Circle.exp_add, Circle.exp_two_pi]) q
  have hsum : ∀ T : Finset (Fin n), IsCycle (∑ k ∈ T,
      Finsupp.single (arc (orient ε g k) (b k) (b k + 2 * π)) (m k : ℚ)) ∧
      chainClass (∑ k ∈ T, Finsupp.single (arc (orient ε g k) (b k) (b k + 2 * π)) (m k : ℚ)) =
        ∑ k ∈ T, ((signOf (ε k) * m k : ℤ) : ℚ) • circleClass ℚ (⟨g k, hg k⟩ : C(Circle, S)) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨IsCycle.zero, ?_⟩
      have h := chainClass_smul (IsCycle.zero (S := S)) (0 : ℚ)
      simpa using h
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨(hcyc a _).add ih.1, ?_⟩
      rw [chainClass_add (hcyc a _) ih.1, ih.2, ← Finsupp.smul_single_one,
        chainClass_smul (hcyc a 1),
        show chainClass (Finsupp.single (arc (orient ε g a) (b a) (b a + 2 * π)) (1 : ℚ)) =
          circleClass ℚ (⟨_, hc a⟩ : C(Circle, S)) from chainClass_circle ⟨_, hc a⟩ (b a)]
      congr 1
      cases h : ε a
      · rw [show (⟨_, hc a⟩ : C(Circle, S)) = (⟨g a, hg a⟩ : C(Circle, S)).comp
          ⟨fun u => u⁻¹, continuous_inv⟩ from ContinuousMap.ext fun u => by simp [orient, h],
          circleClass_comp_inv]
        simp [signOf]
      · rw [show (⟨_, hc a⟩ : C(Circle, S)) = ⟨g a, hg a⟩ from
          ContinuousMap.ext fun u => by simp [orient, h]]
        simp [signOf]
  exact (hsum Finset.univ).2

/-- Turns of a reversed function. -/
theorem loopTurns_comp_inv {f : Circle → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    loopTurns (fun t => f t⁻¹) = -loopTurns f := by
  have e₁ := loopTurns_mul_two_pi (f := fun t => f t⁻¹) (hf.comp continuous_inv) (fun t => h0 _) 0
  have e₂ := loopTurns_mul_two_pi hf h0 (-(2 * π))
  rw [neg_add_cancel] at e₂
  have hsw := increment_add (p := -(2 * π)) (q := 0) (a := 0) (b := -(2 * π)) (c := (0 : ℝ))
    (f := fun x => f (Circle.exp x)) (continuous_angle hf).continuousOn (fun x _ => h0 _)
    ⟨by linarith [Real.pi_pos], le_rfl⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hflip : increment (fun x => f (Circle.exp x)⁻¹) 0 (2 * π) =
      increment (fun x => f (Circle.exp x)) 0 (-(2 * π)) := by
    simp only [← Circle.exp_neg]
    rw [increment_comp (α := fun x : ℝ => -x) (p := -(2 * π)) (q := 0)
      (f := fun x => f (Circle.exp x)) (by fun_prop) (fun x hx => by
        rw [uIcc_of_le Real.two_pi_pos.le] at hx
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩) (continuous_angle hf).continuousOn
      fun x _ => h0 _, neg_zero]
  rw [zero_add, hflip] at e₁
  have h00 : increment (fun x => f (Circle.exp x)) 0 0 = 0 := by
    have := increment_add (p := 0) (q := 0) (a := 0) (b := 0) (c := (0 : ℝ))
      (f := fun x => f (Circle.exp x)) (continuous_angle hf).continuousOn (fun x _ => h0 _)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    linear_combination this
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  push_cast
  linear_combination e₁ + e₂ + hsw + h00

/-- **The turns of oriented circles.** -/
theorem circleTurning_orient {σ : S → ℂ} (hg : IsCurveFamily g)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hσ0 : ∀ k t, σ (g k t) ≠ 0) (k : Fin n) :
    circleTurning σ (orient ε g k) = signOf (ε k) * circleTurning σ (g k) := by
  cases h : ε k
  · rw [show orient ε g k = fun u => g k u⁻¹ from funext fun u => by simp [orient, h]]
    have e : velocityRatio σ (fun u => g k u⁻¹) = fun t => velocityRatio σ (g k) t⁻¹ :=
      funext fun t => by
        simp only [velocityRatio, velocity_comp_inv (hg.contMDiff k)]
        ring
    rw [circleTurning, e, loopTurns_comp_inv (continuous_velocityRatio hσ (hg.contMDiff k)
      (hσ0 k)) (velocityRatio_ne_zero (hg.velocity_ne_zero k) (hσ0 k))]
    simp [signOf, circleTurning]
  · rw [show orient ε g k = g k from funext fun u => by simp [orient, h]]
    simp [signOf]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
