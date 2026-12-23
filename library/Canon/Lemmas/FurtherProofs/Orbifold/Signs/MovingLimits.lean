/-
Operators over the cylinder of an orbifold whose limits move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineOperators

/-!
# Operators over a cylinder when the limits move

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isMoving_lineOperators`: operators with slice terms
  move with their limits.
-/

open scoped ContDiff BoundedContinuousFunction
open Filter Topology

namespace FurtherProofs.Orbifold

open InstantonKnot (IsMoving IsOperatorClass symbolMap)

/-- Bounded paths whose limits in both directions move. -/
private theorem exists_continuous_limits {Z X : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {s : ℝ} (hs : s * s = 1) {β₀ β₁ : Z → X} (h₀ : Continuous β₀)
    (h₁ : Continuous β₁) : ∃ b : Z → ℝ →ᵇ X, Continuous b ∧
      ∀ z, Tendsto (fun t => b z (s * t)) atBot (𝓝 (β₀ z)) ∧
        Tendsto (fun t => b z (s * t)) atTop (𝓝 (β₁ z)) := by
  let θ : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t => max 0 (min 1 (s * t))) (by fun_prop) 1
    fun t => abs_le.2 ⟨by simp, by simp⟩
  let b (z : Z) : ℝ →ᵇ X :=
    BoundedContinuousFunction.const ℝ (β₀ z) + θ • BoundedContinuousFunction.const ℝ (β₁ z - β₀ z)
  have hb (z : Z) (t : ℝ) : b z (s * t) = β₀ z + max 0 (min 1 t) • (β₁ z - β₀ z) := by
    change β₀ z + max 0 (min 1 (s * (s * t))) • (β₁ z - β₀ z) = _
    rw [← mul_assoc, hs, one_mul]
  have hc : Continuous (BoundedContinuousFunction.const ℝ : X → ℝ →ᵇ X) :=
    (LipschitzWith.mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ =>
      le_rfl).continuous
  refine ⟨b, (hc.comp h₀).add ((continuous_const_smul θ).comp (hc.comp (h₁.sub h₀))), fun z =>
    ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩⟩
  · filter_upwards [eventually_le_atBot 0] with t ht
    rw [hb, max_eq_left ((min_le_right 1 t).trans ht), zero_smul, add_zero]
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [hb, min_eq_left ht, max_eq_right zero_le_one, one_smul, add_sub_cancel]

/-- Operators with a term of order zero move along with this term. -/
private theorem isMoving_add_comp {Z E E₁ E₂ E₃ F X : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : E →L[ℝ] F) (P : E₃ →L[ℝ] F) (s : X →L[ℝ] E₂ →L[ℝ] E₃) (Q : E₁ →L[ℝ] E₂) (R : E →L[ℝ] E₁)
    {b : Z → X} (hb : Continuous b) {p q : Z → X → Prop}
    (hp : ∀ z z' a, p z a → p z' (a + (b z' - b z)))
    (hq : ∀ z z' a, q z a → q z' (a + (b z' - b z)))
    (h : ∀ z, IsOperatorClass {K | ∃ a, p z a ∧ q z a ∧ K = A + (P ∘L s a ∘L Q) ∘L R}) :
    IsMoving (fun z => A + (P ∘L s (b z) ∘L Q) ∘L R) fun z =>
      {K | ∃ a, p z a ∧ q z a ∧ K = A + (P ∘L s a ∘L Q) ∘L R} := by
  refine ⟨continuous_const.add ((continuous_const.clm_comp ((s.continuous.comp hb).clm_comp
    continuous_const)).clm_comp continuous_const), h, ?_⟩
  rintro z _ ⟨a, ha, ha', rfl⟩ z'
  refine ⟨_, hp z z' a ha, hq z z' a ha', ?_⟩
  ext x
  simp [add_assoc]

open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

set_option maxSynthPendingDepth 3 in
/-- **Operators with slice terms** move with their limits. -/
theorem MetricBundle.exists_isMoving_lineOperators {Z : Type*} [TopologicalSpace Z]
    {β₀ β₁ : Z → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h₀ : Continuous β₀) (h₁ : Continuous β₁)
    (h : ∀ z, IsOperatorClass (F.lineOperators F' γ L L' (β₀ z) (β₁ z))) :
    ∃ D, IsMoving D fun z => F.lineOperators F' γ L L' (β₀ z) (β₁ z) := by
  obtain ⟨b, hb, hb'⟩ := exists_continuous_limits Ψ.sign_mul_self h₀ h₁
  have key {f : Filter ℝ} {β : Z → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      (h1 : ∀ z, Tendsto (fun t => b z (Ψ.sign * t)) f (𝓝 (β z))) (z z' a)
      (ha : Tendsto (fun t => a (Ψ.sign * t)) f (𝓝 (β z))) :
      Tendsto (fun t => (a + (b z' - b z)) (Ψ.sign * t)) f (𝓝 (β z')) := by
    have h2 := ha.add ((h1 z').sub (h1 z))
    rwa [add_sub_cancel] at h2
  exact ⟨_, isMoving_add_comp ((symbolMap γ).compLpL 2 _ ∘L F'.jetGradient)
    (L'.compLpL 2 Ψ.frame.cylinder.volume) F.sliceTerm (L.compLpL 2 _) F'.jetValue hb
    (key fun z => (hb' z).1) (key fun z => (hb' z).2) h⟩

end FurtherProofs.Orbifold
