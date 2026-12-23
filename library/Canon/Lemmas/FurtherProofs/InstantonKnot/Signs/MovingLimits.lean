/-
Signs of operators over a cylinder whose limits move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Signs when the limits move

Let `𝒟₀ s t` be the operators over a cylinder with the limits `s` and `t`.  Signs for all of these
which multiply if the cylinder is cut are unique up to one sign for each limit.  So if an operator
moves through invertible operators while its limits run through two paths, its sign changes by the
product of two signs which only depend on these paths.

## Main results

* `FurtherProofs.InstantonKnot.exists_isMultiple_mul`: coherent signs over a cylinder are unique
  up to one sign for each limit.
* `FurtherProofs.InstantonKnot.exists_eq_mul_of_continuous`: **signs when the limits move**.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isMoving_lineOperators`: operators with slice
  terms move with their limits.
-/

open scoped ContDiff BoundedContinuousFunction
open Filter Topology

namespace FurtherProofs.InstantonKnot

section Labels

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} [CompleteSpace E] [CompleteSpace F]

/-- **Coherent signs over a cylinder are unique** up to one sign for each limit. -/
theorem exists_isMultiple_mul {𝒟₀ : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {σ τ : 𝓛 → 𝓛 → BorderFunction E F}
    (h : ∀ r s t, ∀ᶠ a in l, IsGlueing l (Y a) (𝒟₀ r t) (𝒟₀ r s) (𝒟₀ s t))
    (hσ : ∀ s t, Orients (𝒟₀ s t) (σ s t)) (hτ : ∀ s t, Orients (𝒟₀ s t) (τ s t))
    (hσ' : ∀ r s t, ∀ᶠ a in l, Multiplies l (Y a) 1 (𝒟₀ r t) (σ r t) (𝒟₀ r s) (σ r s) (𝒟₀ s t)
      (σ s t))
    (hτ' : ∀ r s t, ∀ᶠ a in l, Multiplies l (Y a) 1 (𝒟₀ r t) (τ r t) (𝒟₀ r s) (τ r s) (𝒟₀ s t)
      (τ s t)) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧
      ∀ s t, IsMultiple (ρ s * ρ t) (𝒟₀ s t) (σ s t) (τ s t) := by
  rcases isEmpty_or_nonempty 𝓛 with _ | ⟨⟨r⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  choose c hc hc' using fun s t =>
    (hσ s t).exists_isMultiple (hτ s t) (h s s t).exists.choose_spec.second
  have h1 (r s t : 𝓛) : c r t * (c r s * c s t) = 1 := by
    obtain ⟨a, h1, h2, h3⟩ := ((h r s t).and ((hσ' r s t).and (hτ' r s t))).exists
    have h4 := h1.multiplies_of_isMultiple h2 (hc' r t) (hc' r s) (hc' s t) (hc r s) (hc s t)
    rw [mul_one] at h4
    exact h1.multiplies_unique (hτ r s) (hτ s t) h4 h3
  refine ⟨c r, hc r, fun s t => ?_⟩
  have h2 : c r s * c r t = c s t := by
    linear_combination c s t * h1 r s t - c r s * c r t * hc s t
  exact h2 ▸ hc' s t

variable {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]

/-- **Signs when the limits move.**  The limits run through the paths `x p` and `x q`. -/
theorem exists_eq_mul_of_continuous {κ : Type*} {x : κ → Z → 𝓛} {𝒟₀ : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {σ : 𝓛 → 𝓛 → BorderFunction E F}
    (hx : ∀ p q, ∃ D, IsMoving D fun z => 𝒟₀ (x p z) (x q z))
    (hc : ∃ c, ∀ᶠ a in l, ∀ᶠ b in l, (Y a b).IsBoundedBy c)
    (h : ∀ r s t, ∀ᶠ a in l, IsGlueing l (Y a) (𝒟₀ r t) (𝒟₀ r s) (𝒟₀ s t))
    (hσ : ∀ s t, Orients (𝒟₀ s t) (σ s t))
    (hσ' : ∀ r s t, ∀ᶠ a in l, Multiplies l (Y a) 1 (𝒟₀ r t) (σ r t) (𝒟₀ r s) (σ r s) (𝒟₀ s t)
      (σ s t)) (z₀ z₁ : Z) :
    ∃ ρ : κ → ℤ, (∀ p, ρ p * ρ p = 1) ∧
      ∀ p q {m n : ℕ} {S : Z → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}, Continuous S →
        (∀ z, corner (S z) ∈ 𝒟₀ (x p z) (x q z)) → (∀ z, (S z).IsInvertible) →
          σ (x p z₁) (x q z₁) (S z₁) = ρ p * ρ q * σ (x p z₀) (x q z₀) (S z₀) := by
  choose D hD using hx
  choose τ hτ hτ' using fun p q => (hD p q).exists_orientsMoving (hσ (x p z₀) (x q z₀))
  have h1 (p q r : κ) : ∀ᶠ a in l, Multiplies l (Y a) 1 (𝒟₀ (x p z₁) (x r z₁)) (τ p r z₁)
      (𝒟₀ (x p z₁) (x q z₁)) (τ p q z₁) (𝒟₀ (x q z₁) (x r z₁)) (τ q r z₁) := by
    refine (hτ p r).eventually_multiplies (hτ p q) (hτ q r) hc (fun z => h _ _ _) (z₀ := z₀) ?_ z₁
    filter_upwards [h (x p z₀) (x q z₀) (x r z₀), hσ' (x p z₀) (x q z₀) (x r z₀)] with a h2 h3
    have h4 := h2.multiplies_of_isMultiple h3 (hτ' p r) (hτ' p q) (hτ' q r) (one_mul 1) (one_mul 1)
    rwa [one_mul, one_mul, one_mul] at h4
  obtain ⟨ρ, hρ, h2⟩ := exists_isMultiple_mul (𝒟₀ := fun p q => 𝒟₀ (x p z₁) (x q z₁))
    (fun _ _ _ => h _ _ _) (fun _ _ => hσ _ _) (fun p q => (hτ p q).orients z₁)
    (fun _ _ _ => hσ' _ _ _) h1
  refine ⟨ρ, hρ, fun p q m n S hS hS' hi => ?_⟩
  have h3 := (hτ p q).eq_of_continuous hS hS' hi z₀ z₁
  rw [hτ' p q _ (hS' z₀) (hi z₀), h2 p q _ (hS' z₁) (hi z₁)] at h3
  linear_combination -ρ p * ρ q * h3 - σ (x p z₁) (x q z₁) (S z₁) * (ρ q * ρ q * hρ p + hρ q)

end Labels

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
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

end FurtherProofs.InstantonKnot
