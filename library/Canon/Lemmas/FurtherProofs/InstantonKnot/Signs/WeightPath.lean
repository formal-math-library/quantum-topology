/-
Paths of evolution operators with conditions which end with a small weight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GapFamily
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Paths of evolution operators with conditions

Consider a path of equations `x' - A x + K(t) x = 0` whose limits have no imaginary eigenvalues, and
`k` conditions on the values of the solutions at one time which only the zero solution satisfies.
The path of the evolution operators with these conditions can be continued by letting the weight
`exp (δ t)` grow from `δ = 0` to a small `η`.  This gives a path of invertible operators.

## Main definitions

* `FurtherProofs.InstantonKnot.limitPath U b η`, `FurtherProofs.InstantonKnot.termPath U B η`,
  `FurtherProofs.InstantonKnot.formPath U P Λ t η`: the limits, the terms and the conditions on
  the path that is continued by the weight.
* `FurtherProofs.InstantonKnot.IsOperatorPath F β p p' C ℓ`: paths of invertible operators.

## Main result

* `FurtherProofs.InstantonKnot.isOperatorPath_weightedTerm`: the path of invertible operators.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The first half of the unit interval, stretched to the whole one. -/
def firstHalf (s : I) : I :=
  ⟨min (2 * (s : ℝ)) 1, le_min (mul_nonneg zero_le_two s.2.1) zero_le_one, min_le_right _ _⟩

/-- The second half of the unit interval, stretched to the whole one. -/
def secondHalf (s : I) : ℝ := max (2 * (s : ℝ) - 1) 0

theorem firstHalf_zero : firstHalf 0 = 0 := Subtype.ext (by simp [firstHalf])

theorem firstHalf_one : firstHalf 1 = 1 := Subtype.ext (by simp [firstHalf])

theorem secondHalf_zero : secondHalf 0 = 0 := by simp [secondHalf]

theorem secondHalf_one : secondHalf 1 = 1 := by norm_num [secondHalf]

theorem continuous_firstHalf : Continuous firstHalf :=
  .subtype_mk (by fun_prop) _

theorem continuous_secondHalf : Continuous secondHalf := by
  unfold secondHalf
  fun_prop

section Gap

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- A weight in the second half keeps the gap. -/
theorem exists_hasGap_firstHalf (hT : RegularOperator T) {b : I → Completion S →L[ℝ] Completion S}
    (h : ∀ z, HasGap T 0 (b z)) {g η : ℝ} (hg : HasGap T g (b 1)) (hη : 0 ≤ η) (hηg : η < g)
    (s : I) : ∃ r, HasGap T r (b (firstHalf s)) ∧ |secondHalf s * η| < r := by
  rcases le_total (2 * (s : ℝ)) 1 with hs | hs
  · obtain ⟨r, hr, h1⟩ := (h (firstHalf s)).exists_pos hT
    refine ⟨r, h1, ?_⟩
    rwa [secondHalf, max_eq_right (sub_nonpos.2 hs), zero_mul, abs_zero]
  · have h1 : firstHalf s = 1 := Subtype.ext (min_eq_right hs)
    refine ⟨g, h1 ▸ hg, ?_⟩
    have h2 := s.2.2
    have h3 : 0 ≤ secondHalf s := le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg h3 hη)]
    exact (mul_le_of_le_one_left hη (max_le
        (sub_le_iff_le_add.2 ((two_mul _).trans_le (add_le_add h2 h2))) zero_le_one)).trans_lt hηg

end Gap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame J N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  (U : S ≃ₗᵢ[ℝ] SmoothSection F)

section Form

variable {k : ℕ} (Λ : Completion (SmoothSection F) →L[ℝ] Fin k → ℝ)
  (P : Completion S →L[ℝ] Completion S) (t δ : ℝ)

/-- The conditions `Λ` after the map `P` at the time `t` on sections with the weight `exp (δ t)`. -/
def weightedForm : F.cylinder.jets →L[ℝ] Fin k → ℝ :=
  Real.exp (-(δ * t)) • Λ ∘L termCongr U P ∘L BoundedContinuousFunction.evalCLM ℝ t ∘L F.slicePath

variable {U P t δ} in
theorem weightedForm_apply {v w : S} {K : F.cylinder.jets} (hK : F.slicePath K t =
    Real.exp (δ * t) • (U v : Completion (SmoothSection F))) (hw : P v = w) :
    weightedForm U Λ P t δ K = Λ (U w : Completion (SmoothSection F)) := by
  have h1 : termCongr U P (U v : Completion (SmoothSection F)) = U w := by
    rw [← completionCongr_coe, termCongr_apply, hw, completionCongr_coe]
  change Real.exp (-(δ * t)) • Λ (termCongr U P (F.slicePath K t)) = _
  rw [hK, map_smul, h1, map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul]

theorem weightedForm_id (K : F.cylinder.jets) :
    weightedForm U Λ (.id ℝ _) t 0 K = Λ (F.slicePath K t) := by
  change Real.exp (-(0 * t)) •
    Λ (completionCongr U ((completionCongr U).symm (F.slicePath K t))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, zero_mul, neg_zero, Real.exp_zero, one_smul]

theorem continuous_weightedForm {Z : Type*} [TopologicalSpace Z]
    {P : Z → Completion S →L[ℝ] Completion S} (hP : Continuous P) {δ : Z → ℝ} (hδ : Continuous δ) :
    Continuous fun z => weightedForm U Λ (P z) t (δ z) :=
  (Real.continuous_exp.comp (hδ.mul continuous_const).neg).smul (continuous_const.clm_comp
    (((termCongr U).continuous.comp hP).clm_comp continuous_const))

end Form

section Path

variable (b P : I → Completion S →L[ℝ] Completion S) (B : I → ℝ →ᵇ Completion S →L[ℝ] Completion S)
  {k : ℕ} (Λ : Completion (SmoothSection F) →L[ℝ] Fin k → ℝ) (t η : ℝ)

/-- The limits on the path: first those of the equations, then with the weight. -/
def limitPath (s : I) : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
  termCongr U (b (firstHalf s) - (secondHalf s * η) • .id ℝ _)

omit [MeasurableSpace N] [BorelSpace N] in
theorem limitPath_one : limitPath U b η 1 = termCongr U (b 1 - η • .id ℝ _) := by
  rw [limitPath, firstHalf_one, secondHalf_one, one_mul]

/-- The terms on the path: first those of the equations, then with the weight. -/
def termPath (s : I) : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
  weightedTerm U (hasRates_mul (secondHalf s * η)) (B (firstHalf s))

/-- The conditions on the path. -/
def formPath (s : I) : F.cylinder.jets →L[ℝ] Fin k → ℝ :=
  weightedForm U Λ (P (firstHalf s)) t (secondHalf s * η)

omit [MeasurableSpace N] [BorelSpace N] in
variable {b} in
theorem continuous_limitPath (hb : Continuous b) : Continuous (limitPath U b η) :=
  (termCongr U).continuous.comp ((hb.comp continuous_firstHalf).sub
    ((continuous_secondHalf.mul continuous_const).smul continuous_const))

omit [MeasurableSpace N] [BorelSpace N] in
theorem termPath_zero : termPath U B η 0 = weightedTerm U (hasRates_mul 0) (B 0) := by
  change weightedTerm U (hasRates_mul (secondHalf 0 * η)) (B (firstHalf 0)) = _
  rw [firstHalf_zero, secondHalf_zero, zero_mul]

omit [MeasurableSpace N] [BorelSpace N] in
theorem termPath_one : termPath U B η 1 = weightedTerm U (hasRates_mul η) (B 1) := by
  change weightedTerm U (hasRates_mul (secondHalf 1 * η)) (B (firstHalf 1)) = _
  rw [firstHalf_one, secondHalf_one, one_mul]

variable {P} in
theorem formPath_zero (hP : P 0 = .id ℝ _) (K : F.cylinder.jets) :
    formPath U P Λ t η 0 K = Λ (F.slicePath K t) := by
  rw [formPath, firstHalf_zero, secondHalf_zero, zero_mul, hP, weightedForm_id]

variable {U P t η} in
theorem formPath_one {v w : S} (hw : P 1 v = w) {K : F.cylinder.jets} (hK : F.slicePath K t =
    Real.exp (η * t) • (U v : Completion (SmoothSection F))) :
    formPath U P Λ t η 1 K = Λ (U w : Completion (SmoothSection F)) := by
  rw [formPath, firstHalf_one, secondHalf_one, one_mul]
  exact weightedForm_apply Λ hK hw

end Path

variable (F) in
/-- **A path of invertible operators** over the cylinder: the evolution operators with the terms
`C s` of order zero, which have the limits `p s` and `p' s`, and with the conditions `ℓ s`. -/
structure IsOperatorPath (β : Fin n → V →L[ℝ] V) {k : ℕ}
    (p p' : I → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (C : I → ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (ℓ : I → F.cylinder.jets →L[ℝ] Fin k → ℝ) : Prop where
  continuous_term : Continuous C
  continuous_forms : Continuous ℓ
  tendsto_atBot (s : I) : Tendsto (C s) atBot (𝓝 (p s))
  tendsto_atTop (s : I) : Tendsto (C s) atTop (𝓝 (p' s))
  isInvertible (s : I) : (withForms (F.evolution β (C s)) (ℓ s)).IsInvertible

variable {U} {β : Fin n → V →L[ℝ] V} (hβ : IsParallelSymbol F F β)
  (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {A : End ℝ S} {hA : SolvableOperator A} (hc : HasSmoothCore hA)
  (hβA : ∀ v, (-hβ.operator) (U v) = U (A v)) {b b' P : I → Completion S →L[ℝ] Completion S}
  {g η : ℝ} (h₀ : ∀ z, HasGap A 0 (b z)) (h₀' : HasGap A g (b 1)) (hη : 0 ≤ η) (hηg : η < g)
  [Nonempty N]

include hβ hs hcl hβA h₀ h₀' hη hηg

/-- **The limits are invertible.** -/
theorem isInvertible_evolution_limitPath (hA : RegularOperator A) (s : I) :
    (F.evolution β (.const ℝ (limitPath U b η s))).IsInvertible := by
  obtain ⟨r, hr, hr'⟩ := exists_hasGap_firstHalf hA h₀ h₀' hη hηg s
  exact hr.isInvertible_evolution_const hβ hs hcl hβA hA hr'.le

include hc

/-- **A path of equations, followed by a weight**, gives a path of invertible operators. -/
theorem isOperatorPath_weightedTerm (h₁ : ∀ z, HasGap A 0 (b' z)) (h₁' : HasGap A g (b' 1))
    {B : I → ℝ →ᵇ Completion S →L[ℝ] Completion S} (hB : Continuous B) {K : I → ℝ → End ℝ S}
    (hK : ∀ z, IsOrderZero hA (K z) (B z)) (hB₀ : ∀ z, Tendsto (B z) atBot (𝓝 (b z)))
    (hB₁ : ∀ z, Tendsto (B z) atTop (𝓝 (b' z))) {m k : ℕ}
    {R : F.cylinder.jets × (Fin m → ℝ) →L[ℝ] Lp V 2 T.cylinder.volume × (Fin (m + k) → ℝ)}
    (hR : R.IsInvertible) (hR' : corner R = F.evolution β (termPath U B η 0))
    {Λ : Completion (SmoothSection F) →L[ℝ] Fin k → ℝ} {t₀ : ℝ} (hP : Continuous P)
    (hΛ : ∀ z, ∀ r > 0, ∀ v ∈ weightedPaths hA (-r) r, SolvesPath A (K z) 0 v →
      (∀ w : S, P z (v t₀) = w → Λ (U w : Completion (SmoothSection F)) = 0) → v = 0) :
    IsOperatorPath F β (limitPath U b η) (limitPath U b' η) (termPath U B η)
      (formPath U P Λ t₀ η) := by
  have hδ : Continuous fun s => secondHalf s * η := continuous_secondHalf.mul continuous_const
  refine ⟨continuous_weightedTerm U hδ (hB.comp continuous_firstHalf),
    continuous_weightedForm U Λ t₀ (hP.comp continuous_firstHalf) hδ,
    fun s => tendsto_weightedTerm_atBot (hasRates_mul _) (hB₀ _),
    fun s => tendsto_weightedTerm_atTop (hasRates_mul _) (hB₁ _), fun s => ?_⟩
  refine isInvertible_withForms_evolution hβ hs hcl hc hβA (hB.comp continuous_firstHalf) hδ
    (fun s => hK (firstHalf s)) (fun s => ?_) (z₀ := 0) hR hR' (ℓ := formPath U P Λ t₀ η)
      (fun s r hr v hv hv' J hJ h0 => hΛ _ r hr v hv hv' fun w hw => ?_) s
  · obtain ⟨r, hr, hr'⟩ := exists_hasGap_firstHalf hA.toRegularOperator h₀ h₀' hη hηg s
    obtain ⟨p, hp, hp'⟩ := exists_hasGap_firstHalf hA.toRegularOperator h₁ h₁' hη hηg s
    exact ⟨_, _, _, hB₀ _, hB₁ _, hr.mono (min_le_left r p), hp.mono (min_le_right r p),
      lt_min hr' hp'⟩
  · exact (weightedForm_apply Λ (hJ t₀) hw).symm.trans h0

end FurtherProofs.InstantonKnot
