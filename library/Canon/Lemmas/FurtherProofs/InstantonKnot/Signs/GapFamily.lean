/-
Families of evolution operators with conditions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GapPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms

/-!
# Families of evolution operators with a gap

Let `A` be an operator of Dirac type on the sections over a closed manifold, and let the terms of
order zero in the equation `x' - A x + K(t) x = 0` converge at both ends of the line.  If no
eigenvalue of the limits has a real part near zero, then the equation is given by a Fredholm
operator over the cylinder, also after a small weight, and its kernel consists of decaying paths of
smooth sections.  So in a family of such operators of index `k` one gets isomorphisms from `k`
conditions if none of these paths satisfy them.

## Main results

* `FurtherProofs.InstantonKnot.exists_solvesPath_of_evolution_eq_zero`: the kernel.
* `FurtherProofs.InstantonKnot.HasGap.isInvertible_evolution_const`: constant equations.
* `FurtherProofs.InstantonKnot.isInvertible_withForms_evolution`: families with conditions.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Weight

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')

/-- Isometries preserve the identity. -/
private theorem termCongr_id : termCongr U (.id ℝ _) = .id ℝ _ :=
  ContinuousLinearMap.ext fun x => (completionCongr U).apply_symm_apply x

/-- The term after the weight `exp (δ t)`. -/
theorem weightedTerm_hasRates_mul_apply (δ : ℝ) (B : ℝ →ᵇ Completion S →L[ℝ] Completion S) (t : ℝ) :
    weightedTerm U (hasRates_mul δ) B t = termCongr U (B t - δ • .id ℝ _) := by
  rw [weightedTerm_apply, map_sub, map_smul, termCongr_id]
  simp

variable {U} in
/-- Without a weight the values on vectors are the same. -/
theorem weightedTerm_hasRates_mul_zero {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {t : ℝ} {v w : S}
    (h : B t v = w) :
    weightedTerm U (hasRates_mul 0) B t (U v : Completion S') = (U w : Completion S') := by
  rw [weightedTerm_hasRates_mul_apply, zero_smul, sub_zero, ← completionCongr_coe, termCongr_apply,
    h, completionCongr_coe]

/-- The terms after weights depend continuously on the terms and the weights. -/
theorem continuous_weightedTerm {Z : Type*} [TopologicalSpace Z] {δ : Z → ℝ} (hδ : Continuous δ)
    {B : Z → ℝ →ᵇ Completion S →L[ℝ] Completion S} (hB : Continuous B) :
    Continuous fun z => weightedTerm U (hasRates_mul (δ z)) (B z) := by
  have h (z : Z) : weightedTerm U (hasRates_mul (δ z)) (B z) =
      (termCongr U).compLeftContinuousBounded ℝ (B z) - δ z • .const ℝ (.id ℝ _) := by
    ext1 t
    rw [weightedTerm_hasRates_mul_apply, map_sub, map_smul, termCongr_id]
    rfl
  simp only [h]
  exact (((termCongr U).compLeftContinuousBounded ℝ).continuous.comp hB).sub
    (hδ.smul continuous_const)

end Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} (hβ : IsParallelSymbol F F β)
  (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {U : S ≃ₗᵢ[ℝ] SmoothSection F}
  {A : End ℝ S} {hA : SolvableOperator A} (hc : HasSmoothCore hA)
  (hβA : ∀ v, (-hβ.operator) (U v) = U (A v))

section Single

include hβ hs hcl hβA

variable {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {B₀ B₁ : Completion S →L[ℝ] Completion S}
  {η δ : ℝ}

include hc in
/-- **The kernel of an evolution operator** after a small weight consists of decaying paths. -/
theorem exists_solvesPath_of_evolution_eq_zero {K : ℝ → End ℝ S} (hK : IsOrderZero hA K B)
    (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁)) (h₀ : HasGap A η B₀)
    (h₁ : HasGap A η B₁) (hδ : |δ| < η) {J : F.cylinder.jets}
    (hJ : F.evolution β (weightedTerm U (hasRates_mul δ) B) J = 0) :
    ∃ r > 0, ∃ v ∈ weightedPaths hA (-r) r, SolvesPath A K 0 v ∧
      ∀ t, F.slicePath J t = Real.exp (δ * t) • (U (v t) : Completion (SmoothSection F)) := by
  have h1 := (hβ.isTimeOperator hs hcl).isWeak (fun v w => by
    obtain ⟨v, rfl⟩ := U.surjective v
    obtain ⟨w, rfl⟩ := U.surjective w
    rw [hβA, hβA, U.inner_map_map, U.inner_map_map]
    exact hA.isSymmetric v w) (B := weightedTerm U (hasRates_mul δ) B) (J := J) (f := fun _ => 0)
      continuous_const (by
        change ⇑(F.sliceEquiv (F.evolution β (weightedTerm U (hasRates_mul δ) B) J)) =ᵐ[volume] _
        rw [hJ, map_zero]
        exact Lp.coeFn_zero _ _ _)
  set x : ℝ →ᵇ Completion S := ((completionCongr U).symm.toContinuousLinearEquiv :
    Completion (SmoothSection F) →L[ℝ] Completion S).compLeftContinuousBounded ℝ (F.slicePath J)
  have hx (t : ℝ) : F.slicePath J t = completionCongr U (x t) :=
    ((completionCongr U).apply_symm_apply _).symm
  have h2 : IsWeak toCompletion (-(toCompletion ∘ₗ A)) (fun t => B t - δ • .id ℝ _) 0 x := by
    refine (isWeak_termCongr_iff hβA).1 ?_
    convert h1 using 1
    · exact funext fun t => (weightedTerm_hasRates_mul_apply U δ B t).symm
    · exact funext fun t => map_zero _
    · exact funext fun t => (hx t).symm
  obtain ⟨r, hr, v, hv, hv1, hv2⟩ := h₀.exists_solvesPath h₁ hc hK hB₀ hB₁ hδ x h2
  refine ⟨r, hr, v, hv, hv1, fun t => ?_⟩
  rw [hx, ← completionCongr_coe, hv2, ← map_smul, smul_smul, ← Real.exp_add]
  simp

variable [Nonempty N]

/-- **Constant equations** with a gap give isomorphisms after a small weight. -/
theorem HasGap.isInvertible_evolution_const (h₀ : HasGap A η B₀) (hA : RegularOperator A)
    (hδ : |δ| ≤ η) :
    (F.evolution β (.const ℝ (termCongr U (B₀ - δ • .id ℝ _)))).IsInvertible := by
  obtain ⟨c, hc, h⟩ := h₀.exists_isHyperbolic hA hδ
  exact hβ.isInvertible_evolution hs hcl hc (h.termCongr fun v => by
    rw [LinearMap.neg_apply, map_neg, ← hβA, LinearMap.neg_apply, neg_neg])

/-- **Converging equations** with a gap give Fredholm operators after a small weight. -/
theorem HasGap.isFredholm_evolution (h₀ : HasGap A η B₀) (h₁ : HasGap A η B₁)
    (hA : RegularOperator A) (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁))
    (hδ : |δ| ≤ η) :
    ContinuousLinearMap.IsFredholm (F.evolution β (weightedTerm U (hasRates_mul δ) B)) := by
  obtain ⟨c, hc, h⟩ := h₀.exists_isHyperbolic hA hδ
  obtain ⟨d, hd, h'⟩ := h₁.exists_isHyperbolic hA hδ
  have hcd := lt_min hc hd
  have h1 (v : S) : hβ.operator (U v) = U ((-A) v) := by
    rw [LinearMap.neg_apply, map_neg, ← hβA, LinearMap.neg_apply, neg_neg]
  exact hβ.isFredholm_evolution hs hcl (tendsto_weightedTerm_atBot (hasRates_mul δ) hB₀)
    (tendsto_weightedTerm_atTop (hasRates_mul δ) hB₁) hcd
      ((h.mono hcd.le (min_le_left _ _)).termCongr h1)
        ((h'.mono hcd.le (min_le_right _ _)).termCongr h1)

end Single

variable {Z : Type*} [TopologicalSpace Z] {B : Z → ℝ →ᵇ Completion S →L[ℝ] Completion S}
  (hB : Continuous B) {δ : Z → ℝ} (hδ : Continuous δ)

include hB hδ

variable (F β U) in
/-- Evolution operators depend continuously on the terms and the weights. -/
theorem continuous_evolution_weightedTerm :
    Continuous fun z => F.evolution β (weightedTerm U (hasRates_mul (δ z)) (B z)) :=
  continuous_const.add ((F.sliceTerm.continuous.comp (continuous_weightedTerm U hδ hB)).clm_comp
    continuous_const)

include hβ hs hcl hβA hc

variable [Nonempty N] [PreconnectedSpace Z]

/-- **Families of evolution operators with `k` conditions** are isomorphisms, if one of the
operators is the corner of an isomorphism with `k` more equations than unknowns and if no decaying
solutions satisfy the conditions. -/
theorem isInvertible_withForms_evolution {K : Z → ℝ → End ℝ S}
    (hK : ∀ z, IsOrderZero hA (K z) (B z)) (h : ∀ z, ∃ B₀ B₁ η, Tendsto (B z) atBot (𝓝 B₀) ∧
      Tendsto (B z) atTop (𝓝 B₁) ∧ HasGap A η B₀ ∧ HasGap A η B₁ ∧ |δ z| < η) {z₀ : Z} {m k : ℕ}
    {R : F.cylinder.jets × (Fin m → ℝ) →L[ℝ] Lp V 2 T.cylinder.volume × (Fin (m + k) → ℝ)}
    (hR : R.IsInvertible)
    (hR' : corner R = F.evolution β (weightedTerm U (hasRates_mul (δ z₀)) (B z₀)))
    {ℓ : Z → F.cylinder.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ z, ∀ r > 0, ∀ v ∈ weightedPaths hA (-r) r, SolvesPath A (K z) 0 v → ∀ J,
      (∀ t, F.slicePath J t = Real.exp (δ z * t) • (U (v t) : Completion (SmoothSection F))) →
        ℓ z J = 0 → v = 0) (z : Z) :
    (withForms (F.evolution β (weightedTerm U (hasRates_mul (δ z)) (B z))) (ℓ z)).IsInvertible := by
  refine isInvertible_withForms (continuous_evolution_weightedTerm F β U hB hδ) (fun z => ?_) hR hR'
    (fun z J hJ h0 => ?_) z
  · obtain ⟨B₀, B₁, η, hB₀, hB₁, h₀, h₁, hη⟩ := h z
    exact h₀.isFredholm_evolution hβ hs hcl hβA h₁ hA.toRegularOperator hB₀ hB₁ hη.le
  · obtain ⟨B₀, B₁, η, hB₀, hB₁, h₀, h₁, hη⟩ := h z
    obtain ⟨r, hr, v, hv, hv1, hv2⟩ :=
      exists_solvesPath_of_evolution_eq_zero hβ hs hcl hc hβA (hK z) hB₀ hB₁ h₀ h₁ hη hJ
    have h2 := hℓ z r hr v hv hv1 J hv2 h0
    refine F.cylinder.injective_jetValue (F.sliceEquiv.injective (Lp.ext ?_))
    rw [map_zero, map_zero]
    filter_upwards [F.coeFn_sliceEquiv_jetValue J, Lp.coeFn_zero (E := Completion (SmoothSection F))
      (p := 2) (μ := (volume : Measure ℝ))] with t h3 h4
    rw [h3, h4, hv2, h2]
    simp

end FurtherProofs.InstantonKnot
