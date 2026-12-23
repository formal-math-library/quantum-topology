/-
Generic parameters for equations with conditions and with a gauge group.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ChartTransition
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ConditionOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters

/-!
# Generic parameters for equations with conditions

The solutions of an equation with further conditions form a space `S` without a linear structure.
They have parameters in `R × T`, and near each of them there are local coordinates, in which the
equation and the conditions are differentiable.  If the equation and the conditions are transverse
with all parameters as variables, then for generic `r : R` they are transverse for fixed `r`.

## Main results

* `FurtherProofs.PropertyP.exists_isGδ_conditionOperator`: the theorem.
-/

open Module Function Filter Topology Set
open scoped ContDiff

namespace FurtherProofs.PropertyP

variable {R T X Y F V : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The generic parameters in the last place. -/
private noncomputable def arrange (R T X Y : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : ((Y × T) × X) × R →L[ℝ] ((R × T) × X) × Y :=
  (((ContinuousLinearMap.snd ℝ _ R).prod (.snd ℝ Y T ∘L .fst ℝ _ X ∘L .fst ℝ _ R)).prod
    (.snd ℝ _ X ∘L .fst ℝ _ R)).prod (.fst ℝ Y T ∘L .fst ℝ _ X ∘L .fst ℝ _ R)

variable {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]

/-- **Generic parameters for equations with conditions.**  At the solutions `s` in the set `B` there
are local coordinates: the equation `Ψ s` and the conditions `Γ s`. -/
theorem exists_isGδ_conditionOperator {π : S → R × T} (hπ : Continuous π) {B : Set S}
    {Ψ : S → (R × T) × X → F} {Γ : S → ((R × T) × X) × Y → V} {L : S → (R × T) × X →L[ℝ] F}
    {D : S → ((R × T) × X) × Y →L[ℝ] V} (hΨ : ∀ s ∈ B, ContDiffAt ℝ (2 : ℕ) (Ψ s) 0)
    (hΓ : ∀ s ∈ B, ContDiffAt ℝ (2 : ℕ) (Γ s) 0) (hL : ∀ s ∈ B, HasFDerivAt (Ψ s) (L s) 0)
    (hD : ∀ s ∈ B, HasFDerivAt (Γ s) (D s) 0) (hΨ0 : ∀ s ∈ B, Ψ s 0 = 0) (hΓ0 : ∀ s ∈ B, Γ s 0 = 0)
    (hfred : ∀ s ∈ B, (L s ∘L .inr ℝ (R × T) X).IsFredholm ∧
      (L s ∘L .inr ℝ (R × T) X).toLinearMap.index + finrank ℝ Y + finrank ℝ T < 2 + finrank ℝ V)
    (hsurj : ∀ s ∈ B, Surjective (conditionOperator (L s) (D s) (.id ℝ (R × T))))
    (hB : ∀ s ∈ B, ¬ Surjective (conditionOperator (L s) (D s) (.inr ℝ R T)))
    (hnear : ∀ s ∈ B, ∀ N ∈ 𝓝 (0 : ((R × T) × X) × Y), ∀ᶠ s' in 𝓝 s, s' ∈ B → ∃ u₀ ∈ N,
      u₀.1.1 = π s' - π s ∧ Ψ s u₀.1 = 0 ∧ Γ s u₀ = 0 ∧ ∃ K, ∀ᶠ u in 𝓝 u₀, Ψ s u.1 = 0 →
        Γ s u = 0 → ∃ x y, Ψ s' (u.1.1 - u₀.1.1, x) = 0 ∧ Γ s' ((u.1.1 - u₀.1.1, x), y) = 0 ∧
          ‖x‖ ≤ K * ‖u - u₀‖ ∧ ‖y‖ ≤ K * ‖u - u₀‖) :
    ∃ A : Set R, IsGδ A ∧ Dense A ∧ ∀ s, (π s).1 ∈ A → s ∉ B := by
  have := FiniteDimensional.complete ℝ R
  have := FiniteDimensional.complete ℝ T
  have := FiniteDimensional.complete ℝ Y
  have := FiniteDimensional.complete ℝ V
  set σ := arrange R T X Y
  have hσs : ∀ {s}, s ∈ B → Surjective ((L s ∘L .fst ℝ _ _).prod (D s) ∘L σ) := fun hs v => by
    obtain ⟨u, rfl⟩ := hsurj _ hs v
    exact ⟨(((u.1.1, u.1.2.2), u.2), u.1.2.1), rfl⟩
  have hσi : ∀ s, ((L s ∘L .fst ℝ _ _).prod (D s) ∘L σ) ∘L .inl ℝ _ R =
      conditionOperator (L s) (D s) (.inr ℝ R T) := fun s => rfl
  have hsum : ∀ {s}, s ∈ B → HasFDerivAt (fun u : ((R × T) × X) × Y => (Ψ s u.1, Γ s u))
      ((L s ∘L .fst ℝ _ _).prod (D s)) 0 := fun {s} hs =>
    (HasFDerivAt.comp (0 : ((R × T) × X) × Y) (hL s hs) hasFDerivAt_fst).prodMk (hD s hs)
  refine exists_isGδ_regular_parameters (X := (Y × T) × X) (Z := F × V) one_le_two
    (continuous_fst.comp hπ) fun s hs => ?_
  set p₀ : ((Y × T) × X) × R := (0, (π s).1)
  set δ : ((Y × T) × X) × R → ((R × T) × X) × Y := fun u => σ (u - p₀)
  set H := fun u => (Ψ s (δ u).1, Γ s (δ u))
  have hδ : ∀ u, HasFDerivAt δ σ u := fun u =>
    σ.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const p₀)
  have hδ0 : δ p₀ = 0 := by simp [δ]
  have hδc : ContDiff ℝ (2 : ℕ) δ := σ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hH0 : HasFDerivAt H ((L s ∘L .fst ℝ _ _).prod (D s) ∘L σ) p₀ :=
    HasFDerivAt.comp p₀ (hδ0 ▸ hsum hs) (hδ p₀)
  have h1 : ContDiffAt ℝ (2 : ℕ) (fun u : ((R × T) × X) × Y => (Ψ s u.1, Γ s u)) 0 :=
    (ContDiffAt.comp (0 : ((R × T) × X) × Y) (hΨ s hs) contDiffAt_fst).prodMk (hΓ s hs)
  obtain ⟨U, hU, hUo, h0U⟩ := mem_nhds_iff.1 (h1.eventually (by simp))
  have hHU : ∀ u, δ u ∈ U → ContDiffAt ℝ (2 : ℕ) H u := fun u hu => by
    have h2 : ContDiffAt ℝ (2 : ℕ) (fun u : ((R × T) × X) × Y => (Ψ s u.1, Γ s u)) (δ u) := hU hu
    exact h2.comp u hδc.contDiffAt
  have hfr := isFredholm_conditionOperator (D := D s) (a := .inr ℝ R T) (hfred s hs).1
  refine ⟨δ ⁻¹' U, H, hUo.preimage hδc.continuous, fun u hu => (hHU u hu).contDiffWithinAt,
    show δ p₀ ∈ U from hδ0 ▸ h0U, ?_, ?_, ?_, ?_, fun N hN => ?_⟩
  · show (Ψ s (δ p₀).1, Γ s (δ p₀)) = 0
    rw [hδ0]
    exact Prod.ext (hΨ0 s hs) (hΓ0 s hs)
  · show Surjective (fderiv ℝ H p₀)
    rw [hH0.fderiv]
    exact hσs hs
  · show ((fderiv ℝ H p₀).comp (.inl ℝ _ R)).IsFredholm
    rw [hH0.fderiv, hσi]
    exact hfr.1
  · show ((fderiv ℝ H p₀).comp (.inl ℝ _ R)).toLinearMap.index < (2 : ℕ)
    rw [hH0.fderiv, hσi, hfr.2]
    have h2 := (hfred s hs).2
    show _ < (2 : ℤ)
    linarith
  · have hN' : {u : ((R × T) × X) × Y | u ∈ U ∧ (((u.2, u.1.1.2), u.1.2) : (Y × T) × X) ∈ N} ∈
        𝓝 0 := by
      have h2 : Continuous fun u : ((R × T) × X) × Y =>
          (((u.2, u.1.1.2), u.1.2) : (Y × T) × X) := by fun_prop
      exact inter_mem (hUo.mem_nhds h0U) (h2.continuousAt.preimage_mem_nhds hN)
    filter_upwards [hnear s hs _ hN'] with s' hs' hs'B
    obtain ⟨u₀, ⟨hu₀, hu₀N⟩, ht, h0, h0', K, hK⟩ := hs' hs'B
    set x₀ : (Y × T) × X := ((u₀.2, u₀.1.1.2), u₀.1.2)
    have hδx : δ (x₀, (π s').1) = u₀ := by
      have h2 : u₀.1.1.1 = (π s').1 - (π s).1 := congrArg Prod.fst ht
      simp [δ, σ, arrange, x₀, p₀, ← h2]
    refine ⟨x₀, hu₀N, ?_, fun h2 => hB s' hs'B ?_⟩
    · show (Ψ s (δ (x₀, (π s').1)).1, Γ s (δ (x₀, (π s').1))) = 0
      rw [hδx]
      exact Prod.ext h0 h0'
    · have hx₀ : H (x₀, (π s').1) = 0 := by
        show (Ψ s (δ (x₀, (π s').1)).1, Γ s (δ (x₀, (π s').1))) = 0
        rw [hδx]
        exact Prod.ext h0 h0'
      have h3 : HasStrictFDerivAt H (fderiv ℝ H (x₀, (π s').1)) (x₀, (π s').1) :=
        (hHU _ (hδx ▸ hu₀)).hasStrictFDerivAt (by simp)
      have h4 : HasFDerivAt (fun u => (Ψ s' (σ u).1, Γ s' (σ u)))
          ((L s' ∘L .fst ℝ _ _).prod (D s') ∘L σ) 0 :=
        HasFDerivAt.comp (0 : ((Y × T) × X) × R) (map_zero σ ▸ hsum hs'B) σ.hasFDerivAt
      have hcl := (isFredholm_conditionOperator (D := D s') (a := .inr ℝ R T)
        (hfred s' hs'B).1).1.isClosed_range
      rw [← hσi]
      refine surjective_of_transition (C := |K| * ‖σ‖ + 1) h3 hx₀ h2 h4 ?_ (hσs hs'B) hcl ?_
      · rw [map_zero]
        exact Prod.ext (hΨ0 s' hs'B) (hΓ0 s' hs'B)
      · have h5 : Tendsto δ (𝓝 (x₀, (π s').1)) (𝓝 u₀) := hδx ▸ hδc.continuous.continuousAt
        filter_upwards [h5.eventually hK] with u hu hHu
        obtain ⟨x, y, hx, hy, hxn, hyn⟩ := hu (congrArg Prod.fst hHu) (congrArg Prod.snd hHu)
        have h6 : δ u - u₀ = σ (u - (x₀, (π s').1)) := by
          nth_rw 1 [← hδx]
          rw [← map_sub, sub_sub_sub_cancel_right]
        have h7 : (δ u).1.1 - u₀.1.1 = (u.2 - (π s').1, u.1.1.2 - u₀.1.1.2) :=
          congrArg (fun v => v.1.1) h6
        have h8 : ‖δ u - u₀‖ ≤ ‖σ‖ * ‖u - (x₀, (π s').1)‖ := h6 ▸ σ.le_opNorm _
        rw [h7] at hx hy
        refine ⟨((y, u.1.1.2 - u₀.1.1.2), x), Prod.ext hx hy, ?_⟩
        have h9 : K * ‖δ u - u₀‖ ≤ (|K| * ‖σ‖ + 1) * ‖u - (x₀, (π s').1)‖ := by
          have h10 := mul_le_mul_of_nonneg_left h8 (abs_nonneg K)
          have h11 := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg (δ u - u₀))
          linarith [norm_nonneg (u - (x₀, (π s').1))]
        have h10 : ‖u.1.1.2 - u₀.1.1.2‖ ≤ ‖u - (x₀, (π s').1)‖ :=
          (le_max_right ‖u.1.1.1 - u₀.2‖ _).trans ((le_max_left _ ‖u.1.2 - u₀.1.2‖).trans
            (le_max_left _ ‖u.2 - (π s').1‖))
        refine max_le (max_le (hyn.trans h9) (h10.trans ?_)) (hxn.trans h9)
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        have h11 := mul_nonneg (abs_nonneg K) (norm_nonneg σ)
        linarith

end FurtherProofs.PropertyP
