/-
Functions that do not depend on the fields on the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Existence
import Canon.Lemmas.FurtherNotions.BVBFV.ProductBasis
import Canon.Lemmas.FurtherNotions.BVBFV.SeamUniqueness

/-!
# Pairing functions of outer fields

If the first function does not depend on the fields on the seam, the Gaussian integral along the
seam is trivial and the pairing is the product of the two functions, each on the restrictions of
the fields.

## Main results

* `FurtherNotions.GluedState.isSeamPairing_of_outer`
* `FurtherNotions.GluedState.exists_isGluedState_iff`: half-densities times functions.
-/

open scoped Manifold ContDiff
open Finset Module Set
open BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

/-- A formal function of restricted vectors is formal. -/
theorem comp_map_mem {W W' : GradedSpace.{0}} {r : W'.Point → W.Point} {σ : W'.Index → W.Index}
    (L : ∀ i, W'.space i →ₗ[ℝ] W.space (σ i)) (hr : ∀ i v, r ⟨i, v⟩ = ⟨σ i, L i v⟩)
    (hσ : ∀ i, W.degree (σ i) = W'.degree i) {f : List W.Point → ℂ}
    (hf : f ∈ formalFunctionals W ℂ) :
    (fun l => f (l.map r)) ∈ formalFunctionals W' ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simpa [hr] using hf.1 (pre.map r) (post.map r) (σ i) (L i v) (L i v')
  · simpa [hr] using hf.2.1 (pre.map r) (post.map r) (σ i) c (L i v)
  · obtain ⟨i, v⟩ := x
    obtain ⟨j, w⟩ := y
    simpa [hr, hσ] using hf.2.2 (pre.map r) (post.map r) ⟨σ i, L i v⟩ ⟨σ j, L j w⟩

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {ħ : ℝ}
  {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}

/-- A function without dependence on the seam is contracted to a product. -/
theorem isSeamContraction_of_outer
    (h : ∀ q (β : formsOn P₁ (range G.seam₁) q) l, f₁ (seamFieldB G β :: l) = 0)
    (a : List (stateFields P₁).Point) (c : List (stateFields P₂).Point) :
    IsSeamContraction G ħ f₁ f₂ a c (f₁ a * f₂ c) := by
  refine ⟨0, fun _ _ => 1, fun _ _ _ => f₁ a, fun _ _ _ _ => 0, fun k hk q β => ?_,
    fun k hk q β => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [List.ofFn_succ]
    exact h _ _ _
  · obtain rfl := Nat.le_zero.1 hk
    simp
  · rw [Finset.sum_range_one, Fintype.sum_unique, Fintype.sum_unique]
    simp [contractionSign]

variable (G) in
/-- The kind of a restricted field. -/
def restrictedKind {Q : PolarisedManifold n} : (gluedFields G).Index → (stateFields Q).Index
  | Sum.inl g => Sum.inl g
  | Sum.inr (Sum.inl q) => Sum.inr (Sum.inl q)
  | Sum.inr (Sum.inr q) => Sum.inr (Sum.inr q)

/-- A formal function on the first piece is one of the glued fields. -/
theorem comp_leftRestriction_mem (h₁ : f₁ ∈ formalFunctionals (stateFields P₁) ℂ) :
    (fun l => f₁ (l.map G.leftRestriction)) ∈ formalFunctionals (gluedFields G) ℂ :=
  comp_map_mem (W' := gluedFields G) (σ := restrictedKind G)
    (fun
      | Sum.inl ⟨g⟩ => LinearMap.fst ℝ (ResidualFields P₁ g) (ResidualFields P₂ g)
      | Sum.inr (Sum.inl q) => G.restrictLeft G.outer_aPart_left q
      | Sum.inr (Sum.inr q) => G.restrictLeft G.outer_bPart_left q)
    (fun
      | Sum.inl ⟨_⟩, _ | Sum.inr (Sum.inl _), _ | Sum.inr (Sum.inr _), _ => rfl)
    (fun
      | Sum.inl ⟨_⟩ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl) h₁

/-- A formal function on the second piece is one of the glued fields. -/
theorem comp_rightRestriction_mem (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ) :
    (fun l => f₂ (l.map G.rightRestriction)) ∈ formalFunctionals (gluedFields G) ℂ :=
  comp_map_mem (W' := gluedFields G) (σ := restrictedKind G)
    (fun
      | Sum.inl ⟨g⟩ => LinearMap.snd ℝ (ResidualFields P₁ g) (ResidualFields P₂ g)
      | Sum.inr (Sum.inl q) => G.restrictRight G.outer_aPart_right q
      | Sum.inr (Sum.inr q) => G.restrictRight G.outer_bPart_right q)
    (fun
      | Sum.inl ⟨_⟩, _ | Sum.inr (Sum.inl _), _ | Sum.inr (Sum.inr _), _ => rfl)
    (fun
      | Sum.inl ⟨_⟩ | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _) => rfl) h₂

/-- **Functions of outer fields are multiplied.** -/
theorem isSeamPairing_of_outer (h₁ : f₁ ∈ formalFunctionals (stateFields P₁) ℂ)
    (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ)
    (h : ∀ q (β : formsOn P₁ (range G.seam₁) q) l, f₁ (seamFieldB G β :: l) = 0) :
    IsSeamPairing G ħ f₁ f₂
      (mul (fun l => f₁ (l.map G.leftRestriction)) fun l => f₂ (l.map G.rightRestriction)) :=
  ⟨mul_mem (comp_leftRestriction_mem h₁) (comp_rightRestriction_mem h₂), _, _,
    G.isFieldRestriction_left_right, fun _ => ⟨fun a c => f₁ (a.map _) * f₂ (c.map _),
      fun _ _ => isSeamContraction_of_outer h _ _, rfl⟩⟩

/-- The contraction is bilinear. -/
theorem isSeamContraction_smul {a : List (stateFields P₁).Point} {c : List (stateFields P₂).Point}
    {z : ℂ} (h : IsSeamContraction G ħ f₁ f₂ a c z) (r s : ℂ) :
    IsSeamContraction G ħ (r • f₁) (s • f₂) a c (r * s * z) := by
  obtain ⟨K, T, coeff, J, hK, hrep, rfl⟩ := h
  refine ⟨K, T, fun k q t => r * coeff k q t, J, fun k hk q β => ?_, fun k hk q β => ?_, ?_⟩
  · rw [Pi.smul_apply, hK k hk q β, smul_zero]
  · rw [Pi.smul_apply, hrep k hk q β, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    ring

/-- The pairing is bilinear. -/
theorem isSeamPairing_smul {f : List (gluedFields G).Point → ℂ} (h : IsSeamPairing G ħ f₁ f₂ f)
    (r s : ℂ) : IsSeamPairing G ħ (r • f₁) (s • f₂) ((r * s) • f) := by
  obtain ⟨hf, r₁, r₂, hr, h⟩ := h
  refine ⟨(formalFunctionals _ ℂ).smul_mem _ hf, r₁, r₂, hr, fun l => ?_⟩
  obtain ⟨z, hz, hl⟩ := h l
  refine ⟨fun a c => r * s * z a c, fun t ht => isSeamContraction_smul (hz t ht) r s, ?_⟩
  rw [Pi.smul_apply, hl, smul_eq_mul, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => mul_left_comm _ _ _)

/-- **The glued state of two half-densities times functions**: if `f` is the pairing of `f₁` and
`f₂`, it is `f` times the half-density that in product bases is the product of the two. -/
theorem exists_isGluedState_iff {f : List (gluedFields G).Point → ℂ}
    (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ) (h : IsSeamPairing G ħ f₁ f₂ f)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    (hT₁ : IsHalfDensity T₁) (hT₂ : IsHalfDensity T₂) :
    ∃ T : GradedBasis (PairResidual P₁ P₂) → ℂ, IsHalfDensity T ∧
      (∀ e₁ e₂ e, IsProductBasis e₁ e₂ e → T e = T₁ e₁ * T₂ e₂) ∧
      ∀ Ψ, IsGluedState G ħ (fun e => T₁ e • f₁) (fun e => T₂ e • f₂) Ψ ↔ Ψ = fun e => T e • f := by
  have := fun g => finiteDimensional_residualFields P₁ g
  have := fun g => finiteDimensional_residualFields P₂ g
  have hf₁ := finite_setOf_nontrivial_residualFields P₁
  have hf₂ := finite_setOf_nontrivial_residualFields P₂
  have hfin := finite_setOf_nontrivial_pairResidual (P₁ := P₁) (P₂ := P₂)
  set u₁ : GradedBasis (ResidualFields P₁) := fun g => finBasis ℝ _
  set u₂ : GradedBasis (ResidualFields P₂) := fun g => finBasis ℝ _
  obtain ⟨u, hu⟩ := exists_productBasis u₁ u₂
  have hT := isHalfDensity_extend hfin u (T₁ u₁ * T₂ u₂)
  have hprod : ∀ e₁ e₂ e, IsProductBasis e₁ e₂ e →
      |berezinian u e| ^ (1 / 2 : ℝ) • (T₁ u₁ * T₂ u₂) = T₁ e₁ * T₂ e₂ := fun e₁ e₂ e he => by
    rw [abs_berezinian_of_productBasis hf₁ hf₂ hu he, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      hT₁ u₁ e₁, hT₂ u₂ e₂, smul_mul_smul_comm]
  have key : IsGluedState G ħ (fun e => T₁ e • f₁) (fun e => T₂ e • f₂)
      fun e => (|berezinian u e| ^ (1 / 2 : ℝ) • (T₁ u₁ * T₂ u₂)) • f :=
    ⟨fun e e' => (congrArg (· • f) (hT e e')).trans (smul_assoc _ _ f), fun e₁ e₂ e he => by
      simp only [hprod e₁ e₂ e he]
      exact isSeamPairing_smul h _ _⟩
  exact ⟨_, hT, hprod, fun Ψ => ⟨fun hΨ => isGluedState_unique
    (fun e => (formalFunctionals _ ℂ).smul_mem _ h₂) hΨ key, fun hΨ => hΨ ▸ key⟩⟩

end FurtherNotions.GluedState
