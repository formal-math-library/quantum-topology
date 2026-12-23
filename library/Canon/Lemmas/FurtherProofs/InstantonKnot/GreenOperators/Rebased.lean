/-
The Green operators of other static operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried

/-!
# Other Green operators

Let `R` be a Green operator and let the static operator `G = 1 + β R` be invertible.  Then `R G⁻¹`
is a Green operator, too, and the operators `1 + b R` become `1 + (b - β) R G⁻¹`.  Coherent signs
are carried along.

## Main results

* `FurtherProofs.InstantonKnot.greenOperator_comp_symm`: the other form of an operator.
* `FurtherProofs.InstantonKnot.IsGreen.comp_symm`: **the other Green operator.**
* `FurtherProofs.InstantonKnot.IsGreenLine.comp_symm`: coherent signs.
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Constant terms act on each value. -/
theorem fibreMul_const (β : H →L[ℝ] H) (f : SquarePaths H) :
    fibreMul volume 2 (.const ℝ β) f = β.compLpL 2 volume f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (.const ℝ β) f, β.coeFn_compLpL (p := 2) f] with t h1 h2
  rw [h1, h2]
  rfl

variable {R : PathOperator H} {β : H →L[ℝ] H} {G : SquarePaths H ≃L[ℝ] SquarePaths H}
  (hG : G.toContinuousLinearMap = greenOperator R (.const ℝ β))

include hG

/-- The other form of an operator. -/
theorem greenOperator_comp_symm (b : ℝ →ᵇ H →L[ℝ] H) :
    greenOperator R b ∘L G.symm.toContinuousLinearMap =
      greenOperator (R ∘L G.symm.toContinuousLinearMap) (b - .const ℝ β) := by
  have h1 := greenOperator_sub R (.const ℝ β) b
  rw [← hG, sub_eq_iff_eq_add'] at h1
  rw [h1, greenOperator, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
  exact congrArg (· + _) (ContinuousLinearMap.ext G.apply_symm_apply)

/-- **The other Green operator.** -/
theorem IsGreen.comp_symm (hR : IsGreen R) : IsGreen (R ∘L G.symm.toContinuousLinearMap) where
  exists_norm_sub_le := by
    obtain ⟨C', hC⟩ := hR.exists_norm_sub_le
    obtain ⟨C, hC0, hC'⟩ : ∃ C, 0 ≤ C ∧ C' ≤ C := ⟨max 0 C', by simp, by simp⟩
    obtain ⟨B, hB⟩ : ∃ B : PathOperator H, B = β.compLpL 2 volume := ⟨_, rfl⟩
    have h1 (g : SquarePaths H) : G g = g + B (R g) := by
      have h1 := DFunLike.congr_fun hG g
      rwa [greenOperator, add_apply, ContinuousLinearMap.comp_apply, fibreMul_const, ← hB] at h1
    refine ⟨‖ContinuousLinearMap.id ℝ (SquarePaths H) - R ∘L G.symm.toContinuousLinearMap ∘L B‖ *
      (C * ‖G.symm.toContinuousLinearMap‖), fun θ c s hθ hθ' hs f => ?_⟩
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
    obtain ⟨g, rfl⟩ := G.surjective f
    have h2 : G.symm (cutPath θ c (G g)) =
        cutPath θ c g - G.symm (B (R (cutPath θ c g) - cutPath θ c (R g))) := by
      rw [G.symm_apply_eq, map_sub, G.apply_symm_apply, h1, h1, map_add, map_sub, hB,
        compLpL_cutPath]
      abel
    have h3 : (R ∘L G.symm.toContinuousLinearMap) (cutPath θ c (G g)) -
        cutPath θ c ((R ∘L G.symm.toContinuousLinearMap) (G g)) =
          (ContinuousLinearMap.id ℝ (SquarePaths H) - R ∘L G.symm.toContinuousLinearMap ∘L B)
            (R (cutPath θ c g) - cutPath θ c (R g)) := by
      change R (G.symm (cutPath θ c (G g))) - cutPath θ c (R (G.symm (G g))) =
        R (cutPath θ c g) - cutPath θ c (R g) -
          R (G.symm (B (R (cutPath θ c g) - cutPath θ c (R g))))
      rw [h2, G.symm_apply_apply, map_sub]
      abel
    have h4 := G.symm.toContinuousLinearMap.le_opNorm (G g)
    rw [ContinuousLinearEquiv.coe_coe, G.symm_apply_apply] at h4
    rw [h3]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((hC θ c s hθ hθ' hs g).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC' hs0) (norm_nonneg g)).trans
          (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC0 hs0)))) (norm_nonneg _))).trans_eq ?_
    ring
  mem_approximable hθ := mem_approximable_comp (hR.mem_approximable hθ) _

variable {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} {T : PathOperator H}

/-- Operators over the other Green operator. -/
theorem comp_symm_mem_greenHull (hT : T ∈ greenHull σ R β₀ β₁) :
    T ∘L G.symm.toContinuousLinearMap ∈
      greenHull σ (R ∘L G.symm.toContinuousLinearMap) (β₀ - β) (β₁ - β) := by
  obtain ⟨_, ⟨b, h₀, h₁, rfl⟩, hK⟩ := hT
  refine ⟨_, ⟨b - BoundedContinuousFunction.const ℝ β, h₀.sub_const β, h₁.sub_const β, rfl⟩, ?_⟩
  rw [← greenOperator_comp_symm hG, ← ContinuousLinearMap.sub_comp]
  exact mem_approximable_comp hK _

/-- Operators over the first Green operator. -/
private theorem comp_mem_greenHull
    (hT : T ∈ greenHull σ (R ∘L G.symm.toContinuousLinearMap) (β₀ - β) (β₁ - β)) :
    T ∘L G.toContinuousLinearMap ∈ greenHull σ R β₀ β₁ := by
  obtain ⟨_, ⟨b, h₀, h₁, rfl⟩, hK⟩ := hT
  have h₀' := h₀.add_const β
  have h₁' := h₁.add_const β
  rw [sub_add_cancel] at h₀' h₁'
  refine ⟨_, ⟨b + BoundedContinuousFunction.const ℝ β, h₀', h₁', rfl⟩, ?_⟩
  have h1 := greenOperator_comp_symm hG (b + .const ℝ β)
  rw [add_sub_cancel_right b] at h1
  have h2 : T ∘L G.toContinuousLinearMap - greenOperator R (b + .const ℝ β) =
      (T - greenOperator (R ∘L G.symm.toContinuousLinearMap) b) ∘L G.toContinuousLinearMap := by
    rw [← h1]
    ext f
    simp
  rw [h2]
  exact mem_approximable_comp hK _

theorem carriedClass_refl_greenHull : carriedClass G (.refl ℝ _) (greenHull σ R β₀ β₁) =
    greenHull σ (R ∘L G.symm.toContinuousLinearMap) (β₀ - β) (β₁ - β) := by
  refine Set.ext fun T => ⟨fun hT => ?_, comp_mem_greenHull hG⟩
  have h1 : T ∘L G.toContinuousLinearMap ∈ greenHull σ R β₀ β₁ := hT
  have h2 := comp_symm_mem_greenHull hG h1
  rwa [ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
    ContinuousLinearMap.comp_id] at h2

variable [CompleteSpace H] {hσ : σ * σ = 1} {𝓛 : Type*} {b : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Coherent signs** over the other Green operator. -/
theorem IsGreenLine.comp_symm (h : IsGreenLine hσ R b τ) :
    IsGreenLine hσ (R ∘L G.symm.toContinuousLinearMap) (fun s => b s - β) fun s t =>
      (τ s t).carried G (.refl ℝ _) := by
  have hi (s : 𝓛) : (greenOperator (R ∘L G.symm.toContinuousLinearMap)
      (.const ℝ (b s - β))).IsInvertible := by
    have h1 := (h.isInvertible s).comp (f := G.symm.toContinuousLinearMap) ⟨_, rfl⟩
    rwa [greenOperator_comp_symm hG] at h1
  refine ⟨h.isGreen.comp_symm hG, hi, h.isSignedLine.carried (fun r s t => .of_forall fun a =>
    ((h.isGreen.comp_symm hG).isGlueing hσ a (hi r) (hi s) (hi t)).hull)
      (fun s t T hT => comp_mem_greenHull hG hT) (.of_forall fun a η hη => ?_)⟩
  have h1 := h.isGreen.isSplitting hσ a (const_mem_greenOperators σ R β)
  rw [← hG] at h1
  exact h1.eventually_isNearlyCarried (T := G) (T' := G.prodCongr G) (b := .refl ℝ _)
    (b' := .refl ℝ _) (.of_forall fun r => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
      hη

end FurtherProofs.InstantonKnot
