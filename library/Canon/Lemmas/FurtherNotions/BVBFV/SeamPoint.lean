/-
The contraction and the pairing along a seam that is a point.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.Arcs
import Canon.Lemmas.FurtherNotions.BVBFV.SeamUniqueness

/-!
# A seam that is a point

In dimension one the seam consists of points, where the seam fields `𝔹` and `𝔸` are odd variables.
At one positive point the contraction is the Berezin integral over these two.

## Main results

* `FurtherNotions.GluedState.isSeamContraction_iff_of_point`: the contraction.
* `FurtherNotions.GluedState.isSeamPairing_iff_of_point`: `𝔹` and `𝔸` pair to `iħ`.
-/

open scoped Manifold ContDiff
open Finset Module Set
open BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

local instance uniqueDegree : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))

variable {P₁ P₂ P : PolarisedManifold 0} {G : BoundaryGluing P₁ P₂ P} {ħ : ℝ}
  {y₁ : P₁.N} {y₂ : P₂.N}

/-- No contraction has the sign one, and one at a point that of passing the outer fields. -/
theorem contractionSign_zero_one (e : ℤ) :
    (∀ q : Fin 0 → Fin (0 + 1), contractionSign 0 q e = 1) ∧
      ∀ q : Fin 1 → Fin (0 + 1), contractionSign 0 q e = -koszulSign ℂ 1 e := by
  refine ⟨fun q => by simp [contractionSign], fun q => ?_⟩
  simp [contractionSign, koszulSign, Finset.filter_singleton, Int.negOnePow_add]

/-- **At one seam point the contraction is a Berezin integral.** -/
theorem isSeamContraction_iff_of_point (hy : ∀ x, G.seam₁ x = y₁)
    (hG : ∀ (β : formsOn P₁ (range G.seam₁) 0) (α : formsOn P₂ (range G.seam₂) 0),
      seamIntegral G β α = β.1 y₁ ![] * α.1 y₂ ![])
    {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}
    (h₁ : f₁ ∈ formalFunctionals _ ℂ) (h₂ : f₂ ∈ formalFunctionals _ ℂ)
    {β : formsOn P₁ (range G.seam₁) 0} (hβ : β.1 y₁ ![] = 1)
    {α : formsOn P₂ (range G.seam₂) 0} (hα : α.1 y₂ ![] = 1)
    (a : List (stateFields P₁).Point) (c : List (stateFields P₂).Point) (z : ℂ) :
    IsSeamContraction G ħ f₁ f₂ a c z ↔
      z = f₁ a * f₂ c + Complex.I * ħ * koszulSign ℂ 1 ((stateFields P₁).listDegree a) *
        (f₁ (seamFieldB G β :: a) * f₂ (seamFieldA G α :: c)) := by
  have hoff : ∀ {q} (γ : formsOn P₁ (range G.seam₁) q), ∀ y ≠ y₁, γ.1 y = 0 := fun γ y h =>
    γ.2.2 y fun ⟨x, hx⟩ => h (hx.symm.trans (hy x))
  have hB : ∀ (γ : formsOn P₁ (range G.seam₁) 0),
      f₁ (seamFieldB G γ :: a) = γ.1 y₁ ![] • f₁ (seamFieldB G β :: a) := fun γ =>
    (apply_fieldB h₁ (u := (seamFieldB G β).2) (b := (seamFieldB G γ).2) (hβ.trans_ne one_ne_zero)
      (hoff β) (hoff γ) [] a).trans (congrArg (· • f₁ (seamFieldB G β :: a))
        ((congrArg (γ.1 y₁ ![] / ·) hβ).trans (div_one _)))
  let J : ∀ m : Fin (0 + 1), formsOn P₂ (range G.seam₂) (0 - (m : ℕ))
    | ⟨0, _⟩ => α
  have key : IsSeamContraction G ħ f₁ f₂ a c (f₁ a * f₂ c + Complex.I * ħ *
      koszulSign ℂ 1 ((stateFields P₁).listDegree a) *
        (f₁ (seamFieldB G β :: a) * f₂ (seamFieldA G α :: c))) := by
    refine ⟨1, fun _ _ => 1, fun k _ _ => f₁ (List.ofFn (fun _ : Fin k => seamFieldB G β) ++ a),
      fun k q _ i => J (q i), fun k hk q β' => ?_, fun k hk q β' => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [List.ofFn_succ, List.ofFn_succ]
      exact apply_fieldB_fieldB h₁ (seamFieldB G (β' 0)).2 (seamFieldB G (β' 1)).2 (hoff (β' 0))
        (hoff (β' 1)) _
    · interval_cases k
      · simp
      · obtain rfl : q = fun _ => 0 := funext fun i => Subsingleton.elim (α := Fin 1) _ _
        refine (hB (β' 0)).trans ?_
        have hs : seamIntegral G (β' 0) (J 0) = (β' 0).1 y₁ ![] :=
          (hG (β' 0) α).trans (by rw [hα, mul_one])
        rw [Fintype.sum_unique, Fin.prod_univ_one, hs, Complex.real_smul, mul_comm]
        rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_one, Fintype.sum_unique, Fintype.sum_unique,
        Fintype.sum_unique, Fintype.sum_unique, (contractionSign_zero_one _).1,
        (contractionSign_zero_one _).2]
      simp only [seamValue, pow_zero, pow_one, Nat.factorial, List.ofFn_zero, List.nil_append,
        List.ofFn_succ, List.cons_append]
      rw [show J ((default : Fin 1 → Fin (0 + 1)) 0) = α from rfl]
      push_cast
      ring
  exact ⟨fun h => isSeamContraction_unique h₂ h key, fun h => h ▸ key⟩

/-- Restricted to a piece a glued field vanishes at the seam. -/
theorem valueB_of_isFieldRestriction (x : G.S) {v : (gluedFields G).Point}
    {v₁ : (stateFields P₁).Point} {v₂ : (stateFields P₂).Point} (h : IsFieldRestriction G v v₁ v₂) :
    valueB (ResidualFields P₁) (G.seam₁ x) [v₁] = 0 := by
  obtain ⟨⟨g⟩ | q | (_ | q), w⟩ := v
  · obtain ⟨rfl, -⟩ := h
    rfl
  · obtain ⟨α₁, α₂, rfl, -⟩ := h
    rfl
  · obtain ⟨β₁, β₂, rfl, -, hs, -⟩ := h
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ => ((T ![] : ℝ) : ℂ))
      (hs x).1).trans Complex.ofReal_zero
  · obtain ⟨β₁, β₂, rfl, -⟩ := h
    rfl

/-- **The values `𝔹` and `𝔸` at one seam point pair to `iħ`.** -/
theorem isSeamPairing_iff_of_point (x₀ : G.S) (hx : ∀ x, x = x₀)
    (hG : ∀ (β : formsOn P₁ (range G.seam₁) 0) (α : formsOn P₂ (range G.seam₂) 0),
      seamIntegral G β α = β.1 (G.seam₁ x₀) ![] * α.1 (G.seam₂ x₀) ![])
    (f : List (gluedFields G).Point → ℂ) :
    IsSeamPairing G ħ (valueB _ (G.seam₁ x₀)) (valueA _ (G.seam₂ x₀)) f ↔
      f = (Complex.I * ħ) • one := by
  have hβ := unitAt_self (P := P₁) (s := range G.seam₁) (y := G.seam₁ x₀) ⟨x₀, rfl⟩
  have hα := unitAt_self (P := P₂) (s := range G.seam₂) (y := G.seam₂ x₀) ⟨x₀, rfl⟩
  have h₂ : valueA (ResidualFields P₂) (G.seam₂ x₀) ∈ formalFunctionals (stateFields P₂) ℂ :=
    valueA_mem _
  have key : IsSeamPairing G ħ (valueB (ResidualFields P₁) (G.seam₁ x₀))
      (valueA (ResidualFields P₂) (G.seam₂ x₀)) ((Complex.I * ħ) • one) := by
    refine ⟨Submodule.smul_mem _ _ one_mem, _, _, G.isFieldRestriction_left_right, fun l =>
      ⟨fun a c => Complex.I * ħ * (one a * one c), fun s _ => ?_, ?_⟩⟩
    · refine (isSeamContraction_iff_of_point (fun x => congrArg _ (hx x)) hG (valueB_mem _) h₂ hβ hα
        _ _ _).2 ?_
      have hB :
          valueB (ResidualFields P₁) (G.seam₁ x₀) [seamFieldB G (unitAt _ (G.seam₁ x₀))] = 1 :=
        (valueB_apply (P := P₁) _ _).trans ((congrArg Complex.ofReal hβ).trans Complex.ofReal_one)
      have hA :
          valueA (ResidualFields P₂) (G.seam₂ x₀) [seamFieldA G (unitAt _ (G.seam₂ x₀))] = 1 :=
        (valueA_apply (P := P₂) _ _).trans ((congrArg Complex.ofReal hα).trans Complex.ofReal_one)
      have hB' : ∀ l : List (stateFields P₁).Point, l.length ≠ 1 → valueB _ (G.seam₁ x₀) l = 0 :=
        fun _ => valueB_of_length _
      have hA' : ∀ l : List (stateFields P₂).Point, l.length ≠ 1 → valueA _ (G.seam₂ x₀) l = 0 :=
        fun _ => valueA_of_length _
      obtain ⟨a, c, r⟩ := s
      rcases a with _ | ⟨x, a⟩
      · rcases c with _ | ⟨y, c⟩
        · simp [hA, hB, hB', one, GradedSpace.listDegree, koszulSign]
        · simp [hA', hB', one]
      · rcases a with _ | ⟨y, a⟩
        · simp [valueB_of_isFieldRestriction x₀ (G.isFieldRestriction_left_right x), hB', one]
        · simp [hB', one]
    · rw [Pi.smul_apply, smul_eq_mul, ← congrFun (one_mul' one) l, mul, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun s _ => mul_left_comm _ _ _)
  exact ⟨fun h => isSeamPairing_unique h₂ h key, fun h => h ▸ key⟩

end FurtherNotions.GluedState
