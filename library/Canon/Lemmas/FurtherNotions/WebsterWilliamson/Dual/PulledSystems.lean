import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledActions

/-!
# Systems of maps to the constant sheaf

Let a sequence of torsion complexes on a quotient stack consist of the Tate twists of the first one,
with shifts. A map from one of them to a twist of the constant sheaf extends to a system of maps.
This is compatible with the products with Chern classes on inverse images.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_system`: the systems of maps.
* `FurtherNotions.WebsterWilliamson.exists_pulledAction_system`: the products with Chern classes.
-/

open CategoryTheory DerivedCategory Limits
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open QuotientStack Charts

/-- Let the members of two sequences be images of the ones before under an equivalence. A map
between two members extends to a compatible system of maps. -/
theorem exists_system {C : Type*} [Category* C] [HasZeroMorphisms C] {T : C ⥤ C} [T.IsEquivalence]
    {K L : ℕ → C} (τ : ∀ n, T.obj (K n) ≅ K (n + 1)) (κ : ∀ n, T.obj (L n) ≅ L (n + 1)) {r : ℕ}
    (y : K r ⟶ L r) : ∃ x : ∀ n, K n ⟶ L n, x r = y ∧ (x 0 = 0 → y = 0) ∧
      ∀ n, T.map (x n) ≫ (κ n).hom = (τ n).hom ≫ x (n + 1) := by
  let s (n : ℕ) (x : K n ⟶ L n) : K (n + 1) ⟶ L (n + 1) := (τ n).inv ≫ T.map x ≫ (κ n).hom
  have h₁ : ∃ x₀ : K 0 ⟶ L 0, Nat.rec x₀ s r = y := by
    induction r with
    | zero => exact ⟨y, rfl⟩
    | succ r ih =>
      obtain ⟨y', hy⟩ := T.map_surjective ((τ r).hom ≫ y ≫ (κ r).inv)
      obtain ⟨x₀, rfl⟩ := ih y'
      exact ⟨x₀, by simp [s, hy]⟩
  obtain ⟨x₀, rfl⟩ := h₁
  refine ⟨fun n ↦ Nat.rec x₀ s n, rfl, ?_, fun n ↦ ((τ n).hom_inv_id_assoc _).symm⟩
  rintro (rfl : x₀ = 0)
  induction r with
  | zero => rfl
  | succ r ih => simp [s, ih]

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {S T : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {φ : Map T S} (hφ : φ.IsSmooth) (J : UnitsResolution.{0, 0} k)

/-- A map to the constant sheaf extends to a system of maps that is compatible with the products. -/
theorem exists_pulledAction_system
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    {c : ChernClasses.{w} k F ℓ} (hc : ∀ {S : QuotientStack k} (χ : Character S) {b b' : ℤ}
      (h : b + 1 = b'), χ.chernAction ℓ J (isLevelTorsion_constantTwist F S ℓ b) ≫
        (tateShiftConstantIso F S ℓ h).hom = chernMap c χ h)
    {K : ℕ → Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    (hK : ∀ n, IsLevelTorsion ℓ (K n)) (τ : ∀ n, (tateShift F S ℓ).obj (K n) ≅ K (n + 1))
    {b : ℕ → ℤ} (hb : ∀ n, b n + 1 = b (n + 1)) {r : ℕ} (y : K r ⟶ constantTwist F ℓ S (b r)) :
    ∃ x : ∀ n, K n ⟶ constantTwist F ℓ S (b n), x r = y ∧ (x 0 = 0 → y = 0) ∧
      ∀ (χ : Character T) n, pulledAction hφ J (hK n) (τ n) χ ≫
          (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x (n + 1)) ≫
            (twistIso (constantIso F hφ ℓ) (b (n + 1))).hom =
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (x n) ≫
          (twistIso (constantIso F hφ ℓ) (b n)).hom ≫ chernMap c χ (hb n) := by
  obtain ⟨x, h₁, h₂, h₃⟩ := exists_system τ (fun n ↦ tateShiftConstantIso F S ℓ (hb n)) y
  refine ⟨x, h₁, h₂, fun χ n ↦ ?_⟩
  have h₄ := map_comp_pulledAction @hφ J (hK n) (isLevelTorsion_constantTwist F S ℓ (b n)) (h₃ n) χ
  rw [← pulledAction_constantTwist @hφ J hc (hb n) χ, reassoc_of% h₄]

end FurtherNotions.WebsterWilliamson
