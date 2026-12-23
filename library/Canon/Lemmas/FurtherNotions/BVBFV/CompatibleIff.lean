/-
Compatible identifications in terms of maps of cohomology.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.ZeroExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessReduction

/-!
# Compatible identifications as maps of cohomology

A compatible identification of the residual fields of a glued manifold consists of the restrictions
`H(M, ∂₁M) → H(M₁, ∂₁M₁)` and `H(M, ∂₂M) → H(M₂, ∂₂M₂)` and of two further maps to
`H(M₂, ∂₁M₂)` and `H(M₁, ∂₂M₁)`, on which the only condition is that the pairings add up: that the
classes vanishing on a piece come from the other by extension by zero is a consequence.

## Main results

* `FurtherNotions.BVBFV.exists_extension_eqA`, `exists_extension_eqB`: a class which pairs with the
  restrictions as a class of a piece does is the extension by zero of this class.
* `FurtherNotions.BVBFV.isCompatibleIdentification_iff`
-/

open Set Function
open scoped Manifold ContDiff
open Manifold BVBFV BVBFV.BoundaryGluing QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {rA : ∀ p, P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
  {rB : ∀ q, P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
  (hrA : ∀ (p : ℕ) (α : P.closedA p) (α₁ : P₁.closedA p),
    α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
    rA p (P.classA p α) = P₁.classA p α₁)
  (hrB : ∀ (q : ℕ) (β : P.closedB q) (β₂ : P₂.closedB q),
    β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
    rB q (P.classB q β) = P₂.classB q β₂)

include hrB in
/-- A class of `H(M, ∂₁M)` which pairs as one of `H(M₂, ∂₁M₂)` does with the restrictions is its
extension by zero. -/
theorem exists_extension_eqA {p : ℕ} {x : P.cohomologyA p} {x₂ : P₂.cohomologyA p}
    (h : ∀ q y, classPairing P₂ p q (rB q y) x₂ = classPairing P p q y x) :
    ∃ (α' : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α'.1.1 = 0 ∧
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α'.1.1 ∧
      x₂ = P₂.classA p α₂ ∧ P.classA p α' = x := by
  obtain ⟨y, rfl⟩ := classA_surjective P₂ p x₂
  obtain ⟨θ, y', hθ, hy', hy⟩ := exists_extension_by_zeroA G y
  refine ⟨θ, y', hθ, hy', hy.symm, ?_⟩
  by_cases hp : p ≤ n + 1
  · obtain ⟨κ, hκθ, hκ⟩ := exists_extensionA G (p := p) (hrB (n + 1 - p)) (by omega)
    refine sub_eq_zero.1 (eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun b => ?_)
    rw [map_sub, ← hκθ θ y' hθ hy', hκ, hy, h, sub_self]
  · rw [P.cohomologyA_eq_zero (by omega) x, P.cohomologyA_eq_zero (by omega) (P.classA p θ)]

include hrA in
/-- A class of `H(M, ∂₂M)` which pairs as one of `H(M₁, ∂₂M₁)` does with the restrictions is its
extension by zero. -/
theorem exists_extension_eqB {q : ℕ} {y : P.cohomologyB q} {y₁ : P₁.cohomologyB q}
    (h : ∀ p x, classPairing P₁ p q y₁ (rA p x) = classPairing P p q y x) :
    ∃ (β' : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β'.1.1 = 0 ∧
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β'.1.1 ∧
      y₁ = P₁.classB q β₁ ∧ P.classB q β' = y := by
  obtain ⟨z, rfl⟩ := classB_surjective P₁ q y₁
  obtain ⟨θ, z', hθ, hz', hz⟩ := exists_extension_by_zeroB G z
  refine ⟨θ, z', hθ, hz', hz.symm, ?_⟩
  by_cases hq : q ≤ n + 1
  · obtain ⟨κ, hκθ, hκ⟩ := exists_extensionB G (q := q) (hrA (n + 1 - q)) (by omega)
    refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := n + 1 - q) (by omega) _ fun a => ?_)
    rw [LinearMap.map_sub₂, ← hκθ θ z' hθ hz', hκ, hz, h, sub_self]
  · rw [P.cohomologyB_eq_zero (by omega) y, P.cohomologyB_eq_zero (by omega) (P.classB q θ)]

include hrA hrB in
/-- The other components of a compatible identification, as maps of cohomology. -/
theorem exists_maps_of_compatible (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hb : IsResidualPairing P b) {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) :
    ∃ (τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
      (σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q),
      (∀ p q x y, classPairing P₁ p q (σ q y) (rA p x) + classPairing P₂ p q (rB q y) (τ p x) =
        classPairing P p q y x) ∧
      (∀ p x, Φ (1 - (p : ℕ)) (residualA P p x) =
        (residualA P₁ p (rA p x), residualA P₂ p (τ p x))) ∧
      ∀ q y, Φ ((n : ℤ) - 1 - (q : ℕ)) (residualB P q y) =
        (residualB P₁ q (σ q y), residualB P₂ q (rB q y)) := by
  have hA₁ : ∀ p, componentMapA₁ Φ p = rA p := fun p => LinearMap.ext fun x => by
    obtain ⟨α, rfl⟩ := classA_surjective P p x
    obtain ⟨res, -, hres, -⟩ := G.exists_restrictionA p
    rw [hrA p α (res α) (hres α), ← (hΦ.2.2.2.1 p α (res α) (hres α)).1, componentA_eq_compA]
    rfl
  have hB₂ : ∀ q, componentMapB₂ Φ q = rB q := fun q => LinearMap.ext fun y => by
    obtain ⟨β, rfl⟩ := classB_surjective P q y
    obtain ⟨res, -, hres, -⟩ := G.exists_restrictionB q
    rw [hrB q β (res β) (hres β), ← (hΦ.2.2.2.2 q β (res β) (hres β)).1, componentB_eq_compB]
    rfl
  refine ⟨componentMapA₂ Φ, componentMapB₁ Φ, fun p q x y => ?_, fun p x => ?_, fun q y => ?_⟩
  · rw [← hA₁, ← hB₂]
    exact (classPairing_eq_add_components hb₁ hb₂ hb hΦ x y).symm
  · obtain ⟨h₁, h₂⟩ := hΦ.2.1 _ (residualA P p x) rfl
    rw [← hA₁]
    refine Prod.ext ((eq_residualA_componentA _ h₁).trans ?_)
      ((eq_residualA_componentA _ h₂).trans ?_) <;>
    rw [componentA_eq_compA] <;> rfl
  · obtain ⟨h₁, h₂⟩ := hΦ.2.2.1 _ (residualB P q y) rfl
    rw [← hB₂]
    refine Prod.ext ((eq_residualB_componentB _ h₁).trans ?_)
      ((eq_residualB_componentB _ h₂).trans ?_) <;>
    rw [componentB_eq_compB] <;> rfl

variable {τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p}
  {σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q}
  (hτσ : ∀ p q x y, classPairing P₁ p q (σ q y) (rA p x) + classPairing P₂ p q (rB q y) (τ p x) =
    classPairing P p q y x)

include hrA hrB hτσ in
/-- The value of `τ` on a class with a representative vanishing on the first piece. -/
theorem exists_eq_extensionA {p : ℕ} (α : P.closedA p) {α₁ : P₁.closedA p}
    (hα : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (h0 : α₁.1.1 = 0) :
    ∃ (α' : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α'.1.1 = 0 ∧
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α'.1.1 ∧
      τ p (P.classA p α) = P₂.classA p α₂ ∧ P.classA p α' = P.classA p α :=
  exists_extension_eqA G hrB fun q y => by
    have h := hτσ p q (P.classA p α) y
    rwa [hrA p α α₁ hα, show α₁ = 0 from Subtype.ext (Subtype.ext h0), map_zero, map_zero,
      zero_add] at h

include hrA hrB hτσ in
/-- The value of `σ` on a class with a representative vanishing on the second piece. -/
theorem exists_eq_extensionB {q : ℕ} (β : P.closedB q) {β₂ : P₂.closedB q}
    (hβ : β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (h0 : β₂.1.1 = 0) :
    ∃ (β' : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β'.1.1 = 0 ∧
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β'.1.1 ∧
      σ q (P.classB q β) = P₁.classB q β₁ ∧ P.classB q β' = P.classB q β :=
  exists_extension_eqB G hrA fun p x => by
    have h := hτσ p q x (P.classB q β)
    rwa [hrB q β β₂ hβ, show β₂ = 0 from Subtype.ext (Subtype.ext h0), map_zero, map_zero,
      LinearMap.zero_apply, add_zero] at h

include hrA hrB hτσ in
/-- Maps of cohomology for which the pairings add up make a compatible identification. -/
theorem isCompatibleIdentification_of_maps (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦA : ∀ p x, Φ (1 - (p : ℕ)) (residualA P p x) =
      (residualA P₁ p (rA p x), residualA P₂ p (τ p x)))
    (hΦB : ∀ q y, Φ ((n : ℤ) - 1 - (q : ℕ)) (residualB P q y) =
      (residualB P₁ q (σ q y), residualB P₂ q (rB q y))) :
    IsCompatibleIdentification G b₁ b₂ b Φ := by
  obtain ⟨h₁, h₂, h₃, hA, hB⟩ := residualMap_spec hb₁ hb₂ hb rA rB τ σ fun q p y x => hτσ p q x y
  have e : Φ = fun g => (residualMap rA σ g).prod (residualMap τ rB g) :=
    residual_ext P (fun p x => (hΦA p x).trans (hA p x).symm)
      fun q y => (hΦB q y).trans (hB q y).symm
  rw [← e] at h₁ h₂ h₃
  refine ⟨h₁, h₂, h₃, fun p α α₁ hα => ⟨(congrArg (fun z => componentA P₁ p z.1) (hΦA p _)).trans
    ((componentA_residualA P₁ p _).trans (hrA p α α₁ hα)), fun h0 =>
      (exists_eq_extensionA G hrA hrB hτσ α hα h0).imp fun α' => Exists.imp fun α₂ h =>
        ⟨h.1, h.2.1, (congrArg (fun z => componentA P₂ p z.2) (hΦA p _)).trans
          ((componentA_residualA P₂ p _).trans h.2.2.1), h.2.2.2⟩⟩, fun q β β₂ hβ =>
    ⟨(congrArg (fun z => componentB P₂ q z.2) (hΦB q _)).trans
    ((componentB_residualB P₂ q _).trans (hrB q β β₂ hβ)), fun h0 =>
      (exists_eq_extensionB G hrA hrB hτσ β hβ h0).imp fun β' => Exists.imp fun β₁ h =>
        ⟨h.1, h.2.1, (congrArg (fun z => componentB P₁ q z.1) (hΦB q _)).trans
          ((componentB_residualB P₁ q _).trans h.2.2.1), h.2.2.2⟩⟩⟩

include hrA hrB in
/-- **Compatible identifications as maps of cohomology:** the restrictions `rA` and `rB` and two
further maps `τ` and `σ`, such that the pairings add up. -/
theorem isCompatibleIdentification_iff (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} :
    IsCompatibleIdentification G b₁ b₂ b Φ ↔
      ∃ (τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
        (σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q),
        (∀ p q x y, classPairing P₁ p q (σ q y) (rA p x) + classPairing P₂ p q (rB q y) (τ p x) =
          classPairing P p q y x) ∧
        (∀ p x, Φ (1 - (p : ℕ)) (residualA P p x) =
          (residualA P₁ p (rA p x), residualA P₂ p (τ p x))) ∧
        ∀ q y, Φ ((n : ℤ) - 1 - (q : ℕ)) (residualB P q y) =
          (residualB P₁ q (σ q y), residualB P₂ q (rB q y)) :=
  ⟨exists_maps_of_compatible G hrA hrB hb₁ hb₂ hb, fun ⟨_, _, hτσ, hΦA, hΦB⟩ =>
    isCompatibleIdentification_of_maps G hrA hrB hτσ hb₁ hb₂ hb hΦA hΦB⟩

end FurtherNotions.BVBFV
