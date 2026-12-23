/-
Multiples of relative classes by polynomials over the cohomology of a base.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.SupportedCup
import Canon.Lemmas.GromovWitten.Orbibundle.Total
import Canon.Lemmas.OpenCochains.Thom.Quotient

/-!
# Multiples of relative classes

Let a space lie over the homotopy quotient of a base with the trivial action of the multiplicative
group.  The cohomology of this quotient are the polynomials over that of the base, and they act on
the relative cohomology of the space.

## Main definitions

* `GromovWitten.IsMultiple`: one relative class is a multiple of another.

## Main results

* `GromovWitten.IsMultiple.map`: naturality.
* `GromovWitten.IsMultiple.mul`: products of multiples.
-/

open Set AlgebraicTopology OpenCochains StableMappingClass.Recon StableMappingClass.Moduli
  Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {B B' X Y : Type} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace X]
  [TopologicalSpace Y] {v f v₁ f₁ : ℕ}

/-- The relative class of `σ` is **the product** of the polynomial `a` over the cohomology of the
base and the relative class of `τ`. -/
def IsMultiple (π : C(X, HomotopyQuotient Unit (Still B))) (S : Set X)
    (a : (ComplexCohomology B)[X]) (τ : singularCochain X ℂ (2 * v))
    (σ : singularCochain X ℂ (2 * f)) : Prop :=
  ∃ (k : ℕ) (c : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * k)), k + v = f ∧
    a = toPolynomial B (ComplexCohomology.of (2 * k) (Submodule.Quotient.mk c)) ∧
      σ - cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * v) (2 * f)
        (singularCochainMap ℂ ℂ (2 * k) π c.1) τ ∈ relativeCoboundaries ℂ X ℂ S (2 * f)

namespace IsMultiple

variable {π : C(X, HomotopyQuotient Unit (Still B))} {S T : Set X} {a a₁ : (ComplexCohomology B)[X]}
  {τ τ' : singularCochain X ℂ (2 * v)} {σ σ' : singularCochain X ℂ (2 * f)}

/-- A multiple depends only on the relative classes. -/
theorem congr (h : IsMultiple π S a τ σ) (hτ : τ - τ' ∈ relativeCoboundaries ℂ X ℂ S (2 * v))
    (hσ : σ - σ' ∈ relativeCoboundaries ℂ X ℂ S (2 * f)) : IsMultiple π S a τ' σ' := by
  obtain ⟨k, c, hk, ha, h⟩ := h
  refine ⟨k, c, hk, ha, ?_⟩
  have h1 := Submodule.add_mem _ (Submodule.sub_mem _ h hσ)
    (cup_mem_relativeCoboundaries (singularCocycleMap ℂ ℂ (2 * k) π c).2 hτ
      (N := 2 * f) (by omega))
  rw [map_sub] at h1
  refine mem_of_eq_of_mem ?_ h1
  change _ = σ - cochainCupAux (LinearMap.mul ℂ ℂ) _ _ _ (singularCochainMap ℂ ℂ (2 * k) π c.1) τ -
    (σ - σ') +
      (cochainCupAux (LinearMap.mul ℂ ℂ) _ _ _ (singularCochainMap ℂ ℂ (2 * k) π c.1) τ - _)
  abel

/-- Multiples are natural. -/
theorem map (h : IsMultiple π S a τ σ) (F : C(Y, X)) {S' : Set Y} (hF : MapsTo F S' S)
    {π' : C(Y, HomotopyQuotient Unit (Still B'))}
    {g : C(HomotopyQuotient Unit (Still B'), HomotopyQuotient Unit (Still B))}
    (hg : π.comp F = g.comp π') :
    IsMultiple π' S' (toPolynomial B' (ComplexCohomology.pullback g (ofPolynomial B a)))
      (singularCochainMap ℂ ℂ (2 * v) F τ) (singularCochainMap ℂ ℂ (2 * f) F σ) := by
  obtain ⟨k, c, hk, rfl, h⟩ := h
  refine ⟨k, singularCocycleMap ℂ ℂ (2 * k) g c, hk, ?_, ?_⟩
  · rw [ofPolynomial_toPolynomial]
    exact congrArg _ (singularCohomologyRingMap_of _ _ _ _)
  · have h1 := singularCochainMap_mem_relativeCoboundaries hF h
    rw [map_sub, singularCochainMap_cochainCupAux] at h1
    refine mem_of_eq_of_mem (congrArg (fun x => singularCochainMap ℂ ℂ (2 * f) F σ -
      cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * v) (2 * f) x
        (singularCochainMap ℂ ℂ (2 * v) F τ)) (singularCochainMap_comm hg c.1).symm) h1

/-- **Multiples multiply.** -/
theorem mul {τ₁ : singularCochain X ℂ (2 * v₁)} {σ₁ : singularCochain X ℂ (2 * f₁)}
    (h : IsMultiple π S a τ σ) (h₁ : IsMultiple π T a₁ τ₁ σ₁) (hS : IsOpen S) (hT : IsOpen T)
    {U : Set X} (hU : S ∪ T = U) (hτ : τ ∈ relativeCocycles ℂ X ℂ S (2 * v))
    (hτ₁ : τ₁ ∈ relativeCocycles ℂ X ℂ T (2 * v₁))
    (hσ₁ : σ₁ ∈ relativeCocycles ℂ X ℂ T (2 * f₁)) {v₂ f₂ : ℕ} (hv : v + v₁ = v₂)
    (hf : f + f₁ = f₂) {τ₂ : singularCochain X ℂ (2 * v₂)} {σ₂ : singularCochain X ℂ (2 * f₂)}
    (hτ₂ : τ₂ ∈ relativeCochains ℂ X ℂ U (2 * v₂))
    (hσ₂ : σ₂ ∈ relativeCochains ℂ X ℂ U (2 * f₂)) (h₂ : IsCup S T τ τ₁ τ₂)
    (h₂' : IsCup S T σ σ₁ σ₂) : IsMultiple π U (a * a₁) τ₂ σ₂ := by
  obtain ⟨k, c, hk, rfl, h⟩ := h
  obtain ⟨k₁, c₁, hk₁, rfl, h₁⟩ := h₁
  obtain ⟨u, hu, hu'⟩ := exists_of_mul_of_mk (n := 2 * (k + k₁)) (by omega) c c₁
  refine ⟨k + k₁, u, by omega, by rw [← map_mul, hu'], ?_⟩
  have hc := (singularCocycleMap ℂ ℂ (2 * k) π c).2
  have hc₁ := (singularCocycleMap ℂ ℂ (2 * k₁) π c₁).2
  have h3 := h₂.mul (p' := 2 * f) (q' := 2 * f₁) (m := 2 * (k + k₁)) (M := 2 * f₂) hτ hτ₁ hc hc₁
    (even_two_mul k₁) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hu, singularCochainMap_cochainCupAux]
  exact (h₂'.congr h h₁ (cup_mem_relativeCocycles hc hτ (by omega)) hσ₁ (by omega)).sub_mem h3 hS hT
    hU hσ₂ (mem_relativeCochains_iff_isVanishingOn.2 ((mem_relativeCochains_iff_isVanishingOn.1
      hτ₂).cochainCupAux_right _ _ _ _))

end IsMultiple

end GromovWitten
