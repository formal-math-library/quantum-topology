/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Assembly
import Canon.Lemmas.KTheory.FHT.PointLineProduct
import Canon.Lemmas.KTheory.FHT.PointWeights
import Canon.Lemmas.KTheory.FHT.WeylNumerator
import Canon.Lemmas.KTheory.Spinors.TorusForm

/-!
# The weights of a push-forward from the unit

On the maximal torus the spinors of the Lie algebra have the alternating sum of characters
`e^ρ ∏ (1 - e^(-α))`, the Weyl denominator.  Times an invariant `f` it is the antisymmetrisation
of `e^ρ f` over the product of the Weyl groups, and so the weight of an eigenvector that the
representation is divided by cancels.

## Main results

* `Verlinde.AlcoveComplex.antisymmetrization_rhoShift`: the antisymmetrisation of `e^ρ f`.
* `LieStrata.IsCompactFrame.sum_planeSign_mul_lift_torusWeight`: the values on the torus.
* `LieStrata.IsCompactFrame.eq_antisymmetrization_rhoShift_of_sum_eq`: the weights.
-/

noncomputable section

open Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex Matrix
open KTheory KTheory.Spinors KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator Real

namespace Verlinde.AlcoveComplex

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}

omit [∀ j, DecidableEq (I j)] in
/-- **The antisymmetrisation of `e^ρ f` for invariant `f`** is that of `e^ρ` times `f`. -/
theorem antisymmetrization_rhoShift (hC : ∀ j, (C j).IsSimple)
    {f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)} (hf : IsInvariant C f) :
    antisymmetrization C (rhoShift C f) =
      (AddMonoidAlgebra.ofCoeff (antisymmetrization C (Finsupp.single (productRho C) 1)) *
        f).coeff := by
  classical
  have := fun j => (hC j).1.finite_weylGroup
  have := fun j => Fintype.ofFinite (C j).weylGroup
  have hg : ∀ g : (∀ j, I j → ℤ) →₀ ℤ, antisymmetrization C g =
      ∑ w : ∀ j, (C j).weylGroup, weylSign C w • g.mapDomain (weylApply C w) := fun g => by
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Finsupp.mapDomain_add, smul_add,
        Finset.sum_add_distrib]
    | single y r =>
      rw [← Finsupp.smul_single_one, map_smul, antisymmetrization_single, Finset.smul_sum]
      exact Finset.sum_congr rfl fun w _ => by
        simp [Finsupp.mapDomain_single, Finsupp.smul_single, mul_comm]
  rw [hg, hg]
  refine AddMonoidAlgebra.ofCoeff_injective ?_
  simp only [AddMonoidAlgebra.ofCoeff_coeff, AddMonoidAlgebra.ofCoeff_sum,
    AddMonoidAlgebra.ofCoeff_smul, Finset.sum_mul, smul_mul_assoc, Finsupp.mapDomain_single,
    AddMonoidAlgebra.ofCoeff_single]
  refine Finset.sum_congr rfl fun w _ => congrArg (weylSign C w • ·) ?_
  set ψ := AddMonoidHom.pi fun j =>
    ((w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : (I j → ℤ) →+ (I j → ℤ)).comp
      (Pi.evalAddMonoidHom _ j)
  conv_rhs => rw [← mapDomainRingHom_of_isInvariant hf w]
  clear hf
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [rhoShift]
  | add a b ha hb =>
    rw [rhoShift, AddMonoidAlgebra.coeff_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
      AddMonoidAlgebra.ofCoeff_add, map_add, mul_add]
    exact congrArg₂ (· + ·) ha hb
  | single y r =>
    rw [rhoShift, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, AddMonoidAlgebra.ofCoeff_single,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    show weylApply C w (y + productRho C) = weylApply C w (productRho C) + ψ y
    refine funext fun j => ?_
    rw [Pi.add_apply]
    show (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) (y j + productRho C j) = _
    rw [map_add, add_comm]
    rfl

end Verlinde.AlcoveComplex

namespace LieStrata.IsCompactFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)]
  {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {B : LieAlgebra.Basis (Σ j, I j) H}
  {n : Type*} [Fintype n] [DecidableEq n] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {S : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame S φ B τ) {P : ℕ} {β : Fin P → (Σ j, I j) → ℤ}
  (hβ : Function.Injective β) (hrange : Set.range β = positiveRootSet B)
  (hsimple : ∀ j, (C j).IsSimple)
  (hsame : ∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i)
  (hother : ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0)

include hF hβ hrange hsimple hsame hother

/-- **The Weyl denominator is the antisymmetrisation of `e^ρ`.** -/
theorem sum_planeSign_eq_antisymmetrization {ρ : (Σ j, I j) → ℤ}
    (hρ : 2 • ρ = ∑ k, rootWeight B (β k)) :
    ∑ s : Fin P → Bool, Finsupp.single (planeWeight B ρ β s) (planeSign s) =
      (antisymmetrization C (Finsupp.single (productRho C) 1)).mapDomain
        fun ν (p : Σ j, I j) => ν p.1 p.2 := by
  obtain ⟨D, hD, hfin⟩ := B.exists_cartanDatum
  have hs : ∀ j i i', D.cartan ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i i' := fun j i i' => by
    rw [← hD, hsame]
  have ho : ∀ j j' i i', j ≠ j' → D.cartan ⟨j, i⟩ ⟨j', i'⟩ = 0 := fun j j' i i' hne => by
    rw [← hD, hother _ _ _ _ hne.symm]
  obtain rfl := hF.eq_rho_of_two_smul_eq_sum hβ hrange hρ
  have hden : AddMonoidAlgebra.single (fun _ => 1) (1 : ℤ) *
      (∏ k, (1 - AddMonoidAlgebra.single (-rootWeight B (β k)) (1 : ℤ))) =
        D.weylAlternant fun p => productRho C p.1 p.2 := by
    show _ = D.weylAlternant D.rho
    rw [hfin.weylAlternant_rho_eq_prod, hF.image_eq_finite_positiveRoots_toFinset hrange hD hfin,
      Finset.prod_image fun _ _ _ _ h => hβ h]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => ?_)
    congr 3
    funext q
    simp [rootWeight, CartanDatum.toWeight_apply, hD]
  have hsum := congrArg AddMonoidAlgebra.coeff
    (((sum_planeSign_single (fun _ => 1) fun k => rootWeight B (β k)).trans hden).trans
      (hfin.weylAlternant_sigma hs ho (fun j => (hsimple j).1) (y := productRho C)
        fun j i => Int.one_pos))
  rw [AddMonoidAlgebra.coeff_sum] at hsum
  refine hsum.trans (Finsupp.ext fun z => ?_)
  rw [AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero,
    ← antisymmetrization_single_apply hsimple (productRho C) fun j i => z ⟨j, i⟩,
    ← Finsupp.mapDomain_apply (f := fun (ν : ∀ j, I j → ℤ) (p : Σ j, I j) => ν p.1 p.2)
      (fun ν ν' h => funext fun j => funext fun i => congrFun h ⟨j, i⟩)]

/-- **The values on the maximal torus.** -/
theorem sum_planeSign_mul_lift_torusWeight {ρ : (Σ j, I j) → ℤ}
    (hρ : 2 • ρ = ∑ k, rootWeight B (β k)) {f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)}
    (hf : IsInvariant C f) (y : (Σ j, I j) → ℝ) :
    (∑ s : Fin P → Bool, (planeSign s : ℂ) * weightCharacter (planeWeight B ρ β s) y) *
        AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f =
      ((antisymmetrization C (rhoShift C f)).mapDomain fun ν (p : Σ j, I j) => ν p.1 p.2).sum
        fun ν k => (k : ℂ) * weightExp ν y := by
  have h0 := lift_torusWeight_eq_sum
    (AddMonoidAlgebra.ofCoeff (antisymmetrization C (Finsupp.single (productRho C) 1))) y
  rw [AddMonoidAlgebra.coeff_ofCoeff,
    ← hF.sum_planeSign_eq_antisymmetrization hβ hrange hsimple hsame hother hρ,
    ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)] at h0
  rw [antisymmetrization_rhoShift hsimple hf, ← lift_torusWeight_eq_sum, map_mul, h0]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  congr 1
  simp [weightExp, weightCharacter, Circle.coe_exp]
  ring_nf

/-- **The values with the weight of an eigenvector.** -/
theorem weightExp_mul_sum_planeSign_mul_trace {K : Type*} [Group K] {ρ : (Σ j, I j) → ℤ}
    (hρ : 2 • ρ = ∑ k, rootWeight B (β k)) {f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)}
    (hf : IsInvariant C f) {m : ℕ} (R : K →* Matrix (Fin m) (Fin m) ℂ) (ν : K →* ℂ)
    (χ : (Fin P → Bool) → (K →* ℂ)) {k : K} {y : (Σ j, I j) → ℝ} {μ : (Σ j, I j) → ℤ}
    (hν : ν k = weightExp μ y) (hχ : ∀ s, χ s k = weightCharacter (planeWeight B ρ β s) y)
    (hR : (R k).trace = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f) :
    (weightExp μ y : ℂ) * ((∑ s, (planeSign s : ℂ) * χ s k) * (invTwistRep R ν k).trace) =
      ((antisymmetrization C (rhoShift C f)).mapDomain fun ν (p : Σ j, I j) => ν p.1 p.2).sum
        fun ν k => (k : ℂ) * weightExp ν y := by
  rw [invTwistRep_apply, Matrix.trace_smul, smul_eq_mul, hν, hR,
    ← hF.sum_planeSign_mul_lift_torusWeight hβ hrange hsimple hsame hother hρ hf y]
  simp only [hχ]
  field_simp [Circle.coe_ne_zero]

/-- **The weights.** -/
theorem eq_antisymmetrization_rhoShift_of_sum_eq {ρ : (Σ j, I j) → ℤ}
    (hρ : 2 • ρ = ∑ k, rootWeight B (β k)) {f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)}
    (hf : IsInvariant C f) {g : ((Σ j, I j) → ℤ) →₀ ℤ}
    (hg : ∀ y, (g.sum fun ν k => (k : ℂ) * weightExp ν y) =
      (∑ s : Fin P → Bool, (planeSign s : ℂ) * weightCharacter (planeWeight B ρ β s) y) *
        AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f) :
    g = (antisymmetrization C (rhoShift C f)).mapDomain fun ν (p : Σ j, I j) => ν p.1 p.2 :=
  eq_of_weightExp_sum_eq fun y => (hg y).trans
    (hF.sum_planeSign_mul_lift_torusWeight hβ hrange hsimple hsame hother hρ hf y)

end LieStrata.IsCompactFrame

end
