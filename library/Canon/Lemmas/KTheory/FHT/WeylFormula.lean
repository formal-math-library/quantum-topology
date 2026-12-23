/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AdaptedDecomposition
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Canon.Lemmas.RootSystem.WeylCharacterProduct

/-!
# Weyl's formula in the coordinates of the simple factors

For a decomposition into simple factors the character of the irreducible representation with
highest weight `x = (x_1, …, x_r)` is the product of the Weyl characters of the factors, and its
values at the points of the torus that define the Verlinde ring are the values of the class of
`x`.

## Main results

* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.coeff_highestWeightCharacter`: the
  multiplicities of the weights.
* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.trace_exp_eq_prod`: the values on the
  Cartan subalgebra.
* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.trace_exp_eq_productClass`: the values of
  the classes of the Verlinde ring.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting.IsAdaptedDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
  {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
  {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
  (h : IsAdaptedDecomposition G φ H b C e)

include h

/-- The orthogonal sum of the data of the factors, with symmetrizers in which it is of finite
type. -/
theorem exists_cartanDatum_sigma :
    ∃ C' : CartanDatum (Σ j, I j), C'.IsFiniteType ∧
      (∀ j i i', C'.cartan ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i i') ∧
      (∀ j j' i i', j ≠ j' → C'.cartan ⟨j, i⟩ ⟨j', i'⟩ = 0) ∧
      ∀ p p', (rootSystem H).pairing (e p' : H.root) (e p : H.root) = (C'.cartan p p' : ℂ) := by
  classical
  let a : (Σ j, I j) → (Σ j, I j) → ℤ := fun p p' =>
    if hp : p.1 = p'.1 then (C p'.1).cartan (hp ▸ p.2) p'.2 else 0
  have hsame : ∀ j i i', a ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i i' := fun j i i' => dif_pos rfl
  have hother : ∀ j j' i i', j ≠ j' → a ⟨j, i⟩ ⟨j', i'⟩ = 0 := fun j j' i i' hne => dif_neg hne
  let C₀ : CartanDatum (Σ j, I j) :=
    ⟨Matrix.of a, fun p => (C p.1).d p.2, fun ⟨j, i⟩ => (hsame j i i).trans ((C j).cartan_diag i),
      fun ⟨j, i⟩ ⟨j', i'⟩ hne => by
        show a _ _ ≤ 0
        rcases eq_or_ne j j' with rfl | hj
        · rw [hsame]
          exact (C j).cartan_nonpos i i' fun hi => hne (hi ▸ rfl)
        · rw [hother j j' i i' hj],
      fun p => (C p.1).d_pos p.2, fun ⟨j, i⟩ ⟨j', i'⟩ => by
        show _ * a _ _ = _ * a _ _
        rcases eq_or_ne j j' with rfl | hj
        · rw [hsame, hsame]
          exact (C j).symm i i'
        · rw [hother j j' i i' hj, hother j' j i' i hj.symm, mul_zero, mul_zero]⟩
  have hC : ∀ p p', (rootSystem H).pairing (e p' : H.root) (e p : H.root) =
      (C₀.cartan p p' : ℂ) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩
    show _ = ((a ⟨j, i⟩ ⟨j', i'⟩ : ℤ) : ℂ)
    rcases eq_or_ne j j' with rfl | hj
    · rw [hsame, h.pairing_eq]
    · rw [hother j j' i i' hj, Int.cast_zero, h.pairing_eq_zero j j' i i' hj]
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  obtain ⟨C', -, hcart, hfin, -, -⟩ := exists_cartanDatum_killingForm hω hC
  refine ⟨C', hfin, ?_, ?_, ?_⟩
  · rw [hcart]; exact hsame
  · rw [hcart]; exact hother
  · rw [hcart]; exact hC

variable {lam : Dual ℂ H} {x : ∀ j, I j → ℤ}
  (hlam : ∀ p, lam ((rootSystem H).coroot (e p : H.root)) = (x p.1 p.2 : ℂ))
  (hx : ∀ j i, 0 ≤ x j i)
include hlam hx

omit h [Fintype J] [∀ j, Fintype (I j)] in
/-- A weight that is dominant on each factor is dominant. -/
theorem isDominantWeight : IsDominantWeight H b lam :=
  isDominantWeight_of_forall_mem_support b fun α hα => by
    obtain ⟨p, hp⟩ := e.surjective ⟨α, hα⟩
    refine ⟨(x p.1 p.2).toNat, ?_⟩
    rw [← rootSystem_coroot_apply, show α = (e p : H.root) from (congrArg Subtype.val hp).symm,
      hlam, ← Int.cast_natCast, Int.toNat_of_nonneg (hx _ _)]

/-- The character of the highest weight is that of the orthogonal sum of the factors. -/
theorem exists_highestWeightCharacter_eq :
    ∃ (C' : CartanDatum (Σ j, I j)) (ω : ((Σ j, I j) → ℤ) →+ Dual ℂ H),
      (∀ z p, ω z ((rootSystem H).coroot (e p : H.root)) = z p) ∧
      (∀ z, (C'.weylCharacter fun p => x p.1 p.2).coeff z =
        ∏ j, ((C j).weylCharacter (x j)).coeff fun i => z ⟨j, i⟩) ∧
      highestWeightCharacter H b lam =
        AddMonoidAlgebra.mapDomain ω (C'.weylCharacter fun p => x p.1 p.2) := by
  obtain ⟨C', hfin, hsame, hother, hC⟩ := h.exists_cartanDatum_sigma
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  have hX : lam = ω fun p => x p.1 p.2 := dual_ext_simpleCoroots e fun p => by rw [hlam, hω]
  refine ⟨C', ω, hω, hfin.coeff_weylCharacter_sigma hsame hother h.isFiniteType hx, ?_⟩
  rw [hX]
  exact highestWeightCharacter_eq_mapDomain_weylCharacter b hω hC
    (hX ▸ isDominantWeight hlam hx)

/-- **The multiplicities of the weights**: the weight with the values `z j i` at the simple
coroots has as multiplicity the product of the coefficients of the Weyl characters of the
factors. -/
theorem coeff_highestWeightCharacter {ν : Dual ℂ H} {z : ∀ j, I j → ℤ}
    (hν : ∀ p, ν ((rootSystem H).coroot (e p : H.root)) = (z p.1 p.2 : ℂ)) :
    (highestWeightCharacter H b lam).coeff ν = ∏ j, ((C j).weylCharacter (x j)).coeff (z j) := by
  obtain ⟨C', ω, hω, hcoeff, hch⟩ := h.exists_highestWeightCharacter_eq hlam hx
  have hν' : ν = ω fun p => z p.1 p.2 := dual_ext_simpleCoroots e fun p => by rw [hν, hω]
  rw [hch, hν', ← hcoeff fun p => z p.1 p.2]
  exact Finsupp.mapDomain_apply (weightHom_injective hω) _ _

/-- The value of the character at a combination of the simple coroots is the product of the
values of the Weyl characters of the factors. -/
theorem sum_highestWeightCharacter (t : (Σ j, I j) → ℂ) :
    ((highestWeightCharacter H b lam).coeff.sum fun ν a =>
        (a : ℂ) * Complex.exp (ν (∑ p, t p • (rootSystem H).coroot (e p : H.root)))) =
      ∏ j, ((C j).weylCharacter (x j)).coeff.sum fun z a =>
        (a : ℂ) * Complex.exp (∑ i, (z i : ℂ) * t ⟨j, i⟩) := by
  obtain ⟨C', ω, hω, hcoeff, hch⟩ := h.exists_highestWeightCharacter_eq hlam hx
  let E : Multiplicative ((Σ j, I j) → ℤ) →* ℂ :=
    { toFun := fun z => Complex.exp (∑ p, (z.toAdd p : ℂ) * t p)
      map_one' := by simp
      map_mul' := fun z z' => by
        simp only [toAdd_mul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
          Complex.exp_add] }
  have hprod : (C'.weylCharacter fun p => x p.1 p.2) = ∏ j, AddMonoidAlgebra.mapDomain
      (Function.ExtendByZero.hom ℤ (Sigma.mk j)) ((C j).weylCharacter (x j)) :=
    AddMonoidAlgebra.ext (Finsupp.ext fun z => by
      rw [hcoeff, AddMonoidAlgebra.coeff_prod_mapDomain_extendByZero])
  rw [hch, show (AddMonoidAlgebra.mapDomain ω (C'.weylCharacter fun p => x p.1 p.2)).coeff =
    Finsupp.mapDomain ω (C'.weylCharacter fun p => x p.1 p.2).coeff from rfl,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  trans AddMonoidAlgebra.lift ℤ ℂ _ E (C'.weylCharacter fun p => x p.1 p.2)
  · rw [AddMonoidAlgebra.lift_apply]
    refine Finsupp.sum_congr fun z _ => ?_
    have hz : ω z (∑ p, t p • (rootSystem H).coroot (e p : H.root)) = ∑ p, (z p : ℂ) * t p := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, hω, smul_eq_mul, mul_comm]
    rw [hz, zsmul_eq_mul]
    rfl
  rw [hprod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.lift_apply, show (AddMonoidAlgebra.mapDomain
      (Function.ExtendByZero.hom ℤ (Sigma.mk j)) ((C j).weylCharacter (x j))).coeff =
    Finsupp.mapDomain (Function.ExtendByZero.hom ℤ (Sigma.mk j)) _ from rfl,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  refine Finsupp.sum_congr fun z _ => ?_
  rw [zsmul_eq_mul]
  refine congrArg (fun s => _ * Complex.exp s) ((Fintype.sum_of_injective (Sigma.mk j)
    sigma_mk_injective (fun i => (z i : ℂ) * t ⟨j, i⟩) _ (fun p hp => ?_) fun i => ?_).symm)
  · obtain ⟨j', i⟩ := p
    simp [extendByZero_sigmaMk_apply_of_ne (fun hj : j' = j => hp ⟨hj ▸ i, by subst hj; rfl⟩)]
  · exact congrArg (fun a : ℤ => (a : ℂ) * t ⟨j, i⟩) (extendByZero_sigmaMk_apply_same j z i).symm

variable {k : ℕ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
  (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
  (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
  {v : Fin k → ℂ} (hv : v ≠ 0)
  (hpos : ∀ α : H.root, b.IsPos α → ∀ y ∈ rootSpace H (α.1 : H → ℂ), (ρ y).mulVec v = 0)
  (hwt : ∀ y : H, (ρ (y : L)).mulVec v = lam y • v)
include hρ hirr hv hpos hwt

/-- **The values of an irreducible representation on the Cartan subalgebra.** -/
theorem trace_exp_eq_prod (t : (Σ j, I j) → ℂ) :
    (NormedSpace.exp (ρ ((∑ p, t p • (rootSystem H).coroot (e p : H.root) : H) : L))).trace =
      ∏ j, ((C j).weylCharacter (x j)).coeff.sum fun z a =>
        (a : ℂ) * Complex.exp (∑ i, (z i : ℂ) * t ⟨j, i⟩) := by
  rw [trace_exp_of_highest ρ hρ hirr hv hpos hwt, h.sum_highestWeightCharacter hlam hx]

/-- **The class of a weight in the Verlinde ring** is given by the values of the irreducible
representation at the points `t_σ` of the torus. -/
theorem trace_exp_eq_productClass [∀ j, DecidableEq (I j)] (l : J → ℕ)
    (σ : ∀ j, {σ // σ ∈ Verlinde.levelWeights (C j) (l j)}) :
    (NormedSpace.exp (ρ ((∑ p : Σ j, I j,
        (2 * Real.pi * Complex.I *
          (2 * ((C p.1).scaledWeightForm (Pi.single p.2 1)
            ((σ p.1).1 + (C p.1).rho) : ℂ)) /
          (((C p.1).index : ℂ) * ((C p.1).rootNorm (C p.1).highestRoot : ℂ) *
            ((l p.1 : ℂ) + ((C p.1).dualCoxeterNumber : ℂ)))) •
          (rootSystem H).coroot (e p : H.root) : H) : L))).trace =
      Verlinde.productClass C l x σ := by
  rw [h.trace_exp_eq_prod hlam hx hρ hirr hv hpos hwt]
  refine Finset.prod_congr rfl fun j _ => Finsupp.sum_congr fun z _ => ?_
  rw [Verlinde.torusCharacter]
  have hlin : (C j).scaledWeightForm z ((σ j).1 + (C j).rho) =
      ∑ i, z i * (C j).scaledWeightForm (Pi.single i 1) ((σ j).1 + (C j).rho) := by
    simp [CartanDatum.scaledWeightForm, dotProduct, Pi.single_apply]
  rw [hlin, Int.cast_sum]
  congr 2
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

end KTheory.ConjugationTwisting.IsAdaptedDecomposition
