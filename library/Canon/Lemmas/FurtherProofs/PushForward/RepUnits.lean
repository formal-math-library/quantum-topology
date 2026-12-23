/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.Lie.CompactStrata.Exists
import Canon.Lemmas.Lie.CompactStrata.TorusRepresentation
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.HighestState
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.RepresentationRing
import Canon.Lemmas.FurtherProofs.PushForward.LineMap
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The units of the representation ring

The only units of the representation ring of a simply connected compact group are `1` and `-1`: on
the maximal torus the character of a class is an element of the group ring of the weights, whose
units are the monomials up to sign, and the Weyl group fixes only the constant ones.

## Main definitions

* `KTheory.repOne`: the class of the trivial representation.

## Main results

* `AddMonoidAlgebra.exists_eq_single_of_mul_eq_one`: the units of a group ring.
* `KTheory.eq_repOne_or_neg`: the units of the representation ring.
-/

open LieAlgebra LieAlgebra.IsKilling LieStrata KTheory.ConjugationTwisting
open FurtherProofs.CoherentStates
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **The units of a group ring** with integral coefficients are the monomials up to sign, if the
sums of two finite sets have two unique ones. -/
theorem AddMonoidAlgebra.exists_eq_single_of_mul_eq_one {M : Type*} [AddMonoid M] [TwoUniqueSums M]
    {f f' : AddMonoidAlgebra ℤ M} (h : f * f' = 1) :
    ∃ (c : M) (ε : ℤˣ), f = AddMonoidAlgebra.single c (ε : ℤ) := by
  classical
  have key : ∀ a b, UniqueAdd f.coeff.support f'.coeff.support a b → a ∈ f.coeff.support →
      b ∈ f'.coeff.support → a + b = 0 ∧ f.coeff a * f'.coeff b = 1 := fun a b hab ha hb => by
    have h1 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hab
    rw [h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
    split_ifs at h1 with h0
    · exact ⟨h0.symm, h1.symm⟩
    · exact absurd h1.symm
        (mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb))
  have hne : f.coeff.support.Nonempty ∧ f'.coeff.support.Nonempty := by
    simp only [Finsupp.support_nonempty_iff, ne_eq, AddMonoidAlgebra.coeff_eq_zero]
    exact ⟨fun h0 => by simp [h0] at h, fun h0 => by simp [h0] at h⟩
  by_cases hcard : 1 < f.coeff.support.card * f'.coeff.support.card
  · obtain ⟨⟨a, b⟩, hab, ⟨a', b'⟩, hab', hn, h1, h2⟩ :=
      TwoUniqueSums.uniqueAdd_of_one_lt_card hcard
    rw [Finset.mem_product] at hab hab'
    obtain ⟨rfl, rfl⟩ := h1 hab'.1 hab'.2
      ((key a' b' h2 hab'.1 hab'.2).1.trans (key a b h1 hab.1 hab.2).1.symm)
    exact absurd rfl hn
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show f.coeff.support.card = 1 from by
      nlinarith [hne.1.card_pos, hne.2.card_pos])
    obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (show f'.coeff.support.card = 1 from by
      nlinarith [hne.1.card_pos, hne.2.card_pos])
    have h1 := (key c d (by simp [hc, hd, UniqueAdd]) (by simp [hc]) (by simp [hd])).2
    refine ⟨c, ⟨f.coeff c, f'.coeff d, h1, (mul_comm _ _).trans h1⟩, AddMonoidAlgebra.ext ?_⟩
    rw [AddMonoidAlgebra.coeff_single]
    refine Finsupp.ext fun x => ?_
    rw [Finsupp.single_apply]
    split_ifs with hx
    · exact congrArg _ hx.symm
    · rw [← Finsupp.notMem_support_iff, hc, Finset.mem_singleton]
      exact Ne.symm hx

namespace KTheory

section

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The class of the trivial representation. -/
def repOne : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  idemClass 1 (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
    (show Continuous (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) from continuous_const) 1
    IsIdempotentElem.one intertwines_one

variable {G}

/-- Its character is one. -/
theorem character_repOne (g : G) : equivariantK0.character g (repOne G) = 1 := by
  rw [repOne, character_idemClass]
  simp

/-- The trivial representation acts as the identity. -/
theorem repAct_repOne {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
    (z : equivariantK0 σ) : repAct (repOne G) z = z :=
  k0Product_idemClass_one_left _ _ z

/-- The action of the representation ring is associative. -/
theorem repAct_repAct {R : Type*} [Semiring R] [Algebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
    (a b : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (z : equivariantK0 σ) :
    repAct a (repAct b z) = repAct (repAct a b) z :=
  k0Product_k0Product _ _ a b z

end

section torus

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)

include hF

/-- **The character of a class on the torus** is an element of the group ring of the weights. -/
theorem exists_character_torusElement_eq (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    ∃ f : AddMonoidAlgebra ℤ (ι → ℤ), ∀ z,
      equivariantK0.character (hF.torusElement z) r = weightValue z f := by
  have hrep : ∀ {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hρ : Continuous ρ),
      ∃ f : AddMonoidAlgebra ℤ (ι → ℤ), ∀ z,
        (ρ (hF.torusElement z)).trace = weightValue z f := fun ρ hρ => by
    obtain ⟨g, hg⟩ := exists_trace_eq_weightSum (η := fun z => ρ (hF.torusElement z))
      (hρ.comp hF.continuous_torusElement)
      (by
        rw [show (0 : ι → ℝ) = fun i => ((0 : ι → ℤ) i : ℝ) from funext fun i => by simp,
          hF.torusElement_intCast, map_one])
      (fun v v' => by rw [hF.torusElement_add, map_mul])
      fun m hm => by
        choose m' hm' using hm
        rw [funext hm', hF.torusElement_intCast, map_one]
    exact ⟨⟨g⟩, fun z => (hg z).trans (weightValue_apply z _).symm⟩
  obtain ⟨p, m, ρ, hρ, e, he, heq, π, hπ, rfl⟩ := exists_eq_idemClass_sub_free r
  obtain ⟨k, ρ', hρ', heqv, -⟩ := exists_idemEquiv_free (q := (1 : G →* G))
    (χ := fun _ => (1 : ℂ)) hρ he (intertwines_trivial_iff.1 heq)
  obtain ⟨f, hf⟩ := hrep ρ' hρ'
  obtain ⟨f', hf'⟩ := hrep π hπ
  refine ⟨f - f', fun z => ?_⟩
  rw [idemClass_congr hρ hρ' he IsIdempotentElem.one heq intertwines_one heqv, map_sub,
    equivariantK0.character_idemClass_one, equivariantK0.character_idemClass_one, map_sub, hf, hf']

end torus

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **The units of the representation ring** of a simply connected compact group are `1` and
`-1`. -/
theorem eq_repOne_or_neg (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {r r' : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))} (h : repAct r r' = repOne G) :
    r = repOne G ∨ r = -repOne G := by
  classical
  obtain ⟨H, _, b₀, b, τ, -, -, hF⟩ := exists_isCompactFrame hG
  obtain ⟨f, hf⟩ := exists_character_torusElement_eq hF r
  obtain ⟨f', hf'⟩ := exists_character_torusElement_eq hF r'
  have hmul : f * f' = 1 := AddMonoidAlgebra.ext (eq_of_weightCharacter_sum_eq fun z => by
    rw [← weightValue_apply, ← weightValue_apply, map_mul, map_one, ← hf, ← hf',
      ← character_k0Product (isCommutingPair_numbers 1)]
    exact (congrArg _ h).trans (character_repOne _))
  obtain ⟨c, ε, rfl⟩ := AddMonoidAlgebra.exists_eq_single_of_mul_eq_one hmul
  have hinv : ∀ A ∈ hF.alcoveSystem.weyl, ∀ z,
      weightSum (Finsupp.single c (ε : ℤ)) (A z) = weightSum (Finsupp.single c (ε : ℤ)) z := by
    rintro A hA z
    obtain ⟨g, hg, hgA⟩ := hA
    obtain ⟨g, rfl⟩ := exists_toMatrix_eq hg
    have h1 := (hf (A z)).symm
    rw [hF.torusElement_apply_eq hgA, equivariantK0.character_conj, hf] at h1
    rwa [weightValue_apply, weightValue_apply, AddMonoidAlgebra.coeff_single] at h1
  have hc : c = 0 := funext fun j => by
    have hA := hF.alcoveSystem.reflection_mem _ (hF.alcoveSystem.simple_mem j)
    obtain ⟨d, hd⟩ := hF.exists_weight_comp hA c
    have h1 := hF.apply_eq_of_weightSum_invariant hA (hinv _ hA) hd
    obtain rfl : c = d := by
      by_contra hne
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at h1
      exact ε.ne_zero h1.symm
    have h2 := LinearMap.congr_fun hd (hF.alcoveSystem.coroot (hF.alcoveSystem.simple j))
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.reflection_apply_self, map_neg,
      hF.alcoveSystem.coroot_simple, weightForm_single] at h2
    have h3 : (c j : ℝ) = 0 := by linarith
    exact_mod_cast h3
  have hchar : ∀ g : G, equivariantK0.character g r = (ε : ℤ) := fun g => by
    obtain ⟨k, hk⟩ := hF.exists_smul_torusElement (Conjugation.mk g)
    have hg : g = k * hF.torusElement (hF.classPoint (Conjugation.mk g)) * k⁻¹ := hk.symm
    rw [hg, equivariantK0.character_conj, hf, hc, weightValue_apply]
    simp [weightCharacter, weightForm_zero]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (equivariantK0.eq_of_character_eq fun g => by
      rw [hchar, character_repOne]; simp)
  · exact Or.inr (equivariantK0.eq_of_character_eq fun g => by
      rw [hchar, map_neg, character_repOne]; simp)

end KTheory
