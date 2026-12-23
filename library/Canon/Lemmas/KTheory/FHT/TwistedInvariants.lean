/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TwistedWeights
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The invariants of the normalisers among combinations of twisted characters

Distinct characters of a monoid are linearly independent, so an integral combination of them has
one family of coefficients.  In these coefficients the restrictions of twisted virtual
representations of an extension of a centraliser to the preimage of the torus are the finitely
supported functions on the twisted characters that the normalisers fix.

## Main results

* `LieStrata.eq_of_hom_sum_eq`: the coefficients of a combination of characters are unique.
* `LieStrata.IsCompactFrame.exists_finsupp_trace_eq`: the coefficients of a twisted
  representation.
* `LieStrata.IsCompactFrame.exists_twisted_iff_invariant`: the image is the invariants.
-/

open Module LieAlgebra
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

/-- The coefficients of an integral combination of characters are unique. -/
theorem eq_of_hom_sum_eq {M : Type*} [Monoid M] {g g' : (M →* ℂ) →₀ ℤ}
    (h : ∀ a, (g.sum fun c k => (k : ℂ) * c a) = g'.sum fun c k => (k : ℂ) * c a) : g = g' := by
  have hinj : Function.Injective fun g : (M →* ℂ) →₀ ℤ => g.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero :=
    Finsupp.mapRange_injective _ _ Int.cast_injective
  refine hinj ((linearIndependent_monoidHom M ℂ).finsuppLinearCombination_injective ?_)
  funext a
  simp only [Finsupp.linearCombination_apply]
  rw [Finsupp.sum_mapRange_index (fun _ => by simp), Finsupp.sum_mapRange_index fun _ => by simp]
  simpa [Finsupp.sum, Finset.sum_apply] using h a

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  {δ : Type*} [Fintype δ] [DecidableEq δ]

namespace IsCompactFrame

variable {x : ι → ℝ} {p : E →* Matrix n n ℂ} {χ : E → ℂ} {W : E →* Matrix δ δ ℂ}
  (hE : IsComponentExtension b φ τ x p χ W)
  (hF : IsCompactFrame G φ b τ)

include hE hF

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
/-- An element that normalises the torus normalises its preimage. -/
theorem conj_mem_torusLifts {m : E} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) {t : E}
    (ht : t ∈ hF.torusLifts p) : m * t * m⁻¹ ∈ hF.torusLifts p := by
  obtain ⟨z, hz⟩ := ht
  exact ⟨A z, by rw [map_mul, map_mul, hz, hF.map_inv_eq_adjugate hE,
    hF.conj_torusPoint (hF.centralizerComponent_le _ (map_mem hE m)) hA]⟩

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
/-- A character of the preimage of the torus transported by a normalising element. -/
theorem exists_hom_apply_conj {m : E} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z))
    (c : hF.torusLifts p →* ℂ) :
    ∃ c' : hF.torusLifts p →* ℂ, ∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' → c' t = c t' := by
  let conj : hF.torusLifts p →* hF.torusLifts p :=
    { toFun := fun t => ⟨m * t * m⁻¹, hF.conj_mem_torusLifts hE hA t.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun t t' => Subtype.ext (by simp [mul_assoc]) }
  exact ⟨c.comp conj, fun t t' h => congrArg c (Subtype.ext h)⟩

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] in
/-- Characters whose transports by a normalising element agree are equal. -/
theorem eq_of_apply_conj_eq {m : E} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z))
    {c₁ c₂ : hF.torusLifts p →* ℂ}
    (h : ∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' → c₁ t' = c₂ t') : c₁ = c₂ := by
  refine MonoidHom.ext fun u => ?_
  have hA' : ∀ z, p m⁻¹ * torusDir b φ z * (p m⁻¹).adjugate = torusDir b φ (A.symm z) := by
    intro z
    have hmG := hF.centralizerComponent_le _ (map_mem hE m)
    conv_lhs => rw [← A.apply_symm_apply z, ← hA]
    rw [hF.map_inv_eq_adjugate hE,
      show (p m).adjugate.adjugate = p m from
        left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem hmG)) (hF.adjugate_mul hmG)]
    simp only [mul_assoc, hF.adjugate_mul hmG, mul_one, ← mul_assoc (p m).adjugate (p m),
      one_mul]
  exact h ⟨m⁻¹ * u * m⁻¹⁻¹, hF.conj_mem_torusLifts hE hA' u.2⟩ u (by simp [mul_assoc])

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] [T2Space E] in
/-- The coefficients of a twisted representation on the preimage of the torus. -/
theorem exists_finsupp_trace_eq {d : ℕ} {θ : E →* Matrix (Fin d) (Fin d) ℂ}
    (hθ : Continuous θ) (htw : ∀ k, p k = 1 → θ k = χ k • 1) :
    ∃ g : (hF.torusLifts p →* ℂ) →₀ ℤ,
      (∀ c ∈ g.support, Continuous c ∧ ∀ k : hF.torusLifts p, p k = 1 → c k = χ k) ∧
        ∀ t : hF.torusLifts p, Matrix.trace (θ t) = g.sum fun c k => (k : ℂ) * c t := by
  classical
  obtain ⟨c, hc, hcs, htr⟩ := hF.exists_trace_eq_torusLifts hE hθ htw
  refine ⟨∑ i, Finsupp.single (c i) 1, fun c' hc' => ?_, fun t => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hc')
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hi)]
    exact ⟨hc i, hcs i⟩
  · rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
    simp [htr]

/-- **The restrictions of twisted virtual representations are the invariants of the
normalisers.** -/
theorem exists_twisted_iff_invariant {g : (hF.torusLifts p →* ℂ) →₀ ℤ}
    (hg : ∀ c ∈ g.support, Continuous c ∧ ∀ k : hF.torusLifts p, p k = 1 → c k = χ k) :
    (∃ (N : ℕ) (d : Fin N → ℕ) (θ : ∀ i, E →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (k : Fin N → ℤ),
      (∀ i, Continuous (θ i) ∧ ∀ e, p e = 1 → θ i e = χ e • 1) ∧
        ∀ t : hF.torusLifts p, (g.sum fun c a => (a : ℂ) * c t) =
          ∑ i, (k i : ℂ) * Matrix.trace (θ i t)) ↔
      ∀ (m : E) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)),
        (∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) →
        ∀ c c' : hF.torusLifts p →* ℂ,
          (∀ t t' : hF.torusLifts p, m * t * m⁻¹ = t' → c' t = c t') → g c' = g c := by
  classical
  constructor
  · rintro ⟨N, d, θ, k, -, hsum⟩ m A hA c c' hcc'
    choose f hf using fun c => hF.exists_hom_apply_conj hE hA c
    -- the class function takes equal values at conjugate points
    have hinj : Function.Injective f := fun c₁ c₂ h => hF.eq_of_apply_conj_eq hE hA
      fun t t' htt' => by rw [← hf c₁ t t' htt', ← hf c₂ t t' htt', h]
    have heq : g.mapDomain f = g := eq_of_hom_sum_eq fun t => by
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
      set t' : hF.torusLifts p := ⟨m * t * m⁻¹, hF.conj_mem_torusLifts hE hA t.2⟩
      simp only [fun c => hf c t t' rfl]
      rw [hsum, hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (k i : ℂ) * Matrix.trace (θ i (m * t * m⁻¹)) = _
      rw [map_mul, map_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul,
        inv_mul_cancel, map_one, Matrix.one_mul]
    have hfc : f c = c' := MonoidHom.ext fun t => by
      rw [hf c t ⟨_, hF.conj_mem_torusLifts hE hA t.2⟩ rfl,
        hcc' t ⟨_, hF.conj_mem_torusLifts hE hA t.2⟩ rfl]
    rw [← hfc]
    conv_lhs => rw [← heq]
    rw [Finsupp.mapDomain_apply hinj]
  · intro hinv
    let e := g.support.equivFin
    have hfun : ∀ t, (g.sum fun c a => (a : ℂ) * c t) =
        ∑ i, (g (e.symm i).1 : ℂ) * (e.symm i).1 t := fun t => by
      rw [Finsupp.sum, ← Finset.sum_coe_sort g.support]
      exact (Equiv.sum_comp e.symm fun c => (g c.1 : ℂ) * c.1 t).symm
    obtain ⟨N, d, θ, k, hθ, hsum⟩ := hF.exists_twisted_sum_trace_eq hE
      (fun i => g (e.symm i).1) (fun i => (e.symm i).1)
      (fun i => (hg _ (e.symm i).2).1) (fun i => (hg _ (e.symm i).2).2) fun m A hA t t' htt' => by
        rw [← hfun, ← hfun]
        choose f hf using fun c => hF.exists_hom_apply_conj hE hA c
        have hgf : ∀ c, g (f c) = g c := fun c => hinv m A hA c (f c) (hf c)
        have hfinj : Set.InjOn f g.support := fun c₁ _ c₂ _ h => hF.eq_of_apply_conj_eq hE hA
          fun u u' huu' => by rw [← hf c₁ u u' huu', ← hf c₂ u u' huu', h]
        have hmaps : ∀ c ∈ g.support, f c ∈ g.support := fun c hc => by
          rw [Finsupp.mem_support_iff, hgf] at *
          exact hc
        have himg : g.support.image f = g.support :=
          Finset.eq_of_subset_of_card_le (fun c hc => by
            obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
            exact hmaps c' hc') (by rw [Finset.card_image_of_injOn hfinj])
        simp only [Finsupp.sum]
        conv_rhs => rw [← himg, Finset.sum_image hfinj]
        exact Finset.sum_congr rfl fun c _ => by rw [hgf, hf c t t' htt']
    exact ⟨N, d, θ, k, fun i => ⟨(hθ i).1.continuous, (hθ i).2⟩,
      fun t => (hfun t).trans (hsum t)⟩

end IsCompactFrame

end LieStrata
