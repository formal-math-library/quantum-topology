/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightDecomposition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Equivariant contractions of a differential

A commutative group acts on a vector space that is the sum of its weight spaces, and a differential
is equivariant up to a character.  Then there is an equivariant contraction onto the homology.  If
the homology is finite-dimensional, it is a finite sum of characters.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_equivariant_projection`: stable subspaces are kernels of
  equivariant projections.
* `FurtherNotions.OblomkovRozansky.exists_equivariant_homotopy`: the contraction.
* `FurtherNotions.OblomkovRozansky.exists_equivariant_contraction`: for a finite-dimensional homology.
-/

open MatrixFactorization Module

namespace FurtherNotions.OblomkovRozansky

variable {K Γ V : Type*} [Field K] [CommGroup Γ] [AddCommGroup V] [Module K V]
  {τ : Γ →* Module.End K V}

/-- A stable subspace is the kernel of an equivariant projection. -/
theorem exists_equivariant_projection (hτ : ⨆ χ, weightVectors τ χ = ⊤) {U : Submodule K V}
    (hU : ∀ g, ∀ v ∈ U, τ g v ∈ U) : ∃ q : Module.End K V,
      (∀ g v, q (τ g v) = τ g (q v)) ∧ (∀ v, v - q v ∈ U) ∧ ∀ v ∈ U, q v = 0 := by
  let S : Set (V ⧸ U) := {x | ∃ χ, ∃ v ∈ weightVectors τ χ, U.mkQ v = x}
  have hS : ⊤ ≤ Submodule.span K S := by
    rw [← U.range_mkQ, LinearMap.range_eq_map, ← hτ, Submodule.map_iSup]
    exact iSup_le fun χ => Submodule.map_le_iff_le_comap.2 fun v hv =>
      Submodule.subset_span ⟨χ, v, hv, rfl⟩
  let b := Basis.ofSpan hS
  have hb (k) : ∃ χ, ∃ v ∈ weightVectors τ χ, U.mkQ v = b k := Basis.ofSpan_subset hS ⟨k, rfl⟩
  choose χ c hc hcb using hb
  let s := b.constr K c
  have hs : U.mkQ ∘ₗ s = LinearMap.id := b.ext fun k => by
    rw [LinearMap.comp_apply, b.constr_basis, hcb, LinearMap.id_apply]
  refine ⟨s ∘ₗ U.mkQ, fun g => ?_, fun v => (Submodule.Quotient.eq U).1
    (LinearMap.congr_fun hs (U.mkQ v)).symm, fun v hv => ?_⟩
  · have h : s ∘ₗ U.mapQ U (τ g) (hU g) = τ g ∘ₗ s := b.ext fun k => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, b.constr_basis, ← hcb, Submodule.mkQ_apply,
        Submodule.mapQ_apply, hc k g, ← Submodule.mkQ_apply, map_smul, map_smul, hcb,
        b.constr_basis]
    exact fun v => LinearMap.congr_fun h (U.mkQ v)
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hv, map_zero]

/-- A differential that is equivariant up to a character has an equivariant contraction onto a
complement `P V` of its image in its kernel. -/
theorem exists_equivariant_homotopy (hτ : ⨆ χ, weightVectors τ χ = ⊤) {D : Module.End K V}
    (hD : ∀ v, D (D v) = 0) (c : Γ →* Kˣ) (hc : ∀ g v, D (τ g v) = (c g : K) • τ g (D v)) :
    ∃ P h : Module.End K V, (∀ g v, P (τ g v) = τ g (P v)) ∧
      (∀ g v, h (τ g v) = (c g : K)⁻¹ • τ g (h v)) ∧ (∀ v, P (P v) = P v) ∧ (∀ v, h (P v) = 0) ∧
      (∀ v, P (h v) = 0) ∧ (∀ v, h (h v) = 0) ∧ (∀ v, D (P v) = 0) ∧ (∀ v, P (D v) = 0) ∧
      ∀ v, D (h v) + h (D v) + P v = v := by
  have hc' (g v) : τ g (D v) = D ((c g : K)⁻¹ • τ g v) := by
    rw [map_smul, hc, inv_smul_smul₀ (c g).ne_zero]
  -- equivariant projections along the kernel and along the image
  obtain ⟨q, hq, hqv, hq0⟩ := exists_equivariant_projection hτ (U := LinearMap.ker D)
    fun g v hv => by rw [LinearMap.mem_ker, hc, LinearMap.mem_ker.1 hv, map_zero, smul_zero]
  obtain ⟨r, hr, hrv, hr0⟩ := exists_equivariant_projection hτ (U := LinearMap.range D) (by
    rintro g _ ⟨v, rfl⟩
    exact ⟨_, (hc' g v).symm⟩)
  have hDq (v) : D (q v) = D v := (sub_eq_zero.1 ((map_sub D _ _).symm.trans (hqv v))).symm
  have hqD (v) : q (D v) = 0 := hq0 _ (hD v)
  have hqq (v) : q (q v) = q v :=
    (sub_eq_zero.1 ((map_sub q _ _).symm.trans (hq0 _ (hqv v)))).symm
  have hrr (v) : r (r v) = r v :=
    (sub_eq_zero.1 ((map_sub r _ _).symm.trans (hr0 _ (hrv v)))).symm
  have hDr (v) : D (r v) = D v := by
    obtain ⟨u, hu⟩ := hrv v
    exact (sub_eq_zero.1 ((map_sub D _ _).symm.trans (hu ▸ hD u))).symm
  let P : Module.End K V := r ∘ₗ (LinearMap.id - q)
  have hP (v) : P v = r (v - q v) := rfl
  have hPτ (g v) : P (τ g v) = τ g (P v) := by rw [hP, hP, hq, ← map_sub, hr]
  have hDP (v) : D (P v) = 0 := by rw [hP, hDr, map_sub, hDq, sub_self]
  have hqP (v) : q (P v) = 0 := hq0 _ (hDP v)
  have hPP (v) : P (P v) = P v := by rw [hP (P v), hqP, sub_zero, hP, hrr]
  have hPq (v) : P (q v) = 0 := by rw [hP, hqq, sub_self, map_zero]
  have hPD (v) : P (D v) = 0 := by rw [hP, hqD, sub_zero, hr0 _ ⟨v, rfl⟩]
  -- the inverse of the differential from its image to the complement of its kernel
  have hmem (v) : (LinearMap.id - q - P : Module.End K V) v ∈ LinearMap.range D := hrv (v - q v)
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have hs' (x) : D (s x) = x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  let h : Module.End K V := q ∘ₗ s ∘ₗ (LinearMap.id - q - P : Module.End K V).codRestrict _ hmem
  have hh {u v} (e : D u = v - q v - P v) : h v = q u :=
    sub_eq_zero.1 ((map_sub q _ _).symm.trans (hq0 (s ⟨_, hmem v⟩ - u) (by
      rw [LinearMap.mem_ker, map_sub, hs', e]
      exact sub_self _)))
  have hex (v) : ∃ u, D u = v - q v - P v ∧ h v = q u := (hmem v).imp fun u hu => ⟨hu, hh hu⟩
  have h0 {v} (e : v - q v - P v = 0) : h v = 0 :=
    (hh ((map_zero D).trans e.symm)).trans (map_zero q)
  refine ⟨P, h, hPτ, fun g v => ?_, hPP, fun v => h0 ?_, fun v => ?_, fun v => ?_, hDP, hPD,
    fun v => ?_⟩
  · obtain ⟨u, hu, e⟩ := hex v
    have e' : D ((c g : K)⁻¹ • τ g u) = τ g v - q (τ g v) - P (τ g v) := by
      rw [← hc', hu, map_sub, map_sub, hq, hPτ]
    rw [e, hh e', map_smul, hq]
  · rw [hqP, hPP, sub_zero, sub_self]
  · obtain ⟨u, -, e⟩ := hex v
    rw [e, hPq]
  · obtain ⟨u, -, e⟩ := hex v
    exact e ▸ h0 (by rw [hqq, hPq, sub_zero, sub_self])
  · obtain ⟨u, hu, e⟩ := hex v
    have e' : D v = D v - q (D v) - P (D v) := by rw [hqD, hPD, sub_zero, sub_zero]
    rw [e, hh e', hDq, hu, sub_sub, add_assoc, sub_add_cancel]

/-- If the homology is finite-dimensional, then there is an equivariant contraction onto a finite
sum of characters. -/
theorem exists_equivariant_contraction (hτ : ⨆ χ, weightVectors τ χ = ⊤) {D : Module.End K V}
    (hD : ∀ v, D (D v) = 0) (c : Γ →* Kˣ) (hc : ∀ g v, D (τ g v) = (c g : K) • τ g (D v))
    {E : Submodule K V} [FiniteDimensional K E] (hE : ∀ v, D v = 0 → ∃ e ∈ E, ∃ u, v = e + D u) :
    ∃ (m : ℕ) (χ : Fin m → Γ →* Kˣ) (i : (Fin m → K) →ₗ[K] V) (p : V →ₗ[K] Fin m → K)
      (h : Module.End K V), (∀ g j, τ g (i (Pi.single j 1)) = (χ j g : K) • i (Pi.single j 1)) ∧
      (∀ g v j, p (τ g v) j = (χ j g : K) * p v j) ∧
      (∀ g v, h (τ g v) = (c g : K)⁻¹ • τ g (h v)) ∧ (∀ x, p (i x) = x) ∧ (∀ x, h (i x) = 0) ∧
      (∀ v, p (h v) = 0) ∧ (∀ v, h (h v) = 0) ∧ (∀ x, D (i x) = 0) ∧
      ∀ v, D (h v) + h (D v) + i (p v) = v := by
  obtain ⟨P, h, hPτ, hh, hPP, hhP, hPh, hhh, hDP, hPD, hDh⟩ :=
    exists_equivariant_homotopy hτ hD c hc
  have : FiniteDimensional K (LinearMap.range P) := by
    refine Submodule.finiteDimensional_of_le (S₂ := E.map P) ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨e, he, u, h⟩ := hE (P v) (hDP v)
    exact ⟨e, he, by rw [← hPP v, h, map_add, hPD, add_zero]⟩
  let S : Set (LinearMap.range P) := {x | ∃ χ, x.1 ∈ weightVectors τ χ}
  have hS : ⊤ ≤ Submodule.span K S := by
    rw [← P.range_rangeRestrict, LinearMap.range_eq_map P.rangeRestrict, ← hτ, Submodule.map_iSup]
    exact iSup_le fun χ => Submodule.map_le_iff_le_comap.2 fun v hv =>
      Submodule.subset_span ⟨χ, map_mem_weightVectors P hPτ hv⟩
  let b₀ := Basis.ofSpan hS
  have := FiniteDimensional.fintypeBasisIndex b₀
  let b := b₀.reindex (Fintype.equivFin _)
  have hb (j) : ∃ χ, (b j).1 ∈ weightVectors τ χ :=
    Basis.ofSpan_subset hS ⟨_, (b₀.reindex_apply _ j).symm⟩
  choose χ hχ using hb
  let i := (LinearMap.range P).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let p := b.equivFun.toLinearMap ∘ₗ P.rangeRestrict
  have hip (v) : i (p v) = P v := congrArg Subtype.val (b.equivFun.symm_apply_apply _)
  have hPi (x) : P (i x) = i x := by
    obtain ⟨v, hv⟩ := (b.equivFun.symm x).2
    exact (congrArg P hv.symm).trans ((hPP v).trans hv)
  have hpi (x) : p (i x) = x := b.equivFun.eq_symm_apply.1 (Subtype.ext (hPi x))
  have hτi (g) (x : Fin _ → K) : τ g (i x) = i fun j => χ j g * x j := by
    have hix (x) : i x = ∑ j, x j • (b j).1 :=
      (congrArg Subtype.val (b.equivFun_symm_apply x)).trans (by simp)
    simp only [hix, map_sum, map_smul, hχ _ g, smul_smul, mul_comm]
  refine ⟨_, fun j => (χ j).toHomUnits, i, p, h, fun g j => ?_, fun g v j => ?_, hh, hpi,
    fun x => ?_, fun v => ?_, hhh, fun x => ?_, fun v => ?_⟩
  · rw [hτi, ← map_smul]
    congr 1
    ext k
    obtain rfl | h := eq_or_ne k j <;> simp [*]
  · refine congrFun (?_ : p (τ g v) = fun j => χ j g * p v j) j
    rw [← hpi fun j => χ j g * p v j, ← hτi, hip, ← hPτ]
    exact congrArg b.equivFun (Subtype.ext (hPP _).symm)
  · rw [← hPi, hhP]
  · exact (congrArg b.equivFun (Subtype.ext (hPh v))).trans (map_zero _)
  · rw [← hPi, hDP]
  · rw [hip, hDh]

end FurtherNotions.OblomkovRozansky
