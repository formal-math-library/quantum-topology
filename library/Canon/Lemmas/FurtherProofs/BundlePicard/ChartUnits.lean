/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundlePicard.WordApproximation

/-!
# Cocycles of words with trivial character

If the character of a cocycle of words at the point outside the first chart is trivial, then its
units depend on the point of the group over the first chart alone, and this dependence is a
character.

## Main results

* `HopfAlgebra.CellDatum.WordCocycle.exists_monoidHom`: **the character of the first chart.**
-/

noncomputable section

open HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LaurentSeries
open scoped Polynomial

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {C : TwoChartCurve ℂ}

/-- The letters zero do not change the product of a word. -/
theorem carries_nil_of_eq_zero {w : List (ι × ℂ ⊗[ℂ] C.A)} (h : ∀ p ∈ w, p.2 = 0) :
    C.Carries 1 1 (D.word w) (D.word []) := by
  rw [TwoChartCurve.Carries, map_one, map_one, mul_one, one_mul, D.word_eq_one h]
  rfl

namespace WordCocycle

variable (τ : D.WordCocycle C)
  (hτ : ∀ (v : List (ι × C.A)) (δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)),
    C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word []) → τ.unit (paramWord 1 v) [] 1 δ = 1)

include hτ in
/-- Words that differ by a point over the second chart. -/
theorem unit_one_eq_one {w w' : List (ι × ℂ ⊗[ℂ] C.A)} {δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)}
    (h : C.Carries 1 δ (D.word w) (D.word w')) : τ.unit w w' 1 δ = 1 := by
  rw [← paramWord_map_lid w, ← paramWord_map_lid w'] at h ⊢
  obtain ⟨h1, h2⟩ := τ.unit_eq_unit_nil h
  rw [h2, hτ _ _ h1]

include hτ in
/-- The unit does not depend on the first word and the point over the second chart. -/
theorem unit_eq_of_carries {v v' w : List (ι × ℂ ⊗[ℂ] C.A)} {γ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)}
    {δ δ' : Points ℂ H (ℂ ⊗[ℂ] C.A₁)} (h : C.Carries γ δ (D.word v) (D.word w))
    (h' : C.Carries γ δ' (D.word v') (D.word w)) : τ.unit v w γ δ = τ.unit v' w γ δ' := by
  have h1 := h.mul h'.inv
  rw [mul_inv_cancel] at h1
  have h2 := τ.unit_mul_unit h1 h'
  rw [τ.unit_one_eq_one hτ h1, one_mul, one_mul, inv_mul_cancel_right] at h2
  exact h2.symm

variable [Module.Finite ℤ X] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

include hD in
/-- Points over the first chart are words over the function field. -/
theorem exists_word_eq_pointsMap (γ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)) (R : Type) [CommRing R]
    [Algebra ℂ R] : ∃ w : List (ι × R ⊗[ℂ] FractionRing C.A),
      pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R)
        ((IsScalarTower.toAlgHom ℂ C.A (FractionRing C.A)).comp C.i₀))
          (paramMap H C.A₀ (Algebra.ofId ℂ R) γ) = D.word w := by
  let j := (IsScalarTower.toAlgHom ℂ C.A (FractionRing C.A)).comp C.i₀
  obtain ⟨w, hw⟩ := D.exists_word_eq (γ := pointsMap ℂ H
    (j.comp (Algebra.TensorProduct.lid ℂ C.A₀).toAlgHom) γ)
    (D.elementary_eq_top hD (FractionRing C.A) ▸ Subgroup.mem_top _)
  let i : FractionRing C.A →ₐ[ℂ] R ⊗[ℂ] FractionRing C.A := Algebra.TensorProduct.includeRight
  refine ⟨w.map (Prod.map id i), ?_⟩
  rw [← map_word, hw, pointsMap_pointsMap_apply, pointsMap_pointsMap_apply]
  refine congrArg (fun f => pointsMap ℂ H f γ) (Algebra.TensorProduct.ext' fun r a => ?_)
  change Algebra.ofId ℂ R r ⊗ₜ[ℂ] j a = (1 : R) ⊗ₜ[ℂ] j (r • a)
  rw [map_smul, ← TensorProduct.smul_tmul, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

variable [Algebra.FiniteType ℂ H] (E : C.Disc)

include hτ hD E in
/-- The unit depends on the point over the first chart alone. -/
theorem unit_eq_unit_of_carries {v v' w : List (ι × ℂ ⊗[ℂ] C.A)} {γ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)}
    {δ δ' : Points ℂ H (ℂ ⊗[ℂ] C.A₁)} (h : C.Carries γ δ (D.word v) (D.word w))
    (h' : C.Carries γ δ' (D.word v') (D.word [])) : τ.unit v w γ δ = τ.unit v' [] γ δ' := by
  have hj (a : ℂ) : (Polynomial.aeval a).comp (Algebra.ofId ℂ ℂ[X]) = AlgHom.id ℂ ℂ :=
    Subsingleton.elim _ _
  have hX (a : ℂ) (v : List (ι × C.A)) :
      mapWord C.A (Polynomial.aeval a) (paramWord Polynomial.X v) = paramWord a v := by
    rw [mapWord_paramWord, Polynomial.aeval_X]
  obtain ⟨u, hu⟩ := exists_word_eq_pointsMap hD γ ℂ[X]
  obtain ⟨p, κ, hp⟩ := E.exists_carries hu
    (paramWord Polynomial.X (w.map (Prod.map id (Algebra.TensorProduct.lid ℂ C.A))))
  have h1 := τ.unit_mapWord_aeval hp 1 0
  have h2 (a : ℂ) := hp.map (Polynomial.aeval a : ℂ[X] →ₐ[ℂ] ℂ)
  simp only [paramMap_paramMap, hj, paramMap_id, hX, paramWord_map_lid] at h1
  simp only [map_word, paramMap_paramMap, hj, paramMap_id] at h2
  have h3 := h2 1
  have h4 := h2 0
  change C.Carries γ _ (D.word (mapWord C.A _ p)) (D.word (mapWord C.A _ (paramWord _ _))) at h3 h4
  rw [hX, paramWord_map_lid] at h3
  rw [hX] at h4
  have h5 : ∀ q ∈ paramWord (0 : ℂ) (w.map (Prod.map id (Algebra.TensorProduct.lid ℂ C.A))),
      q.2 = 0 := fun q => eq_zero_of_mem_paramWord_zero
  have h6 := carries_nil_of_eq_zero (D := D) h5
  have h7 := τ.unit_mul_unit h4 h6
  rw [τ.unit_zero h5 fun _ h => absurd h List.not_mem_nil] at h7
  simp only [mul_one] at h7
  have h8 := h4.mul h6
  simp only [mul_one] at h8
  rw [τ.unit_eq_of_carries hτ h h3, h1, h7, τ.unit_eq_of_carries hτ h8 h']

include hτ hD E in
/-- **The character of the points over the first chart** of a cocycle of words. -/
theorem exists_monoidHom : ∃ l : Points ℂ H C.A₀ →* ℂˣ,
    (∀ {w w' : List (ι × ℂ ⊗[ℂ] C.A)} {u₀ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)}
      {u₁ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)}, C.Carries u₀ u₁ (D.word w) (D.word w') →
        τ.unit w w' u₀ u₁ = l (pointsMap ℂ H (Algebra.TensorProduct.lid ℂ C.A₀).toAlgHom u₀)) ∧
    ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] FractionRing C.A))
      (γ : Points ℂ H (R ⊗[ℂ] C.A₀)),
      pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R)
        ((IsScalarTower.toAlgHom ℂ C.A (FractionRing C.A)).comp C.i₀)) γ = D.word w →
      ∃ u : Rˣ, ∀ y : R →ₐ[ℂ] ℂ, (l (pointsMap ℂ H (evalParam C.A₀ y) γ) : ℂ) = y u := by
  have hex (γ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)) (w : List (ι × ℂ ⊗[ℂ] C.A)) :
      ∃ (v : List (ι × ℂ ⊗[ℂ] C.A)) (δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)),
        C.Carries γ δ (D.word v) (D.word w) := by
    obtain ⟨u, hu⟩ := exists_word_eq_pointsMap hD γ ℂ
    rw [Subsingleton.elim (Algebra.ofId ℂ ℂ) (AlgHom.id ℂ ℂ), paramMap_id] at hu
    exact E.exists_carries hu w
  choose v δ hv using fun γ => hex γ []
  let l₀ : Points ℂ H (ℂ ⊗[ℂ] C.A₀) →* ℂˣ := MonoidHom.mk' (fun γ => τ.unit (v γ) [] γ (δ γ))
    fun γ γ' => by
      obtain ⟨w, κ, hw⟩ := hex γ (v γ')
      rw [← τ.unit_eq_unit_of_carries hτ hD E hw (hv γ), τ.unit_mul_unit hw (hv γ')]
      exact (τ.unit_eq_of_carries hτ (hw.mul (hv γ')) (hv (γ * γ'))).symm
  have hl₀ {w w' : List (ι × ℂ ⊗[ℂ] C.A)} {u₀ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)}
      {u₁ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)} (h : C.Carries u₀ u₁ (D.word w) (D.word w')) :
      τ.unit w w' u₀ u₁ = l₀ u₀ :=
    τ.unit_eq_unit_of_carries hτ hD E h (hv u₀)
  let j := (Algebra.TensorProduct.lid ℂ C.A₀).symm.toAlgHom
  have hj (γ : Points ℂ H (ℂ ⊗[ℂ] C.A₀)) :
      pointsMap ℂ H j (pointsMap ℂ H (Algebra.TensorProduct.lid ℂ C.A₀).toAlgHom γ) = γ := by
    rw [pointsMap_pointsMap_apply, show j.comp (Algebra.TensorProduct.lid ℂ C.A₀).toAlgHom =
      AlgHom.id ℂ _ from AlgHom.ext (Algebra.TensorProduct.lid ℂ C.A₀).symm_apply_apply]
    rfl
  refine ⟨l₀.comp (pointsMap ℂ H j), fun h => ?_, fun {R} _ _ w γ h => ?_⟩
  · rw [MonoidHom.comp_apply, hj]
    exact hl₀ h
  · obtain ⟨p, κ, hp⟩ := E.exists_carries h []
    refine ⟨τ.unit p [] γ κ, fun y => ?_⟩
    have h1 := hp.map y
    rw [map_word, map_word] at h1
    rw [evalParam, ← pointsMap_pointsMap_apply, MonoidHom.comp_apply, hj]
    rw [← hl₀ h1]
    exact (congrArg Units.val (τ.map_unit y hp)).symm

end WordCocycle

end HopfAlgebra.CellDatum
