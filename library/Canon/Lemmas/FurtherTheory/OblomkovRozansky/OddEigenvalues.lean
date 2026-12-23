/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FixedPointFibre

/-!
# Odd vectors at a fixed point

At a fixed point where the differentials vanish, the eigenvalues on odd vectors are an invariant of
the homotopy class of an equivariant factorization.

## Main results

* `FurtherTheory.isEmpty_iso_of_odd`: a scalar action on odd vectors is kept.
* `FurtherTheory.KoszulPresentation.rep_odd`: the action on the odd vectors of a Koszul matrix.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- If an element that fixes a point acts by a scalar on the odd vectors of one factorization and by
two numbers on those of another, then the two are not isomorphic up to homotopy. -/
theorem isEmpty_iso_of_odd {X Y : MixedFactorization S F} {z : S.Point}
    (hX : X.diff ∅ z = 0) (hY : Y.diff ∅ z = 0) {s : StrongGroup G n ℓ}
    (hs : strongIncl G n ℓ s • z = z) {c : ℂ}
    (hc : ∀ v, X.sign v = -v → X.rep (strongIncl G n ℓ s) v = c • v)
    {w : Fin 2 → Y.carrier} {d : Fin 2 → ℂ} (hw : ∀ i, w i ≠ 0) (hodd : ∀ i, Y.sign (w i) = -w i)
    (hd : ∀ i, Y.rep (strongIncl G n ℓ s) (w i) = d i • w i) (hne : d 0 ≠ d 1) :
    IsEmpty ((Quotient.functor (homotopic (S := S) (F := F))).obj X ≅
      (Quotient.functor homotopic).obj Y) := by
  refine ⟨fun i => hne ?_⟩
  obtain ⟨φ, hφs, hφ⟩ := exists_equiv_of_iso i hX hY
  have key : ∀ i, d i = c := fun i => by
    obtain ⟨v, hv⟩ := φ.surjective (w i)
    have h := hφ s hs v
    rw [hc v (φ.injective (by rw [hφs, hv, hodd, map_neg, hv])), map_smul, hv, hd] at h
    exact (smul_left_injective ℂ (hw i) h).symm
  rw [key, key]

/-- The odd vectors of a Koszul matrix, where the products of oddly many generators have one
weight. -/
theorem KoszulPresentation.rep_odd {ι : Type} [Fintype ι] [LinearOrder ι] {a b : ι → S.Point → ℂ}
    {χ : ι → StrongGroup G n ℓ → ℂˣ} {X : MixedFactorization S F}
    (P : KoszulPresentation a b (weightAction χ) X) {s : StrongGroup G n ℓ} {c : ℂ}
    (hc : ∀ A : Finset ι, ¬ Even A.card → ∏ k ∈ A, (χ k s : ℂ)⁻¹ = c) {v : X.carrier}
    (hv : X.sign v = -v) : X.rep (strongIncl G n ℓ s) v = c • v := by
  obtain ⟨e, -, he, hsign, -⟩ := P.exists_basis ∅
  refine e.repr.injective (Finsupp.ext fun A => ?_)
  have h1 : e.coord A ∘ₗ X.rep (strongIncl G n ℓ s) = (∏ k ∈ A, (χ k s : ℂ)⁻¹) • e.coord A :=
    e.ext fun B => by
      rcases eq_or_ne B A with rfl | hB
      · simp [he, strongProj_strongIncl]
      · simp [he, hB]
  have h2 : e.repr (X.rep (strongIncl G n ℓ s) v) A = (∏ k ∈ A, (χ k s : ℂ)⁻¹) * e.repr v A :=
    LinearMap.congr_fun h1 v
  rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hA : Even A.card
  · have h3 : e.coord A ∘ₗ X.sign = e.coord A := e.ext fun B => by
      rcases eq_or_ne B A with rfl | hB
      · simp [hsign, hA.neg_one_pow]
      · simp [hsign, hB]
    have h4 : e.repr (X.sign v) A = e.repr v A := LinearMap.congr_fun h3 v
    rw [hv, map_neg, Finsupp.neg_apply] at h4
    rw [show e.repr v A = 0 by linear_combination (-1 / 2 : ℂ) * h4, mul_zero, mul_zero]
  · rw [hc A hA]

end FurtherTheory
