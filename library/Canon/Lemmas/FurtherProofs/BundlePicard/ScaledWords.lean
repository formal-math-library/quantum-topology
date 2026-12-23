/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.ConjugateVectors
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.FurtherProofs.BundlePicard.NearLoops
import Canon.Lemmas.FurtherProofs.BundlePicard.WordCharacter

/-!
# Scaled words

A character of words is trivial at a word that has no pole if all letters are scaled by a parameter.
A word whose letters are sums of small functions and others is the product of the two words of the
parts, up to a loop without pole.

## Main definitions

* `HopfAlgebra.CellDatum.inverseWord`: the word with the inverse product.
* `HopfAlgebra.CellDatum.regularAway`: the functions with poles at one point only.

## Main results

* `HopfAlgebra.CellDatum.exists_word_mul_mem_range`: words with small letters.
* `HopfAlgebra.CellDatum.IsWordCharacter.eq_one_of_scale`: **scaled words.**
* `HopfAlgebra.CellDatum.IsWordCharacter.restrict`: characters at one point.
-/

noncomputable section

open HopfAlgebra TensorProduct
open AlgebraicGeometry (ArcGroup evalAlgHom exists_pointsMap_eval_mem_range)
open LaurentSeries
open scoped Polynomial

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace LaurentSeries

/-- The order of the expansion of a function with parameters. -/
theorem le_orderTop_expand {A : Type} [CommRing A] [Algebra ℂ A] (e : A →ₐ[ℂ] LaurentSeries ℂ)
    {R : Type} [CommRing R] [Algebra ℂ R] (r : R) {a : A} {n : ℤ} (ha : e a ∈ degreeGE n) :
    (n : WithTop ℤ) ≤ (expand e R (r ⊗ₜ a)).orderTop := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun m hm => ?_
  rw [expand_tmul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_mapCoeffAlgHom,
    ha m (WithTop.coe_lt_coe.1 hm), map_zero, smul_zero]

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y)

/-- The inverse of a word: its letters in the opposite order with the opposite sign. -/
def inverseWord {A : Type} [Neg A] (w : List (ι × A)) : List (ι × A) :=
  (w.map (Prod.map id Neg.neg)).reverse

/-- The inverse of a word under an additive map. -/
theorem map_inverseWord {A B : Type} [Neg A] [Neg B] {g : A → B} (hg : ∀ a, g (-a) = -g a)
    (w : List (ι × A)) :
    (inverseWord w).map (Prod.map id g) = inverseWord (w.map (Prod.map id g)) := by
  simp only [inverseWord, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun q _ => Prod.ext rfl (hg q.2)

/-- The letters of the inverse of a word. -/
theorem mem_inverseWord {A : Type} [Neg A] {w : List (ι × A)} {q : ι × A} :
    q ∈ inverseWord w ↔ ∃ p ∈ w, (p.1, -p.2) = q := by
  simp only [inverseWord, List.mem_reverse, List.mem_map]
  rfl

/-- The product of the inverse of a word. -/
theorem word_inverseWord {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R)) :
    D.word (inverseWord w) = (D.word w)⁻¹ := by
  rw [inverseWord, word, word, List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
  simp only [Function.comp_def, x_inv, Prod.map_fst, Prod.map_snd, id]

section

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Words whose letters have no pole. -/
theorem word_mem_range {w : List (ι × LaurentSeries R)} (h : ∀ q ∈ w, 0 ≤ q.2.orderTop) :
    D.word w ∈ (ArcGroup.toLoopGroup ℂ H R).range := by
  refine list_prod_mem fun g hg => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
  obtain ⟨f, hf⟩ := exists_ofPowerSeriesAlgHom_eq (k := ℂ) (h q hq)
  refine ⟨D.x q.1 f, ?_⟩
  rw [ArcGroup.toLoopGroup, map_x]
  exact congrArg (D.x q.1) hf

variable [Algebra.FiniteType ℂ H]

/-- A word whose letters are split into a small part and another one is the product of the words of
the parts, up to a loop without pole. -/
theorem exists_word_mul_mem_range {A : Type} [AddCommGroup A] (w : List (ι × A))
    {f : A → LaurentSeries R} (hf : ∀ a b, f (a - b) = f a - f b) :
    ∃ n : ℤ, ∀ σ : A → A, ((∀ a, (n : WithTop ℤ) ≤ (f (σ a)).orderTop) ∨
        ∀ a, (n : WithTop ℤ) ≤ (f (a - σ a)).orderTop) →
      D.word (w.map (Prod.map id f)) * ((D.word (w.map (Prod.map id fun a => f (a - σ a))))⁻¹ *
        (D.word (w.map (Prod.map id fun a => f (σ a))))⁻¹) ∈
          (ArcGroup.toLoopGroup ℂ H R).range := by
  let P (g : A → MvPolynomial A (LaurentSeries R)) := D.word (w.map (Prod.map id g))
  have hP (g : A → MvPolynomial A (LaurentSeries R)) (y : A → LaurentSeries R) :
      pointsMap ℂ H (evalAlgHom ℂ y) (P g) =
        D.word (w.map (Prod.map id fun a => MvPolynomial.eval y (g a))) := by
    rw [map_word, List.map_map]
    rfl
  let p₀ := P fun a => MvPolynomial.C (f a)
  let p₁ := P MvPolynomial.X
  let p₂ := P fun a => MvPolynomial.C (f a) - MvPolynomial.X a
  have h₀ (y : A → LaurentSeries R) : pointsMap ℂ H (evalAlgHom ℂ y) p₀ =
      D.word (w.map (Prod.map id f)) := by
    simp only [p₀, hP, MvPolynomial.eval_C]
  have h₁ (y : A → LaurentSeries R) : pointsMap ℂ H (evalAlgHom ℂ y) p₁ =
      D.word (w.map (Prod.map id y)) := by
    simp only [p₁, hP, MvPolynomial.eval_X]
  have h₂ (y : A → LaurentSeries R) : pointsMap ℂ H (evalAlgHom ℂ y) p₂ =
      D.word (w.map (Prod.map id fun a => f a - y a)) := by
    simp only [p₂, hP, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have h : D.word (w.map (Prod.map id (0 : A → LaurentSeries R))) = 1 := by
    rw [word, List.map_map]
    exact List.prod_eq_one fun g hg => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
      exact D.x_zero q.1
  have h' : D.word (w.map (Prod.map id fun a => f a - (0 : A → LaurentSeries R) a)) =
      D.word (w.map (Prod.map id f)) := by
    simp only [Pi.zero_apply, sub_zero]
  obtain ⟨m, hm⟩ := exists_pointsMap_eval_mem_range (p := p₀ * (p₂⁻¹ * p₁⁻¹)) (by
    rw [map_mul, map_mul, map_inv, map_inv, h₀, h₁, h₂, h, h', inv_one, mul_one, mul_inv_cancel]
    exact one_mem _)
  obtain ⟨n, hn⟩ := exists_pointsMap_eval_mem_range (p := p₀ * (p₁⁻¹ * p₂⁻¹)) (by
    rw [map_mul, map_mul, map_inv, map_inv, h₀, h₁, h₂, h, h', inv_one, one_mul, mul_inv_cancel]
    exact one_mem _)
  simp only [map_mul, map_inv, h₀, h₁, h₂] at hm hn
  refine ⟨max m n, fun σ hσ => ?_⟩
  rcases hσ with hσ | hσ
  · simpa only [hf] using
      hm (fun a => f (σ a)) fun a => (WithTop.coe_le_coe.2 (le_max_left m n)).trans (hσ a)
  · simpa only [hf, sub_sub_cancel] using
      hn (fun a => f (a - σ a)) fun a => (WithTop.coe_le_coe.2 (le_max_right m n)).trans (hσ a)

end

variable {D} {A S : Type} [CommRing A] [Algebra ℂ A] {ε : S → A →ₐ[ℂ] LaurentSeries ℂ}
  {φ : List (ι × A) → ℂˣ}

/-- A character is trivial at a word that has no pole after scaling. -/
theorem IsWordCharacter.eq_one_of_scale (hφ : D.IsWordCharacter ε φ) {w : List (ι × A)}
    (hw : D.IsRegularWord (fun s => expand (ε s) ℂ[X])
      (w.map (Prod.map id fun a => (Polynomial.X : ℂ[X]) ⊗ₜ[ℂ] a))) : φ w = 1 := by
  obtain ⟨u, hu⟩ := hφ.exists_unit hw
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have h (r : ℂ) : (φ (w.map (Prod.map id fun a => r • a)) : ℂ) = c := by
    have h1 := hu (Polynomial.aeval r)
    rw [← hc, Polynomial.aeval_C, List.map_map] at h1
    refine Eq.trans (congrArg (fun v => (φ v : ℂ)) (List.map_congr_left fun q _ => ?_)) h1
    exact Prod.ext rfl (by simp [evalParam])
  have h0 := h 0
  rw [hφ.map_zero fun p hp => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact zero_smul ℂ q.2] at h0
  refine Units.ext ((congrArg (fun v => (φ v : ℂ)) ?_).trans ((h 1).trans h0.symm))
  exact (List.map_id w).symm.trans
    (List.map_congr_left fun q _ => Prod.ext rfl (one_smul ℂ q.2).symm)

variable (ε) in
/-- The functions without pole off the point `s`. -/
def regularAway (s : S) : Subalgebra ℂ A where
  carrier := {a | ∀ s', s' ≠ s → ε s' a ∈ degreeGE 0}
  mul_mem' h h' s' hs' := by
    rw [map_mul]
    exact mul_mem_degreeGE (h s' hs') (h' s' hs')
  add_mem' h h' s' hs' := by
    rw [map_add]
    exact add_mem (h s' hs') (h' s' hs')
  algebraMap_mem' c s' _ := by
    rw [AlgHom.commutes]
    exact algebraMap_mem_degreeGE c

/-- Words over functions with poles at one point only. -/
theorem isRegularWord_map {R B C : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C] {η : S → C →ₐ[ℂ] LaurentSeries R} (s : S) {ψ : B →ₐ[ℂ] C}
    (hψ : ∀ s', s' ≠ s → ∀ b, 0 ≤ (η s' (ψ b)).orderTop) {w : List (ι × B)}
    (hw : D.IsRegularWord (fun _ : Unit => (η s).comp ψ) w) :
    D.IsRegularWord η (w.map (Prod.map id ψ)) := fun s' => by
  by_cases hs' : s' = s
  · subst hs'
    rw [← map_word, pointsMap_pointsMap]
    exact hw ()
  · rw [map_word, List.map_map]
    refine D.word_mem_range fun q hq => ?_
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
    exact hψ s' hs' q'.2

/-- The restriction of a character to the functions with one pole. -/
theorem IsWordCharacter.restrict (hφ : D.IsWordCharacter ε φ) (s : S) :
    D.IsWordCharacter (fun _ : Unit => (ε s).comp (regularAway ε s).val)
      fun w => φ (w.map (Prod.map id (regularAway ε s).val)) where
  map_append {w w'} h h' := by
    have hε (s') (hs' : s' ≠ s) (b : regularAway ε s) : 0 ≤ (ε s' b).orderTop :=
      HahnSeries.le_orderTop_iff_forall.2 fun k hk => b.2 s' hs' k (WithTop.coe_lt_coe.1 hk)
    rw [List.map_append]
    exact hφ.map_append (isRegularWord_map s hε h) (isRegularWord_map s hε h')
  map_zero h := hφ.map_zero fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (congrArg Subtype.val (h q hq) : _)
  exists_unit {R} _ _ {w} h := by
    let ψ := Algebra.TensorProduct.map (AlgHom.id ℂ R) (regularAway ε s).val
    have hψ (s') (hs' : s' ≠ s) (b) : 0 ≤ (expand (ε s') R (ψ b)).orderTop := by
      induction b with
      | zero => simp
      | add b c hb hc =>
        rw [map_add, map_add]
        exact (le_min hb hc).trans HahnSeries.min_orderTop_le_orderTop_add
      | tmul r b => exact le_orderTop_expand _ r (b.2 s' hs')
    have : @IsScalarTower ℂ ℂ (LaurentSeries R) _ Algebra.toSMul Algebra.toSMul :=
      .of_algebraMap_eq fun _ => rfl
    have hs : expand ((ε s).comp (regularAway ε s).val) R = (expand (ε s) R).comp ψ :=
      Algebra.TensorProduct.ext' fun r b => by
        rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, expand_tmul, expand_tmul]
        rfl
    rw [hs] at h
    obtain ⟨u, hu⟩ := hφ.exists_unit (isRegularWord_map s hψ h)
    refine ⟨u, fun y => (congrArg (fun v => (φ v : ℂ)) ?_).trans (hu y)⟩
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun q _ => Prod.ext rfl ?_
    have h1 : (regularAway ε s).val.comp (evalParam _ y) = (evalParam A y).comp ψ :=
      Algebra.TensorProduct.ext' fun r b => by simp [evalParam, ψ]
    exact DFunLike.congr_fun h1 q.2

end HopfAlgebra.CellDatum
