/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.OppositeWord
import Canon.Lemmas.FurtherProofs.BasicBundle.TransitionFactor
import Canon.Lemmas.FurtherProofs.BundlePicard.LineFrames
import Canon.Lemmas.FurtherProofs.BundlePicard.ScaledWords

/-!
# The character of a cocycle of words

Let `τ` be a cocycle of words on a curve and `x` the point that the first chart misses.  A word
whose product has no pole at `x` glues the trivial bundle, and the unit of `τ` that compares it with
the empty word is a character of these words.  The unit of two words that differ by a point over the
second chart is a value of this character.

## Main definitions

* `HopfAlgebra.CellDatum.paramWord`: a word whose letters are multiplied by a parameter.

## Main results

* `HopfAlgebra.CellDatum.WordCocycle.exists_isWordCharacter`: **the character.**
* `HopfAlgebra.CellDatum.WordCocycle.unit_eq_unit_nil`: units of words that differ by a point over
  the second chart.
-/

noncomputable section

open HopfAlgebra TensorProduct
open AlgebraicGeometry (ArcGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open LaurentSeries
open scoped Polynomial

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] {u₀ : Points k H (R ⊗[k] C.A₀)} {u₁ v₁ : Points k H (R ⊗[k] C.A₁)}
  {g g' : Points k H (R ⊗[k] C.A)}

/-- The inverse points carry the bundles in the other direction. -/
theorem Carries.inv (h : C.Carries u₀ u₁ g g') : C.Carries u₀⁻¹ u₁⁻¹ g' g := by
  rw [Carries, map_inv, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]

/-- The point over the second chart is determined by that over the first one. -/
theorem Carries.unique (h : C.Carries u₀ u₁ g g') (h' : C.Carries u₀ v₁ g g') : u₁ = v₁ :=
  pointsMap_injective (φ := (C.res₁ R).restrictScalars k) (C.res₁_injective R)
    (mul_left_cancel (Eq.trans (show g * _ = _ from h) (Eq.symm h')))

end ClassicalLanglands.Picard.TwoChartCurve

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]

section Words

variable {A R R' : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [CommRing R']
  [Algebra ℂ R']

/-- The word whose letters are those of `v`, multiplied by the parameter `r`. -/
def paramWord (r : R) (v : List (ι × A)) : List (ι × R ⊗[ℂ] A) :=
  v.map (Prod.map id fun a => r ⊗ₜ[ℂ] a)

theorem paramWord_append (r : R) (v v' : List (ι × A)) :
    paramWord r (v ++ v') = paramWord r v ++ paramWord r v' :=
  List.map_append

theorem mapWord_append (f : R →ₐ[ℂ] R') (w w' : List (ι × R ⊗[ℂ] A)) :
    mapWord A f (w ++ w') = mapWord A f w ++ mapWord A f w' :=
  List.map_append

/-- Change of parameters in a word with one parameter. -/
theorem mapWord_paramWord (f : R →ₐ[ℂ] R') (r : R) (v : List (ι × A)) :
    mapWord A f (paramWord r v) = paramWord (f r) v := by
  rw [mapWord, paramWord, paramWord, List.map_map]
  exact List.map_congr_left fun q _ => Prod.ext rfl (Algebra.TensorProduct.map_tmul ..)

theorem eq_zero_of_mem_paramWord_zero {v : List (ι × A)} {p : ι × R ⊗[ℂ] A}
    (hp : p ∈ paramWord (0 : R) v) : p.2 = 0 := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  exact TensorProduct.zero_tmul _ q.2

theorem paramWord_inverseWord (r : R) (v : List (ι × A)) :
    paramWord r (inverseWord v) = inverseWord (paramWord r v) :=
  map_inverseWord (fun a => TensorProduct.tmul_neg r a) v

/-- The values of a word at a point of the parameters. -/
theorem mapWord_eq_paramWord (y : R →ₐ[ℂ] ℂ) (w : List (ι × R ⊗[ℂ] A)) :
    mapWord A y w = paramWord 1 (w.map (Prod.map id (evalParam A y))) := by
  rw [mapWord, paramWord, List.map_map]
  exact List.map_congr_left fun q _ => Prod.ext rfl
    ((Algebra.TensorProduct.lid ℂ A).symm_apply_apply _).symm

/-- Words over the complex numbers. -/
theorem paramWord_map_lid (w : List (ι × ℂ ⊗[ℂ] A)) :
    paramWord 1 (w.map (Prod.map id (Algebra.TensorProduct.lid ℂ A))) = w := by
  rw [paramWord, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun q _ => Prod.ext rfl
    ((Algebra.TensorProduct.lid ℂ A).symm_apply_apply q.2)

end Words

variable {D : CellDatum ℂ H ι X Y} {C : TwoChartCurve ℂ}

namespace WordCocycle

variable (τ : D.WordCocycle C)

section Parameter

variable {w w' : List (ι × ℂ[X] ⊗[ℂ] C.A)} {u₀ : Points ℂ H (ℂ[X] ⊗[ℂ] C.A₀)}
  {u₁ : Points ℂ H (ℂ[X] ⊗[ℂ] C.A₁)}

/-- The units of words with one parameter on the affine line are constant. -/
theorem unit_mapWord_aeval (h : C.Carries u₀ u₁ (D.word w) (D.word w')) (a b : ℂ) :
    τ.unit (mapWord C.A (Polynomial.aeval a) w) (mapWord C.A (Polynomial.aeval a) w')
        (paramMap H C.A₀ (Polynomial.aeval a) u₀) (paramMap H C.A₁ (Polynomial.aeval a) u₁) =
      τ.unit (mapWord C.A (Polynomial.aeval b) w) (mapWord C.A (Polynomial.aeval b) w')
        (paramMap H C.A₀ (Polynomial.aeval b) u₀) (paramMap H C.A₁ (Polynomial.aeval b) u₁) := by
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (τ.unit w w' u₀ u₁).isUnit
  rw [← τ.map_unit _ h, ← τ.map_unit _ h]
  refine Units.ext ?_
  change Polynomial.aeval a (τ.unit w w' u₀ u₁).val = Polynomial.aeval b (τ.unit w w' u₀ u₁).val
  rw [← hc, Polynomial.aeval_C, Polynomial.aeval_C]

/-- Words with the same product for all values of a parameter that is a factor of all letters. -/
theorem unit_eq_one_of_word_eq (h : D.word w = D.word w')
    (h₀ : ∀ p ∈ mapWord C.A (Polynomial.aeval (0 : ℂ)) w, p.2 = 0)
    (h₀' : ∀ p ∈ mapWord C.A (Polynomial.aeval (0 : ℂ)) w', p.2 = 0) (a : ℂ) :
    τ.unit (mapWord C.A (Polynomial.aeval a) w) (mapWord C.A (Polynomial.aeval a) w') 1 1 = 1 := by
  have h1 := τ.unit_mapWord_aeval (u₀ := 1) (u₁ := 1) (w := w) (w' := w') (by
    rw [TwoChartCurve.Carries, map_one, map_one, mul_one, one_mul, h]) a 0
  simp only [map_one] at h1
  rw [h1]
  exact τ.unit_zero h₀ h₀'

end Parameter

/-- A prefix of two words does not change their unit. -/
theorem unit_append (w v : List (ι × C.A)) {δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)}
    (h : C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word [])) :
    τ.unit (paramWord 1 (w ++ v)) (paramWord 1 w) 1 δ = τ.unit (paramWord 1 v) [] 1 δ := by
  have hj (a : ℂ) : (Polynomial.aeval a).comp (Algebra.ofId ℂ ℂ[X]) = AlgHom.id ℂ ℂ :=
    Subsingleton.elim _ _
  have h1 : C.Carries 1 (paramMap H C.A₁ (Algebra.ofId ℂ ℂ[X]) δ)
      (D.word (paramWord Polynomial.X w ++ paramWord 1 v)) (D.word (paramWord Polynomial.X w)) := by
    have h2 := h.map (Algebra.ofId ℂ ℂ[X])
    rw [map_one, map_word, map_word] at h2
    change C.Carries 1 _ (D.word (mapWord C.A _ (paramWord 1 v))) 1 at h2
    rw [mapWord_paramWord, map_one, TwoChartCurve.Carries, map_one, mul_one] at h2
    rw [TwoChartCurve.Carries, word_append, mul_assoc, h2, mul_one, map_one, one_mul]
  have h2 := τ.unit_mapWord_aeval h1 1 0
  simp only [mapWord_append, mapWord_paramWord, map_one, Polynomial.aeval_X, paramMap_paramMap, hj,
    paramMap_id] at h2
  have h3 := τ.unit_eq_one_of_word_eq (w := paramWord 0 w ++ paramWord Polynomial.X v)
    (w' := paramWord Polynomial.X v) (by
      rw [word_append, D.word_eq_one fun p => eq_zero_of_mem_paramWord_zero, one_mul]) (by
      rw [mapWord_append, mapWord_paramWord, mapWord_paramWord, map_zero, Polynomial.aeval_X]
      exact fun p hp => (List.mem_append.1 hp).elim eq_zero_of_mem_paramWord_zero
        eq_zero_of_mem_paramWord_zero) (by
      rw [mapWord_paramWord, Polynomial.aeval_X]
      exact fun p => eq_zero_of_mem_paramWord_zero) 1
  rw [mapWord_append, mapWord_paramWord, mapWord_paramWord, map_zero, Polynomial.aeval_X] at h3
  have h0 : D.word (paramWord (0 : ℂ) w) = 1 := D.word_eq_one fun p => eq_zero_of_mem_paramWord_zero
  have c₁ : C.Carries 1 1 (D.word (paramWord (0 : ℂ) w ++ paramWord 1 v))
      (D.word (paramWord (1 : ℂ) v)) := by
    rw [TwoChartCurve.Carries, map_one, map_one, mul_one, word_append, h0]
  have c₂ : C.Carries 1 1 (D.word []) (D.word (paramWord (0 : ℂ) w)) := by
    rw [TwoChartCurve.Carries, map_one, map_one, mul_one, h0, one_mul]
    rfl
  have h4 := τ.unit_mul_unit (c₁.mul h) c₂
  rw [← τ.unit_mul_unit c₁ h, h3, τ.unit_zero (fun _ h => absurd h List.not_mem_nil)
    fun p => eq_zero_of_mem_paramWord_zero] at h4
  simp only [one_mul, mul_one] at h4
  rw [paramWord_append, h2, h4]

/-- The unit of two words that differ by a point over the second chart is that of one word without
pole. -/
theorem unit_eq_unit_nil {w w' : List (ι × C.A)} {δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)}
    (h : C.Carries 1 δ (D.word (paramWord (1 : ℂ) w)) (D.word (paramWord 1 w'))) :
    C.Carries 1 δ (D.word (paramWord (1 : ℂ) (inverseWord w' ++ w))) (D.word []) ∧
      τ.unit (paramWord 1 w) (paramWord 1 w') 1 δ =
        τ.unit (paramWord 1 (inverseWord w' ++ w)) [] 1 δ := by
  have h1 : C.Carries 1 δ (D.word (paramWord (1 : ℂ) (inverseWord w' ++ w))) (D.word []) := by
    rw [TwoChartCurve.Carries, map_one, one_mul] at h
    rw [TwoChartCurve.Carries, paramWord_append, word_append, paramWord_inverseWord,
      word_inverseWord, mul_assoc, h, inv_mul_cancel, map_one, one_mul]
    rfl
  refine ⟨h1, ?_⟩
  have h2 : D.word (paramWord (Polynomial.X : ℂ[X]) w) =
      D.word (paramWord Polynomial.X (w' ++ (inverseWord w' ++ w))) := by
    rw [paramWord_append, paramWord_append, word_append, word_append, paramWord_inverseWord,
      word_inverseWord, mul_inv_cancel_left]
  have h3 (v : List (ι × C.A)) (c : ℂ) :
      mapWord C.A (Polynomial.aeval c) (paramWord Polynomial.X v) = paramWord c v := by
    rw [mapWord_paramWord, Polynomial.aeval_X]
  have h4 := τ.unit_eq_one_of_word_eq h2 (by
    rw [h3]
    exact fun p => eq_zero_of_mem_paramWord_zero) (by
    rw [h3]
    exact fun p => eq_zero_of_mem_paramWord_zero) 1
  rw [h3, h3] at h4
  have c₁ : C.Carries 1 1 (D.word (paramWord (1 : ℂ) w))
      (D.word (paramWord (1 : ℂ) (w' ++ (inverseWord w' ++ w)))) := by
    rw [TwoChartCurve.Carries, map_one, map_one, mul_one, one_mul, paramWord_append,
      paramWord_append, word_append, word_append, paramWord_inverseWord, word_inverseWord,
      mul_inv_cancel_left]
  have c₂ : C.Carries 1 δ (D.word (paramWord (1 : ℂ) (w' ++ (inverseWord w' ++ w))))
      (D.word (paramWord (1 : ℂ) w')) := by
    have h5 := c₁.inv.mul h
    rwa [inv_one, inv_one, one_mul, one_mul] at h5
  have h5 := τ.unit_mul_unit c₁ c₂
  rw [h4, one_mul, one_mul, one_mul, τ.unit_append _ _ h1] at h5
  exact h5.symm

section Character

variable (E : C.Disc)

/-- Words whose expansion has no pole glue the trivial bundle. -/
theorem exists_carries_nil {R : Type} [CommRing R] [Algebra ℂ R] {w : List (ι × R ⊗[ℂ] C.A)}
    (hw : D.IsRegularWord (fun _ : Unit => expand E.exp R) w) :
    ∃ δ : Points ℂ H (R ⊗[ℂ] C.A₁), C.Carries 1 δ (D.word w) (D.word []) := by
  obtain ⟨δ, hδ⟩ := E.exists_point_eq (hw ())
  refine ⟨δ⁻¹, ?_⟩
  rw [TwoChartCurve.Carries, map_inv, hδ, mul_inv_cancel, map_one, one_mul]
  rfl

/-- The expansion of a word over the complex numbers. -/
theorem expand_word_paramWord (v : List (ι × C.A)) :
    pointsMap ℂ H (expand E.exp ℂ) (D.word (paramWord (1 : ℂ) v)) =
      pointsMap ℂ H E.exp (D.word v) := by
  rw [map_word, map_word, paramWord, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => Prod.ext rfl ?_
  exact (E.expand_eq _).trans (congrArg E.exp (by simp))

/-- Words over the second chart have no pole. -/
theorem isRegularWord_of_carries {v : List (ι × C.A)} {δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)}
    (h : C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word [])) :
    D.IsRegularWord (fun _ : Unit => E.exp) v := fun _ => by
  rw [← expand_word_paramWord]
  have h1 : D.word (paramWord (1 : ℂ) v) = pointsMap ℂ H ((C.res₁ ℂ).restrictScalars ℂ) δ⁻¹ := by
    rw [map_inv, eq_inv_iff_mul_eq_one, h, map_one, one_mul]
    rfl
  rw [h1, pointsMap_pointsMap_apply]
  refine mem_range_of_forall_degreeGE fun a => ?_
  refine (congrArg (· ∈ degreeGE 0) ((E.expand_eq _).trans
    (congrArg E.exp (C.lid_res₁ (δ⁻¹.toAlgHom a))))).mpr ((E.mem_range_iff _).1 ⟨_, rfl⟩)

/-- **The character of a cocycle of words** at the point that the first chart misses. -/
theorem exists_isWordCharacter :
    ∃ φ : List (ι × C.A) → ℂˣ, D.IsWordCharacter (fun _ : Unit => E.exp) φ ∧
      (∀ (v : List (ι × C.A)) (δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁)),
        C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word []) →
          τ.unit (paramWord 1 v) [] 1 δ = φ v) ∧
      ∀ v, φ v ≠ 1 → ∃ δ, C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word []) := by
  classical
  let φ (v : List (ι × C.A)) : ℂˣ :=
    if h : ∃ δ, C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word []) then
      τ.unit (paramWord 1 v) [] 1 h.choose else 1
  have hφ (v : List (ι × C.A)) (δ : Points ℂ H (ℂ ⊗[ℂ] C.A₁))
      (h : C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word [])) :
      τ.unit (paramWord 1 v) [] 1 δ = φ v := by
    have h' : ∃ δ, C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word []) := ⟨δ, h⟩
    rw [show φ v = τ.unit (paramWord 1 v) [] 1 h'.choose from dif_pos h', h.unique h'.choose_spec]
  have hreg {v : List (ι × C.A)} (hv : D.IsRegularWord (fun _ : Unit => E.exp) v) :
      ∃ δ, C.Carries 1 δ (D.word (paramWord (1 : ℂ) v)) (D.word []) :=
    exists_carries_nil E fun s => by
      rw [expand_word_paramWord]
      exact hv s
  refine ⟨φ, ⟨fun {v v'} h h' => ?_, fun {v} h => ?_, fun {R} _ _ w h => ?_⟩, hφ,
    fun v hv => by_contra fun h => hv (dif_neg h)⟩
  · obtain ⟨δ, hδ⟩ := hreg h
    obtain ⟨δ', hδ'⟩ := hreg h'
    have h1 : C.Carries 1 δ' (D.word (paramWord (1 : ℂ) (v ++ v')))
        (D.word (paramWord (1 : ℂ) v)) := by
      rw [TwoChartCurve.Carries, map_one, one_mul] at hδ'
      rw [TwoChartCurve.Carries, paramWord_append, word_append, mul_assoc, hδ', map_one, one_mul]
      exact mul_one _
    have h2 := τ.unit_mul_unit h1 hδ
    rw [τ.unit_append _ _ hδ', hφ _ _ hδ', hφ _ _ hδ, one_mul] at h2
    rw [← hφ _ _ (by simpa using h1.mul hδ), ← h2, mul_comm]
  · have h1 : ∀ p ∈ paramWord (1 : ℂ) v, p.2 = 0 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (congrArg (fun a => (1 : ℂ) ⊗ₜ[ℂ] a) (h q hq)).trans (TensorProduct.tmul_zero _ _)
    rw [← hφ v 1 (by
      rw [TwoChartCurve.Carries, map_one, map_one, mul_one, one_mul, D.word_eq_one h1]
      rfl)]
    exact τ.unit_zero h1 fun _ h => absurd h List.not_mem_nil
  · obtain ⟨δ, hδ⟩ := exists_carries_nil E h
    refine ⟨τ.unit w [] 1 δ, fun y => ?_⟩
    have h1 := hδ.map y
    rw [map_one, map_word, map_word] at h1
    have h2 := τ.map_unit y hδ
    rw [mapWord_eq_paramWord, map_one] at h2
    rw [← hφ _ (paramMap H C.A₁ y δ) (by
      rw [← mapWord_eq_paramWord]
      exact h1)]
    exact (congrArg Units.val h2).symm

end Character

end WordCocycle

end HopfAlgebra.CellDatum
