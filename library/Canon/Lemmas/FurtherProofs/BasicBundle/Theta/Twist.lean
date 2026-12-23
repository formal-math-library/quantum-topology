/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Corner
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinants of words of loops

The inverses of the letters of a word of matrices of Laurent series are applied to the vectors of
power series, the first letter to the part of the vector from a high degree on, the next one to that
from a smaller degree on, and so on.  Then the corner of the product of the word is applied.  The
result is the identity in high degrees, so it has a determinant.

## Main definitions

* `BasicBundle.Theta.tailTwist q m g`: the corner of `g` on the part from the degree `m` on.
* `BasicBundle.Theta.wordTwist q p w`: the inverses of the letters, one after the other.
* `BasicBundle.Theta.twistedCorner q p w`: the corner of the product after these.

## Main results

* `BasicBundle.Theta.hasDet_twistedCorner`: the determinant.
* `BasicBundle.Theta.HasDet.map`: maps of `ℂ`-algebras preserve it.
* `BasicBundle.Theta.isUnit_wordTwist`: unipotent letters give an automorphism.
-/

noncomputable section

open PowerSeries

namespace BasicBundle.Theta

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A vector of power series as a vector of Laurent series. -/
def laurentVector (v : ι → R⟦X⟧) (i : ι) : LaurentSeries R :=
  v i

/-- The part of a vector of power series from the degree `m` on. -/
def tailPart (m : ℕ) : Module.End R (ι → R⟦X⟧) where
  toFun v i := PowerSeries.mk fun k => if m ≤ k then coeff k (v i) else 0
  map_add' v w := by
    ext i k
    simp only [coeff_mk, Pi.add_apply, map_add]
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' r v := by
    ext i k
    simp only [coeff_mk, Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs
    · rfl
    · exact (smul_zero r).symm

theorem coeff_tailPart (m k : ℕ) (v : ι → R⟦X⟧) (i : ι) :
    coeff k (tailPart m v i) = if m ≤ k then coeff k (v i) else 0 :=
  coeff_mk k fun k => if m ≤ k then coeff k (v i) else 0

theorem coeff_laurentVector (v : ι → R⟦X⟧) (i : ι) (k : ℕ) :
    (laurentVector v i).coeff k = coeff k (v i) :=
  LaurentSeries.coeff_coe_powerSeries (v i) k

/-- Vectors of high order have no other part. -/
theorem tailPart_of_le {m : ℕ} {v : ι → R⟦X⟧}
    (hv : ∀ i, ((m : ℤ) : WithTop ℤ) ≤ (laurentVector v i).orderTop) : tailPart m v = v := by
  ext i k
  rw [coeff_tailPart]
  split_ifs with h
  · rfl
  · rw [← coeff_laurentVector]
    exact (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.2 (by omega : (k : ℤ) < m)).trans_le (hv i))).symm

variable [Fintype ι]

/-- The order of the product of a matrix and a vector. -/
theorem le_orderTop_mulVec {g : Matrix ι ι (LaurentSeries R)} {v : ι → LaurentSeries R}
    {a b : WithTop ℤ} (hg : ∀ i j, a ≤ (g i j).orderTop) (hv : ∀ i, b ≤ (v i).orderTop) (i : ι) :
    a + b ≤ (g.mulVec v i).orderTop := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_induction _ (fun f : LaurentSeries R => a + b ≤ f.orderTop)
    (fun f h hf hh => (le_min hf hh).trans HahnSeries.min_orderTop_le_orderTop_add) ?_ fun j _ =>
      (add_le_add (hg i j) (hv j)).trans HahnSeries.orderTop_add_le_mul
  rw [HahnSeries.orderTop_zero]
  exact le_top

variable [Algebra ℂ R] {q : ℕ → ℂ⟦X⟧}

/-- The regular part of a series without negative coefficients. -/
theorem coe_regularPart {f : LaurentSeries R} (hf : 0 ≤ f.orderTop) :
    (regularPart q f : LaurentSeries R) = f := by
  have h0 (k : ℤ) (hk : k < 0) : f.coeff k = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hk).trans_le hf)
  ext k
  rw [PowerSeries.coeff_coe]
  split_ifs with hk
  · exact (h0 k hk).symm
  · rw [coeff_regularPart, finsum_eq_zero_of_forall_eq_zero fun n => by
      rw [h0 _ (by omega), zero_mul], add_zero, Int.natAbs_of_nonneg (not_lt.1 hk)]

theorem regularPart_coe (f : R⟦X⟧) : regularPart q (f : LaurentSeries R) = f :=
  HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| coe_regularPart <|
    HahnSeries.le_orderTop_iff_forall.2 fun k hk => by
      rw [PowerSeries.coeff_coe, if_pos (by exact_mod_cast hk)]

/-- The corner of a matrix on a vector which it maps to power series. -/
theorem laurentVector_corner {g : Matrix ι ι (LaurentSeries R)} {v : ι → R⟦X⟧}
    (h : ∀ i, 0 ≤ (g.mulVec (laurentVector v) i).orderTop) :
    laurentVector (corner q g v) = g.mulVec (laurentVector v) :=
  funext fun i => coe_regularPart (h i)

/-- The corner of a matrix, applied to the part of a vector from the degree `m` on. -/
def tailTwist (q : ℕ → ℂ⟦X⟧) (m : ℕ) (g : Matrix ι ι (LaurentSeries R)) : Module.End R (ι → R⟦X⟧) :=
  1 + (corner q g - 1) * tailPart m

theorem tailTwist_apply (m : ℕ) (g : Matrix ι ι (LaurentSeries R)) (v : ι → R⟦X⟧) :
    tailTwist q m g v = v + (corner q g (tailPart m v) - tailPart m v) :=
  rfl

variable [DecidableEq ι]

/-- The inverses of the letters of a word, one after the other, each on the part of a vector from a
degree on. -/
def wordTwist (q : ℕ → ℂ⟦X⟧) (p : ℕ) :
    List (Matrix ι ι (LaurentSeries R))ˣ → Module.End R (ι → R⟦X⟧)
  | [] => 1
  | a :: w => wordTwist q p w *
      tailTwist q ((w.length + 1) * p) ((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
        Matrix ι ι (LaurentSeries R))

/-- **The corner of the product of a word**, after the inverses of its letters. -/
def twistedCorner (q : ℕ → ℂ⟦X⟧) (p : ℕ) (w : List (Matrix ι ι (LaurentSeries R))ˣ) :
    Module.End R (ι → R⟦X⟧) :=
  corner q ((w.prod : (Matrix ι ι (LaurentSeries R))ˣ) : Matrix ι ι (LaurentSeries R)) *
    wordTwist q p w

/-- In high degrees the inverses of the letters make up the inverse of the product. -/
theorem laurentVector_wordTwist {p : ℕ} {w : List (Matrix ι ι (LaurentSeries R))ˣ}
    (hw : ∀ a ∈ w, ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R)) i j).orderTop) {v : ι → R⟦X⟧}
    (hv : ∀ i, ((w.length * p : ℤ) : WithTop ℤ) ≤ (laurentVector v i).orderTop) :
    ((w.prod : (Matrix ι ι (LaurentSeries R))ˣ) : Matrix ι ι (LaurentSeries R)).mulVec
      (laurentVector (wordTwist q p w v)) = laurentVector v := by
  induction w generalizing v with
  | nil => simp [wordTwist]
  | cons a w ih =>
    have h (i : ι) : ((w.length * p : ℤ) : WithTop ℤ) ≤
        (((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) : Matrix ι ι (LaurentSeries R)).mulVec
          (laurentVector v) i).orderTop := by
      refine le_trans (le_of_eq ?_) (le_orderTop_mulVec (hw a List.mem_cons_self) hv i)
      rw [← WithTop.coe_add, List.length_cons]
      congr 1
      push_cast
      ring
    have h1 : laurentVector (tailTwist q ((w.length + 1) * p)
        ((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) : Matrix ι ι (LaurentSeries R)) v) =
          ((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) : Matrix ι ι (LaurentSeries R)).mulVec
            (laurentVector v) := by
      rw [tailTwist_apply, tailPart_of_le (by exact_mod_cast hv), add_sub_cancel]
      exact laurentVector_corner fun i => le_trans (by exact_mod_cast Nat.zero_le _) (h i)
    rw [wordTwist, Module.End.mul_apply, List.prod_cons, Units.val_mul, ← Matrix.mulVec_mulVec,
      ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) fun i => by rw [h1]; exact h i, h1,
      Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- **The twisted corner is the identity in high degrees.** -/
theorem twistedCorner_apply {p : ℕ} {w : List (Matrix ι ι (LaurentSeries R))ˣ}
    (hw : ∀ a ∈ w, ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R)) i j).orderTop) {v : ι → R⟦X⟧}
    (hv : ∀ i, ((w.length * p : ℤ) : WithTop ℤ) ≤ (laurentVector v i).orderTop) :
    twistedCorner q p w v = v := by
  have h := laurentVector_wordTwist (q := q) hw hv
  refine funext fun i => HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
  refine congrFun ((laurentVector_corner fun i => ?_).trans h) i
  rw [h]
  exact le_trans (by exact_mod_cast Nat.zero_le _) (hv i)

omit [Algebra ℂ R] in
/-- The determinant of an endomorphism which is the identity in high degrees. -/
theorem hasDet_of_forall_eq {Z : Module.End R (ι → R⟦X⟧)} {N : ℕ}
    (hZ : ∀ k i, N ≤ k → Z (Pi.single i (X ^ k)) = Pi.single i (X ^ k)) :
    HasDet Z (truncation N Z).det := by
  refine ⟨N, fun n hn => ?_⟩
  have hcol : ∀ k l : ι × Fin n, N ≤ l.2.1 → truncation n Z k l = if k = l then 1 else 0 := by
    intro k l hl
    rw [truncation, Matrix.of_apply, hZ _ _ hl, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rw [coeff_X_pow, if_pos (by rw [h2])]
    · rw [coeff_X_pow, if_neg fun h => h2 (Prod.ext h1 (Fin.ext h))]
    · exact absurd (by rw [h2]) h1
    · exact map_zero _
  rw [Matrix.twoBlockTriangular_det' (truncation n Z) (fun k => k.2.1 < N) fun k hk l hl => by
    rw [hcol k l (not_lt.1 hl), if_neg (by rintro rfl; exact hl hk)]]
  have h2 : ((truncation n Z).toSquareBlockProp fun k => ¬k.2.1 < N) = 1 := by
    ext k l
    refine (hcol k.1 l.1 (not_lt.1 l.2)).trans ?_
    rw [Matrix.one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  let e : ι × Fin N ≃ {k : ι × Fin n // k.2.1 < N} :=
    { toFun := fun k => ⟨(k.1, Fin.castLE hn k.2), k.2.2⟩
      invFun := fun k => (k.1.1, ⟨k.1.2, k.2⟩)
      left_inv := fun k => rfl
      right_inv := fun k => rfl }
  rw [h2, Matrix.det_one, mul_one, ← Matrix.det_submatrix_equiv_self e]
  rfl

/-- **The determinant of a word.** -/
theorem hasDet_twistedCorner {p : ℕ} {w : List (Matrix ι ι (LaurentSeries R))ˣ}
    (hw : ∀ a ∈ w, ∀ i j, ((-p : ℤ) : WithTop ℤ) ≤ (((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R)) i j).orderTop) :
    HasDet (twistedCorner q p w) (truncation (w.length * p) (twistedCorner q p w)).det :=
  hasDet_of_forall_eq fun k i hk => twistedCorner_apply hw fun j => by
    rw [laurentVector, Pi.single_apply]
    split_ifs
    · rw [HahnSeries.ofPowerSeries_X_pow]
      exact le_trans (by exact_mod_cast hk) HahnSeries.orderTop_single_le
    · rw [map_zero, HahnSeries.orderTop_zero]
      exact le_top

/-- A unipotent matrix gives an automorphism. -/
theorem isUnit_tailTwist {wt : ι → ℕ} {g : Matrix ι ι (LaurentSeries R)}
    (hg : ∀ i j, (g - 1) i j ≠ 0 → wt j < wt i) (m : ℕ) : IsUnit (tailTwist q m g) := by
  have key (n : ℕ) (v : ι → R⟦X⟧) (i : ι) (hi : wt i < n) :
      (((corner q g - 1) * tailPart m : Module.End R (ι → R⟦X⟧)) ^ n) v i = 0 := by
    induction n generalizing i with
    | zero => exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      set u := (((corner q g - 1) * tailPart m : Module.End R (ι → R⟦X⟧)) ^ n) v
      have hu (j : ι) (hj : wt j < n) : laurentVector (tailPart m u) j = 0 := by
        rw [laurentVector, show tailPart m u j = 0 by
          ext k
          rw [coeff_tailPart, ih j hj, map_zero, ite_self], map_zero]
      have h : g.mulVec (laurentVector (tailPart m u)) i = laurentVector (tailPart m u) i := by
        rw [← sub_eq_zero, ← Pi.sub_apply]
        nth_rw 2 [← Matrix.one_mulVec (laurentVector (tailPart m u))]
        rw [← Matrix.sub_mulVec]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : (g - 1) i j = 0
        · exact mul_eq_zero_of_left hj _
        · exact mul_eq_zero_of_right _ (hu j (by have := hg i j hj; omega))
      exact sub_eq_zero.2 ((congrArg (regularPart q) h).trans (regularPart_coe _))
  refine IsNilpotent.isUnit_one_add ⟨Finset.univ.sup wt + 1, LinearMap.ext fun v => funext fun i =>
    key _ v i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))⟩

/-- **The inverses of unipotent letters give an automorphism.** -/
theorem isUnit_wordTwist (p : ℕ) {w : List (Matrix ι ι (LaurentSeries R))ˣ}
    (hw : ∀ a ∈ w, ∃ wt : ι → ℕ, ∀ i j, (((a⁻¹ : (Matrix ι ι (LaurentSeries R))ˣ) :
      Matrix ι ι (LaurentSeries R)) - 1) i j ≠ 0 → wt j < wt i) : IsUnit (wordTwist q p w) := by
  induction w with
  | nil => exact isUnit_one
  | cons a w ih =>
    obtain ⟨wt, hwt⟩ := hw a List.mem_cons_self
    exact (ih fun b hb => hw b (List.mem_cons_of_mem a hb)).mul (isUnit_tailTwist hwt _)

section Map

open LaurentSeries (mapCoeffAlgHom)

variable {S : Type*} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)

/-- A map of algebras on the coefficients of a vector of power series. -/
def mapVector (v : ι → R⟦X⟧) (i : ι) : S⟦X⟧ :=
  PowerSeries.map f (v i)

/-- A map of algebras on the coefficients of the letters of a word. -/
def mapLetter : (Matrix ι ι (LaurentSeries R))ˣ →* (Matrix ι ι (LaurentSeries S))ˣ :=
  Units.map (mapCoeffAlgHom f).toRingHom.mapMatrix.toMonoidHom

omit [DecidableEq ι] [Fintype ι] in
theorem laurentVector_mapVector (v : ι → R⟦X⟧) :
    laurentVector (mapVector f v) = mapCoeffAlgHom f ∘ laurentVector v := by
  ext i k
  rw [laurentVector, mapVector, Function.comp_apply, LaurentSeries.coeff_mapCoeffAlgHom,
    laurentVector, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact (map_zero f).symm
  · exact PowerSeries.coeff_map _ _ _

theorem regularPart_map (g : LaurentSeries R) :
    regularPart q (mapCoeffAlgHom f g) = PowerSeries.map f (regularPart q g) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_regularPart, coeff_regularPart, map_add,
    map_finsum _ (finite_support_negative g _)]
  simp

omit [DecidableEq ι] in
theorem corner_map (g : Matrix ι ι (LaurentSeries R)) (v : ι → R⟦X⟧) :
    corner q (g.map (mapCoeffAlgHom f)) (mapVector f v) = mapVector f (corner q g v) := by
  funext i
  refine (congrArg (regularPart q) ?_).trans (regularPart_map f _)
  exact (congrArg (fun u => (g.map (mapCoeffAlgHom f)).mulVec u i)
    (laurentVector_mapVector f v)).trans ((mapCoeffAlgHom f).toRingHom.map_mulVec g _ i).symm

omit [DecidableEq ι] [Fintype ι] in
theorem tailPart_map (m : ℕ) (v : ι → R⟦X⟧) :
    tailPart m (mapVector f v) = mapVector f (tailPart m v) := by
  ext i k
  rw [coeff_tailPart, mapVector, mapVector, PowerSeries.coeff_map, PowerSeries.coeff_map,
    coeff_tailPart]
  split_ifs
  · rfl
  · exact (map_zero f).symm

omit [DecidableEq ι] in
theorem tailTwist_map (m : ℕ) (g : Matrix ι ι (LaurentSeries R)) (v : ι → R⟦X⟧) :
    tailTwist q m (g.map (mapCoeffAlgHom f)) (mapVector f v) =
      mapVector f (tailTwist q m g v) := by
  rw [tailTwist_apply, tailPart_map, corner_map, tailTwist_apply]
  funext i
  simp only [mapVector, Pi.add_apply, Pi.sub_apply, map_add, map_sub]

theorem wordTwist_map (p : ℕ) (w : List (Matrix ι ι (LaurentSeries R))ˣ) (v : ι → R⟦X⟧) :
    wordTwist q p (w.map (mapLetter f)) (mapVector f v) = mapVector f (wordTwist q p w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, wordTwist, List.length_map, Module.End.mul_apply, ← map_inv, wordTwist,
      Module.End.mul_apply, ← ih]
    exact congrArg _ (tailTwist_map f _ _ v)

theorem twistedCorner_map (p : ℕ) (w : List (Matrix ι ι (LaurentSeries R))ˣ) (v : ι → R⟦X⟧) :
    twistedCorner q p (w.map (mapLetter f)) (mapVector f v) =
      mapVector f (twistedCorner q p w v) := by
  rw [twistedCorner, Module.End.mul_apply, wordTwist_map, ← map_list_prod]
  exact corner_map f _ _

/-- **The determinant of a word commutes with maps of algebras.** -/
theorem HasDet.map {p : ℕ} {w : List (Matrix ι ι (LaurentSeries R))ˣ} {d : R}
    (h : HasDet (twistedCorner q p w) d) :
    HasDet (twistedCorner q p (w.map (mapLetter f))) (f d) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  rw [← hN n hn, AlgHom.map_det]
  congr 1
  ext k l
  have h1 : (Pi.single l.1 (X ^ (l.2 : ℕ)) : ι → S⟦X⟧) =
      mapVector f (Pi.single l.1 (X ^ (l.2 : ℕ))) := by
    funext i
    rw [mapVector, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [truncation, Matrix.of_apply, h1, twistedCorner_map]
  exact PowerSeries.coeff_map _ _ _

end Map

end BasicBundle.Theta
