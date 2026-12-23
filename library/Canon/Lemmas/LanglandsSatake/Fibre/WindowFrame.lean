import Canon.Lemmas.LanglandsSatake.Fibre.Window
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial frames between windows

A square matrix `P` of polynomials is column reduced for column degrees `e` when the column `b`
has degree at most `e b` and the matrix of the coefficients in these degrees is invertible; the
numerators of frames in the opposite big cell, and of translations, are of this kind.  For a
monic `G` of degree `L` the rows formed by `P tⁱ e_b`, `i < w`, and `P g tⁱ e_b`,
`w + i + e b < L`, for a monic `g` of degree `w`, have a right inverse, and their span is the
image of the multiples of `P` as soon as `G` is one of them.  So they are the data of a graft
from the window of `g` to that of `G`; for `P = h` they include the lattices between `f` and
`1 / f` in those between `f h` and `1 / (f h)`.

## Main definitions

* `LanglandsSatake.IsColumnReduced`: the condition on `P`.
* `LanglandsSatake.frameMatrix`: the rows.
* `LanglandsSatake.windowInclusion`: the rows including a window in a larger one.

## Main results

* `LanglandsSatake.isColumnReduced_add`, `LanglandsSatake.IsColumnReduced.mul_diagonal`: big-cell
  frames and their translates by the torus.
* `LanglandsSatake.exists_rightInverse_frameMatrix`: the right inverse.
* `LanglandsSatake.range_vecMulLinear_frameMatrix`: the span.
* `LanglandsSatake.exists_rightInverse_windowInclusion`, `LanglandsSatake.windowInclusion_X_pow`.
-/

noncomputable section

open Polynomial Matrix

namespace LanglandsSatake

variable {R : Type*} [CommRing R] {n w L : ℕ} {G g : R[X]}
  {P : Matrix (Fin n) (Fin n) R[X]} {e : Fin n → ℕ}

/-- The column `b` has degree at most `e b`, and the coefficients in these degrees form an
invertible matrix. -/
def IsColumnReduced (P : Matrix (Fin n) (Fin n) R[X]) (e : Fin n → ℕ) : Prop :=
  (∀ a b, (P a b).natDegree ≤ e b) ∧
    ∃ T : Matrix (Fin n) (Fin n) R, T * Matrix.of (fun a b => (P a b).coeff (e b)) = 1

/-- A column reduced matrix detects degrees: if `P q` has degree less than `L`, then `q b` has
degree less than `L - e b`. -/
theorem IsColumnReduced.coeff_eq_zero (hP : IsColumnReduced P e) {q : Fin n → R[X]}
    (hq : ∀ a, ((P *ᵥ q) a).degree < L) (b : Fin n) (i : ℕ) (hi : L ≤ i + e b) :
    (q b).coeff i = 0 := by
  classical
  obtain ⟨T, hT⟩ := hP.2
  by_contra hne
  let S : Finset ℕ :=
    Finset.univ.biUnion fun c : Fin n => (q c).support.image fun j => j + e c
  have hS : i + e b ∈ S := Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_image.2 ⟨i, mem_support_iff.2 hne, rfl⟩⟩
  set J := S.max' ⟨_, hS⟩ with hJ
  have hmax : ∀ c j, (q c).coeff j ≠ 0 → j + e c ≤ J := fun c j hcj => S.le_max' _
    (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Finset.mem_image.2 ⟨j, mem_support_iff.2 hcj, rfl⟩⟩)
  obtain ⟨c₀, -, hc₀⟩ := Finset.mem_biUnion.1 (S.max'_mem ⟨_, hS⟩)
  obtain ⟨j₀, hj₀, hJ₀⟩ := Finset.mem_image.1 hc₀
  rw [mem_support_iff] at hj₀
  rw [← hJ] at hJ₀
  let v : Fin n → R := fun c => if e c ≤ J then (q c).coeff (J - e c) else 0
  have hv : Matrix.of (fun a c => (P a c).coeff (e c)) *ᵥ v = 0 := by
    funext a
    have hcoeff : ((P *ᵥ q) a).coeff J = ∑ c, (P a c).coeff (e c) * v c := by
      simp only [Matrix.mulVec, dotProduct, finsetSum_coeff]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hqdeg : (q c).natDegree ≤ J - e c := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
        by_contra h
        have := hmax c j h
        omega
      rcases le_or_gt (e c) J with hc | hc
      · simp only [v, if_pos hc]
        conv_lhs => rw [show J = e c + (J - e c) by omega]
        exact coeff_mul_add_eq_of_natDegree_le (hP.1 a c) hqdeg
      · have hq0 : q c = 0 := ext fun j => by
          by_contra h
          have := hmax c j h
          omega
        simp [v, Nat.not_le.2 hc, hq0]
    rw [Pi.zero_apply, ← coeff_eq_zero_of_degree_lt ((hq a).trans_le
      (Nat.cast_le.2 (hi.trans (S.le_max' _ hS)))), hcoeff]
    rfl
  have h0 := congrArg (T *ᵥ ·) hv
  simp only [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  refine hj₀ ?_
  have := congrFun h0 c₀
  simpa [v, ← hJ₀] using this

/-- A monic scalar plus terms of lower degree is column reduced: the numerator of a frame in
`1 + u⁻¹ Mₙ(R[u⁻¹])` times a power of `u`. -/
theorem isColumnReduced_add {f : R[X]} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d)
    {B : Matrix (Fin n) (Fin n) R[X]} (hB : ∀ a b, (B a b).degree < d) :
    IsColumnReduced (f • (1 : Matrix (Fin n) (Fin n) R[X]) + B) fun _ : Fin n => d := by
  refine ⟨fun a b => ?_, 1, ?_⟩
  · rw [Matrix.add_apply]
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_le_of_degree_le (hB a b).le))
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [hd]
  · rw [Matrix.one_mul]
    ext a b
    rw [Matrix.of_apply, Matrix.add_apply, coeff_add, coeff_eq_zero_of_degree_lt (hB a b),
      add_zero, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [← hd, hf.coeff_natDegree]

/-- Multiplying the columns by monic polynomials keeps the matrix column reduced: the translate
of a frame by a point of the torus. -/
theorem IsColumnReduced.mul_diagonal (hP : IsColumnReduced P e) {d : Fin n → R[X]}
    (hd : ∀ b, (d b).Monic) :
    IsColumnReduced (P * Matrix.diagonal d) fun b => e b + (d b).natDegree := by
  obtain ⟨T, hT⟩ := hP.2
  refine ⟨fun a b => ?_, T, (congrArg (T * ·) ?_).trans hT⟩
  · rw [Matrix.mul_diagonal]
    exact natDegree_mul_le.trans (Nat.add_le_add_right (hP.1 a b) _)
  · ext a b
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.mul_diagonal,
      coeff_mul_add_eq_of_natDegree_le (hP.1 a b) le_rfl, (hd b).coeff_natDegree, mul_one]

/-- The column of a row. -/
def frameColumn : Fin n × Fin w ⊕ (Σ b : Fin n, Fin (L - (w + e b))) → Fin n :=
  Sum.elim (fun p => p.1) (fun p => p.1)

/-- The degree of the leading term of a row. -/
def frameDegree : Fin n × Fin w ⊕ (Σ b : Fin n, Fin (L - (w + e b))) → ℕ :=
  Sum.elim (fun p => p.2) (fun p => w + p.2)

/-- The monic polynomial of a row. -/
def framePolynomial (g : R[X]) :
    Fin n × Fin w ⊕ (Σ b : Fin n, Fin (L - (w + e b))) → R[X] :=
  Sum.elim (fun p => X ^ (p.2 : ℕ)) (fun p => g * X ^ (p.2 : ℕ))

variable (L e) in
/-- The rows: the classes modulo `G` of `P tⁱ e_b`, `i < w`, and of `P g tⁱ e_b`,
`w + i + e b < L`. -/
def frameMatrix (G g : R[X]) (w : ℕ) (P : Matrix (Fin n) (Fin n) R[X]) :
    Matrix (Fin n × Fin w ⊕ (Σ b : Fin n, Fin (L - (w + e b)))) (Fin n × Fin L) R :=
  Matrix.of fun r => windowRemainder G n L (P *ᵥ Pi.single (frameColumn r) (framePolynomial g r))

/-- The first rows are those of multiplication by `P`. -/
theorem frameMatrix_inl (p : Fin n × Fin w) :
    (frameMatrix L e G g w P).row (Sum.inl p) = (windowMatrix G w L P).row p :=
  rfl

/-- The further rows. -/
theorem frameMatrix_inr (p : Σ b : Fin n, Fin (L - (w + e b))) :
    (frameMatrix L e G g w P).row (Sum.inr p) =
      windowRemainder G n L (P *ᵥ Pi.single p.1 (g * X ^ (p.2 : ℕ))) :=
  rfl

variable (hG : G.Monic) (hL : G.natDegree = L) (hg : g.Monic) (hw : g.natDegree = w)

include hG hL hg hw

/-- **The rows are independent over every point**: they have a right inverse. -/
theorem exists_rightInverse_frameMatrix (hP : IsColumnReduced P e) (hwL : ∀ b, w + e b ≤ L) :
    ∃ D : Matrix (Fin n × Fin L) (Fin n × Fin w ⊕ (Σ b : Fin n, Fin (L - (w + e b)))) R,
      frameMatrix L e G g w P * D = 1 := by
  classical
  nontriviality R
  obtain ⟨T, hT⟩ := hP.2
  let ι := Fin n × Fin w ⊕ (Σ b : Fin n, Fin (L - (w + e b)))
  let out : ι → ℕ := fun r => frameDegree r + e (frameColumn r)
  have hout : ∀ r : ι, out r < L := by
    rintro (⟨b, i⟩ | ⟨b, i⟩)
    · have h1 := hwL b
      have h2 := i.2
      change (i : ℕ) + e b < L
      omega
    · have h2 := i.2
      change w + (i : ℕ) + e b < L
      omega
  have hmonic : ∀ r : ι, (framePolynomial g r).Monic ∧
      (framePolynomial g r).natDegree = frameDegree r := by
    rintro (⟨b, i⟩ | ⟨b, i⟩)
    · exact ⟨monic_X_pow _, natDegree_X_pow _⟩
    · refine ⟨hg.mul (monic_X_pow _), ?_⟩
      change (g * X ^ (i : ℕ)).natDegree = w + i
      rw [hg.natDegree_mul (monic_X_pow _), hw, natDegree_X_pow]
  have hinj : ∀ r r' : ι, frameColumn r = frameColumn r' → frameDegree r = frameDegree r' →
      r = r' := by
    rintro (⟨b, i⟩ | ⟨b, i⟩) (⟨b', i'⟩ | ⟨b', i'⟩) hc hd <;>
      simp only [frameColumn, frameDegree, Sum.elim_inl, Sum.elim_inr] at hc hd <;> subst hc
    · rw [Fin.ext hd]
    · omega
    · omega
    · rw [Fin.ext (Nat.add_left_cancel hd)]
  -- the coefficient of a row in a degree
  have hcoeff : ∀ (r : ι) (a : Fin n) (j : Fin L), out r ≤ j →
      frameMatrix L e G g w P r (a, j) =
        if (j : ℕ) = out r then (P a (frameColumn r)).coeff (e (frameColumn r)) else 0 := by
    intro r a j hj
    obtain ⟨hm, hd⟩ := hmonic r
    have hle : (P a (frameColumn r) * framePolynomial g r).natDegree ≤ out r :=
      natDegree_mul_le.trans (by have := hP.1 a (frameColumn r); simp only [out]; omega)
    have hentry : frameMatrix L e G g w P r (a, j) =
        (P a (frameColumn r) * framePolynomial g r).coeff j := by
      change ((P *ᵥ Pi.single (frameColumn r) (framePolynomial g r)) a %ₘ G).coeff j = _
      rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply,
        (modByMonic_eq_self_iff hG).2]
      rw [degree_eq_natDegree hG.ne_zero, hL]
      exact (degree_le_natDegree).trans_lt (Nat.cast_lt.2 (hle.trans_lt (hout r)))
    rw [hentry]
    split_ifs with h
    · rw [h, show out r = e (frameColumn r) + frameDegree r from Nat.add_comm _ _,
        coeff_mul_add_eq_of_natDegree_le (hP.1 a _) hd.le, ← hd, hm.coeff_natDegree, mul_one]
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle (lt_of_le_of_ne hj (Ne.symm h)))
  let D₀ : Matrix (Fin n × Fin L) ι R :=
    Matrix.of fun q r' => if (q.2 : ℕ) = out r' then T (frameColumn r') q.1 else 0
  let U : Matrix ι ι R := frameMatrix L e G g w P * D₀
  have hU : ∀ r r' : ι, out r ≤ out r' → U r r' =
      if out r' = out r then ((1 : Matrix (Fin n) (Fin n) R) (frameColumn r') (frameColumn r))
        else 0 := by
    intro r r' hle
    change ∑ q, frameMatrix L e G g w P r q *
      (if (q.2 : ℕ) = out r' then T (frameColumn r') q.1 else 0) = _
    rw [Fintype.sum_prod_type, ← hT]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hterm : ∀ a : Fin n, (∑ j : Fin L, frameMatrix L e G g w P r (a, j) *
        if (j : ℕ) = out r' then T (frameColumn r') a else 0) =
        if out r' = out r then T (frameColumn r') a * (P a (frameColumn r)).coeff (e (frameColumn r))
          else 0 := fun a => by
      rw [Finset.sum_eq_single (⟨out r', hout r'⟩ : Fin L)
        (fun j _ hj => by rw [if_neg fun h => hj (Fin.ext h), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, hcoeff r a _ hle, ite_mul, zero_mul]
      split_ifs <;> ring
    simp only [hterm]
    split_ifs <;> simp
  have htri : U.BlockTriangular fun r => OrderDual.toDual (out r) := fun r r' h => by
    rw [hU r r' (OrderDual.toDual_lt_toDual.1 h).le,
      if_neg (Nat.ne_of_gt (OrderDual.toDual_lt_toDual.1 h))]
  have hdet : U.det = 1 := by
    rw [htri.det]
    refine Finset.prod_eq_one fun a _ => ?_
    suffices U.toSquareBlock (fun r => OrderDual.toDual (out r)) a = 1 by rw [this, Matrix.det_one]
    refine Matrix.ext fun r r' => ?_
    have hrr : out r'.1 = out r.1 := OrderDual.toDual_inj.1 (r'.2.trans r.2.symm)
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, hU _ _ hrr.ge, if_pos hrr, Matrix.one_apply,
      Matrix.one_apply]
    refine if_congr ⟨fun h => Subtype.ext ?_, fun h => by rw [h]⟩ rfl rfl
    refine hinj _ _ h.symm ?_
    simp only [out, h] at hrr
    omega
  refine ⟨D₀ * U⁻¹, ?_⟩
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv U (by rw [hdet]; exact isUnit_one)

omit hG hL hg hw

/-- A combination of the rows is the class of `P` times a vector of polynomials. -/
theorem vecMul_frameMatrix
    (x : Fin n × Fin w ⊕ (Σ b : Fin n, Fin (L - (w + e b))) → R) :
    x ᵥ* frameMatrix L e G g w P = windowRemainder G n L (P *ᵥ
      fun b => windowLift n w (x ∘ Sum.inl) b +
        g * ∑ i : Fin (L - (w + e b)), monomial (i : ℕ) (x (Sum.inr ⟨b, i⟩))) := by
  classical
  have hrow : x ᵥ* frameMatrix L e G g w P =
      ∑ r, x r • windowRemainder G n L
        (P *ᵥ Pi.single (frameColumn r) (framePolynomial g r)) := by
    funext q
    simp [Matrix.vecMul, dotProduct, frameMatrix, Finset.sum_apply]
  rw [hrow]
  simp only [← map_smul, ← Matrix.mulVec_smul, ← map_sum, ← Matrix.mulVec_sum]
  refine congrArg (fun v => windowRemainder G n L (P *ᵥ v)) (funext fun b => ?_)
  rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
    Fintype.sum_prod_type, Fintype.sum_sigma,
    Finset.sum_eq_single b (fun c _ hc => by
      simp [frameColumn, Pi.single_eq_of_ne (Ne.symm hc)]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single b (fun c _ hc => by
      simp [frameColumn, Pi.single_eq_of_ne (Ne.symm hc)]) (fun h => absurd (Finset.mem_univ _) h),
    windowLift_apply, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
    simp [frameColumn, framePolynomial, smul_eq_C_mul, ← C_mul_X_pow_eq_monomial,
      mul_left_comm]

include hG hL hg hw

/-- **The span of the rows** is the image of all multiples of `P`, when `G` is one of them. -/
theorem range_vecMulLinear_frameMatrix (hP : IsColumnReduced P e)
    {Q : Matrix (Fin n) (Fin n) R[X]} (hPQ : P * Q = G • (1 : Matrix (Fin n) (Fin n) R[X])) :
    LinearMap.range (frameMatrix L e G g w P).vecMulLinear =
      LinearMap.range (windowRemainder G n L ∘ₗ (mulVecLin P).restrictScalars R) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (vecMul_frameMatrix x).symm⟩
  rintro _ ⟨q, rfl⟩
  nontriviality R
  -- replace the vector by one with a product of degree less than `L`
  set q' := q - Q *ᵥ fun a => (P *ᵥ q) a /ₘ G with hq'
  have hrem : ∀ a, (P *ᵥ q') a = (P *ᵥ q) a %ₘ G := fun a => by
    rw [hq', Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, hPQ, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, modByMonic_eq_sub_mul_div]
  have hdeg := hP.coeff_eq_zero (q := q') fun a => by
    rw [hrem]
    exact degree_modByMonic_window_lt hG hL _
  refine ⟨Sum.elim (fun p => (q' p.1 %ₘ g).coeff p.2) fun p => (q' p.1 /ₘ g).coeff p.2, ?_⟩
  rw [Matrix.vecMulLinear_apply, vecMul_frameMatrix]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, mulVecLin_apply]
  have hvec : (fun b => windowLift n w ((fun p => (q' p.1 %ₘ g).coeff p.2) : Fin n × Fin w → R) b +
      g * ∑ i : Fin (L - (w + e b)), monomial (i : ℕ) ((q' b /ₘ g).coeff i)) = q' := by
    funext b
    conv_rhs => rw [← modByMonic_add_div (q' b) g]
    congr 1
    · exact congrFun (windowLift_windowRemainder (m := w) hg hw q') b
    · refine congrArg (g * ·) ?_
      rcases eq_or_ne (q' b /ₘ g) 0 with h0 | h0
      · simp [h0]
      rw [Fin.sum_univ_eq_sum_range (fun i => monomial i ((q' b /ₘ g).coeff i)),
        ← as_sum_range' _ _ ?_]
      have hb : ¬(q' b).degree < g.degree := fun h => h0 ((divByMonic_eq_zero_iff hg).2 h)
      have hqne : q' b ≠ 0 := fun h => hb (by
        rw [h, degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hg.ne_zero))
      have h1 : ¬ L ≤ (q' b).natDegree + e b := fun h =>
        leadingCoeff_ne_zero.2 hqne (hdeg b _ h)
      have h2 : w ≤ (q' b).natDegree := hw ▸ natDegree_le_natDegree (le_of_not_gt hb)
      rw [natDegree_divByMonic _ hg, hw]
      omega
  simp only [Sum.elim_comp_inl, Sum.elim_inr]
  rw [hvec]
  refine windowRemainder_congr hG hL fun a => ?_
  rw [hrem, modByMonic_eq_sub_mul_div, sub_sub_cancel_left, dvd_neg]
  exact dvd_mul_right _ _

omit hG hL hg hw

/-! ### Including a window in a larger one -/

variable {a c : ℕ} {f h : R[X]}

/-- The rows including the lattices between `f` and `1 / f` in those between `f h` and
`1 / (f h)`: the classes of `h tⁱ e_b`, `i < 2 a`, and of the new vectors `f ^ 2 h tⁱ e_b`,
`i < c`. -/
def windowInclusion (n a c : ℕ) (f h : R[X]) :
    Matrix (Fin n × Fin (2 * a) ⊕ Fin n × Fin c) (Fin n × Fin (2 * (a + c))) R :=
  Matrix.of fun r => windowRemainder ((f * h) ^ 2) n (2 * (a + c))
    (Sum.elim (fun p => Pi.single p.1 (h * X ^ (p.2 : ℕ)))
      (fun p => Pi.single p.1 (f ^ 2 * h * X ^ (p.2 : ℕ))) r)

/-- The inclusion of a window has a right inverse. -/
theorem exists_rightInverse_windowInclusion (hf : f.Monic) (hfa : f.natDegree = a)
    (hh : h.Monic) (hhc : h.natDegree = c) :
    ∃ D : Matrix (Fin n × Fin (2 * (a + c))) (Fin n × Fin (2 * a) ⊕ Fin n × Fin c) R,
      windowInclusion n a c f h * D = 1 := by
  classical
  have hP : IsColumnReduced (h • (1 : Matrix (Fin n) (Fin n) R[X])) (fun _ : Fin n => c) := by
    refine ⟨fun i j => ?_, 1, ?_⟩
    · rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [hhc]
    · rw [Matrix.one_mul]
      ext i j
      rw [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [← hhc, hh.coeff_natDegree]
  nontriviality R
  have hG : ((f * h) ^ 2).Monic := (hf.mul hh).pow 2
  have hGd : ((f * h) ^ 2).natDegree = 2 * (a + c) := by
    rw [(hf.mul hh).natDegree_pow, hf.natDegree_mul hh, hfa, hhc]
  have hfd : (f ^ 2).natDegree = 2 * a := by rw [hf.natDegree_pow, hfa]
  obtain ⟨D, hD⟩ := exists_rightInverse_frameMatrix hG hGd (hf.pow 2) hfd hP (fun _ => by omega)
  let eqv : Fin n × Fin (2 * a) ⊕ Fin n × Fin c ≃
      Fin n × Fin (2 * a) ⊕ (Σ _ : Fin n, Fin (2 * (a + c) - (2 * a + c))) :=
    (Equiv.refl _).sumCongr ((Equiv.sigmaEquivProd _ _).symm.trans
      (Equiv.sigmaCongrRight fun _ => finCongr (by omega)))
  refine ⟨D.submatrix id eqv, ?_⟩
  have hI : windowInclusion n a c f h =
      (frameMatrix (2 * (a + c)) (fun _ => c) ((f * h) ^ 2) (f ^ 2) (2 * a)
        (h • (1 : Matrix (Fin n) (Fin n) R[X]))).submatrix eqv id := by
    refine Matrix.ext fun r q => congrFun (congrArg (windowRemainder _ n _) ?_) q
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← Pi.single_smul, smul_eq_mul]
    rcases r with ⟨b, i⟩ | ⟨b, i⟩ <;>
      simp [eqv, frameColumn, framePolynomial, mul_assoc, mul_left_comm]
  rw [hI, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hD,
    Matrix.submatrix_one _ eqv.injective]

/-- For powers of `t` the inclusion shifts the slots by `c` and adds the top ones. -/
theorem windowInclusion_X_pow (r : Fin n × Fin (2 * a) ⊕ Fin n × Fin c) :
    (windowInclusion n a c (X ^ a : R[X]) (X ^ c)).row r =
      Pi.single (Sum.elim (fun p => ((p.1, ⟨p.2 + c, by omega⟩) : Fin n × Fin (2 * (a + c))))
        (fun p => (p.1, ⟨2 * a + c + p.2, by omega⟩)) r) 1 := by
  set q := Sum.elim (fun p => ((p.1, ⟨p.2 + c, by omega⟩) : Fin n × Fin (2 * (a + c))))
    (fun p => (p.1, ⟨2 * a + c + p.2, by omega⟩)) r with hq
  nontriviality R
  rw [← windowRemainder_windowLift (F := (X ^ a * X ^ c : R[X]) ^ 2)
    (((monic_X_pow a).mul (monic_X_pow c)).pow 2)
    (by rw [← pow_add, ← pow_mul, natDegree_X_pow, mul_comm]) (Pi.single q 1), windowLift_single]
  refine congrArg (windowRemainder _ n _) ?_
  rcases r with ⟨b, i⟩ | ⟨b, i⟩ <;>
    simp [hq, ← pow_add, ← pow_mul, add_comm, mul_comm, add_left_comm]

end LanglandsSatake

end
