/-
The sign of the leading coefficient of the cofactor of a closed braid with kernel vector `1`.
-/
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Lescop.KernelForm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The sign of the leading coefficient

Let the linking matrix `E` of a closed braid on `m + 1` strands with `N` cycles annihilate the
vector `1` and have nullity at least three.  With all colours `-1` the last cofactor of the
matrix of the Artin relators has no terms of degree at most `N` in `X`, `t = exp X`, and the
coefficient of degree `N + 1` has the sign of `(-1)^(m + N - 1 + b₋)`: in a basis that makes `E`
diagonal it is, up to this sign and positive factors, the determinant of a skew form on the
kernel.

Route: the alternating form `Lescop.kernelForm` and block triangular determinants.

## Main results

* `Lescop.IsLabelledWord.coeff_adjugate_sign`
-/

noncomputable section

namespace Lescop

open AddMonoidAlgebra Alexander
open scoped BigOperators Matrix

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric matrix that annihilates `1` is diagonal in a basis that has `1` at `K` and no
other vector with an entry there. -/
theorem exists_congr_diagonal_of_mulVec_one {E : Matrix ι ι ℝ} (hE : E.IsSymm) (K : ι)
    (h1 : E *ᵥ 1 = 0) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ), IsUnit P.det ∧ (∀ i ≠ K, P K i = 0) ∧
      (∀ i, P i K = 1) ∧ d K = 0 ∧ P.transpose * E * P = Matrix.diagonal d := by
  set B := E.submatrix (Subtype.val : {i // i ≠ K} → ι) Subtype.val with hB
  have hBh : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hE.submatrix _).eq
  set U : Matrix {i // i ≠ K} {i // i ≠ K} ℝ := 
    ↑hBh.eigenvectorUnitary with hU
  have hUdet : IsUnit U.det :=
    Matrix.UnitaryGroup.det_isUnit _
  have hdiag : U.transpose * B * U = Matrix.diagonal hBh.eigenvalues := by
    have h := hBh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.trans (congrArg Matrix.diagonal (funext fun i => rfl))
  set P : Matrix ι ι ℝ := Matrix.of fun k i =>
    if hi : i = K then 1 else if hk : k = K then 0 else U ⟨k, hk⟩ ⟨i, hi⟩ with hP
  refine ⟨P, fun i => if hi : i = K then 0 else hBh.eigenvalues ⟨i, hi⟩, ?_,
    fun i hi => by simp [hP, hi], fun i => by simp [hP], by simp, ?_⟩
  · rw [Matrix.twoBlockTriangular_det' P (· = K) fun i hi j hj => by simp [hP, hi, hj]]
    have e1 : P.toSquareBlockProp (· = K) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [Matrix.one_apply, if_pos (Subtype.ext (hi.trans hj.symm))]
      simp [Matrix.toSquareBlockProp, hP, hi, hj]
    have e2 : P.toSquareBlockProp (fun i => ¬ i = K) = U := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [Matrix.toSquareBlockProp, hP, hi, hj]
    simpa [e1, e2] using hUdet
  · have hcol : ∀ a, (E * P) a K = 0 := fun a => by
      rw [Matrix.mul_apply]
      simpa [hP, Matrix.mulVec, dotProduct] using congrFun h1 a
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
    rcases eq_or_ne j K with rfl | hj
    · simp [hcol]
      intro h'; simp [h']
    rcases eq_or_ne i K with rfl | hi
    · rw [if_neg hj.symm]
      have h2 : ∀ b, ∑ a, E a b = 0 := fun b => by
        rw [Finset.sum_congr rfl fun a _ => (hE.apply a b).symm]
        simpa [Matrix.mulVec, dotProduct] using congrFun h1 b
      simp only [Matrix.transpose_apply, Matrix.mul_apply]
      rw [Finset.sum_congr rfl fun a _ => show P a i * ∑ b, E a b * P b j = ∑ b, E a b * P b j by
        simp [hP], Finset.sum_comm]
      simp [← Finset.sum_mul, h2]
    · have hsub : ∀ F : ι → ℝ, F K = 0 → ∑ a, F a = ∑ a : {a // a ≠ K}, F a := fun F hF => by
        rw [← Finset.sum_subtype ((Finset.univ : Finset ι).erase K) (by simp) F,
          Finset.sum_erase _ hF]
      simp only [Matrix.transpose_apply, Matrix.mul_apply]
      rw [hsub _ (by simp [hP, hi])]
      have hd := congrFun (congrFun hdiag ⟨i, hi⟩) ⟨j, hj⟩
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply] at hd
      simp only [Subtype.mk.injEq] at hd
      rw [dif_neg hi, ← hd]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.transpose_apply, Matrix.mul_apply, hsub _ (by simp [hP, hj])]
      simp [hP, hi, hj, a.2, hB]
      exact Or.inl (Finset.sum_congr rfl fun b _ => by simp [b.2])

/-- A skew matrix of size two has non-negative determinant. -/
theorem det_nonneg_of_skew_of_card_two {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix κ κ ℝ} (hT : ∀ i j, T i j = -T j i) (hc : Fintype.card κ = 2) : 0 ≤ T.det := by
  set e := Fintype.equivFinOfCardEq hc
  rw [← Matrix.det_submatrix_equiv_self e.symm T, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]
  have h0 := hT (e.symm 0) (e.symm 0)
  have h1 := hT (e.symm 1) (e.symm 1)
  rw [show T (e.symm 0) (e.symm 0) = 0 by linarith, hT (e.symm 1) (e.symm 0)]
  nlinarith [sq_nonneg (T (e.symm 0) (e.symm 1))]

/-- The block on the range of an injection. -/
theorem det_toSquareBlockProp_range {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (X : Matrix κ κ ℝ) :
    (X.toSquareBlockProp fun r => ∃ i, f i = r).det = (X.submatrix f f).det :=
  by
  classical
  let e : ι ≃ {r // ∃ i, f i = r} := Equiv.ofInjective f hf
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl

/-- A matrix that is the identity in the rows outside the range of an injection. -/
theorem det_eq_det_submatrix_of_rows {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) {X : Matrix κ κ ℝ}
    (hX : ∀ r, (¬ ∃ i, f i = r) → X r = Pi.single r 1) : X.det = (X.submatrix f f).det := by
  have h1 : (X.toSquareBlockProp fun r => ¬ ∃ i, f i = r) = 1 := by
    refine Matrix.ext fun r c => ?_
    change X r c = _
    rw [hX r r.2]
    simp [Matrix.one_apply, Pi.single_apply, Subtype.ext_iff, eq_comm]
  rw [Matrix.twoBlockTriangular_det X (fun r => ∃ i, f i = r) fun r hr c ⟨i, hi⟩ => by
      rw [hX r hr, Pi.single_apply, if_neg]
      exact fun hc => hr ⟨i, hi.trans hc⟩,
    det_toSquareBlockProp_range hf, h1, Matrix.det_one, mul_one]

/-- A matrix that is diagonal in the rows at the non-zero `d i` and triangular at `K`. -/
theorem det_eq_det_block_mul_prod (D : Matrix ι ι ℝ) (K : ι) (d : ι → ℝ) (hdK : d K = 0)
    (hrow : ∀ i ≠ K, d i ≠ 0 → ∀ j, D i j = if i = j then d i else 0)
    (hK : ∀ j ≠ K, d j = 0 → D K j = 0) (hKK : D K K = 1) :
    D.det = (D.toSquareBlockProp fun i => i ≠ K ∧ d i = 0).det *
      ∏ i ∈ Finset.univ.filter fun i => d i ≠ 0, d i := by
  rw [Matrix.twoBlockTriangular_det D (fun i => i ≠ K ∧ d i = 0) fun i hi j hj => by
    rcases eq_or_ne i K with rfl | hiK
    · exact hK j hj.1 hj.2
    · rw [hrow i hiK (fun hc => hi ⟨hiK, hc⟩), if_neg]
      rintro rfl
      exact hi hj]
  congr 1
  set p := fun i : ι => ¬ (i ≠ K ∧ d i = 0) with hp
  rw [Matrix.twoBlockTriangular_det' (D.toSquareBlockProp p) (fun i => i.1 ≠ K)
    fun i hi j hj => by
      change D i.1 j.1 = 0
      rw [hrow _ hi (fun hc => i.2 ⟨hi, hc⟩), if_neg]
      exact fun e => hi (e.trans (not_not.1 hj))]
  have e2 : ((D.toSquareBlockProp p).toSquareBlockProp fun i => ¬ i.1 ≠ K) = 1 := by
    refine Matrix.ext fun i j => ?_
    have hi : i.1.1 = K := not_not.1 i.2
    have hj : j.1.1 = K := not_not.1 j.2
    change D i.1.1 j.1.1 = _
    rw [hi, hj, hKK, show i = j from Subtype.ext (Subtype.ext (hi.trans hj.symm)),
      Matrix.one_apply_eq]
  have e1 : ((D.toSquareBlockProp p).toSquareBlockProp fun i => i.1 ≠ K) =
      Matrix.diagonal fun i => d i.1.1 := by
    refine Matrix.ext fun i j => ?_
    change D i.1.1 j.1.1 = _
    rw [hrow _ i.2 (fun hc => i.1.2 ⟨i.2, hc⟩), Matrix.diagonal_apply]
    simp [Subtype.ext_iff]
  rw [e1, e2, Matrix.det_one, mul_one, Matrix.det_diagonal]
  refine Finset.prod_bij (fun i _ => i.1.1) (fun i _ => Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun hc => i.1.2 ⟨i.2, hc⟩⟩)
    (fun i _ i' _ e => Subtype.ext (Subtype.ext e)) (fun i hi => ?_) fun i _ => rfl
  have hd := (Finset.mem_filter.1 hi).2
  exact ⟨⟨⟨i, fun hc => hd hc.2⟩, fun hc => hd (by rw [show i = K from hc]; exact hdK)⟩,
    Finset.mem_univ _, rfl⟩

/-- The coefficients of a matrix of series between constant matrices. -/
theorem coeff_map_C_mul_mul_map_C {κ : Type*} [Fintype κ] (A R : Matrix κ κ ℝ)
    (M : Matrix κ κ (PowerSeries ℝ)) (k : ℕ) (r c : κ) :
    PowerSeries.coeff k ((A.map PowerSeries.C * M * R.map PowerSeries.C :
      Matrix κ κ (PowerSeries ℝ)) r c) =
      A r ⬝ᵥ M.map (PowerSeries.coeff k) *ᵥ fun b => R b c := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_C, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Linear

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : List (Fin (m + 1 - 1) × Bool)} {g : Fin (m + 1) → ι} {f : ι → Fin (m + 1)}
  {E : Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- The constant term of the row of a strand that is not a slot. -/
theorem loopTerm_zero_apply (a : ι → ℝ) {r : Fin (m + 1)} (hr : ¬ ∃ i, f i = r)
    (k : Fin (m + 1)) :
    loopTerm w g f a 0 r k =
      (if Braid.strandPerm w r = k then 1 else 0) - if r = k then 1 else 0 := by
  classical
  rw [loopTerm, Matrix.of_apply, loopMatrix_of_forall_ne a hr]
  change PowerSeries.coeff 0 (expSeries (multiRow (colourChar g a) (Braid.artinRelator w r) k)) = _
  rw [Braid.artinRelator, Braid.artinWordEquiv_of_eq_strandConjugator]
  simp [multiRow_mul, multiRow_inv, multiRow_of, Pi.single_apply, apply_ite expSeries,
    apply_ite PowerSeries.constantCoeff, eq_comm]
  ring

namespace IsLabelledWord

variable (h : IsLabelledWord w g f E)
include h

omit [DecidableEq ι] in
/-- The tree of the cycles. -/
theorem det_kept_block (a : ι → ℝ) :
    ((loopTerm w g f a 0).toSquareBlockProp fun r => ¬ ∃ i, f i = r).det =
      (-1) ^ (m + 1 - Fintype.card ι) := by
  classical
  have hex : ∀ r : Fin (m + 1), ∃ t : ℕ, ((Braid.strandPerm w) ^ t) r = f (g r) := fun r =>
    (h.sameCycle_slot r).symm.exists_nat_pow_eq
  set dist : {r : Fin (m + 1) // ¬ ∃ i, f i = r} → ℕ := fun r => Nat.find (hex r) with hdist
  set S := (loopTerm w g f a 0).toSquareBlockProp fun r => ¬ ∃ i, f i = r
  have hS : ∀ i j, S i j =
      (if Braid.strandPerm w i.1 = j.1 then 1 else 0) - if i = j then 1 else 0 := fun i j => by
    rw [show S i j = loopTerm w g f a 0 i.1 j.1 from rfl, loopTerm_zero_apply a i.2]
    simp [Subtype.ext_iff]
  have hstep : ∀ i j, Braid.strandPerm w i.1 = j.1 → dist j < dist i := fun i j hij => by
    have hspec := Nat.find_spec (hex i.1)
    obtain ⟨t, ht⟩ : ∃ t, Nat.find (hex i.1) = t + 1 := by
      refine ⟨Nat.find (hex i.1) - 1, ?_⟩
      have : Nat.find (hex i.1) ≠ 0 := fun h0 => by
        rw [h0, pow_zero, Equiv.Perm.one_apply] at hspec
        exact i.2 ⟨_, hspec.symm⟩
      omega
    have hle : Nat.find (hex j.1) ≤ t := by
      refine Nat.find_min' _ ?_
      rw [ht, pow_succ, Equiv.Perm.mul_apply, hij] at hspec
      rw [hspec, ← hij, h.label_perm]
    change Nat.find (hex j.1) < Nat.find (hex i.1)
    omega
  have htri : S.transpose.BlockTriangular dist := fun i j hji => by
    rw [Matrix.transpose_apply, hS, if_neg fun hc => absurd (hstep j i hc) (by omega),
      if_neg (by rintro rfl; omega), sub_zero]
  rw [← Matrix.det_transpose, htri.det, Finset.prod_congr rfl fun d _ => show
    (S.transpose.toSquareBlock dist d).det =
      (-1 : ℝ) ^ ((Finset.univ : Finset _).filter fun i => dist i = d).card by
    have hneg : S.transpose.toSquareBlock dist d = -1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, hS,
        if_neg fun hc => absurd (hstep j i hc) (by omega), Matrix.neg_apply, Matrix.one_apply]
      simp only [Subtype.mk.injEq, eq_comm, zero_sub]
    rw [hneg, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_subtype],
    Finset.prod_pow_eq_pow_sum,
    ← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image_of_mem dist (Finset.mem_univ x)]
  rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
    show Fintype.card {r // ∃ i, f i = r} = Fintype.card ι from
      Fintype.card_eq.2 ⟨(Equiv.ofInjective f h.injective_slot).symm⟩]

/-- In a basis that makes `E` diagonal the determinant of the loop matrix is a power of `X` times
a series whose constant term is, up to sign, the determinant of a skew form on the kernel times
the non-zero diagonal entries. -/
theorem exists_det_loopMatrix_eq (h1 : E *ᵥ 1 = 0) (hlast : f (g (Fin.last m)) = Fin.last m)
    {P : Matrix ι ι ℝ} {d : ι → ℝ} (hP : IsUnit P.det)
    (hPK : ∀ i ≠ g (Fin.last m), P (g (Fin.last m)) i = 0)
    (hPone : ∀ i, P i (g (Fin.last m)) = 1) (hdK : d (g (Fin.last m)) = 0)
    (hPd : P.transpose * E * P = Matrix.diagonal d) :
    ∃ (B : PowerSeries ℝ)
      (T : Matrix {i // i ≠ g (Fin.last m) ∧ d i = 0} {i // i ≠ g (Fin.last m) ∧ d i = 0} ℝ),
      (∀ i j, T i j = -T j i) ∧
      PowerSeries.C (P.det * P.det) * expSeries ((loopMatrix w g f 1).updateRow (Fin.last m)
          (Pi.single (Fin.last m) 1)).det =
        PowerSeries.X ^ Fintype.card {i // i ≠ g (Fin.last m) ∧ d i = 0} * B ∧
      PowerSeries.constantCoeff B = (-1) ^ (m + 1 - Fintype.card ι) *
        (T.det * ∏ i ∈ Finset.univ.filter fun i => d i ≠ 0, d i) := by
  classical
  set K := g (Fin.last m) with hK
  set L := Fin.last m
  have hinj := h.injective_slot
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) (PowerSeries ℝ) :=
    expSeries.mapMatrix ((loopMatrix w g f 1).updateRow L (Pi.single L 1)) with hM
  have hker : ∀ i, d i = 0 → E *ᵥ (fun k => P k i) = 0 := fun i hi => by
    have h0 : P.transpose *ᵥ (E *ᵥ fun k => P k i) = 0 := funext fun j => by
      have := congrFun (congrFun hPd j) i
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply] at this
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine (Eq.trans ?_ this).trans ?_
      · simp [Matrix.mul_apply]
      · split_ifs with hji
        · rw [hji, hi]
        · rfl
    exact Matrix.eq_zero_of_mulVec_eq_zero (by rw [Matrix.det_transpose]; exact hP.ne_zero) h0
  -- the changes of basis
  set row := fun i : ι => if i ≠ K ∧ d i = 0 then fun r => -formRow w g f (fun k => P k i) r
      else Function.extend f (fun k => P k i) 0
  set L₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (Function.extend f row fun r => Pi.single r 1) with hL₀
  set R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k c =>
    Function.extend f (fun i => P (g k) i) (fun c' => if k = c' then 1 else 0) c with hR₀
  have hLslot : ∀ i, L₀ (f i) = row i := fun i => by
    funext r
    simp [hL₀, hinj.extend_apply]
  have hLkept : ∀ r, (¬ ∃ i, f i = r) → L₀ r = Pi.single r 1 := fun r hr => by
    funext c
    simp [hL₀, Function.extend_apply' _ _ _ hr]
  have hRslot : ∀ k i, R₀ k (f i) = P (g k) i := fun k i => by
    simp [hR₀, hinj.extend_apply]
  have hRkept : ∀ k c, (¬ ∃ i, f i = c) → R₀ k c = if k = c then 1 else 0 := fun k c hc => by
    simp [hR₀, Function.extend_apply' _ _ _ hc]
  have hLdet : L₀.det = P.det := by
    rw [det_eq_det_submatrix_of_rows hinj hLkept, ← Matrix.det_transpose P]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.submatrix_apply, hLslot, row, Matrix.transpose_apply]
    split_ifs <;> simp [h.formRow_slot, hinj.extend_apply]
  have hRdet : R₀.det = P.det := by
    rw [← Matrix.det_transpose, det_eq_det_submatrix_of_rows hinj fun c hc => funext fun k => by
      simp [hRkept k c hc, Pi.single_apply], ← Matrix.det_transpose P]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp [hRslot, h.label_slot]
  -- the changed matrix
  set N : Matrix (Fin (m + 1)) (Fin (m + 1)) (PowerSeries ℝ) :=
    L₀.map PowerSeries.C * M * R₀.map PowerSeries.C with hN
  have hMrow : ∀ r c, r ≠ L → ∀ k, PowerSeries.coeff k (M r c) = loopTerm w g f 1 k r c :=
    fun r c hr k => by
      simp [hM, Matrix.updateRow_ne hr, loopTerm]
  have hMlast : ∀ c, PowerSeries.constantCoeff (M L c) = if L = c then 1 else 0 := fun c => by
    rcases eq_or_ne L c with rfl | hc
    · simp [hM]
    · simp [hM, hc, hc.symm]
  have hzero : ∀ y : Fin (m + 1) → ℝ, ∀ r, r ≠ L → ∀ k,
      (M.map (PowerSeries.coeff k) *ᵥ y) r = (loopTerm w g f 1 k *ᵥ y) r := fun y r hr k => by
    simp [Matrix.mulVec, dotProduct, hMrow r _ hr]
  have hZrow : ∀ i, i ≠ K → d i = 0 → ∀ k (y : Fin (m + 1) → ℝ),
      L₀ (f i) ⬝ᵥ M.map (PowerSeries.coeff k) *ᵥ y =
        -(formRow w g f (fun k => P k i) ⬝ᵥ loopTerm w g f 1 k *ᵥ y) := fun i hiK hi k y => by
    simp only [hLslot, row, if_pos (And.intro hiK hi)]
    rw [show (fun r => -formRow w g f (fun k => P k i) r) =
      -formRow w g f (fun k => P k i) from rfl, neg_dotProduct, neg_inj]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases eq_or_ne r L with rfl | hr
    · rw [show L = f K from hlast.symm, h.formRow_slot, hPK i hiK]
      simp
    · rw [hzero y r hr]
  set zr := fun r : Fin (m + 1) => ∃ i, (i ≠ K ∧ d i = 0) ∧ f i = r with hzr
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) (PowerSeries ℝ) := Matrix.of fun r c =>
    if zr r then PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (N r c) else N r c with hB
  have hsplit : N = Matrix.of fun r c => (if zr r then PowerSeries.X else 1) * B r c := by
    refine Matrix.ext fun r c => ?_
    simp only [Matrix.of_apply, hB]
    split_ifs with hr
    · obtain ⟨i, hi, rfl⟩ := hr
      refine PowerSeries.ext fun n => ?_
      cases n with
      | zero =>
        rw [hN, coeff_map_C_mul_mul_map_C, hZrow i hi.1 hi.2, Matrix.dotProduct_mulVec,
          (loopTerm_add 1 fun k => P k i).1, (h.formRow_vecMul (hker i hi.2)).1,
          zero_dotProduct, neg_zero]
        simp
      | succ n => simp [PowerSeries.coeff_succ_X_mul]
    · rw [one_mul]
  set B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := PowerSeries.constantCoeff.mapMatrix B with hB₀
  have hB₀row : ∀ r c, ¬ zr r → B₀ r c =
      L₀ r ⬝ᵥ M.map (PowerSeries.coeff 0) *ᵥ fun b => R₀ b c := fun r c hr => by
    rw [← coeff_map_C_mul_mul_map_C, ← hN]
    simp [hB₀, hB, hr]
  have hkept : ∀ r, (¬ ∃ i, f i = r) → ∀ c,
      B₀ r c = (loopTerm w g f 1 0 *ᵥ fun b => R₀ b c) r := fun r hr c => by
    rw [hB₀row r c fun ⟨i, _, hi⟩ => hr ⟨i, hi⟩, hLkept r hr, single_dotProduct, one_mul,
      hzero _ r fun e => hr ⟨K, hlast.trans e.symm⟩]
  have hkept0 : ∀ r, (¬ ∃ i, f i = r) → ∀ j, B₀ r (f j) = 0 := fun r hr j => by
    rw [hkept r hr, show (fun b => R₀ b (f j)) = (fun k => P k j) ∘ g from
        funext fun b => hRslot b j,
      (loopTerm_add 1 fun k => P k j).1, h.loopTerm_zero_mulVec, Function.extend_apply' _ _ _ hr,
      Pi.zero_apply]
  have hkeptBlock : (B₀.toSquareBlockProp fun r => ¬ ∃ i, f i = r).det =
      (-1) ^ (m + 1 - Fintype.card ι) := by
    rw [← h.det_kept_block 1]
    refine congrArg Matrix.det (Matrix.ext fun r c => ?_)
    change B₀ r c = loopTerm w g f 1 0 r c
    rw [hkept r r.2]
    simp [Matrix.mulVec, dotProduct, hRkept _ _ c.2]
  set D : Matrix ι ι ℝ := B₀.submatrix f f
  have hcol : ∀ j, (fun b => R₀ b (f j)) = (fun k => P k j) ∘ g := fun j =>
    funext fun b => hRslot b j
  have hDZ : ∀ i, i ≠ K → d i = 0 → ∀ j, D i j =
      -kernelForm w g f (fun k => P k i) (fun k => P k j) 1 := fun i hiK hi j => by
    have hzi : zr (f i) := ⟨i, ⟨hiK, hi⟩, rfl⟩
    calc D i j = PowerSeries.coeff 1 (N (f i) (f j)) := by simp [D, hB₀, hB, hzi]
      _ = _ := by rw [hN, coeff_map_C_mul_mul_map_C, hZrow i hiK hi, hcol, kernelForm]
  have hDrest : ∀ i, ¬ (i ≠ K ∧ d i = 0) → ∀ j, D i j =
      (∑ k ∈ Finset.univ.erase K, P k i * (E *ᵥ fun l => P l j) k) + P K i * P K j := by
    intro i hi j
    rw [show D i j = B₀ (f i) (f j) from rfl,
      hB₀row _ _ fun ⟨i', hi', e⟩ => hi (hinj e ▸ hi'), hLslot]
    simp only [row, if_neg hi, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
        (fun r _ hr => by
          rw [Function.extend_apply' _ _ _ fun ⟨i', hi'⟩ => hr (Finset.mem_image.2
            ⟨i', Finset.mem_univ _, hi'⟩), Pi.zero_apply, zero_mul]),
      Finset.sum_image hinj.injOn, ← Finset.add_sum_erase _ _ (Finset.mem_univ K), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [hinj.extend_apply, hzero _ _ (by
        rw [← hlast]; exact fun e => Finset.ne_of_mem_erase hl (hinj e)), hcol,
        (loopTerm_add 1 fun l => P l j).1, h.loopTerm_zero_mulVec, hinj.extend_apply]
    · rw [hinj.extend_apply, hlast]
      simp only [hcol]
      simp [Matrix.mulVec, dotProduct, hMlast, hK]
  have hdiag : ∀ i ≠ K, ∀ j,
      (∑ k ∈ Finset.univ.erase K, P k i * (E *ᵥ fun l => P l j) k) =
        if i = j then d i else 0 := fun i hi j => by
    rw [Finset.sum_erase _ (by rw [hPK i hi, zero_mul]),
      show (if i = j then d i else 0) = (P.transpose * E * P) i j by
        rw [hPd, Matrix.diagonal_apply],
      Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hDdet : D.det = (D.toSquareBlockProp fun i => i ≠ K ∧ d i = 0).det *
      ∏ i ∈ Finset.univ.filter fun i => d i ≠ 0, d i := by
    refine det_eq_det_block_mul_prod D K d hdK (fun i hi hdi j => ?_) (fun j hj hdj => ?_) ?_
    · rw [hDrest i (fun hc => hdi hc.2), hdiag i hi, hPK i hi, zero_mul, add_zero]
    · rw [hDrest K (fun hc => hc.1 rfl), hker j hdj, hPK j hj]
      simp
    · rw [hDrest K (fun hc => hc.1 rfl), hker K hdK, hPone]
      simp
  refine ⟨B.det, D.toSquareBlockProp fun i => i ≠ K ∧ d i = 0, fun i j => ?_, ?_, ?_⟩
  · change D i.1 j.1 = -D j.1 i.1
    rw [hDZ i i.2.1 i.2.2, hDZ j j.2.1 j.2.2, neg_neg,
      h.kernelForm_swap (hker _ i.2.2) (hker _ j.2.2) h1]
  · have hNdet : N.det = PowerSeries.C (P.det * P.det) * M.det := by
      rw [hN, Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det PowerSeries.C L₀, ← RingHom.map_det PowerSeries.C R₀, hLdet, hRdet,
        map_mul]
      ring
    rw [RingHom.map_det, ← hM, ← hNdet, hsplit, Matrix.det_mul_column, Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const, Fintype.card_subtype,
      show Finset.univ.filter zr =
          (Finset.univ.filter fun i => i ≠ K ∧ d i = 0).map ⟨f, hinj⟩ by ext; simp [hzr],
      Finset.card_map]
  · rw [RingHom.map_det, ← hB₀, Matrix.twoBlockTriangular_det B₀ (fun r => ∃ i, f i = r)
        fun r hr c ⟨i, hi⟩ => hi ▸ hkept0 r hr i,
      det_toSquareBlockProp_range hinj, hkeptBlock, hDdet, mul_comm]

/-- **The sign of the leading coefficient of the last cofactor.** -/
theorem coeff_adjugate_sign (hE : E.IsSymm) (h1 : E *ᵥ 1 = 0)
    (hlast : f (g (Fin.last m)) = Fin.last m) (hrank : E.rank + 3 ≤ Fintype.card ι) :
    (∀ d < Fintype.card ι + 1, PowerSeries.coeff d (expSeries
      ((multiMatrix (Braid.artinRelator w) (colourChar g 1)).adjugate
        (Fin.last m) (Fin.last m))) = 0) ∧
      0 ≤ (-1) ^ (m + (Fintype.card ι - 1) + E.negInertia) *
        PowerSeries.coeff (Fintype.card ι + 1) (expSeries
          ((multiMatrix (Braid.artinRelator w) (colourChar g 1)).adjugate
            (Fin.last m) (Fin.last m))) := by
  set χ := colourChar g (1 : ι → ℝ) with hχ
  set J := multiMatrix (Braid.artinRelator w) χ with hJ
  set K := g (Fin.last m) with hK
  set L := Fin.last m
  have hinj := h.injective_slot
  have hne : ∀ i ≠ K, f i ≠ L := fun i hi hc => hi (hinj (hc.trans hlast.symm))
  -- the cofactor through the loop rows
  set v := fun i : {i // i ≠ K} => multiRow χ (Dichromatic.loopWord w (f i))
  set Q := (loopMatrix w g f 1).updateRow L (Pi.single L 1) with hQ
  have hrows : (replaceRows J (fun i : {i // i ≠ K} => f i) v).updateRow L (Pi.single L 1) = Q := by
    refine Matrix.ext fun r k => ?_
    rcases eq_or_ne r L with rfl | hr
    · simp [hQ]
    rw [hQ, Matrix.updateRow_ne hr, Matrix.updateRow_ne hr]
    by_cases hs : ∃ i, f i = r
    · obtain ⟨i, rfl⟩ := hs
      have hi : i ≠ K := fun hc => hr (hc ▸ hlast)
      rw [loopMatrix_slot hinj]
      exact congrFun (Function.Injective.extend_apply (hinj.comp Subtype.val_injective) v J
        ⟨i, hi⟩) k
    · rw [loopMatrix_of_forall_ne 1 hs]
      exact congrFun (Function.extend_apply' v J r fun ⟨i, hi⟩ => hs ⟨i, hi⟩) k
  have hdet := det_replaceRows (J := J) (f := fun i : {i // i ≠ K} => f i) (v := v)
    (z := fun i => 1 - single (χ (FreeGroup.of (f i))).toAdd (1 : ℤ))
    (u := fun i => loopCoeff w χ (f i)) (K := L)
    (hinj.comp Subtype.val_injective) (fun i => hne i i.2)
    (fun i => smul_multiRow_loopWord (h.colourChar_relator 1) (f i)
      (Multiplicative.toAdd.injective ((h.loop i 1).trans (by rw [h1]; simp))))
    (fun i i' hii => h.loopCoeff_eq_zero_of_ne χ (by
      rw [h.label_slot]; exact fun hc => hii (Subtype.ext hc.symm)))
    (fun i => h.loopCoeff_eq_zero_of_ne χ (fun hc => i.2 hc.symm)) (Pi.single L 1)
  rw [hrows, ← Matrix.adjugate_apply J L L] at hdet
  have hdetS := congrArg expSeries hdet
  rw [map_mul, map_mul, map_prod, map_prod] at hdetS
  -- the factors `1 - τ`
  set z : PowerSeries ℝ := expSeries (1 - single (-1 : ℝ) (1 : ℤ))
  obtain ⟨z₁, hz₁⟩ : PowerSeries.X ∣ z := PowerSeries.X_dvd_iff.2 (by simp [z])
  have hz₁0 : PowerSeries.constantCoeff z₁ = 1 := by
    have := congrArg (PowerSeries.coeff 1) hz₁
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    simp [z, coeff_one_expSeries_single, PowerSeries.coeff_one]
  have hprod : ∏ i : {i // i ≠ K}, expSeries (1 - single (χ (FreeGroup.of (f i))).toAdd (1 : ℤ)) =
      PowerSeries.X ^ (Fintype.card ι - 1) * z₁ ^ (Fintype.card ι - 1) := by
    rw [← mul_pow, ← hz₁]
    simp [z, hχ, colourChar_of]
  rw [hprod] at hdetS
  obtain ⟨P, d, hP, hPK, hPone, hdK, hPd⟩ := exists_congr_diagonal_of_mulVec_one hE K h1
  obtain ⟨B, T, hskew, hB, hB0⟩ := h.exists_det_loopMatrix_eq h1 hlast hP hPK hPone hdK hPd
  set k := Fintype.card {i // i ≠ K ∧ d i = 0} with hk
  -- the sizes
  have hrankd : E.rank = (Finset.univ.filter fun i => d i ≠ 0).card := by
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det P.transpose E (by rwa [Matrix.det_transpose]),
      ← Matrix.rank_mul_eq_left_of_isUnit_det P (P.transpose * E) hP, hPd, Matrix.rank_diagonal,
      Fintype.card_subtype]
  have hsize : k + 1 + (Finset.univ.filter fun i => d i ≠ 0).card = Fintype.card ι := by
    have h' : Finset.univ.filter (fun i => d i = 0) =
        insert K (Finset.univ.filter fun i => i ≠ K ∧ d i = 0) := by
      ext i
      by_cases hi : i = K <;> simp [hi, hdK]
    rw [hk, Fintype.card_subtype, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => d i = 0), h',
      Finset.card_insert_of_notMem (by simp)]
  -- the series
  have hunit : IsUnit ((∏ i : {i // i ≠ K}, expSeries (loopCoeff w χ (f i) (f i))) *
      PowerSeries.C (P.det * P.det)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [loopCoeff_self, hP.ne_zero]
  obtain ⟨V, hV⟩ := hunit
  set x := expSeries (J.adjugate L L)
  have hx : x = PowerSeries.X ^ (Fintype.card ι - 1 + k) *
      ((↑V⁻¹ : PowerSeries ℝ) * z₁ ^ (Fintype.card ι - 1) * B) := by
    have : (V : PowerSeries ℝ) * x = PowerSeries.X ^ (Fintype.card ι - 1 + k) *
        (z₁ ^ (Fintype.card ι - 1) * B) := by
      rw [hV, pow_add]
      linear_combination (-PowerSeries.C (P.det * P.det)) * hdetS +
        PowerSeries.X ^ (Fintype.card ι - 1) * z₁ ^ (Fintype.card ι - 1) * hB
    rw [← Units.inv_mul_cancel_left V x, this]
    ring
  have hvanish : ∀ e, e < Fintype.card ι - 1 + k → PowerSeries.coeff e x = 0 := fun e he => by
    rw [hx, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  refine ⟨fun e he => hvanish e (by omega), ?_⟩
  rcases lt_or_eq_of_le (show 2 ≤ k by omega) with hk3 | hk2
  · rw [hvanish _ (by omega), mul_zero]
  rw [hx, show Fintype.card ι + 1 = Fintype.card ι - 1 + k by omega,
    PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_pow, hz₁0, one_pow,
    mul_one, hB0]
  have hVinv : PowerSeries.constantCoeff (↑V⁻¹ : PowerSeries ℝ) = (P.det * P.det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have := congrArg PowerSeries.constantCoeff (Units.inv_mul V)
    rw [map_mul, hV] at this
    simpa [loopCoeff_self] using this
  have hT : 0 ≤ T.det := det_nonneg_of_skew_of_card_two hskew hk2.symm
  have hneg : E.negInertia = (Finset.univ.filter fun i => d i < 0).card := by
    have hEh : E.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hE.eq]
    rw [← hEh.negInertia_congr P hP, hPd, Matrix.negInertia_diagonal, Fintype.card_subtype]
  have hpos : 0 ≤ (-1 : ℝ) ^ E.negInertia *
      ∏ i ∈ Finset.univ.filter fun i => d i ≠ 0, d i := by
    rw [hneg, show Finset.univ.filter (fun i => d i < 0) =
      (Finset.univ.filter fun i => d i ≠ 0).filter (fun i => d i < 0) by
        ext i; simpa using fun hlt => ne_of_lt hlt,
      ← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs <;> nlinarith
  have hsign : (-1 : ℝ) ^ (m + (Fintype.card ι - 1)) * (-1) ^ (m + 1 - Fintype.card ι) = 1 := by
    have : Fintype.card ι ≤ m + 1 := by
      simpa using Fintype.card_le_of_injective f hinj
    rw [← pow_add, show m + (Fintype.card ι - 1) + (m + 1 - Fintype.card ι) = 2 * m by omega,
      pow_mul, neg_one_sq, one_pow]
  rw [hVinv, pow_add]
  calc (0 : ℝ) ≤ (P.det * P.det)⁻¹ * T.det *
        ((-1) ^ E.negInertia * ∏ i ∈ Finset.univ.filter fun i => d i ≠ 0, d i) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 (mul_self_nonneg _)) hT) hpos
    _ = _ := by linear_combination (-((P.det * P.det)⁻¹ * T.det *
        ((-1) ^ E.negInertia * ∏ i ∈ Finset.univ.filter fun i => d i ≠ 0, d i))) * hsign

end IsLabelledWord

end Lescop

end
