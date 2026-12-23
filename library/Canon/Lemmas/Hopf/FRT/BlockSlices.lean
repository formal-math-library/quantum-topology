/-
The slices of the tensor powers of a matrix whose entries are matrices.
-/
import Canon.Lemmas.Hopf.FRT.InvariantForms
import Canon.Lemmas.Hopf.FRT.DualPairing
import Canon.Lemmas.Hopf.FRT.VectorSymmetry

/-!
# Slices of block matrices

Let the entries of `L` be matrices. The slice `(s, t)` of its tensor power on words of length `p`
is the matrix of the entries `(s, t)`. For the words one letter longer the slices are the sums of
tensor products of a slice of one letter and a slice of the rest, so they are triangular when
those of one letter are, and the slices next to the diagonal grow as skew primitive elements do.

## Main definitions

* `Bialgebra.FRT.consWord`: the tensor product of a matrix on a letter with one on words.
* `Bialgebra.FRT.sliceWord`: the slices.

## Main results

* `Bialgebra.FRT.intertwines_iff_slices`, `Bialgebra.FRT.isNatural_of_forall_intertwines`.
* `Bialgebra.FRT.sliceWord_eq_diagonal_mul_wordRep`.
-/

open scoped TensorProduct

open Finset Matrix Coalgebra WithConv

universe u v w

namespace Bialgebra.FRT

variable {k : Type u} [Field k] {ι : Type}

/-- The tensor product of a matrix on the first letter with a matrix on the other letters. -/
def consWord {p : ℕ} (x : Matrix ι ι k) (y : Matrix (Fin p → ι) (Fin p → ι) k) :
    Matrix (Fin (p + 1) → ι) (Fin (p + 1) → ι) k :=
  Matrix.of fun I J => x (I 0) (J 0) * y (Fin.tail I) (Fin.tail J)

/-- The entries of a product over one more letter. -/
@[simp]
theorem consWord_apply {p : ℕ} (x : Matrix ι ι k) (y : Matrix (Fin p → ι) (Fin p → ι) k)
    (I J : Fin (p + 1) → ι) :
    consWord x y I J = x (I 0) (J 0) * y (Fin.tail I) (Fin.tail J) := rfl

/-- The transpose of a tensor product. -/
theorem consWord_transpose {p : ℕ} (x : Matrix ι ι k) (y : Matrix (Fin p → ι) (Fin p → ι) k) :
    (consWord x y)ᵀ = consWord xᵀ yᵀ := rfl

variable [DecidableEq ι]

/-- The tensor product of two diagonal matrices. -/
theorem consWord_diagonal {p : ℕ} (a : ι → k) (b : (Fin p → ι) → k) :
    consWord (diagonal a) (diagonal b) =
      diagonal fun I : Fin (p + 1) → ι => a (I 0) * b (Fin.tail I) := by
  ext I J
  by_cases h : I = J
  · subst h
    simp
  · rw [consWord_apply, diagonal_apply_ne _ h]
    by_cases h0 : I 0 = J 0
    · rw [diagonal_apply_ne b fun ht => h ?_, mul_zero]
      rw [← Fin.cons_self_tail I, ← Fin.cons_self_tail J, h0, ht]
    · rw [diagonal_apply_ne _ h0, zero_mul]

variable [Fintype ι]

omit [DecidableEq ι] in
/-- The product of two tensor products. -/
theorem consWord_mul {p : ℕ} (x x' : Matrix ι ι k)
    (y y' : Matrix (Fin p → ι) (Fin p → ι) k) :
    consWord x y * consWord x' y' = consWord (x * x') (y * y') := by
  ext I J
  simp only [Matrix.mul_apply, consWord_apply, sum_pi_succ, Finset.sum_mul_sum, Fin.cons_zero,
    Fin.tail_cons]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun K _ => by ring

omit [Fintype ι] in
/-- The tensor product of two identities. -/
theorem consWord_one (p : ℕ) :
    consWord (1 : Matrix ι ι k) (1 : Matrix (Fin p → ι) (Fin p → ι) k) = 1 := by
  rw [← diagonal_one, ← diagonal_one, consWord_diagonal, ← diagonal_one]
  simp

/-- The slices of the tensor powers of a matrix of matrices. -/
def sliceWord (L : Matrix ι ι (Matrix ι ι k)) (p : ℕ) :
    Matrix ι ι (Matrix (Fin p → ι) (Fin p → ι) k) :=
  Matrix.of fun s t => Matrix.of fun I J => wordMatrix L p I J s t

/-- The slices on single letters. -/
def sliceOne (L : Matrix ι ι (Matrix ι ι k)) : Matrix ι ι (Matrix ι ι k) :=
  Matrix.of fun s t => Matrix.of fun I J => L I J s t

variable {L : Matrix ι ι (Matrix ι ι k)}

/-- The slices on the empty word. -/
theorem sliceWord_zero : sliceWord L 0 = 1 := by
  refine Matrix.ext fun s t => Matrix.ext fun I J => ?_
  by_cases h : s = t <;> simp [sliceWord, Matrix.one_apply, h, Subsingleton.elim I J]

/-- The slices on words with one more letter. -/
theorem sliceWord_succ (p : ℕ) (s t : ι) :
    sliceWord L (p + 1) s t = ∑ r, consWord (sliceOne L s r) (sliceWord L p r t) := by
  ext I J
  obtain ⟨⟨i, I'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (p + 1) => ι).surjective I
  obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (p + 1) => ι).surjective J
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Matrix.sum_apply, consWord_apply, Fin.cons_zero,
    Fin.tail_cons]
  change wordMatrix L (p + 1) (Fin.cons i I') (Fin.cons j J') s t = _
  simp only [wordMatrix_cons, Matrix.mul_apply]
  rfl

/-- A scalar matrix intertwines `L` exactly when it commutes with the slices. -/
theorem intertwines_iff_slices {a b : ℕ} {g : Matrix (Fin b → ι) (Fin a → ι) k} :
    Intertwines L g ↔ ∀ s t, sliceWord L b s t * g = g * sliceWord L a s t := by
  have l : ∀ I J s t, (wordMatrix L b * g.map (algebraMap k (Matrix ι ι k))) I J s t =
      (sliceWord L b s t * g) I J := fun I J s t => by
    simp only [Matrix.mul_apply, map_apply, Matrix.sum_apply, ← Algebra.commutes (g _ J),
      ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, sliceWord, of_apply]
    exact Finset.sum_congr rfl fun K _ => mul_comm _ _
  have r : ∀ I J s t, (g.map (algebraMap k (Matrix ι ι k)) * wordMatrix L a) I J s t =
      (g * sliceWord L a s t) I J := fun I J s t => by
    simp only [Matrix.mul_apply, map_apply, Matrix.sum_apply, ← Algebra.smul_def,
      Matrix.smul_apply, smul_eq_mul, sliceWord, of_apply]
  constructor
  · exact fun h s t => Matrix.ext fun I J => by rw [← l, ← r, h]
  · exact fun h => Matrix.ext fun I J => Matrix.ext fun s t => by rw [l, r, h]

omit [DecidableEq ι] in
/-- What is intertwined by all intertwiners of `T` commutes with what commutes with `T`. -/
theorem isNatural_of_forall_intertwines {H : Type v} [Ring H] [Algebra k H] {T : Matrix ι ι H}
    {B : Type w} [Ring B] [Algebra k B] {L' : Matrix ι ι B}
    (h : ∀ (a b : ℕ) (g : Matrix (Fin b → ι) (Fin a → ι) k),
      Intertwines T g → Intertwines L' g) :
    BMW.Datum.IsNatural (k := k) T L' := by
  intro p F hF u w hw
  subst hw
  let g : Matrix (Fin 1 → ι) (Fin w.length → ι) k :=
    Matrix.of fun U I => F (U 0) (List.ofFn I)
  have hT : Intertwines T g := by
    ext U J
    have e := hF (U 0) (List.ofFn J) (List.length_ofFn)
    rw [BMW.Datum.formValue_ofFn] at e
    simp only [Matrix.mul_apply, map_apply, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp,
      wordMatrix_apply, g, of_apply] at e ⊢
    simpa [Algebra.smul_def, Algebra.commutes] using e.symm
  have e := congrFun (congrFun (h _ _ g hT) ![u]) fun p => w[p]
  simp only [Matrix.mul_apply, map_apply, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp,
    g, of_apply] at e
  have hw : List.ofFn (fun p : Fin w.length => w[p]) = w := List.ofFn_getElem
  conv_lhs => rw [← hw]
  rw [BMW.Datum.formValue_ofFn]
  simpa [hw, Algebra.smul_def, Algebra.commutes] using e.symm

section Triangular

variable [LinearOrder ι] (htri : ∀ s t, t < s → sliceOne L s t = 0)
include htri

/-- The slices are triangular. -/
theorem sliceWord_eq_zero : ∀ (p : ℕ) (s t : ι), t < s → sliceWord L p s t = 0
  | 0, s, t, h => by rw [sliceWord_zero, Matrix.one_apply_ne h.ne']
  | p + 1, s, t, h => by
    rw [sliceWord_succ]
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases lt_or_ge r s with hr | hr
    · rw [htri s r hr]; ext I J; simp
    · rw [sliceWord_eq_zero p r t (h.trans_le hr)]; ext I J; simp

/-- The diagonal slices on words with one more letter. -/
theorem sliceWord_succ_self (p : ℕ) (s : ι) :
    sliceWord L (p + 1) s s = consWord (sliceOne L s s) (sliceWord L p s s) := by
  rw [sliceWord_succ, Finset.sum_eq_single s (fun r _ hr => ?_) (by simp)]
  rcases lt_or_gt_of_ne hr with hr | hr
  · rw [htri s r hr]; ext I J; simp
  · rw [sliceWord_eq_zero htri p r s hr]; ext I J; simp

/-- The diagonal slices of diagonal slices. -/
theorem sliceWord_self {δ : ι → ι → k} (hδ : ∀ s, sliceOne L s s = diagonal (δ s)) :
    ∀ (p : ℕ) (s : ι), sliceWord L p s s = diagonal fun I : Fin p → ι => ∏ l, δ s (I l)
  | 0, s => by simp [sliceWord_zero]
  | p + 1, s => by
    rw [sliceWord_succ_self htri, hδ, sliceWord_self hδ p, consWord_diagonal]
    simp [Fin.prod_univ_succ, Fin.tail]

/-- A slice above the diagonal with nothing between that contributes. -/
theorem sliceWord_succ_of_lt (p : ℕ) {s t : ι} (hst : s < t)
    (hbetween : ∀ r, s < r → r < t → sliceOne L s r = 0 ∨ sliceWord L p r t = 0) :
    sliceWord L (p + 1) s t = consWord (sliceOne L s s) (sliceWord L p s t) +
      consWord (sliceOne L s t) (sliceWord L p t t) := by
  rw [sliceWord_succ, ← Finset.sum_pair (f := fun r =>
    consWord (sliceOne L s r) (sliceWord L p r t)) hst.ne]
  refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  rcases lt_or_gt_of_ne hr.1 with h | h
  · rw [htri s r h]; ext I J; simp
  · rcases lt_or_gt_of_ne hr.2 with h' | h'
    · rcases hbetween r h h' with e | e <;> rw [e] <;> ext I J <;> simp
    · rw [sliceWord_eq_zero htri p r t h']; ext I J; simp

/-- A slice that is zero on single letters and has nothing between that contributes is zero. -/
theorem sliceWord_eq_zero_of_sliceOne {s t : ι} (hst : s < t) (h : sliceOne L s t = 0)
    (hbetween : ∀ p r, s < r → r < t → sliceOne L s r = 0 ∨ sliceWord L p r t = 0) :
    ∀ p, sliceWord L p s t = 0
  | 0 => by rw [sliceWord_zero, Matrix.one_apply_ne hst.ne]
  | p + 1 => by
    rw [sliceWord_succ_of_lt htri p hst (hbetween p),
      sliceWord_eq_zero_of_sliceOne hst h hbetween p, h]
    ext I J
    simp

end Triangular

section Representation

variable {U : Type w} [Ring U] [Bialgebra k U] {ρ : U →ₐ[k] Matrix ι ι k}

/-- The tensor powers of `ρ` at an element with a given comultiplication, on words with one more
letter. -/
theorem wordRep_succ {κ : Type*} (S : Finset κ) {x : U} {y z : κ → U}
    (hx : comul (R := k) x = ∑ l ∈ S, y l ⊗ₜ z l) (p : ℕ) :
    wordRep ρ (p + 1) x = ∑ l ∈ S, consWord (ρ (y l)) (wordRep ρ p (z l)) := by
  ext I J
  obtain ⟨⟨i, I'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (p + 1) => ι).surjective I
  obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (p + 1) => ι).surjective J
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, wordRep_apply, wordMatrix_cons,
    LinearMap.convMul_def, Matrix.sum_apply, consWord_apply, Fin.cons_zero, Fin.tail_cons,
    LinearMap.comp_apply, hx, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply,
    coordFun_apply]

/-- The slices next to the diagonal grow like a skew primitive element. -/
theorem sliceWord_eq_diagonal_mul_wordRep [LinearOrder ι]
    (htri : ∀ s t, t < s → sliceOne L s t = 0) {δ : ι → ι → k}
    (hδ : ∀ s, sliceOne L s s = diagonal (δ s)) {s t u : ι} (hst : s < t)
    (hbetween : ∀ p r, s < r → r < t → sliceOne L s r = 0 ∨ sliceWord L p r t = 0)
    {x g h : U} (hx : comul (R := k) x = x ⊗ₜ g + h ⊗ₜ x) (hxε : counit (R := k) x = 0)
    (hg : comul (R := k) g = g ⊗ₜ g) (hgε : counit (R := k) g = 1)
    (hρx : sliceOne L s t = diagonal (δ u) * ρ x) (hρh : diagonal (δ u) * ρ h = diagonal (δ s))
    (hρg : diagonal (δ u) * ρ g = diagonal (δ t)) :
    ∀ p, sliceWord L p s t =
      (diagonal fun I : Fin p → ι => ∏ l, δ u (I l)) * wordRep ρ p x := by
  have hdiag : ∀ p, (diagonal fun I : Fin (p + 1) → ι => ∏ l, δ u (I l)) =
      consWord (diagonal (δ u)) (diagonal fun I : Fin p → ι => ∏ l, δ u (I l)) := fun p => by
    rw [consWord_diagonal]
    simp [Fin.prod_univ_succ, Fin.tail]
  have hgp : ∀ p, (diagonal fun I : Fin p → ι => ∏ l, δ u (I l)) * wordRep ρ p g =
      diagonal fun I : Fin p → ι => ∏ l, δ t (I l) := by
    intro p
    induction p with
    | zero => simp [wordRep, hgε]
    | succ p ih =>
      rw [wordRep_succ {()} (y := fun _ => g) (z := fun _ => g) (by simpa using hg) p,
        Finset.sum_singleton, hdiag, consWord_mul, ih, hρg, consWord_diagonal]
      simp [Fin.prod_univ_succ, Fin.tail]
  intro p
  induction p with
  | zero => simp [sliceWord_zero, hst.ne, wordRep, hxε]
  | succ p ih =>
    rw [sliceWord_succ_of_lt htri p hst (hbetween p), ih, hρx, hδ, ← hρh, sliceWord_self htri hδ,
      ← hgp, wordRep_succ Finset.univ (y := fun b : Bool => cond b x h)
        (z := fun b : Bool => cond b g x) (by simpa using hx) p, hdiag]
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, cond_true, cond_false, Matrix.mul_add,
      consWord_mul]
    exact add_comm _ _

/-- What commutes with the coefficients commutes with the tensor powers. -/
theorem wordRep_mul_comm_of_intertwines {a b : ℕ} {g : Matrix (Fin b → ι) (Fin a → ι) k}
    (hg : Intertwines (coordFun ρ) g) (x : U) :
    wordRep ρ b x * g = g * wordRep ρ a x := by
  ext I J
  have e := congrArg (fun φ => φ.ofConv x) (congrFun (congrFun hg I) J)
  simp only [Matrix.mul_apply, map_apply, ← Algebra.commutes (g _ J), ← Algebra.smul_def,
    WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, ← wordRep_apply] at e ⊢
  simpa [mul_comm] using e

end Representation

end Bialgebra.FRT
