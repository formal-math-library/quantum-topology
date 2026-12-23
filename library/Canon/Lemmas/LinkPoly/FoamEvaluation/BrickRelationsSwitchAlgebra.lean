/-
The algebra of the switch relation on brick webs.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The algebra of the switch relation

Pigments that may step to the right and pigments that may step to the left are two disjoint sets
`P` and `Q`.  A square with a step to the right first has one colouring for each pigment of `P`, one
with a step to the left first one for each pigment of `Q`; their degrees differ from that of the web
without steps by the difference of the numbers of pigments of the two sets above and below.

* `GlFoam.switchDegree`, `GlFoam.sum_switchDegree`: the degrees of `P` are those of `Q` and
  `n - 1, n - 3, …, 1 - n`, with `n = |P| - |Q|`.
* `GlFoam.det_switch_ne_zero`, `GlFoam.eq_zero_of_switch_rows`: a square matrix
  with rows `± 1 / (x_c - x_q)`, `q ∈ Q`, and `x_c ^ t`,
  `t < n`, has non-zero determinant, whatever the signs: let every `x_q` collide with an `x_c`.
-/

namespace GlFoam

section Degree

variable {ι : Type*} [LinearOrder ι]

/-- `1` if the first pigment is below the second, `-1` if above, `0` if they are equal. -/
def orderSign (a b : ι) : ℤ := if a < b then 1 else if b < a then -1 else 0

/-- The pigments of `P` above `a` less those below, less the same for `Q`. -/
def switchDegree (P Q : Finset ι) (a : ι) : ℤ :=
  ∑ b ∈ P, orderSign a b - ∑ b ∈ Q, orderSign a b

/-- A walk with steps `1` and `-1` telescopes. -/
theorem sum_walk {M : Type*} [AddCommGroup M] (Φ : ℤ → M) (S : Finset ι) (w : ι → ℤ) :
    ∑ a ∈ S, (Φ (∑ b ∈ S with b < a, w b + w a) - Φ (∑ b ∈ S with b < a, w b)) =
      Φ (∑ b ∈ S, w b) - Φ 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hm ih =>
    have hmem : m ∉ S := fun h => lt_irrefl m (hm m h)
    have h₁ : (insert m S).filter (· < m) = S := by
      rw [Finset.filter_insert, if_neg (lt_irrefl m), Finset.filter_true_of_mem hm]
    have h₂ : ∀ a ∈ S, (insert m S).filter (· < a) = S.filter (· < a) := fun a ha => by
      rw [Finset.filter_insert, if_neg (hm a ha).not_gt]
    have h₃ : ∑ a ∈ S, (Φ (∑ b ∈ insert m S with b < a, w b + w a) -
        Φ (∑ b ∈ insert m S with b < a, w b)) = Φ (∑ b ∈ S, w b) - Φ 0 := by
      rw [← ih]; exact Finset.sum_congr rfl fun a ha => by rw [h₂ a ha]
    rw [Finset.sum_insert hmem, h₁, h₃, Finset.sum_insert hmem, add_comm (w m)]
    abel

/-- Every sequence indexed by the integers has a sum. -/
theorem exists_antidifference {M : Type*} [AddCommGroup M] (ψ : ℤ → M) :
    ∃ Φ : ℤ → M, Φ 0 = 0 ∧ ∀ z, Φ (z + 1) - Φ z = ψ z := by
  refine ⟨fun z => ∑ t ∈ Finset.Ico 0 z, ψ t - ∑ t ∈ Finset.Ico z 0, ψ t, by simp, fun z => ?_⟩
  rcases le_or_gt 0 z with hz | hz
  · have : Finset.Ico 0 (z + 1) = insert z (Finset.Ico 0 z) := by ext; simp; omega
    simp [this, Finset.Ico_eq_empty_of_le hz,
      Finset.Ico_eq_empty_of_le (show (0 : ℤ) ≤ z + 1 by omega)]
  · have : Finset.Ico z 0 = insert z (Finset.Ico (z + 1) 0) := by ext; simp; omega
    simp [this, Finset.Ico_eq_empty_of_le hz.le,
      Finset.Ico_eq_empty_of_le (show z + 1 ≤ (0 : ℤ) by omega)]

/-- **The identity of degrees of the switch.**  With `n = |P| - |Q|`, the degrees of the pigments
of `P` are those of the pigments of `Q` together with `n - 1 - 2 t` for `t < n`. -/
theorem sum_switchDegree {M : Type*} [AddCommGroup M] (φ : ℤ → M) {P Q : Finset ι}
    (hd : Disjoint P Q) {n : ℕ} (hn : Q.card + n = P.card) :
    ∑ a ∈ P, φ (switchDegree P Q a) =
      ∑ a ∈ Q, φ (switchDegree P Q a) + ∑ t ∈ Finset.range n, φ ((n : ℤ) - 1 - 2 * t) := by
  obtain ⟨Φ, hΦ₀, hΦ⟩ := exists_antidifference fun z => φ ((n : ℤ) - 1 - 2 * z)
  set w : ι → ℤ := fun a => if a ∈ P then 1 else -1
  have hwP : ∀ a ∈ P, w a = 1 := fun a ha => if_pos ha
  have hwQ : ∀ a ∈ Q, w a = -1 := fun a ha => if_neg fun h => Finset.disjoint_left.1 hd h ha
  have hW : ∑ b ∈ P ∪ Q, w b = (n : ℤ) := by
    rw [Finset.sum_union hd, Finset.sum_congr rfl hwP, Finset.sum_congr rfl hwQ]
    simp [← hn]
  have key : ∀ a ∈ P ∪ Q,
      switchDegree P Q a = (n : ℤ) - w a - 2 * ∑ b ∈ P ∪ Q with b < a, w b := fun a ha => by
    have h : switchDegree P Q a = ∑ b ∈ P ∪ Q, w b * orderSign a b := by
      rw [Finset.sum_union hd, switchDegree, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun b hb => ?_
      · rw [hwP b hb, one_mul]
      · rw [hwQ b hb, neg_one_mul]
    rw [h, ← hW, Finset.sum_filter, Finset.mul_sum]
    refine eq_sub_of_add_eq' (eq_sub_of_add_eq ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_ite_eq' (P ∪ Q) a w |>.trans (if_pos ha),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy b a with hb | rfl | hb
    · simp [orderSign, hb, hb.ne, hb.not_gt]; ring
    · simp [orderSign]
    · simp [orderSign, hb, hb.ne', hb.not_gt]
  have hsum := sum_walk Φ (P ∪ Q) w
  rw [hW, hΦ₀, sub_zero, Finset.sum_union hd] at hsum
  have hΦn : Φ n = ∑ t ∈ Finset.range n, φ ((n : ℤ) - 1 - 2 * t) := by
    have h := Finset.sum_range_sub (fun t : ℕ => Φ t) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hΦ₀, sub_zero, hΦ] at h
    exact h.symm
  have hP : ∀ a ∈ P, Φ (∑ b ∈ P ∪ Q with b < a, w b + w a) - Φ (∑ b ∈ P ∪ Q with b < a, w b) =
      φ (switchDegree P Q a) := fun a ha => by
    rw [hwP a ha, hΦ, key a (Finset.mem_union_left _ ha), hwP a ha]
  have hQ : ∀ a ∈ Q, Φ (∑ b ∈ P ∪ Q with b < a, w b + w a) - Φ (∑ b ∈ P ∪ Q with b < a, w b) =
      -φ (switchDegree P Q a) := fun a ha => by
    have h := hΦ (∑ b ∈ P ∪ Q with b < a, w b + -1)
    simp only [neg_add_cancel_right] at h
    rw [key a (Finset.mem_union_right _ ha), hwQ a ha, ← neg_sub (Φ (_ : ℤ)), h]
    congr 2; ring
  rw [Finset.sum_congr rfl hP, Finset.sum_congr rfl hQ, Finset.sum_neg_distrib, hΦn] at hsum
  rw [← hsum]
  abel

end Degree

section Determinant

variable {ι k K : Type*} [DecidableEq ι] [CommRing k] [IsDomain k] [Field K]

open MvPolynomial in
/-- **The determinant of the switch.**  Let `P` and `Q` be disjoint sets of variables and let a
square matrix have, for `q ∈ Q`, the rows `v_q u_c s_{qc} / (x_c - x_q)` and, for `t < n`, the rows
`u_c x_c ^ t`, the columns being those of `c ∈ P`.  If the constants `s` and the scalars `u`, `v`
are non-zero, so is its determinant. -/
theorem det_switch_ne_zero (f : MvPolynomial ι k →+* K) (hf : Function.Injective f)
    {P Q : Finset ι} (hd : Disjoint P Q) {n : ℕ} (e : P ≃ Q ⊕ Fin n) (s : Q → P → k)
    (hs : ∀ q c, s q c ≠ 0) (u : P → K) (hu : ∀ c, u c ≠ 0) (v : Q → K) (hv : ∀ q, v q ≠ 0) :
    (Matrix.of fun r c => Sum.elim
      (fun q : Q => v q * u c * f (C (s q c)) / (f (X c.1) - f (X q.1)))
      (fun t : Fin n => u c * f (X c.1) ^ (t : ℕ)) (e r)).det ≠ 0 := by
  classical
  set A : Matrix (Q ⊕ Fin n) P (MvPolynomial ι k) := Matrix.of fun r c => Sum.elim
    (fun q : Q => C (s q c) * ∏ d ∈ P.erase c.1, (X d - X q.1)) (fun t : Fin n => X c.1 ^ (t : ℕ)) r
  set R : Q ⊕ Fin n → K :=
    Sum.elim (fun q : Q => v q / ∏ d ∈ P, (f (X d) - f (X q.1))) fun _ => 1
  have hne : ∀ c ∈ P, ∀ q ∈ Q, f (X c) - f (X q) ≠ 0 := fun c hc q hq h => by
    rw [sub_eq_zero] at h
    exact Finset.disjoint_left.1 hd hc (X_injective (hf h) ▸ hq)
  have hR : ∀ r, R r ≠ 0 := by
    rintro (q | t)
    · exact div_ne_zero (hv q) (Finset.prod_ne_zero_iff.2 fun d hd => hne d hd q.1 q.2)
    · exact one_ne_zero
  have hM : (Matrix.of fun r c => Sum.elim
      (fun q : Q => v q * u c * f (C (s q c)) / (f (X c.1) - f (X q.1)))
      (fun t : Fin n => u c * f (X c.1) ^ (t : ℕ)) (e r)) =
        Matrix.of fun r c => R (e r) * (u c * (A.submatrix e id).map f r c) := by
    funext r c
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, A, R]
    rcases e r with q | t
    · simp only [Sum.elim_inl, map_mul, map_prod, map_sub]
      rw [← Finset.mul_prod_erase P _ c.2]
      have h₁ := hne c.1 c.2 q.1 q.2
      have h₂ : ∏ d ∈ P.erase c.1, (f (X d) - f (X q.1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun d hd => hne d (Finset.mem_of_mem_erase hd) q.1 q.2
      field_simp
    · simp
  have hdet₀ : (Matrix.of fun r c => R (e r) * (u c * (A.submatrix e id).map f r c)) =
      Matrix.diagonal (fun r => R (e r)) * ((A.submatrix e id).map f * Matrix.diagonal u) := by
    funext r c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, mul_comm (u c)]
  rw [hM, hdet₀, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun r _ => hR _)
    (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun c _ => hu c))
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine (map_ne_zero_iff f hf).2 fun hdet => ?_
  -- every variable of `Q` is sent to that of its partner in `P`
  set φ : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    aeval fun i => if h : i ∈ Q then X (e.symm (Sum.inl ⟨i, h⟩)).1 else X i
  have hP : ∀ d ∈ P, φ (X d) = X d := fun d hdP => by
    simp [φ, Finset.disjoint_left.1 hd hdP]
  have hQ : ∀ q : Q, φ (X q.1) = X (e.symm (Sum.inl q)).1 := fun q => by simp [φ]
  have hdet' : ((A.submatrix id e.symm).map φ).det = 0 := by
    rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
      show A.submatrix id e.symm = (A.submatrix e id).submatrix e.symm e.symm by ext; simp,
      Matrix.det_submatrix_equiv_self, hdet, map_zero]
  have hblocks : (A.submatrix id e.symm).map φ = Matrix.fromBlocks
      (Matrix.diagonal fun q => C (s q (e.symm (Sum.inl q))) *
        ∏ d ∈ P.erase (e.symm (Sum.inl q)).1, (X d - X (e.symm (Sum.inl q)).1))
      0 (Matrix.of fun (t : Fin n) (q : Q) => X (e.symm (Sum.inl q)).1 ^ (t : ℕ))
      (Matrix.vandermonde fun t => X (e.symm (Sum.inr t)).1).transpose := by
    have hz : ∀ (q : Q) (b : Q ⊕ Fin n), b ≠ Sum.inl q →
        φ (C (s q (e.symm b)) * ∏ d ∈ P.erase (e.symm b).1, (X d - X q.1)) = 0 := fun q b hb => by
      rw [map_mul, map_prod, Finset.prod_eq_zero (i := (e.symm (Sum.inl q)).1), mul_zero]
      · exact Finset.mem_erase.2
          ⟨fun h => hb (e.symm.injective (Subtype.ext h)).symm, (e.symm (Sum.inl q)).2⟩
      · rw [map_sub, hP _ (e.symm (Sum.inl q)).2, hQ, sub_self]
    refine Matrix.ext ?_
    rintro (q | t) (q' | t')
    · by_cases h : q = q'
      · subst h
        simp only [A, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
          Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, map_mul, map_prod,
          map_sub, hQ]
        congr 1
        · simp [φ]
        · exact Finset.prod_congr rfl fun d hd => by rw [hP d (Finset.mem_of_mem_erase hd)]
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ h]
        exact hz q (Sum.inl q') fun h' => h (Sum.inl.inj h').symm
    · exact hz q (Sum.inr t') Sum.inr_ne_inl
    · simp [A, hP]
    · simp [A, hP, Matrix.vandermonde_apply]
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_transpose,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hdet'
  rcases hdet' with ⟨q, -, hq⟩ | hv'
  · rcases mul_eq_zero.1 hq with h | h
    · exact hs _ _ (C_eq_zero.1 h)
    · obtain ⟨d, hd', h'⟩ := Finset.prod_eq_zero_iff.1 h
      exact (Finset.mem_erase.1 hd').1 (X_injective (sub_eq_zero.1 h'))
  · exact Matrix.det_vandermonde_ne_zero_iff.2
      (fun a b h => Sum.inr_injective (e.symm.injective (Subtype.ext (X_injective h)))) hv'

open MvPolynomial in
/-- The columns of a switch matrix are independent: a vector on `P` that every row annihilates is
zero.  The rows are given with their signs and scalars, as `M` and `U`. -/
theorem eq_zero_of_switch_rows (f : MvPolynomial ι k →+* K) (hf : Function.Injective f)
    {P Q : Finset ι} (hd : Disjoint P Q) {n : ℕ} (hn : Q.card + n = P.card) (M : Q → P → K)
    (U : P → K) (v : Q → K) (hU : ∀ c, U c ≠ 0) (hv : ∀ q, v q ≠ 0)
    (hM : ∀ q c, ∃ s : k, s ≠ 0 ∧ M q c = v q * U c * f (C s) / (f (X c.1) - f (X q.1)))
    (w : P → K) (h₁ : ∀ q, ∑ c, M q c * w c = 0)
    (h₂ : ∀ t : Fin n, ∑ c, U c * f (X c.1) ^ (t : ℕ) * w c = 0) : w = 0 := by
  classical
  choose s hs hM using hM
  have e : P ≃ Q ⊕ Fin n := Fintype.equivOfCardEq (by simp [← hn])
  refine Matrix.eq_zero_of_mulVec_eq_zero (det_switch_ne_zero f hf hd e s hs U hU v hv) ?_
  funext r
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  simp only [Matrix.of_apply]
  rcases e r with q | t
  · simp only [Sum.elim_inl, ← hM]
    exact h₁ q
  · exact h₂ t

end Determinant

end GlFoam
