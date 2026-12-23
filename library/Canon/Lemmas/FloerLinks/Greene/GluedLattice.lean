/-
The unimodular lattice glued from a linear lattice and a vector of its numerator's norm.
-/
import Canon.Lemmas.FloerLinks.Greene.ShiftTorsion
import Canon.Lemmas.Greene.CorrectionTerms
import Canon.Lemmas.Greene.HomologyClass
import Canon.Lemmas.QuadraticForm.Elkies.Basis

/-!
# The glued lattice of a lens space surgery

A string `l` of numerator `p` and denominator `q` and `a` with `q a ^ 2 ≡ -1` modulo `p` give a
unimodular lattice on one vertex more: the linear lattice of `l` with a vertex of norm `ν`,
`p ν = q a ^ 2 + 1`, which pairs to `-a` with the first one.  It has a vector of norm `p` orthogonal
to the linear lattice, and the square of a covector is that of its part along this vector plus
`covectorSquare` of the rest.  If the torsion coefficients of `l` are not negative, every
characteristic vector has square at least the rank, so by Elkies' theorem the lattice is
`ℤ ^ (n+1)`: the linear lattice sits in the orthogonal complement of a vector of norm `p`, with
the greatest shifts of the classes those of the surgery.

## Main definitions

* `FloerLinks.Greene.gluedMatrix`: the Gram matrix of the glued lattice.

## Main results

* `FloerLinks.Greene.gluedMatrix_sq`: the square of a vector.
* `FloerLinks.Greene.exists_perp_embedding`: the embedding in `ℤ ^ (n+1)`.
-/

namespace FloerLinks.Greene

open Matrix _root_.Greene
open LinearMap (BilinForm)

/-- The linear lattice with one more vertex of norm `ν`, which pairs to `-a` with the first. -/
def gluedMatrix (l : List ℤ) (ν a : ℤ) : Matrix (Fin (l.length + 1)) (Fin (l.length + 1)) ℤ :=
  of (Fin.cons (Fin.cons ν (atFirst l.length (-a)))
    fun i => Fin.cons (atFirst l.length (-a) i) (chainMatrix l i))

/-- The chain matrix is symmetric. -/
theorem isSymm_chainMatrix (l : List ℤ) : (chainMatrix l).IsSymm := IsSymm.ext fun i j => by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · simp [chainMatrix, h, h.symm, or_comm]

/-- The glued matrix is symmetric. -/
theorem isSymm_gluedMatrix (l : List ℤ) (ν a : ℤ) : (gluedMatrix l ν a).IsSymm :=
  IsSymm.ext fun i j => by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [gluedMatrix, (isSymm_chainMatrix l).apply]

/-- The covector of a vector of the glued lattice. -/
theorem gluedMatrix_mulVec (l : List ℤ) (ν a x₀ : ℤ) (x : Fin l.length → ℤ) :
    gluedMatrix l ν a *ᵥ Fin.cons x₀ x = Fin.cons (ν * x₀ - a * firstCoord l.length x)
      (chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h := dotProduct_atFirst x (-a)
    simp only [dotProduct] at h
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, gluedMatrix, of_apply, Fin.cons_zero,
      Fin.cons_succ, h]
    ring
  | succ i =>
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, gluedMatrix, of_apply, Fin.cons_succ,
      Fin.cons_zero, Pi.sub_apply]
    by_cases hi : (i : ℕ) = 0
    · simp [atFirst, hi]
      ring
    · simp [atFirst, hi]

/-- The class of the image of a vector is the numerator times its first coordinate. -/
theorem classOf_chainMatrix_mulVec : ∀ (l : List ℤ) (x : Fin l.length → ℤ),
    classOf l (chainMatrix l *ᵥ x) = num l * firstCoord l.length x
  | [], _ => by simp [classOf, firstCoord]
  | a :: l, x => by
    have e := chainMatrix_cons_mulVec (R := ℤ) a l (x 0) (Fin.tail x)
    have hx : (Fin.cons (x 0) (Fin.tail x) : Fin (l.length + 1) → ℤ) = x := Fin.cons_self_tail x
    rw [hx] at e
    simp only [Int.cast_id] at e
    change chainMatrix (a :: l) *ᵥ x = Fin.cons (a * x 0 - firstCoord l.length (Fin.tail x))
      (chainMatrix l *ᵥ Fin.tail x - atFirst l.length (x 0)) at e
    rw [e, sub_eq_add_neg (chainMatrix l *ᵥ Fin.tail x),
      show -atFirst l.length (x 0) = atFirst l.length (-x 0) by
        funext j; simp only [atFirst, Pi.neg_apply]; split_ifs <;> simp]
    simp only [classOf, Fin.cons_zero, Fin.tail_cons, Int.cast_id]
    rw [classOf_add_atFirst, classOf_chainMatrix_mulVec l, num_cons]
    simp only [Int.cast_id]
    show _ = (a * num l - den l) * x 0
    ring

/-- The class of the zero covector. -/
@[simp] theorem classOf_zero {R : Type*} [CommRing R] : ∀ l : List ℤ,
    classOf (R := R) l 0 = 0
  | [] => rfl
  | _ :: l => by
    show (num l : R) * 0 + classOf l 0 = 0
    rw [mul_zero, zero_add]
    exact classOf_zero l

/-- The square of a covector is not negative, and vanishes only at zero. -/
theorem covectorSquare_nonneg_and_eq_zero : ∀ (l : List ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) →
    ∀ ξ : Fin l.length → ℚ, 0 ≤ covectorSquare l ξ ∧ (covectorSquare l ξ = 0 → ξ = 0)
  | [], _, ξ => ⟨le_rfl, fun _ => funext fun j => j.elim0⟩
  | a :: l, hl, ξ => by
    have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hq : (0 : ℚ) < num l := by exact_mod_cast num_pos l hl'
    have hp : (0 : ℚ) < num (a :: l) := by exact_mod_cast num_pos _ hl
    obtain ⟨h1, h2⟩ := covectorSquare_nonneg_and_eq_zero l hl' (Fin.tail ξ)
    have h0 := div_nonneg (sq_nonneg (classOf (a :: l) ξ)) (mul_pos hp hq).le
    refine ⟨add_nonneg h0 h1, fun h => ?_⟩
    rw [covectorSquare, add_eq_zero_iff_of_nonneg h0 h1] at h
    have ht := h2 h.2
    rw [div_eq_zero_iff, sq_eq_zero_iff, or_iff_left (mul_pos hp hq).ne'] at h
    rw [classOf, ht, classOf_zero, add_zero, mul_eq_zero] at h
    funext j
    cases j using Fin.cases with
    | zero => exact h.1.resolve_left hq.ne'
    | succ j => exact congrFun ht j

/-- A vector in the kernel of a chain matrix modulo `d` is given by its first coordinate. -/
theorem dvd_of_dvd_chainMatrix_mulVec {d : ℤ} : ∀ (l : List ℤ) (x : Fin l.length → ℤ),
    (∀ j : Fin l.length, (j : ℕ) + 1 < l.length → d ∣ (chainMatrix l *ᵥ x) j) →
      d ∣ firstCoord l.length x → ∀ j, d ∣ x j
  | [], _, _, _, j => j.elim0
  | a :: l, x, hd, h0, j => by
    have e := chainMatrix_cons_mulVec (R := ℤ) a l (x 0) (Fin.tail x)
    have hx : (Fin.cons (x 0) (Fin.tail x) : Fin (l.length + 1) → ℤ) = x := Fin.cons_self_tail x
    rw [hx] at e
    change chainMatrix (a :: l) *ᵥ x = Fin.cons (a * x 0 - firstCoord l.length (Fin.tail x))
      (chainMatrix l *ᵥ Fin.tail x - atFirst l.length (x 0)) at e
    cases j using Fin.cases with
    | zero => exact h0
    | succ j =>
      refine dvd_of_dvd_chainMatrix_mulVec l (Fin.tail x) (fun i hi => ?_) ?_ j
      · have h := hd i.succ (by simp only [Fin.val_succ, List.length_cons]; omega)
        rw [e] at h
        simp only [Fin.cons_succ, Pi.sub_apply, atFirst] at h
        refine (dvd_iff_dvd_of_dvd_sub ?_).1 h
        split_ifs <;> simp [dvd_neg]
        exact h0
      · have h := hd 0 (by simp only [Fin.val_zero, List.length_cons]; have := j.isLt; omega)
        rw [e] at h
        exact (dvd_sub_right (h0.mul_left a)).1 h

section Glue

variable {l : List ℤ} {p : ℕ} {m t a u : ℤ} (hl : ∀ x ∈ l, (2 : ℤ) ≤ x) (hp : num l = p)
  (hm : m ^ 2 + den l = p * t) (ha : m * a - 1 = p * u)

/-- The norm of the vertex glued to the linear lattice. -/
def gluedNorm (p : ℕ) (t a u : ℤ) : ℤ := t * a ^ 2 - 2 * u - p * u ^ 2

include hm ha in
/-- The numerator times the norm of the glued vertex. -/
theorem mul_gluedNorm : (p : ℤ) * gluedNorm p t a u = den l * a ^ 2 + 1 := by
  rw [gluedNorm]
  linear_combination (-a ^ 2) * hm + (m * a + 1 + p * u) * ha

include hl hp hm ha in
/-- The covector map of the glued lattice is onto. -/
theorem exists_gluedMatrix_mulVec_eq (η₀ : ℤ) (ξ : Fin l.length → ℤ) :
    ∃ x : Fin l.length → ℤ, gluedMatrix l (gluedNorm p t a u) a *ᵥ
      Fin.cons ((p : ℤ) * η₀ + a * classOf l ξ) x = Fin.cons η₀ ξ := by
  have hν := mul_gluedNorm (l := l) hm ha
  set x₀ := (p : ℤ) * η₀ + a * classOf l ξ with hx₀
  obtain ⟨x, hx, hfst⟩ := exists_mulVec_eq_of_dvd l hl (ξ + atFirst l.length (a * x₀)) <| by
    rw [classOf_add_atFirst, hp, Int.cast_id]
    exact ⟨gluedNorm p t a u * classOf l ξ + den l * a * η₀, by
      rw [hx₀]; linear_combination (-classOf l ξ) * hν⟩
  refine ⟨x, ?_⟩
  rw [gluedMatrix_mulVec, hx, add_sub_cancel_right]
  congr 1
  rw [classOf_add_atFirst, hp, Int.cast_id] at hfst
  refine mul_left_cancel₀ (show (p : ℤ) ≠ 0 by have := num_pos l hl; omega) ?_
  linear_combination x₀ * hν - a * hfst + hx₀

include hl hp hm ha in
/-- **The square of a vector** is the square along the vector of norm `p` plus that of the
covector of the linear lattice. -/
theorem gluedMatrix_sq (x₀ : ℤ) (x : Fin l.length → ℤ) :
    ((Fin.cons x₀ x ⬝ᵥ gluedMatrix l (gluedNorm p t a u) a *ᵥ Fin.cons x₀ x : ℤ) : ℚ) =
      (x₀ : ℚ) ^ 2 / p + covectorSquare l
        (fun j => ((chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) j : ℤ)) := by
  set G := (chainMatrix l).map (Int.cast : ℤ → ℚ) with hG
  have hp' : (p : ℚ) ≠ 0 := by
    have := num_pos l hl
    exact_mod_cast (show (p : ℤ) ≠ 0 by omega)
  set ξ : Fin l.length → ℤ := chainMatrix l *ᵥ x - atFirst l.length (a * x₀) with hξ
  have hcast : (fun j => (ξ j : ℚ)) =
      G *ᵥ (fun j => (x j : ℚ)) - atFirst l.length ((a : ℚ) * x₀) := by
    funext j
    simp only [hξ, Pi.sub_apply, mulVec, dotProduct, hG, Matrix.map_apply, atFirst]
    split_ifs <;> push_cast <;> ring
  obtain ⟨y, hy, -, hyf⟩ := exists_mulVec_eq l hl (atFirst l.length ((a : ℚ) * p))
  obtain ⟨z, hz, hzs, -⟩ := exists_mulVec_eq l hl fun j => (ξ j : ℚ)
  have hy0 : firstCoord l.length y = (den l : ℚ) * a := by
    have h := classOf_add_atFirst l (0 : Fin l.length → ℚ) ((a : ℚ) * p)
    rw [zero_add, classOf_zero, zero_add, ← hyf, hp, Int.cast_natCast] at h
    exact mul_left_cancel₀ hp' (by linear_combination h)
  -- a second solution of the system of `ξ`
  set z' : Fin l.length → ℚ := (fun j => (x j : ℚ)) - ((x₀ : ℚ) / p) • y with hz'
  have hGz' : G *ᵥ z' = fun j => (ξ j : ℚ) := by
    rw [hz', mulVec_sub, mulVec_smul, hy, hcast]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, atFirst, smul_eq_mul]
    split_ifs
    · field_simp
    · field_simp
      ring
  have hsymm : ∀ v w : Fin l.length → ℚ, (G *ᵥ v) ⬝ᵥ w = (G *ᵥ w) ⬝ᵥ v := fun v w => by
    have hs : G.IsSymm := (isSymm_chainMatrix l).map _
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs.eq]
  have hsq : covectorSquare l (fun j => (ξ j : ℚ)) = (fun j => (ξ j : ℚ)) ⬝ᵥ z' := by
    rw [← hzs]
    nth_rewrite 1 [← hGz']
    rw [hsymm, hz]
  have hξy : (fun j => (ξ j : ℚ)) ⬝ᵥ y = (a : ℚ) * p * firstCoord l.length (fun j => (x j : ℚ)) -
      (a : ℚ) * x₀ * ((den l : ℚ) * a) := by
    rw [hcast, sub_dotProduct, hsymm, hy, dotProduct_atFirst, dotProduct_atFirst, hy0]
  have hfirst : firstCoord l.length (fun j => (x j : ℚ)) = ((firstCoord l.length x : ℤ) : ℚ) := by
    cases l with
    | nil => simp [firstCoord]
    | cons b k => rfl
  have hν : (p : ℚ) * gluedNorm p t a u = den l * a ^ 2 + 1 := by
    exact_mod_cast mul_gluedNorm (l := l) hm ha
  rw [gluedMatrix_mulVec, hsq, hz', dotProduct_sub, dotProduct_smul, hξy, hfirst]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
  rw [show chainMatrix l *ᵥ x - atFirst l.length (a * x₀) = ξ from rfl]
  push_cast
  rw [Finset.sum_congr rfl fun j _ => mul_comm (x j : ℚ) (ξ j)]
  field_simp
  linear_combination (x₀ : ℚ) ^ 2 * hν

variable (hp2 : 2 ≤ p) (hT : ∀ i, 0 ≤ latticeTorsion l p m t i)

include hl hp hp2 hm hT in
/-- The square of the class is at least the rank and eight times the torsion coefficient. -/
theorem length_succ_le_of_covector {s i : ℤ} {ξ : Fin l.length → ℤ}
    (hξ : ∀ j, Even (ξ j + l.get j)) (hs : 2 * (p : ℤ) ∣ s - (p + 2 * i))
    (hN : 2 * num l ∣ classOf l ξ + shiftClass p m t i) :
    (l.length : ℚ) + 1 ≤ (s : ℚ) ^ 2 / p + covectorSquare l (fun j => ξ j) := by
  have hle := sub_covectorSquare_le_maxShift l hl ξ hξ
  rw [maxShift_congr (N' := -shiftClass p m t i) (by simpa using hN),
    maxShift_neg hl (even_shiftClass hp hm i)] at hle
  have ht := hT i
  simp only [latticeTorsion, slopeShift] at ht
  set r := i % (p : ℤ) with hr
  have h0 := Int.emod_nonneg i (show (p : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos i (show (0 : ℤ) < p by omega)
  obtain ⟨c, hc⟩ := hs
  have hsr : s = 2 * r - p + 2 * p * (c + 1 + i / p) := by
    have := Int.emod_add_mul_ediv i (p : ℤ)
    linear_combination hc - 2 * this
  have hsq : (2 * r - (p : ℤ)) ^ 2 ≤ s ^ 2 := by
    refine sq_le_sq.2 ?_
    set k := c + 1 + i / (p : ℤ)
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      rw [abs_of_neg (by nlinarith : s < 0), abs_le]
      constructor <;> nlinarith
    · simp [hsr, hk]
    · have : (p : ℤ) ≤ p * k := by nlinarith
      rw [abs_of_nonneg (by nlinarith : 0 ≤ s), abs_le]
      constructor <;> nlinarith
  have hsq' : (2 * (r : ℚ) - p) ^ 2 / p ≤ (s : ℚ) ^ 2 / p := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
    exact_mod_cast hsq
  linarith

/-- The glued lattice, as a bilinear form. -/
noncomputable def gluedForm (l : List ℤ) (p : ℕ) (t a u : ℤ) :
    BilinForm ℤ (Fin (l.length + 1) → ℤ) :=
  toBilin' (gluedMatrix l (gluedNorm p t a u) a)

include hl hp hm ha in
/-- A characteristic vector has a characteristic covector, in the class of its pairing with the
vector of norm `p`. -/
theorem exists_class_of_characteristic (x₀ : ℤ) (x : Fin l.length → ℤ)
    (hv : ∀ y, Even (Fin.cons x₀ x ⬝ᵥ gluedMatrix l (gluedNorm p t a u) a *ᵥ y +
      y ⬝ᵥ gluedMatrix l (gluedNorm p t a u) a *ᵥ y)) :
    (∀ j, Even ((chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) j + l.get j)) ∧
      ∃ i, x₀ = p + 2 * i ∧
        2 * num l ∣ classOf l (chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) +
          shiftClass p m t i := by
  set A := gluedMatrix l (gluedNorm p t a u) a with hA
  have hAs : A.IsSymm := isSymm_gluedMatrix _ _ _
  have hpair : ∀ v y, v ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ v := fun v y => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hAs.eq, dotProduct_comm]
  have hj : ∀ j : Fin l.length,
      Even ((chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) j + l.get j) := fun j => by
    have h := hv (Pi.single j.succ 1)
    rw [hpair, single_dotProduct, single_dotProduct, one_mul, one_mul, mulVec_single_one,
      hA, gluedMatrix_mulVec] at h
    simpa [gluedMatrix, chainMatrix] using h
  have h0 : Even (gluedNorm p t a u * x₀ - a * firstCoord l.length x + gluedNorm p t a u) := by
    have h := hv (Pi.single 0 1)
    rw [hpair, single_dotProduct, single_dotProduct, one_mul, one_mul, mulVec_single_one,
      hA, gluedMatrix_mulVec] at h
    simpa [gluedMatrix] using h
  have hev : Even (x₀ + p) := by
    obtain ⟨y, hy⟩ := exists_gluedMatrix_mulVec_eq hl hp hm ha 1 0
    have hz : classOf l (0 : Fin l.length → ℤ) = 0 := classOf_zero l
    rw [hz, mul_one, mul_zero, add_zero] at hy
    have h := hv (Fin.cons (p : ℤ) y)
    rw [hA, hy] at h
    simpa [dotProduct, Fin.sum_univ_succ] using h
  refine ⟨hj, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x₀ = p + 2 * i :=
    ⟨(x₀ - p) / 2, by rw [Int.even_iff] at hev; omega⟩
  refine ⟨i, hi, ?_⟩
  rw [show chainMatrix l *ᵥ x - atFirst l.length (a * x₀) =
      chainMatrix l *ᵥ x + atFirst l.length (-(a * x₀)) by
    funext j; simp only [Pi.sub_apply, Pi.add_apply, atFirst]; split_ifs <;> ring,
    classOf_add_atFirst, classOf_chainMatrix_mulVec, hp, Int.cast_id]
  set f := firstCoord l.length x
  -- the parity left over
  have hE : Even (f - a * t * x₀ + m * u * x₀ + t) ∨ Odd (p : ℤ) := by
    rcases Int.even_or_odd (p : ℤ) with hpe | hpo
    · left
      have hao : Odd a := by
        have : Odd (m * a) := by
          rw [show m * a = (p : ℤ) * u + 1 by linear_combination ha]
          exact (hpe.mul_right u).add_one
        exact (Int.odd_mul.1 this).2
      have hxe : Even x₀ := hi ▸ hpe.add (even_two_mul i)
      simp only [gluedNorm, Int.even_add, Int.even_sub, Int.even_mul, Int.even_pow' two_ne_zero,
        Int.not_even_iff_odd.2 hao, even_two, hpe, hxe, true_or, or_true, false_or,
        or_false, iff_true, true_iff] at h0 ⊢
      tauto
    · exact Or.inr hpo
  have hN : classOf l (chainMatrix l *ᵥ x + atFirst l.length (-(a * x₀))) +
      shiftClass p m t i = (p : ℤ) * (f - a * t * x₀ + m * u * x₀ + t) := by
    rw [classOf_add_atFirst, classOf_chainMatrix_mulVec, hp, Int.cast_id, shiftClass, hi]
    linear_combination (-a * (p + 2 * i)) * hm + (m * (p + 2 * i)) * ha
  rw [classOf_add_atFirst, classOf_chainMatrix_mulVec, hp, Int.cast_id] at hN
  rw [hN, mul_comm (2 : ℤ)]
  refine mul_dvd_mul_left _ ?_
  rcases hE with hE | hpo
  · exact even_iff_two_dvd.1 hE
  · have hc := even_classOf l _ hj
    have hs := even_shiftClass hp hm i
    have h2 : Even ((p : ℤ) * (f - a * t * x₀ + m * u * x₀ + t)) := by
      rw [← hN]
      rw [show chainMatrix l *ᵥ x - atFirst l.length (a * x₀) =
          chainMatrix l *ᵥ x + atFirst l.length (-(a * x₀)) by
        funext j; simp only [Pi.sub_apply, Pi.add_apply, atFirst]; split_ifs <;> ring,
        classOf_add_atFirst, classOf_chainMatrix_mulVec, hp, Int.cast_id] at hc
      rw [hp] at hs
      rw [Int.even_iff] at hc hs ⊢
      omega
    exact even_iff_two_dvd.1
      ((Int.even_mul.1 h2).resolve_left (Int.not_even_iff_odd.2 hpo))

include hl hp hp2 hm hT ha in
/-- **The embedding.**  If the torsion coefficients of the lattice are not negative, the linear
lattice is orthogonal in `ℤ ^ (n+1)` to a vector `σ` of norm `p`, congruent modulo `p` to
`q a` times the weighted sum of its vertices, and the greatest shifts of its classes are those of
the surgery. -/
theorem exists_perp_embedding :
    ∃ (σ : Fin (l.length + 1) → ℤ) (w : Fin l.length → perp σ),
      σ ⬝ᵥ σ = p ∧ (Matrix.of fun i j => perpForm σ (w i) (w j)) = chainMatrix l ∧
      (∀ j, (p : ℤ) ∣ σ j - den l * a *
        weightedVertexSum l.get (fun i => (w i : Fin (l.length + 1) → ℤ)) j) ∧
      ∀ i : ℤ, IsGreatest {r : ℚ | ∃ c : Fin (l.length + 1) → ℤ, (∀ j, Odd (c j)) ∧
          c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧
          r = ((l.length : ℚ) - restrictedSquare w c) / 4}
        (maxShift l (shiftClass p m t i)) := by
  classical
  set A := gluedMatrix l (gluedNorm p t a u) a with hA
  have hAs : A.IsSymm := isSymm_gluedMatrix _ _ _
  have hpair : ∀ v y, v ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ v := fun v y => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hAs.eq, dotProduct_comm]
  set B := gluedForm l p t a u with hB
  have hBa : ∀ v y, B v y = v ⬝ᵥ A *ᵥ y := fun v y => toBilin'_apply' _ _ _
  have hsq := gluedMatrix_sq hl hp hm ha
  have honto : ∀ ζ, ∃ v, A *ᵥ v = ζ := fun ζ => by
    obtain ⟨x, hx⟩ := exists_gluedMatrix_mulVec_eq hl hp hm ha (ζ 0) (Fin.tail ζ)
    exact ⟨_, hx.trans (Fin.cons_self_tail ζ)⟩
  have hpos : ∀ v, v ≠ 0 → 0 < B v v := fun v hv => by
    obtain ⟨x₀, x, rfl⟩ : ∃ x₀ x, v = Fin.cons x₀ x :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    rw [hBa, ← Int.cast_pos (R := ℚ), hA, hsq]
    set ξ := chainMatrix l *ᵥ x - atFirst l.length (a * x₀) with hξ
    obtain ⟨h1, h2⟩ := covectorSquare_nonneg_and_eq_zero l hl fun j => (ξ j : ℚ)
    by_cases h0 : x₀ = 0
    · subst h0
      refine add_pos_of_nonneg_of_pos (by positivity) (h1.lt_of_ne fun h => hv ?_)
      have h3 : chainMatrix l *ᵥ x = 0 := by
        funext j
        have := congrFun (h2 h.symm) j
        simpa [hξ, atFirst] using this
      have h4 : x = 0 := by
        refine eq_zero_of_mulVec_eq_zero ?_ h3
        rw [det_chainMatrix]
        exact (num_pos l hl).ne'
      funext j
      cases j using Fin.cases <;> simp [h4]
    · refine add_pos_of_pos_of_nonneg (div_pos ?_ ?_) h1
      · positivity
      · exact_mod_cast (show 0 < p by omega)
  have hbij : Function.Bijective B := by
    refine ⟨fun v y h => ?_, fun φ => ?_⟩
    · funext j
      obtain ⟨z, hz⟩ := honto (Pi.single j 1)
      have := LinearMap.congr_fun h z
      rw [hBa, hBa, hz, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
      exact this
    · obtain ⟨v, hv⟩ := honto fun j => φ (Pi.single j 1)
      refine ⟨v, (Pi.basisFun ℤ _).ext fun j => ?_⟩
      rw [Pi.basisFun_apply, hBa, hpair, hv, single_dotProduct, one_mul]
  obtain ⟨N, b, hb⟩ := QuadraticForm.Elkies.exists_orthonormal_basis
    (B := B) (fun v y => by rw [hBa, hBa, hpair]) hpos hbij fun v hv => by
      rw [Module.finrank_fin_fun]
      obtain ⟨x₀, x, rfl⟩ : ∃ x₀ x, v = Fin.cons x₀ x :=
        ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
      obtain ⟨hj, i, hi, hN⟩ := exists_class_of_characteristic hl hp hm ha x₀ x fun y => by
        simpa only [hBa] using hv y
      have h := length_succ_le_of_covector hl hp hm hp2 hT hj (s := x₀) (by simp [hi]) hN
      rw [← hsq, ← hA, ← hBa] at h
      exact_mod_cast h
  obtain rfl : N = l.length + 1 := by
    simpa using (Module.finrank_eq_card_basis b).symm
  set f := b.equivFun with hf
  have hdot : ∀ v y, B v y = f v ⬝ᵥ f y := fun v y => by
    conv_lhs => rw [← b.sum_equivFun v, ← b.sum_equivFun y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, dotProduct, hf]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨y, hy⟩ := exists_gluedMatrix_mulVec_eq hl hp hm ha 1 0
  have hz : classOf l (0 : Fin l.length → ℤ) = 0 := classOf_zero l
  rw [hz, mul_one, mul_zero, add_zero, ← hA] at hy
  set S : Fin (l.length + 1) → ℤ := Fin.cons (p : ℤ) y with hS
  have hS0 : ∀ v, B v S = v 0 := fun v => by
    rw [hBa, hy]
    simp [dotProduct, Fin.sum_univ_succ]
  let σ := f S
  let w : Fin l.length → perp σ := fun j => ⟨f (Pi.single j.succ 1), by
    rw [mem_perp, ← hdot, hS0]
    simp⟩
  have hgram : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j := fun i j => by
    rw [perpForm_apply]
    simp only [w]
    rw [← hdot, hBa, single_dotProduct, one_mul, mulVec_single_one]
    simp [hA, gluedMatrix]
  have hgram' : (Matrix.of fun i j => perpForm σ (w i) (w j)) = chainMatrix l := by
    ext i j; exact hgram i j
  have hσσ : σ ⬝ᵥ σ = p := by rw [← hdot, hS0]; simp [hS]
  have hrs : ∀ x₀ x, restrictedSquare w (f (Fin.cons x₀ x)) = covectorSquare l
      (fun j => ((chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) j : ℤ)) := fun x₀ x => by
    have hξ : ∀ j, f (Fin.cons x₀ x) ⬝ᵥ (w j : Fin (l.length + 1) → ℤ) =
        (chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) j := fun j => by
      simp only [w]
      rw [← hdot, hBa, hpair, single_dotProduct, one_mul, hA, gluedMatrix_mulVec, Fin.cons_succ]
    obtain ⟨z, hz, hzs, -⟩ := exists_mulVec_eq l hl
      fun j => (((chainMatrix l *ᵥ x - atFirst l.length (a * x₀)) j : ℤ) : ℚ)
    rw [restrictedSquare, hgram']
    simp only [hξ]
    rw [← hzs]
    congr 1
    conv_lhs => rw [← hz]
    rw [mulVec_mulVec, nonsing_inv_mul, one_mulVec]
    rw [← Int.cast_det, det_chainMatrix, isUnit_iff_ne_zero]
    simp only [ne_eq, Int.cast_eq_zero]
    exact (num_pos l hl).ne'
  refine ⟨σ, w, hσσ, hgram', fun j => ?_, fun i => ⟨?_, ?_⟩⟩
  · -- the two vectors in the kernel of the chain matrix modulo `p`
    set W := weightedVertexSum l.get (fun i => (w i : Fin (l.length + 1) → ℤ)) with hW
    let P : Fin l.length → ℤ := fun i => num ((List.ofFn l.get).take i)
    have hg : ∀ i j : Fin l.length, (w i : Fin (l.length + 1) → ℤ) ⬝ᵥ w j =
        if i = j then l.get i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 :=
      fun i j => (hgram i j).trans rfl
    have hWf : W = f (Fin.cons 0 P) := by
      have e : (Fin.cons 0 P : Fin (l.length + 1) → ℤ) =
          ∑ i, P i • (Pi.single i.succ 1 : Fin (l.length + 1) → ℤ) := by
        funext k
        cases k using Fin.cases <;> simp [Finset.sum_apply, Pi.single_apply, Fin.succ_ne_zero]
      rw [e, map_sum]
      simp only [map_smul]
      rfl
    have hGP : ∀ k : Fin l.length, (k : ℕ) + 1 < l.length → (chainMatrix l *ᵥ P) k = 0 :=
      fun k hk => by
      have h := weightedVertexSum_dotProduct l.get (fun i => (w i : Fin (l.length + 1) → ℤ)) hg k
      rw [if_neg (by omega), ← hW, hWf] at h
      simp only [w] at h
      rwa [← hdot, hBa, hpair, single_dotProduct, one_mul, hA, gluedMatrix_mulVec, Fin.cons_succ,
        mul_zero, show atFirst l.length (0 : ℤ) = 0 by funext j; simp [atFirst], sub_zero] at h
    have hGy : chainMatrix l *ᵥ y = atFirst l.length (a * p) ∧
        (p : ℤ) * firstCoord l.length y = den l * (a * p) := by
      rw [hA, gluedMatrix_mulVec] at hy
      have h := (Fin.cons_inj.1 hy).2
      rw [sub_eq_zero] at h
      refine ⟨h, ?_⟩
      have e := classOf_chainMatrix_mulVec l y
      rw [h, show atFirst l.length (a * (p : ℤ)) = 0 + atFirst l.length (a * p) by rw [zero_add],
        classOf_add_atFirst, hz, zero_add, hp, Int.cast_id] at e
      exact e.symm
    have hdvd : ∀ k, (p : ℤ) ∣ y k - den l * a * P k := by
      refine dvd_of_dvd_chainMatrix_mulVec l (fun k => y k - den l * a * P k) (fun k hk => ?_) ?_
      · have e : chainMatrix l *ᵥ (fun k => y k - den l * a * P k) =
            chainMatrix l *ᵥ y - (den l * a) • (chainMatrix l *ᵥ P) := by
          rw [← mulVec_smul, ← mulVec_sub]; rfl
        rw [e, Pi.sub_apply, Pi.smul_apply, hGP k hk, smul_zero, sub_zero, hGy.1, atFirst]
        split_ifs <;> simp
      · have h2 := hGy.2
        cases l with
        | nil => simp [num_nil] at hp; omega
        | cons c k =>
          change (p : ℤ) * y ⟨0, Nat.succ_pos _⟩ = _ at h2
          show _ ∣ y ⟨0, Nat.succ_pos _⟩ - den (c :: k) * a * P ⟨0, Nat.succ_pos _⟩
          refine ⟨0, ?_⟩
          have : y ⟨0, Nat.succ_pos _⟩ = den (c :: k) * a :=
            mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega) (by linear_combination h2)
          simp only [P, List.take_zero, num_nil, mul_one, this, sub_self, mul_zero]
    have hcomb : ∃ d : Fin (l.length + 1) → ℤ, σ - (den l * a) • W = (p : ℤ) • f d := by
      refine ⟨Fin.cons 1 fun k => (y k - den l * a * P k) / p, ?_⟩
      rw [hWf, ← map_smul, ← map_smul, ← map_sub]
      congr 1
      funext k
      cases k using Fin.cases with
      | zero => simp [hS]
      | succ k => simp [hS, Int.mul_ediv_cancel' (hdvd k)]
    obtain ⟨d, hd⟩ := hcomb
    exact ⟨f d j, by simpa [smul_eq_mul] using congrFun hd j⟩
  · -- attained
    obtain ⟨ξ, hξ, ⟨k, hk⟩, hval⟩ := exists_covectorSquare_eq_maxShift l hl (-shiftClass p m t i)
      (by have := even_shiftClass hp hm i; rw [Int.even_iff] at this ⊢; omega)
    rw [maxShift_neg hl (even_shiftClass hp hm i)] at hval
    obtain ⟨x, hx⟩ := exists_gluedMatrix_mulVec_eq hl hp hm ha (gluedNorm p t a u) ξ
    set x₀ := (p : ℤ) * gluedNorm p t a u + a * classOf l ξ with hx₀
    have hv : ∀ y, Even (B (Fin.cons x₀ x) y + B y y) := fun y => by
      let φ : (Fin (l.length + 1) → ℤ) →+ ZMod 2 :=
        { toFun := fun z => ((B (Fin.cons x₀ x) z + B z z : ℤ) : ZMod 2)
          map_zero' := by simp
          map_add' := fun c d => by
            have h2 : (2 : ZMod 2) = 0 := rfl
            have hs : B d c = B c d := by rw [hBa, hBa, hpair]
            simp only [map_add, LinearMap.add_apply, hs, Int.cast_add]
            linear_combination (((B c d : ℤ) : ZMod 2)) * h2 }
      have hφ : φ.toIntLinearMap = 0 := (Pi.basisFun ℤ _).ext fun j => by
        change ((B (Fin.cons x₀ x) _ + B _ _ : ℤ) : ZMod 2) = 0
        rw [ZMod.intCast_eq_zero_iff_even, Pi.basisFun_apply, hBa, hBa, hpair,
          single_dotProduct, single_dotProduct, one_mul, one_mul, mulVec_single_one, hA, hx]
        cases j using Fin.cases with
        | zero => exact ⟨gluedNorm p t a u, by simp [gluedMatrix]⟩
        | succ j => simpa [gluedMatrix, chainMatrix] using hξ j
      exact ZMod.intCast_eq_zero_iff_even.1 (LinearMap.congr_fun hφ y)
    refine ⟨f (Fin.cons x₀ x), fun j => ?_, ?_, ?_⟩
    · have h := hv (f.symm (Pi.single j 1))
      simp only [hdot, LinearEquiv.apply_symm_apply, dotProduct_single, mul_one,
        Pi.single_eq_same] at h
      rcases Int.even_or_odd (f (Fin.cons x₀ x) j) with he | ho
      · exact absurd ((Int.even_add.1 h).1 he) Int.not_even_one
      · exact ho
    · rw [← hdot, hS0, Fin.cons_zero, Int.modEq_iff_dvd]
      obtain ⟨e, he⟩ : Even (gluedNorm p t a u + u * (p + 2 * i) - a * t) := by
        obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
        obtain ⟨c', hc'⟩ := Int.even_mul_succ_self u
        exact ⟨t * c - u - p * c' + p * u + u * i - a * t, by
          rw [gluedNorm]
          linear_combination t * hc - (p : ℤ) * hc'⟩
      refine ⟨-(e + a * k), ?_⟩
      rw [hp] at hk
      simp only [shiftClass] at hk
      rw [hx₀]
      linear_combination (-(p : ℤ) - 2 * i) * ha - a * hk - (p : ℤ) * he
    · rw [hrs, ← hval]
      have e : chainMatrix l *ᵥ x - atFirst l.length (a * x₀) = ξ := by
        rw [gluedMatrix_mulVec] at hx
        exact (Fin.cons_inj.1 hx).2
      rw [e]
  · -- greatest
    rintro r ⟨c, hc, hmod, rfl⟩
    obtain ⟨x₀, x, hcx⟩ : ∃ x₀ x, f.symm c = Fin.cons x₀ x :=
      ⟨f.symm c 0, Fin.tail (f.symm c), (Fin.cons_self_tail _).symm⟩
    have hc' : c = f (Fin.cons x₀ x) := by rw [← hcx, f.apply_symm_apply]
    have hv : ∀ y, Even (Fin.cons x₀ x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ y) := fun y => by
      rw [← hBa, ← hBa, hdot, hdot, ← hc', dotProduct, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.even_sum _ fun j _ => ?_
      obtain ⟨d, hd⟩ := hc j
      obtain ⟨e, he⟩ := Int.even_mul_succ_self (f y j)
      exact ⟨e + d * f y j, by rw [hd]; linear_combination he⟩
    obtain ⟨hj, i', hi', hN⟩ := exists_class_of_characteristic hl hp hm ha x₀ x hv
    rw [hc', hrs]
    refine (sub_covectorSquare_le_maxShift l hl _ hj).trans_eq ?_
    rw [maxShift_congr (N' := -shiftClass p m t i) ?_, maxShift_neg hl (even_shiftClass hp hm i)]
    obtain ⟨c₁, hc₁⟩ := hN
    rw [hc', ← hdot, hS0, Fin.cons_zero, hi', Int.modEq_iff_dvd] at hmod
    obtain ⟨c₂, hc₂⟩ := hmod
    refine ⟨c₁ - m * c₂, ?_⟩
    rw [hp] at hc₁ ⊢
    simp only [shiftClass] at hc₁ ⊢
    linear_combination hc₁ - m * hc₂

end Glue

end FloerLinks.Greene
