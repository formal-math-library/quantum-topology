/-
The rank two operators of an even supersymmetric form.
-/
import Canon.Lemmas.LieSuper.Classical

/-!
# Rank two operators of an even supersymmetric form

Let `ω` be an even supersymmetric bilinear form on a super vector space with a homogeneous basis,
with Gram matrix `G`.  For homogeneous vectors `u`, `v` of degrees `i`, `j` the operator

`u ∧ v : w ↦ ω(v, w) u - (-1)^(i j) ω(u, w) v`

preserves the form in the graded sense, and the supercommutator of two such operators is a
combination of four others.  These operators span the orthosymplectic Lie superalgebra of the
form, so that its structure can be read off from the values of the form on a suitable family of
vectors.

## Main definitions

* `LieSuper.homVec ε i`: the vectors of degree `i`.
* `LieSuper.formPair G u v`: the value `ω(u, v)`.
* `LieSuper.wedge G i j u v`: the operator `u ∧ v`.
* `LieSuper.IsSuperForm ε G`: the form with Gram matrix `G` is even and supersymmetric.

## Main statements

* `LieSuper.IsSuperForm.wedge_skew`: the operator `u ∧ v` preserves the form.
* `LieSuper.IsSuperForm.superCommutator_wedge_wedge`: the supercommutator
  `[s ∧ t, a ∧ b] = ω(t, a) s ∧ b - (-1)^(|s||t|) ω(s, a) t ∧ b +
  (-1)^((|s|+|t|)|a|) (ω(t, b) a ∧ s - (-1)^(|s||t|) ω(s, b) a ∧ t)`.
* `LieSuper.IsSuperForm.superCommutator_wedge_of_mulVec`: an even operator that preserves the
  form and has `u`, `v` as eigenvectors has `u ∧ v` as an eigenvector for the supercommutator,
  with the sum of the eigenvalues.
-/

open Matrix

namespace LieSuper

variable {K : Type*} [Field K] {ι : Type*} (ε : ι → ZMod 2)

/-- The vectors of degree `i` of the super vector space with a basis of degrees `ε`: those whose
coordinates at the basis vectors of the other degree vanish. -/
def homVec (i : ZMod 2) : Submodule K (ι → K) where
  carrier := {u | ∀ a, ε a ≠ i → u a = 0}
  add_mem' := fun hu hv a ha => by simp [hu a ha, hv a ha]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c u hu a ha => by simp [hu a ha]

/-- The sign `(-1)^(i j)` of the exchange of two homogeneous elements of degrees `i` and `j`. -/
def exSign (K : Type*) [Field K] (i j : ZMod 2) : K :=
  (-1) ^ (i.val * j.val)

variable [Fintype ι] (G : Matrix ι ι K)

/-- The value `ω(u, v) = uᵀ G v` of the bilinear form with Gram matrix `G`. -/
def formPair (u v : ι → K) : K :=
  u ⬝ᵥ G *ᵥ v

/-- The operator `u ∧ v : w ↦ ω(v, w) u - (-1)^(i j) ω(u, w) v` of two vectors `u`, `v` of degrees
`i`, `j`, for the form `ω` with Gram matrix `G`. -/
def wedge (i j : ZMod 2) (u v : ι → K) : Matrix ι ι K :=
  vecMulVec u (v ᵥ* G) - exSign K i j • vecMulVec v (u ᵥ* G)

/-- The form with Gram matrix `G` is even and supersymmetric: basis vectors of different degrees
are orthogonal, and `ω(e_b, e_a) = (-1)^(|a||b|) ω(e_a, e_b)`. -/
structure IsSuperForm (ε : ι → ZMod 2) (G : Matrix ι ι K) : Prop where
  /-- Basis vectors of different degrees are orthogonal. -/
  even : ∀ a b, ε a ≠ ε b → G a b = 0
  /-- The form is supersymmetric. -/
  symm : ∀ a b, G b a = exSign K (ε a) (ε b) * G a b

variable {ε G}

/-- The exchange sign is symmetric in the two degrees. -/
theorem exSign_comm (i j : ZMod 2) : exSign K i j = exSign K j i := by
  rw [exSign, exSign, mul_comm]

/-- The exchange sign squares to `1`. -/
@[simp]
theorem exSign_mul_self (i j : ZMod 2) : exSign K i j * exSign K i j = 1 := by
  rw [exSign, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The exchange sign with an even first element is `1`. -/
@[simp]
theorem exSign_zero_left (j : ZMod 2) : exSign K 0 j = 1 := by
  simp [exSign]

/-- The exchange sign with an even second element is `1`. -/
@[simp]
theorem exSign_zero_right (i : ZMod 2) : exSign K i 0 = 1 := by
  simp [exSign]

/-- The exchange sign of two odd elements is `-1`. -/
@[simp]
theorem exSign_one_one : exSign K 1 1 = -1 := by
  simp [exSign, ZMod.val_one]

/-- The exchange sign is not zero. -/
theorem exSign_ne_zero (i j : ZMod 2) : exSign K i j ≠ 0 := fun h => by
  have := exSign_mul_self (K := K) i j
  rw [h, zero_mul] at this
  exact zero_ne_one this

omit [Fintype ι] in
/-- A basis vector is homogeneous of its degree. -/
theorem single_mem_homVec [DecidableEq ι] (a : ι) (c : K) :
    Pi.single a c ∈ homVec (K := K) ε (ε a) := by
  intro b hb
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact hb rfl

/-- The value `ω(u, v)` as the product of the row `uᵀ G` with `v`. -/
theorem formPair_eq_vecMul_dotProduct (u v : ι → K) : formPair G u v = u ᵥ* G ⬝ᵥ v := by
  rw [formPair, dotProduct_mulVec]

/-- The form is additive in its first argument. -/
@[simp]
theorem formPair_add_left (u u' v : ι → K) :
    formPair G (u + u') v = formPair G u v + formPair G u' v := by
  rw [formPair, formPair, formPair, add_dotProduct]

/-- The form is additive in its second argument. -/
@[simp]
theorem formPair_add_right (u v v' : ι → K) :
    formPair G u (v + v') = formPair G u v + formPair G u v' := by
  rw [formPair, formPair, formPair, mulVec_add, dotProduct_add]

/-- The form is homogeneous in its first argument. -/
@[simp]
theorem formPair_smul_left (c : K) (u v : ι → K) :
    formPair G (c • u) v = c * formPair G u v := by
  rw [formPair, formPair, smul_dotProduct, smul_eq_mul]

/-- The form is homogeneous in its second argument. -/
@[simp]
theorem formPair_smul_right (c : K) (u v : ι → K) :
    formPair G u (c • v) = c * formPair G u v := by
  rw [formPair, formPair, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The form of a difference in the first argument is the difference. -/
@[simp]
theorem formPair_sub_left (u u' v : ι → K) :
    formPair G (u - u') v = formPair G u v - formPair G u' v := by
  rw [formPair, formPair, formPair, sub_dotProduct]

/-- The form of a difference in the second argument is the difference. -/
@[simp]
theorem formPair_sub_right (u v v' : ι → K) :
    formPair G u (v - v') = formPair G u v - formPair G u v' := by
  rw [formPair, formPair, formPair, mulVec_sub, dotProduct_sub]

/-- The form vanishes when its first argument is zero. -/
@[simp]
theorem formPair_zero_left (v : ι → K) : formPair G 0 v = 0 := by
  rw [formPair, zero_dotProduct]

/-- The form vanishes when its second argument is zero. -/
@[simp]
theorem formPair_zero_right (u : ι → K) : formPair G u 0 = 0 := by
  rw [formPair, mulVec_zero, dotProduct_zero]

/-- The form on two basis vectors is the entry of the Gram matrix. -/
theorem formPair_single_single [DecidableEq ι] (a b : ι) :
    formPair G (Pi.single a 1) (Pi.single b 1) = G a b := by
  simp [formPair]

/-! ### The operators `u ∧ v` are bilinear in `u` and `v` -/

/-- The operator `u ∧ v` is additive in `u`. -/
theorem wedge_add_left (i j : ZMod 2) (u u' v : ι → K) :
    wedge G i j (u + u') v = wedge G i j u v + wedge G i j u' v := by
  simp only [wedge, add_vecMulVec, vecMulVec_add, add_vecMul, smul_add]
  abel

/-- The operator `u ∧ v` is additive in `v`. -/
theorem wedge_add_right (i j : ZMod 2) (u v v' : ι → K) :
    wedge G i j u (v + v') = wedge G i j u v + wedge G i j u v' := by
  simp only [wedge, add_vecMulVec, vecMulVec_add, add_vecMul, smul_add]
  abel

/-- The operator `u ∧ v` is homogeneous in `u`. -/
theorem wedge_smul_left (i j : ZMod 2) (c : K) (u v : ι → K) :
    wedge G i j (c • u) v = c • wedge G i j u v := by
  simp only [wedge, smul_vecMulVec, vecMulVec_smul, smul_vecMul, smul_sub, smul_comm c]

/-- The operator `u ∧ v` is homogeneous in `v`. -/
theorem wedge_smul_right (i j : ZMod 2) (c : K) (u v : ι → K) :
    wedge G i j u (c • v) = c • wedge G i j u v := by
  simp only [wedge, smul_vecMulVec, vecMulVec_smul, smul_vecMul, smul_sub, smul_comm c]

/-- The operator `0 ∧ v` is zero. -/
@[simp]
theorem wedge_zero_left (i j : ZMod 2) (v : ι → K) : wedge G i j 0 v = 0 := by
  simp [wedge]

/-- The operator `u ∧ 0` is zero. -/
@[simp]
theorem wedge_zero_right (i j : ZMod 2) (u : ι → K) : wedge G i j u 0 = 0 := by
  simp [wedge]

/-- Exchanging the two vectors multiplies `u ∧ v` by `-(-1)^(i j)`. -/
theorem wedge_swap (i j : ZMod 2) (u v : ι → K) :
    wedge G j i v u = -(exSign K i j • wedge G i j u v) := by
  rw [wedge, wedge, smul_sub, smul_smul, exSign_mul_self, one_smul, exSign_comm j i]
  abel

/-- A submodule that contains `u ∧ v` contains `v ∧ u`. -/
theorem wedge_mem_swap {N : Submodule K (Matrix ι ι K)} {i j : ZMod 2} {u v : ι → K}
    (h : wedge G i j u v ∈ N) : wedge G j i v u ∈ N := by
  rw [wedge_swap]
  exact N.neg_mem (N.smul_mem _ h)

/-- The operator `u ∧ u` of an even vector is zero. -/
@[simp]
theorem wedge_self_zero (u : ι → K) : wedge G 0 0 u u = 0 := by
  simp [wedge]

/-- If a submodule contains the operators `x ∧ y` of the vectors of two sets, then it contains
those of the vectors of their spans. -/
theorem wedge_mem_of_mem_span {N : Submodule K (Matrix ι ι K)} {i j : ZMod 2}
    {A B : Set (ι → K)} (h : ∀ x ∈ A, ∀ y ∈ B, wedge G i j x y ∈ N) {u v : ι → K}
    (hu : u ∈ Submodule.span K A) (hv : v ∈ Submodule.span K B) : wedge G i j u v ∈ N := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    induction hv using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => rw [wedge_zero_right]; exact N.zero_mem
    | add y y' _ _ hy hy' => rw [wedge_add_right]; exact N.add_mem hy hy'
    | smul c y _ hy => rw [wedge_smul_right]; exact N.smul_mem c hy
  | zero => rw [wedge_zero_left]; exact N.zero_mem
  | add x x' _ _ hx hx' => rw [wedge_add_left]; exact N.add_mem hx hx'
  | smul c x _ hx => rw [wedge_smul_left]; exact N.smul_mem c hx

/-- The operator `u ∧ v` applied to a vector. -/
theorem wedge_mulVec (i j : ZMod 2) (u v w : ι → K) :
    wedge G i j u v *ᵥ w = formPair G v w • u - (exSign K i j * formPair G u w) • v := by
  ext a
  simp only [wedge, sub_mulVec, smul_mulVec, vecMulVec_mulVec, formPair_eq_vecMul_dotProduct,
    Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  ring

/-- The product of the rank one matrices `u (vᵀ G)` and `w yᵀ` is `ω(v, w)` times `u yᵀ`. -/
theorem vecMulVec_vecMul_mul (u v w y : ι → K) :
    vecMulVec u (v ᵥ* G) * vecMulVec w y = formPair G v w • vecMulVec u y := by
  rw [vecMulVec_mul_vecMulVec, ← formPair_eq_vecMul_dotProduct, vecMulVec_smul']
  ext a b
  simp [vecMulVec_apply]
  ring

/-! ### Even supersymmetric forms -/

namespace IsSuperForm

variable (hG : IsSuperForm ε G)

include hG

/-- For an even form the row `vᵀ G` of a homogeneous vector `v` is homogeneous of the same
degree. -/
theorem vecMul_mem {j : ZMod 2} {v : ι → K} (hv : v ∈ homVec ε j) :
    v ᵥ* G ∈ homVec (K := K) ε j := by
  intro b hb
  simp only [vecMul, dotProduct]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : ε c = j
  · rw [hG.even c b (by rw [hc]; exact fun h => hb h.symm), mul_zero]
  · rw [hv c hc, zero_mul]

/-- `G u` in terms of `uᵀ G`. -/
theorem mulVec_apply {i : ZMod 2} {u : ι → K} (hu : u ∈ homVec ε i) (a : ι) :
    (G *ᵥ u) a = exSign K i (ε a) * (u ᵥ* G) a := by
  simp only [mulVec, vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ε c = i
  · rw [hG.symm c a, hc]
    ring
  · rw [hu c hc]
    ring

/-- Vectors of different degrees are orthogonal. -/
theorem formPair_eq_zero {i j : ZMod 2} {u v : ι → K} (hu : u ∈ homVec ε i)
    (hv : v ∈ homVec ε j) (hij : i ≠ j) : formPair G u v = 0 := by
  rw [formPair_eq_vecMul_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : ε b = j
  · rw [hG.vecMul_mem hu b (by rw [hb]; exact fun h => hij h.symm), zero_mul]
  · rw [hv b hb, mul_zero]

/-- The form is supersymmetric on homogeneous vectors. -/
theorem formPair_comm {i j : ZMod 2} {u v : ι → K} (hu : u ∈ homVec ε i)
    (hv : v ∈ homVec ε j) : formPair G v u = exSign K i j * formPair G u v := by
  simp only [formPair, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ε a = j
  · by_cases hb : ε b = i
    · rw [hG.symm b a, hb, ha]
      ring
    · rw [hu b hb]
      ring
  · rw [hv a ha]
    ring

/-- The operator `u ∧ v` is homogeneous of degree `i + j`. -/
theorem wedge_mem_parityPart {i j : ZMod 2} {u v : ι → K} (hu : u ∈ homVec ε i)
    (hv : v ∈ homVec ε j) : wedge G i j u v ∈ parityPart ε (i + j) := by
  intro a b hab
  have h1 : u a * (v ᵥ* G) b = 0 := by
    by_cases ha : ε a = i
    · rw [hG.vecMul_mem hv b (fun hb => hab (by rw [ha, hb])), mul_zero]
    · rw [hu a ha, zero_mul]
  have h2 : v a * (u ᵥ* G) b = 0 := by
    by_cases ha : ε a = j
    · rw [hG.vecMul_mem hu b (fun hb => hab (by rw [ha, hb, add_comm])), mul_zero]
    · rw [hv a ha, zero_mul]
  simp [wedge, vecMulVec_apply, h1, h2]

/-- The operator `u ∧ v` preserves the form in the graded sense. -/
theorem wedge_skew {i j : ZMod 2} {u v : ι → K} (hu : u ∈ homVec ε i) (hv : v ∈ homVec ε j)
    (a b : ι) :
    ((wedge G i j u v)ᵀ * G) a b +
      (-1 : K) ^ ((ε a + ε b).val * (ε a).val) * (G * wedge G i j u v) a b = 0 := by
  have e1 : ((wedge G i j u v)ᵀ * G) a b =
      (v ᵥ* G) a * (u ᵥ* G) b - exSign K i j * ((u ᵥ* G) a * (v ᵥ* G) b) := by
    simp [wedge, transpose_sub, transpose_smul, transpose_vecMulVec, Matrix.sub_mul,
      Matrix.smul_mul, vecMulVec_mul, vecMulVec_apply]
  have e2 : (G * wedge G i j u v) a b =
      exSign K i (ε a) * (u ᵥ* G) a * (v ᵥ* G) b -
        exSign K i j * (exSign K j (ε a) * (v ᵥ* G) a * (u ᵥ* G) b) := by
    simp [wedge, Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec, vecMulVec_apply,
      hG.mulVec_apply hu, hG.mulVec_apply hv]
  have hua : ε a ≠ i → (u ᵥ* G) a = 0 := hG.vecMul_mem hu a
  have hva : ε a ≠ j → (v ᵥ* G) a = 0 := hG.vecMul_mem hv a
  have hub : ε b ≠ i → (u ᵥ* G) b = 0 := hG.vecMul_mem hu b
  have hvb : ε b ≠ j → (v ᵥ* G) b = 0 := hG.vecMul_mem hv b
  rw [e1, e2]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  generalize ε a = x at hua hva ⊢
  generalize ε b = y at hub hvb ⊢
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one x with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one y with rfl | rfl <;>
    simp only [ne_eq, not_true_eq_false, h01, h10, not_false_eq_true, forall_true_left,
      IsEmpty.forall_iff] at hua hva hub hvb <;>
    (simp [exSign, ZMod.val_one, hua, hva, hub, hvb, h11]; try ring)

/-- An even operator `u ∧ v` is skew for the form. -/
theorem transpose_wedge_mul_add {i : ZMod 2} {u v : ι → K} (hu : u ∈ homVec ε i)
    (hv : v ∈ homVec ε i) : (wedge G i i u v)ᵀ * G + G * wedge G i i u v = 0 := by
  ext a b
  have h := hG.wedge_skew hu hv a b
  have hm := hG.wedge_mem_parityPart hu hv
  rw [Matrix.add_apply, Matrix.zero_apply]
  by_cases hab : ε a = ε b
  · have h0 : ε a + ε b = 0 := by
      rw [hab]
      rcases ZMod.two_eq_zero_or_one (ε b) with h | h <;> rw [h] <;> decide
    rwa [h0, ZMod.val_zero, zero_mul, pow_zero, one_mul] at h
  · have e1 : ((wedge G i i u v)ᵀ * G) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hcb : ε c = ε b
      · rw [transpose_apply, hm c a, zero_mul]
        rw [hcb]
        intro h'
        apply hab
        have h2 : ε b + ε a = 0 := by
          rw [h']
          rcases ZMod.two_eq_zero_or_one i with h | h <;> rw [h] <;> decide
        have h3 : ε a = -ε b := eq_neg_of_add_eq_zero_right h2
        rw [h3]
        rcases ZMod.two_eq_zero_or_one (ε b) with h | h <;> rw [h] <;> decide
      · rw [hG.even c b hcb, mul_zero]
    have e2 : (G * wedge G i i u v) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hac : ε a = ε c
      · rw [hm c b, mul_zero]
        rw [← hac]
        intro h'
        apply hab
        have h2 : ε a + ε b = 0 := by
          rw [h']
          rcases ZMod.two_eq_zero_or_one i with h | h <;> rw [h] <;> decide
        have h3 : ε a = -ε b := eq_neg_of_add_eq_zero_left h2
        rw [h3]
        rcases ZMod.two_eq_zero_or_one (ε b) with h | h <;> rw [h] <;> decide
      · rw [hG.even a c hac, zero_mul]
    rw [e1, e2, add_zero]

variable [DecidableEq ι]

/-- **The supercommutator of two rank two operators.** -/
theorem superCommutator_wedge_wedge {is it ia ib : ZMod 2} {s t a b : ι → K}
    (hs : s ∈ homVec ε is) (ht : t ∈ homVec ε it) (ha : a ∈ homVec ε ia)
    (hb : b ∈ homVec ε ib) :
    superCommutator (parityPart (R := K) ε) (wedge G is it s t) (wedge G ia ib a b) =
      formPair G t a • wedge G is ib s b -
        (exSign K is it * formPair G s a) • wedge G it ib t b +
        exSign K (is + it) ia • (formPair G t b • wedge G ia is a s -
          (exSign K is it * formPair G s b) • wedge G ia it a t) := by
  rw [superCommutator_of_mem (hG.wedge_mem_parityPart hs ht) (hG.wedge_mem_parityPart ha hb)]
  have e1 := hG.formPair_comm hs ha
  have e2 := hG.formPair_comm hs hb
  have e3 := hG.formPair_comm ht ha
  have e4 := hG.formPair_comm ht hb
  have z1 : is ≠ ia → formPair G s a = 0 := hG.formPair_eq_zero hs ha
  have z2 : is ≠ ib → formPair G s b = 0 := hG.formPair_eq_zero hs hb
  have z3 : it ≠ ia → formPair G t a = 0 := hG.formPair_eq_zero ht ha
  have z4 : it ≠ ib → formPair G t b = 0 := hG.formPair_eq_zero ht hb
  simp only [wedge, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_vecMul_mul, e1, e2, e3, e4]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ZMod.two_eq_zero_or_one is with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one it with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one ia with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one ib with rfl | rfl <;>
    simp only [ne_eq, not_true_eq_false, h01, h10, not_false_eq_true, forall_true_left,
      IsEmpty.forall_iff] at z1 z2 z3 z4 <;>
    simp [exSign, ZMod.val_one, z1, z2, z3, z4, h11] <;>
    module

/-- The supercommutator `[s ∧ t, a ∧ b]` vanishes when the four values of the form between the
two pairs vanish. -/
theorem superCommutator_wedge_wedge_eq_zero {is it ia ib : ZMod 2} {s t a b : ι → K}
    (hs : s ∈ homVec ε is) (ht : t ∈ homVec ε it) (ha : a ∈ homVec ε ia)
    (hb : b ∈ homVec ε ib) (h1 : formPair G t a = 0) (h2 : formPair G s a = 0)
    (h3 : formPair G t b = 0) (h4 : formPair G s b = 0) :
    superCommutator (parityPart (R := K) ε) (wedge G is it s t) (wedge G ia ib a b) = 0 := by
  rw [hG.superCommutator_wedge_wedge hs ht ha hb, h1, h2, h3, h4]
  simp only [mul_zero, zero_smul, sub_zero, smul_zero, add_zero]

/-- If `[s ∧ t, a ∧ b]` lies in a submodule and, of the four values of the form between the
two pairs, only `ω(t, a)` is not zero, then `s ∧ b` lies in the submodule. -/
theorem wedge_mem_of_superCommutator_mem {N : Submodule K (Matrix ι ι K)}
    {is it ia ib : ZMod 2} {s t a b : ι → K} (hs : s ∈ homVec ε is) (ht : t ∈ homVec ε it)
    (ha : a ∈ homVec ε ia) (hb : b ∈ homVec ε ib)
    (hN : superCommutator (parityPart (R := K) ε) (wedge G is it s t) (wedge G ia ib a b) ∈ N)
    (h1 : formPair G t a ≠ 0) (h2 : formPair G s a = 0) (h3 : formPair G t b = 0)
    (h4 : formPair G s b = 0) : wedge G is ib s b ∈ N := by
  rw [hG.superCommutator_wedge_wedge hs ht ha hb, h2, h3, h4] at hN
  simp only [mul_zero, zero_smul, sub_zero, smul_zero, add_zero] at hN
  exact (N.smul_mem_iff h1).1 hN

omit hG in
/-- **Eigenvectors give eigenvectors.**  If an even operator `X` is skew for the form and `u`,
`v` are eigenvectors of `X`, then `u ∧ v` is an eigenvector of the supercommutator with `X`, for
the sum of the eigenvalues. -/
theorem superCommutator_wedge_of_mulVec {X : Matrix ι ι K} (hX0 : X ∈ parityPart ε 0)
    (hX : Xᵀ * G + G * X = 0) {i j : ZMod 2} {u v : ι → K}
    (hm : wedge G i j u v ∈ parityPart ε (i + j)) {lam mu : K} (h1 : X *ᵥ u = lam • u)
    (h2 : X *ᵥ v = mu • v) :
    superCommutator (parityPart (R := K) ε) X (wedge G i j u v) =
      (lam + mu) • wedge G i j u v := by
  rw [superCommutator_of_mem hX0 hm, ZMod.val_zero, zero_mul, pow_zero, one_smul]
  have hGX : G * X = -(Xᵀ * G) := eq_neg_of_add_eq_zero_right hX
  have key : ∀ w : ι → K, ∀ c : K, X *ᵥ w = c • w → (w ᵥ* G) ᵥ* X = -(c • (w ᵥ* G)) := by
    intro w c hw
    rw [vecMul_vecMul, hGX, vecMul_neg, ← vecMul_vecMul, vecMul_transpose, hw, smul_vecMul]
  simp only [wedge, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, h1, h2, key u lam h1, key v mu h2, smul_vecMulVec,
    vecMulVec_smul, vecMulVec_neg]
  module

end IsSuperForm

end LieSuper
