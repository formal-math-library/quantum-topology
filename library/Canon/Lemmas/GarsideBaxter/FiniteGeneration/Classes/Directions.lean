import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Blocks
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Operators in the directions of a tensor power of a truncated polynomial ring

For the variables `x(i, u)`, `u : Fin r → Fin p`, the direction `l` has the shift raising `u l` by
one; its operator `D l` is the coefficient of `t ^ (p ^ l)` of the exponential of that shift.  The
`D l` commute, have vanishing `p`-th powers and raise the weight in direction `l` by `p ^ l`.
Direction zero is the shift derivation, and `x(i, u) ↦ x(i, cons 0 u) ^ p` carries the operators
of `r` directions to those of the directions `1, …, r`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.directionOp`: the operator of a direction.
* `GarsideBaxter.FiniteGeneration.stepOp`: the operator or its `(p - 1)`th power, by parity.
* `GarsideBaxter.FiniteGeneration.frobeniusSucc`: the map between successive numbers of
  directions.
-/

noncomputable section

open MvPolynomial
open scoped Kronecker Nat

namespace GarsideBaxter.FiniteGeneration

open Substitution

variable (k : Type*) [Field k] (p : ℕ) {r : ℕ}

/-- The shift in the direction `l`. -/
def directionShift (l : Fin r) : Matrix (Fin r → Fin p) (Fin r → Fin p) k :=
  Matrix.of fun v u => if (v l : ℕ) = u l + 1 ∧ ∀ m, m ≠ l → v m = u m then 1 else 0

variable {k}

/-- A shift of a direction raises its coordinate by one alone. -/
theorem eq_of_directionShift_ne_zero {l : Fin r} {v u : Fin r → Fin p}
    (h : directionShift k p l v u ≠ 0) : (v l : ℕ) = u l + 1 ∧ ∀ m, m ≠ l → v m = u m := by
  by_contra e
  exact h (if_neg e)

/-- The powers of the shift. -/
theorem directionShift_pow_apply (l : Fin r) (b : ℕ) (v u : Fin r → Fin p) :
    (directionShift k p l ^ b) v u =
      if (v l : ℕ) = u l + b ∧ ∀ m, m ≠ l → v m = u m then 1 else 0 := by
  induction b generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    refine if_congr ⟨fun h => by simp [h], fun h => funext fun m => ?_⟩ rfl rfl
    by_cases hm : m = l
    · subst hm; exact Fin.ext (by simpa using h.1)
    · exact h.2 m hm
  | succ b ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih]
    by_cases h : (v l : ℕ) = u l + (b + 1) ∧ ∀ m, m ≠ l → v m = u m
    · have hlt : (u l : ℕ) + b < p := by have := (v l).isLt; omega
      rw [if_pos h, Finset.sum_eq_single (Function.update u l ⟨(u l : ℕ) + b, hlt⟩)]
      · rw [directionShift, Matrix.of_apply, if_pos, if_pos, one_mul]
        · refine ⟨by simp, fun m hm => by simp [hm]⟩
        · refine ⟨by simp; omega, fun m hm => by simp [hm, h.2 m hm]⟩
      · intro w _ hw
        by_cases h' : (w l : ℕ) = u l + b ∧ ∀ m, m ≠ l → w m = u m
        · refine absurd (funext fun m => ?_) hw
          by_cases hm : m = l
          · subst hm; simpa using Fin.ext h'.1
          · simpa [hm] using h'.2 m hm
        · simp [h']
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_contra hne
      obtain ⟨h₁, h₂⟩ := eq_of_directionShift_ne_zero p (left_ne_zero_of_mul hne)
      by_cases h' : (w l : ℕ) = u l + b ∧ ∀ m, m ≠ l → w m = u m
      · exact h ⟨by omega, fun m hm => (h₂ m hm).trans (h'.2 m hm)⟩
      · exact hne (by rw [if_neg h', mul_zero])

/-- The shifts of two directions commute. -/
theorem commute_directionShift (l m : Fin r) :
    Commute (directionShift k p l) (directionShift k p m) := by
  rcases eq_or_ne l m with rfl | hlm
  · exact Commute.refl _
  have key : ∀ {a b : Fin r}, a ≠ b → ∀ v u, (directionShift k p a * directionShift k p b) v u =
      if ((v a : ℕ) = u a + 1 ∧ (v b : ℕ) = u b + 1 ∧ ∀ c, c ≠ a → c ≠ b → v c = u c) then 1
      else 0 := by
    intro a b hab v u
    rw [Matrix.mul_apply]
    by_cases h : (v a : ℕ) = u a + 1 ∧ (v b : ℕ) = u b + 1 ∧ ∀ c, c ≠ a → c ≠ b → v c = u c
    · rw [if_pos h, Finset.sum_eq_single (Function.update u b (v b))]
      · rw [directionShift, Matrix.of_apply, if_pos, directionShift, Matrix.of_apply, if_pos,
          one_mul]
        · exact ⟨by simp [h.2.1], fun c hc => by simp [hc]⟩
        · refine ⟨by simp [hab, h.1], fun c hc => ?_⟩
          by_cases hcb : c = b
          · subst hcb; simp
          · simpa [hcb] using h.2.2 c hc hcb
      · intro w _ hw
        by_contra hne
        refine hw (funext fun c => ?_)
        obtain ⟨-, h₁⟩ := eq_of_directionShift_ne_zero p (left_ne_zero_of_mul hne)
        obtain ⟨-, h₂⟩ := eq_of_directionShift_ne_zero p (right_ne_zero_of_mul hne)
        by_cases hc : c = b
        · subst hc; simpa using (h₁ c hab.symm).symm
        · simpa [hc] using h₂ c hc
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_contra hne
      obtain ⟨a₁, h₁⟩ := eq_of_directionShift_ne_zero p (left_ne_zero_of_mul hne)
      obtain ⟨b₁, h₂⟩ := eq_of_directionShift_ne_zero p (right_ne_zero_of_mul hne)
      refine h ⟨?_, ?_, fun c hca hcb => (h₁ c hca).trans (h₂ c hcb)⟩
      · rw [a₁, congrArg Fin.val (h₂ a hab)]
      · rw [congrArg Fin.val (h₁ b hab.symm), b₁]
  ext v u
  rw [key hlm, key hlm.symm]
  exact if_congr ⟨fun h => ⟨h.2.1, h.1, fun c a b => h.2.2 c b a⟩,
    fun h => ⟨h.2.1, h.1, fun c a b => h.2.2 c b a⟩⟩ rfl rfl

variable (k) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The shift of the direction `l` on the variables `x(i, u)`. -/
abbrev variableShift (l : Fin r) :
    Matrix (ι × (Fin r → Fin p)) (ι × (Fin r → Fin p)) k :=
  (1 : Matrix ι ι k) ⊗ₖ directionShift k p l

/-- **The operator of the direction `l`.** -/
def directionOp (l : Fin r) : Module.End k (MvPolynomial (ι × (Fin r → Fin p)) k) :=
  expOp p (variableShift k p ι l) (p ^ (l : ℕ))

/-- The operator of a step in the direction `l` from the position `a`. -/
def stepOp (l : Fin r) (a : ℕ) : Module.End k (MvPolynomial (ι × (Fin r → Fin p)) k) :=
  if Even a then directionOp k p ι l else directionOp k p ι l ^ (p - 1)

variable {k ι}

/-- The powers of the shift of the variables in a direction. -/
theorem variableShift_pow_apply (l : Fin r) (b : ℕ) (y x : ι × (Fin r → Fin p)) :
    (variableShift k p ι l ^ b) y x =
      if y.1 = x.1 ∧ (y.2 l : ℕ) = x.2 l + b ∧ ∀ m, m ≠ l → y.2 m = x.2 m then 1 else 0 := by
  have h : variableShift k p ι l ^ b = (1 : Matrix ι ι k) ⊗ₖ (directionShift k p l ^ b) := by
    induction b with
    | zero => rw [pow_zero, pow_zero, Matrix.one_kronecker_one]
    | succ b ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, one_mul]
  rw [h, Matrix.kroneckerMap_apply, directionShift_pow_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- The shift of the variables has power `p` zero. -/
theorem variableShift_pow_char (l : Fin r) : variableShift k p ι l ^ p = 0 := by
  ext y x
  rw [variableShift_pow_apply, if_neg, Matrix.zero_apply]
  exact fun h => by have := (y.2 l).isLt; omega

/-- An entry of the exponential of a direction. -/
theorem expMat_variableShift {R : Type*} [CommRing R] [Algebra k R] (l : Fin r) (t : R)
    (y x : ι × (Fin r → Fin p)) :
    expMat p (variableShift k p ι l) t y x =
      if y.1 = x.1 ∧ (x.2 l : ℕ) ≤ y.2 l ∧ ∀ m, m ≠ l → y.2 m = x.2 m then
        ((((y.2 l : ℕ) - x.2 l) ! : k)⁻¹) • t ^ ((y.2 l : ℕ) - x.2 l)
      else 0 := by
  rw [expMat_apply]
  simp only [variableShift_pow_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ((y.2 l : ℕ) - x.2 l)]
    · rw [if_pos ⟨h.1, by omega, h.2.2⟩, mul_one]
    · intro b _ hb
      rw [if_neg fun h' => hb (by omega), mul_zero, zero_smul]
    · intro hb
      exact absurd (Finset.mem_range.2 (by have := (y.2 l).isLt; omega)) hb
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg fun h' => h ⟨h'.1, by omega, h'.2.2⟩, mul_zero, zero_smul]

/-- The operators of the directions commute. -/
theorem commute_directionOp (l m : Fin r) :
    Commute (directionOp k p ι l) (directionOp k p ι m) := by
  refine commute_expOp p ?_ _ _
  rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    (commute_directionShift p l m).eq]

/-- The operators of the steps commute. -/
theorem commute_stepOp (l m : Fin r) (a b : ℕ) :
    Commute (stepOp k p ι l a) (stepOp k p ι m b) := by
  unfold stepOp
  split_ifs
  exacts [commute_directionOp p l m, (commute_directionOp p l m).pow_right _,
    (commute_directionOp p l m).pow_left _, (commute_directionOp p l m).pow_pow _ _]

variable [Fact p.Prime] [CharP k p]

/-- The operator of a direction has power `p` zero. -/
theorem directionOp_pow_char (l : Fin r) : directionOp k p ι l ^ p = 0 :=
  expOp_pow_char p (variableShift_pow_char p l) l

/-- Two consecutive steps compose to zero. -/
theorem stepOp_succ_mul (l : Fin r) (a : ℕ) : stepOp k p ι l (a + 1) * stepOp k p ι l a = 0 := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  unfold stepOp
  by_cases ha : Even a
  · rw [if_pos ha, if_neg (by simp [Nat.even_add_one, ha]), ← pow_succ, hp, directionOp_pow_char]
  · rw [if_neg ha, if_pos (Nat.even_add_one.2 ha), ← pow_succ', hp, directionOp_pow_char]

omit [Fact p.Prime] [CharP k p] in
variable (ι) in
/-- The degree and the weights of a variable. -/
def variableWeight (x : ι × (Fin r → Fin p)) : ℕ × (Fin r → ℕ) :=
  (1, fun m => (x.2 m : ℕ))

omit [Fact p.Prime] [CharP k p] in
/-- The operator of the direction `l` raises the weight there by `p ^ l`. -/
theorem isWeightedHomogeneous_directionOp (l : Fin r) {μ : ℕ × (Fin r → ℕ)}
    {f : MvPolynomial (ι × (Fin r → Fin p)) k}
    (hf : IsWeightedHomogeneous (variableWeight p ι) f μ) :
    IsWeightedHomogeneous (variableWeight p ι) (directionOp k p ι l f)
      (μ + (0, Pi.single l (p ^ (l : ℕ)))) := by
  classical
  have h := isWeightedHomogeneous_expOp p (w := variableWeight p ι)
    (e := ((0 : ℕ), Pi.single l 1)) (N := variableShift k p ι l) (fun y x hyx => ?_)
    (p ^ (l : ℕ)) hf
  · rwa [show p ^ (l : ℕ) • ((0 : ℕ), (Pi.single l 1 : Fin r → ℕ)) =
      (0, Pi.single l (p ^ (l : ℕ))) by
        rw [Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one]] at h
  · have h := variableShift_pow_apply (k := k) p (ι := ι) l 1 y x
    rw [pow_one] at h
    rw [h] at hyx
    obtain ⟨-, h₁, h₂⟩ := (ite_ne_right_iff.1 hyx).1
    refine Prod.ext (by simp [variableWeight]) (funext fun m => ?_)
    by_cases hm : m = l
    · subst hm; simp [variableWeight, h₁]
    · simp [variableWeight, hm, h₂ m hm]

omit [Fact p.Prime] [CharP k p] in
/-- The weights of the powers of the operator of a direction. -/
theorem isWeightedHomogeneous_directionOp_pow (l : Fin r) (n : ℕ) {μ : ℕ × (Fin r → ℕ)}
    {f : MvPolynomial (ι × (Fin r → Fin p)) k}
    (hf : IsWeightedHomogeneous (variableWeight p ι) f μ) :
    IsWeightedHomogeneous (variableWeight p ι) ((directionOp k p ι l ^ n) f)
      (μ + (0, Pi.single l (n * p ^ (l : ℕ)))) := by
  induction n with
  | zero => simpa [Prod.mk_zero_zero] using hf
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := isWeightedHomogeneous_directionOp p l ih
    rw [add_assoc, show ((0 : ℕ), (Pi.single l (n * p ^ (l : ℕ)) : Fin r → ℕ)) +
        (0, Pi.single l (p ^ (l : ℕ))) = (0, Pi.single l (n * p ^ (l : ℕ) + p ^ (l : ℕ))) by
      rw [Prod.mk_add_mk, add_zero, ← Pi.single_add], ← add_one_mul] at h
    exact h

/-! ### Successive numbers of directions -/

variable (k ι) in
/-- The variables of `r + 1` directions as pairs. -/
def consVariable : ((ι × (Fin r → Fin p)) × Fin p) ≃ (ι × (Fin (r + 1) → Fin p)) where
  toFun z := (z.1.1, Fin.cons z.2 z.1.2)
  invFun x := ((x.1, Fin.tail x.2), x.2 0)
  left_inv z := by simp
  right_inv x := by simp

omit [CharP k p] in
/-- Direction zero is the shift derivation. -/
theorem directionOp_zero_rename (f : MvPolynomial ((ι × (Fin r → Fin p)) × Fin p) k) :
    directionOp k p ι 0 (rename (consVariable p ι) f) =
      rename (consVariable p ι) (shiftDerivation k p (ι × (Fin r → Fin p)) f) := by
  have h0 : directionOp k p ι (0 : Fin (r + 1)) = expOp p (variableShift k p ι 0) 1 := by
    simp [directionOp]
  rw [h0, ← expDerivation_apply (N := variableShift k p ι (0 : Fin (r + 1))) p]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f z hf =>
    simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, map_add, hf]
    congr 2
    rw [expDerivation_apply, expOp_one_X, expDerivation_apply, expOp_one_X, map_sum]
    refine (Fintype.sum_equiv (consVariable p ι) _ _ fun w => ?_).symm
    rw [map_mul, rename_X, rename_C]
    congr 2
    have h := variableShift_pow_apply (k := k) p (ι := ι) (0 : Fin (r + 1)) 1
      (consVariable p ι w) (consVariable p ι z)
    rw [pow_one] at h
    rw [h, shiftMatrix, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    obtain ⟨⟨i, u⟩, a⟩ := w
    obtain ⟨⟨i', u'⟩, a'⟩ := z
    simp only [consVariable, Equiv.coe_fn_mk, Fin.cons_zero, Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, h'⟩
      refine ⟨rfl, h', fun m hm => ?_⟩
      obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 hm
      simp
    · rintro ⟨rfl, h', hu⟩
      exact ⟨⟨rfl, funext fun m => by simpa using hu m.succ (Fin.succ_ne_zero m)⟩, h'⟩

variable (k ι r) in
/-- `x(i, u) ↦ x(i, cons 0 u) ^ p`. -/
def frobeniusSucc : MvPolynomial (ι × (Fin r → Fin p)) k →ₐ[k]
    MvPolynomial (ι × (Fin (r + 1) → Fin p)) k :=
  (rename (consVariable p ι)).comp (frobeniusZero k p (ι × (Fin r → Fin p)))

omit [Fintype ι] [DecidableEq ι] [CharP k p] in
/-- The lifted Frobenius on a variable. -/
theorem frobeniusSucc_X (x : ι × (Fin r → Fin p)) :
    frobeniusSucc k p r ι (X x) =
      X (x.1, Fin.cons ⟨0, (Fact.out : p.Prime).pos⟩ x.2) ^ p := by
  simp [frobeniusSucc, frobeniusZero, consVariable]

/-- The map carries the operators to those of the higher directions. -/
theorem directionOp_succ_frobeniusSucc (l : Fin r) (f : MvPolynomial (ι × (Fin r → Fin p)) k) :
    directionOp k p ι l.succ (frobeniusSucc k p r ι f) =
      frobeniusSucc k p r ι (directionOp k p ι l f) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  let φ : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (Polynomial.X ^ p)
  have hφ : Polynomial.lcoeff k (p ^ (l.succ : ℕ)) ∘ₗ φ.toLinearMap =
      Polynomial.lcoeff k (p ^ (l : ℕ)) := by
    refine LinearMap.ext fun q => ?_
    show Polynomial.coeff (Polynomial.aeval (Polynomial.X ^ p) q) _ = q.coeff _
    rw [Fin.val_succ, pow_succ', show Polynomial.aeval (Polynomial.X ^ p) q =
      Polynomial.expand k p q from rfl, Polynomial.coeff_expand_mul' hp]
  rw [directionOp, directionOp, expOp, expOp]
  refine (op_comm_algHom (frobeniusSucc k p r ι) _
    (expMat p (variableShift k p ι l) Polynomial.X) φ (fun x => ?_) _ f).trans (by rw [hφ])
  have : CharP (MvPolynomial (ι × (Fin (r + 1) → Fin p)) (Polynomial k)) p :=
    charP_of_injective_algebraMap
      (algebraMap k (MvPolynomial (ι × (Fin (r + 1) → Fin p)) (Polynomial k))).injective p
  rw [frobeniusSucc_X, map_pow, subst_X, sum_pow_char]
  simp only [frobeniusSucc_X, map_pow, map_X, mul_pow]
  refine Fintype.sum_of_injective (fun y : ι × (Fin r → Fin p) =>
    ((y.1, Fin.cons ⟨0, hp⟩ y.2) : ι × (Fin (r + 1) → Fin p)))
    (fun a b h => ?_) _ _ (fun y hy => ?_) (fun y => ?_) |>.symm
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.cons_right_injective _ h.2)
  · rw [expMat_variableShift, if_neg, map_zero, zero_pow hp.ne', zero_mul]
    rintro ⟨-, -, h⟩
    refine hy ⟨(y.1, Fin.tail y.2), Prod.ext rfl ?_⟩
    rw [← show y.2 0 = ⟨0, hp⟩ by simpa using h 0 (Fin.succ_ne_zero l).symm]
    exact Fin.cons_self_tail _
  · congr 1
    rw [← map_pow]
    congr 1
    rw [expMat_variableShift, expMat_variableShift, apply_ite φ, map_zero, map_smul, map_pow,
      show φ Polynomial.X = Polynomial.X ^ p from Polynomial.aeval_X _]
    have hiff : (y.1 = x.1 ∧ (x.2 l : ℕ) ≤ y.2 l ∧ ∀ m, m ≠ l → y.2 m = x.2 m) ↔
        ((y.1, Fin.cons ⟨0, hp⟩ y.2) : ι × (Fin (r + 1) → Fin p)).1 = x.1 ∧
          ((Fin.cons ⟨0, hp⟩ x.2 : Fin (r + 1) → Fin p) l.succ : ℕ) ≤
            (Fin.cons ⟨0, hp⟩ y.2 : Fin (r + 1) → Fin p) l.succ ∧
          ∀ m, m ≠ l.succ → (Fin.cons ⟨0, hp⟩ y.2 : Fin (r + 1) → Fin p) m =
            (Fin.cons ⟨0, hp⟩ x.2 : Fin (r + 1) → Fin p) m := by
      refine and_congr Iff.rfl (and_congr (by simp) ⟨fun h m hm => ?_, fun h m hm => ?_⟩)
      · obtain rfl | ⟨m, rfl⟩ := Fin.eq_zero_or_eq_succ m
        · simp
        · simpa using h m fun e => hm (congrArg Fin.succ e)
      · simpa using h m.succ fun e => hm (Fin.succ_injective _ e)
    by_cases h : y.1 = x.1 ∧ (x.2 l : ℕ) ≤ y.2 l ∧ ∀ m, m ≠ l → y.2 m = x.2 m
    · rw [if_pos h, if_pos (hiff.1 h)]
      simp only [Fin.cons_succ]
      rw [_root_.smul_pow, ← pow_mul, ← pow_mul, mul_comm _ p, inv_pow]
      congr 2
      exact (map_natCast (frobenius k p) _).symm
    · rw [if_neg h, if_neg (hiff.not.1 h), zero_pow hp.ne']

end GarsideBaxter.FiniteGeneration
