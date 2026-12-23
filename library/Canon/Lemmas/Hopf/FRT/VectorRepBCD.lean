/-
The quantum vector representations of types B, C and D commute with their braidings.
-/
import Canon.Lemmas.BMW.Family

/-!
# Generators of the vector representations of types B, C, D

A skew primitive generator of a quantum group acts on the vector representation by a matrix `E`
and two diagonal companions `P`, `Q`, on the tensor square by `E ⊗ Q + P ⊗ E`. It is a symmetry
of a braiding datum if this operator commutes with the braiding and kills cup and cap. Symmetries
extend along the one-step extension of data, and each step adds one more pair of simple root
generators, so the generators of types B, C and D are symmetries.
-/

open Finset

namespace BMW

open Ext3

variable {k : Type*} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operator `E ⊗ Q + P ⊗ E` commutes with the braiding and kills cup and cap. -/
structure Datum.IsSymmetry (d : Datum k k ι) (E : ι → ι → k) (P Q : ι → k) : Prop where
  comm : ∀ c e a b, (∑ p, E c p * d.X p e a b) * Q e + P c * ∑ p, E e p * d.X c p a b =
    (∑ p, d.X c e p b * E p a) * Q b + P a * ∑ p, d.X c e a p * E p b
  cup : ∀ c e, (∑ p, E c p * d.C p e) * Q e + P c * ∑ p, E e p * d.C c p = 0
  cap : ∀ a b, (∑ p, d.D p b * E p a) * Q b + P a * ∑ p, d.D a p * E p b = 0

/-- A matrix of the smaller index type, read on the extension. -/
def extMat (E : ι → ι → k) : Ext3 ι → Ext3 ι → k
  | mid i, mid j => E i j
  | _, _ => 0

/-- A diagonal of the smaller index type, read on the extension with `1` outside. -/
def extDiag (P : ι → k) : Ext3 ι → k
  | mid i => P i
  | _ => 1

set_option maxHeartbeats 2000000 in
/-- Symmetries extend. -/
theorem Datum.IsSymmetry.extend {d : Datum k k ι} {E : ι → ι → k} {P Q : ι → k}
    (h : d.IsSymmetry E P Q) : d.extend.IsSymmetry (extMat E) (extDiag P) (extDiag Q) := by
  constructor
  · intro c e a b
    change (∑ p, extMat E c p * extX d p e a b) * extDiag Q e +
        extDiag P c * ∑ p, extMat E e p * extX d c p a b =
      (∑ p, extX d c e p b * extMat E p a) * extDiag Q b +
        extDiag P a * ∑ p, extX d c e a p * extMat E p b
    rcases c with _ | c | _ <;> rcases e with _ | e | _ <;> rcases a with _ | a | _ <;>
      rcases b with _ | b | _ <;>
      simp [Ext3.sum_eq, extX, extMat, extDiag, Finset.mul_sum]
    all_goals first
      | (have := h.comm c e a b; simp only [Finset.mul_sum] at this; exact this)
      | ring1
      | (have h0 := congrArg ((d.q⁻¹ - d.q) * (d.q⁻¹ * d.a⁻¹) * ·) (h.cap a b).symm
         simp only [mul_zero, mul_add, Finset.mul_sum, Finset.sum_mul] at h0 ⊢
         refine h0.trans (congrArg₂ _ ?_ ?_) <;> exact Finset.sum_congr rfl fun _ _ => by ring)
      | (have h0 := congrArg ((d.q⁻¹ - d.q) * ·) (h.cup c e)
         simp only [mul_zero, mul_add, Finset.mul_sum, Finset.sum_mul] at h0 ⊢
         refine Eq.trans (congrArg₂ _ ?_ ?_) h0 <;> exact Finset.sum_congr rfl fun _ _ => by ring)
  · intro c e
    change (∑ p, extMat E c p * extC d p e) * extDiag Q e +
        extDiag P c * ∑ p, extMat E e p * extC d c p = 0
    rcases c with _ | c | _ <;> rcases e with _ | e | _ <;>
      simp [Ext3.sum_eq, extC, extMat, extDiag]
    exact h.cup c e
  · intro a b
    change (∑ p, extD d p b * extMat E p a) * extDiag Q b +
        extDiag P a * ∑ p, extD d a p * extMat E p b = 0
    rcases a with _ | a | _ <;> rcases b with _ | b | _ <;>
      simp [Ext3.sum_eq, extD, extMat, extDiag]
    exact h.cap a b

/-- A matrix with two given entries. -/
def twoEntry {κ : Type} [DecidableEq κ] (r₁ s₁ r₂ s₂ : κ) (w : k) (x y : κ) : k :=
  (if x = r₁ then if y = s₁ then 1 else 0 else 0) + if x = r₂ then if y = s₂ then w else 0 else 0

/-- A matrix with two entries times a vector. -/
theorem sum_twoEntry_mul {κ : Type} [Fintype κ] [DecidableEq κ] (r₁ s₁ r₂ s₂ : κ) (w : k) (x : κ)
    (f : κ → k) : ∑ p, twoEntry r₁ s₁ r₂ s₂ w x p * f p =
      (if x = r₁ then f s₁ else 0) + if x = r₂ then w * f s₂ else 0 := by
  simp only [twoEntry, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A vector times a matrix with two entries. -/
theorem sum_mul_twoEntry {κ : Type} [Fintype κ] [DecidableEq κ] (r₁ s₁ r₂ s₂ : κ) (w : k) (y : κ)
    (f : κ → k) : ∑ p, f p * twoEntry r₁ s₁ r₂ s₂ w p y =
      (if y = s₁ then f r₁ else 0) + if y = s₂ then f r₂ * w else 0 := by
  simp only [twoEntry, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The Cartan element of the first step. -/
def stepK (q : k) : Ext3 (Ext3 ι) → k
  | lo => q
  | mid lo => q⁻¹
  | mid hi => q
  | hi => q⁻¹
  | _ => 1

set_option maxHeartbeats 2000000 in
/-- The raising generator of a step is a symmetry. -/
theorem Datum.step_raise (d : Datum k k ι) :
    d.extend.extend.IsSymmetry (twoEntry lo (mid lo) (mid hi) hi (-d.q)) (stepK d.q)
      (fun _ => 1) := by
  have hq := d.hq
  have ha := d.ha
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | (_ | c | _) | _ <;> rcases e with _ | (_ | e | _) | _ <;>
      rcases a with _ | (_ | a | _) | _ <;> rcases b with _ | (_ | b | _) | _ <;>
      simp only [reduceCtorEq, Ext3.mid.injEq, if_true, if_false, add_zero, zero_add, mul_zero,
        mul_one, stepK]
    all_goals try dsimp only [Datum.extend, extX, extC, extD]
    all_goals try simp only [reduceCtorEq, Ext3.mid.injEq, if_true, if_false, smul_eq_mul, mul_one,
      mul_zero, zero_mul, add_zero, zero_add]
    all_goals try split_ifs
    all_goals try field_simp
    all_goals try ring1
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | (_ | c | _) | _ <;> rcases e with _ | (_ | e | _) | _ <;>
      simp [Datum.extend, extC, stepK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | (_ | a | _) | _ <;> rcases b with _ | (_ | b | _) | _ <;>
      simp [Datum.extend, extD, stepK]
    all_goals field_simp
    all_goals ring

set_option maxHeartbeats 2000000 in
/-- The lowering generator of a step is a symmetry. -/
theorem Datum.step_lower (d : Datum k k ι) :
    d.extend.extend.IsSymmetry (twoEntry (mid lo) lo hi (mid hi) (-d.q⁻¹)) (fun _ => 1)
      (fun x => (stepK d.q x)⁻¹) := by
  have hq := d.hq
  have ha := d.ha
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | (_ | c | _) | _ <;> rcases e with _ | (_ | e | _) | _ <;>
      rcases a with _ | (_ | a | _) | _ <;> rcases b with _ | (_ | b | _) | _ <;>
      simp only [reduceCtorEq, Ext3.mid.injEq, if_true, if_false, add_zero, zero_add, mul_zero,
        one_mul, stepK]
    all_goals try dsimp only [Datum.extend, extX, extC, extD]
    all_goals try simp only [reduceCtorEq, Ext3.mid.injEq, if_true, if_false, smul_eq_mul, mul_one,
      mul_zero, zero_mul, add_zero, zero_add]
    all_goals try split_ifs
    all_goals try field_simp
    all_goals try ring1
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | (_ | c | _) | _ <;> rcases e with _ | (_ | e | _) | _ <;>
      simp [Datum.extend, extC, stepK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | (_ | a | _) | _ <;> rcases b with _ | (_ | b | _) | _ <;>
      simp [Datum.extend, extD, stepK]
    all_goals field_simp
    all_goals ring


/-- The Cartan element of the short root of type B on the three smallest indices. -/
def shortK (q : k) : Ext3 Unit → k
  | lo => q
  | mid _ => 1
  | hi => q⁻¹

/-- The Cartan element of the long root of type C on the two smallest indices. -/
def longK (q : k) : Ext3 Empty → k
  | lo => q ^ 2
  | mid x => x.elim
  | hi => (q ^ 2)⁻¹

/-- The Cartan element of the second root at the fork of type D on the four smallest indices. -/
def forkK (q : k) : Ext3 (Ext3 Empty) → k
  | lo => q
  | mid lo => q
  | mid hi => q⁻¹
  | mid (mid x) => x.elim
  | hi => q⁻¹

/-- The raising generator of the short root of type B is a symmetry. -/
theorem Datum.short_raise (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    ((Datum.unit k k q hq hz).extend).IsSymmetry
      (twoEntry lo (mid ()) (mid ()) hi (-1)) (shortK q) (fun _ => 1) := by
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | ⟨⟩ | _ <;> rcases e with _ | ⟨⟩ | _ <;> rcases a with _ | ⟨⟩ | _ <;>
      rcases b with _ | ⟨⟩ | _ <;>
      simp [Datum.extend, Datum.unit, extX, shortK]
    all_goals field_simp
    all_goals ring
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | ⟨⟩ | _ <;> rcases e with _ | ⟨⟩ | _ <;>
      simp [Datum.extend, Datum.unit, extC, shortK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | ⟨⟩ | _ <;> rcases b with _ | ⟨⟩ | _ <;>
      simp [Datum.extend, Datum.unit, extD, shortK]
    all_goals field_simp
    all_goals ring

/-- The lowering generator of the short root of type B is a symmetry. -/
theorem Datum.short_lower (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    ((Datum.unit k k q hq hz).extend).IsSymmetry
      (twoEntry (mid ()) lo hi (mid ()) (-1)) (fun _ => 1) (fun x => (shortK q x)⁻¹) := by
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | ⟨⟩ | _ <;> rcases e with _ | ⟨⟩ | _ <;> rcases a with _ | ⟨⟩ | _ <;>
      rcases b with _ | ⟨⟩ | _ <;>
      simp [Datum.extend, Datum.unit, extX, shortK]
    all_goals field_simp
    all_goals ring
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | ⟨⟩ | _ <;> rcases e with _ | ⟨⟩ | _ <;>
      simp [Datum.extend, Datum.unit, extC, shortK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | ⟨⟩ | _ <;> rcases b with _ | ⟨⟩ | _ <;>
      simp [Datum.extend, Datum.unit, extD, shortK]
    all_goals field_simp
    all_goals ring

/-- The raising generator of the long root of type C is a symmetry. -/
theorem Datum.long_raise (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    ((Datum.emptySymp (k := k) (R := k) q hq hz).extend).IsSymmetry
      (twoEntry lo hi lo hi 0) (longK q) (fun _ => 1) := by
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | ⟨⟨⟩⟩ | _ <;> rcases e with _ | ⟨⟨⟩⟩ | _ <;> rcases a with _ | ⟨⟨⟩⟩ | _ <;>
      rcases b with _ | ⟨⟨⟩⟩ | _ <;>
      simp [Datum.extend, Datum.emptySymp, extX, longK]
    all_goals field_simp
    all_goals ring
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | ⟨⟨⟩⟩ | _ <;> rcases e with _ | ⟨⟨⟩⟩ | _ <;>
      simp [Datum.extend, Datum.emptySymp, extC, longK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | ⟨⟨⟩⟩ | _ <;> rcases b with _ | ⟨⟨⟩⟩ | _ <;>
      simp [Datum.extend, Datum.emptySymp, extD, longK]
    all_goals field_simp
    all_goals ring

/-- The lowering generator of the long root of type C is a symmetry. -/
theorem Datum.long_lower (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    ((Datum.emptySymp (k := k) (R := k) q hq hz).extend).IsSymmetry
      (twoEntry hi lo hi lo 0) (fun _ => 1) (fun x => (longK q x)⁻¹) := by
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | ⟨⟨⟩⟩ | _ <;> rcases e with _ | ⟨⟨⟩⟩ | _ <;> rcases a with _ | ⟨⟨⟩⟩ | _ <;>
      rcases b with _ | ⟨⟨⟩⟩ | _ <;>
      simp [Datum.extend, Datum.emptySymp, extX, longK]
    all_goals field_simp
    all_goals ring
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | ⟨⟨⟩⟩ | _ <;> rcases e with _ | ⟨⟨⟩⟩ | _ <;>
      simp [Datum.extend, Datum.emptySymp, extC, longK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | ⟨⟨⟩⟩ | _ <;> rcases b with _ | ⟨⟨⟩⟩ | _ <;>
      simp [Datum.extend, Datum.emptySymp, extD, longK]
    all_goals field_simp
    all_goals ring

/-- The raising generator of the second root at the fork of type D is a symmetry. -/
theorem Datum.fork_raise (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    ((Datum.emptyOrth (k := k) (R := k) q hq hz).extend.extend).IsSymmetry
      (twoEntry lo (mid hi) (mid lo) hi (-q)) (forkK q) (fun _ => 1) := by
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases e with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases a with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      rcases b with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [Datum.extend, Datum.emptyOrth, extX, extC, extD, forkK]
    all_goals field_simp
    all_goals first | ring1 | simp
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases e with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [Datum.extend, Datum.emptyOrth, extC, forkK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases b with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [Datum.extend, Datum.emptyOrth, extD, forkK]
    all_goals field_simp
    all_goals ring

/-- The lowering generator of the second root at the fork of type D is a symmetry. -/
theorem Datum.fork_lower (q : k) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    ((Datum.emptyOrth (k := k) (R := k) q hq hz).extend.extend).IsSymmetry
      (twoEntry (mid hi) lo hi (mid lo) (-q⁻¹)) (fun _ => 1) (fun x => (forkK q x)⁻¹) := by
  constructor
  · intro c e a b
    rw [sum_twoEntry_mul, sum_twoEntry_mul, sum_mul_twoEntry, sum_mul_twoEntry]
    rcases c with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases e with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases a with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      rcases b with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [Datum.extend, Datum.emptyOrth, extX, extC, extD, forkK]
    all_goals field_simp
    all_goals first | ring1 | simp
  · intro c e
    rw [sum_twoEntry_mul, sum_twoEntry_mul]
    rcases c with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases e with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [Datum.extend, Datum.emptyOrth, extC, forkK]
    all_goals field_simp
    all_goals ring
  · intro a b
    rw [sum_mul_twoEntry, sum_mul_twoEntry]
    rcases a with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases b with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [Datum.extend, Datum.emptyOrth, extD, forkK]
    all_goals field_simp
    all_goals ring

end BMW
