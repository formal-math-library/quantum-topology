import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Basic

/-!
# Balanced lattice germs

A *germ* is a set with a partial, cancellative, associative product, graded by an
additive length, with a top element that every element divides on both sides.
It is a *Garside germ* when any two elements have a greatest common left divisor. A balanced
lattice interval of a group, with the product restricted to the pairs whose lengths add, is one.

* `GarsideBaxter.PreGerm`, `GarsideBaxter.GarsideGerm`: the structures.
* `GarsideBaxter.PreGerm.rc`, `GarsideBaxter.PreGerm.lc`: the complements in the top.
* `GarsideBaxter.PreGerm.conj`: the automorphism `a ↦ Δ⁻¹ a Δ`.
* `GarsideBaxter.GarsideGerm.exists_join`: least common right multiples.
* `GarsideBaxter.GarsideGerm.mirror`: the opposite germ.
-/

namespace GarsideBaxter

/-- A graded cancellative germ with a top element. `IsMul a b c` says that the product of `a`
and `b` is defined and equal to `c`. -/
structure PreGerm (P : Type*) where
  /-- The identity. -/
  one : P
  /-- The top element. -/
  top : P
  /-- The length. -/
  len : P → ℕ
  /-- The partial product. -/
  IsMul : P → P → P → Prop
  unique : ∀ {a b c c'}, IsMul a b c → IsMul a b c' → c = c'
  cancel_left : ∀ {a b b' c}, IsMul a b c → IsMul a b' c → b = b'
  cancel_right : ∀ {a a' b c}, IsMul a b c → IsMul a' b c → a = a'
  one_isMul : ∀ a, IsMul one a a
  isMul_one : ∀ a, IsMul a one a
  assoc : ∀ {a b c d},
    (∃ ab, IsMul a b ab ∧ IsMul ab c d) ↔ ∃ bc, IsMul b c bc ∧ IsMul a bc d
  len_add : ∀ {a b c}, IsMul a b c → len c = len a + len b
  eq_one : ∀ {a}, len a = 0 → a = one
  exists_rc : ∀ a, ∃ b, IsMul a b top
  exists_lc : ∀ a, ∃ b, IsMul b a top

/-- A germ in which left divisibility has meets. -/
structure GarsideGerm (P : Type*) extends PreGerm P where
  exists_meet : ∀ a b, ∃ d, (∃ x, IsMul d x a) ∧ (∃ y, IsMul d y b) ∧
    ∀ e, (∃ x, IsMul e x a) → (∃ y, IsMul e y b) → ∃ z, IsMul e z d

namespace PreGerm

variable {P : Type*} (G : PreGerm P)

/-- Left divisibility in a germ. -/
def Pre (a b : P) : Prop := ∃ x, G.IsMul a x b

/-- The complement on the right in the top. -/
noncomputable def rc (a : P) : P := (G.exists_rc a).choose

/-- The complement on the left in the top. -/
noncomputable def lc (a : P) : P := (G.exists_lc a).choose

/-- An element times its right complement is the top. -/
theorem mul_rc (a : P) : G.IsMul a (G.rc a) G.top := (G.exists_rc a).choose_spec

/-- The left complement of an element times the element is the top. -/
theorem lc_mul (a : P) : G.IsMul (G.lc a) a G.top := (G.exists_lc a).choose_spec

variable {G}

/-- Right complements are characterised by the product. -/
theorem rc_eq {a b : P} (h : G.IsMul a b G.top) : G.rc a = b := G.cancel_left (G.mul_rc a) h

/-- Left complements are characterised by the product. -/
theorem lc_eq {a b : P} (h : G.IsMul a b G.top) : G.lc b = a := G.cancel_right (G.lc_mul b) h

/-- The left complement undoes the right one. -/
theorem lc_rc (a : P) : G.lc (G.rc a) = a := lc_eq (G.mul_rc a)

/-- The right complement undoes the left one. -/
theorem rc_lc (a : P) : G.rc (G.lc a) = a := rc_eq (G.lc_mul a)

variable (G) in
/-- Left divisibility is reflexive. -/
theorem pre_refl (a : P) : G.Pre a a := ⟨G.one, G.isMul_one a⟩

variable (G) in
/-- The identity divides everything. -/
theorem one_pre (a : P) : G.Pre G.one a := ⟨a, G.one_isMul a⟩

variable (G) in
/-- Everything divides the top. -/
theorem pre_top (a : P) : G.Pre a G.top := G.exists_rc a

/-- Left divisibility is transitive. -/
theorem Pre.trans {a b c : P} (h : G.Pre a b) (h' : G.Pre b c) : G.Pre a c := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  obtain ⟨xy, -, h⟩ := G.assoc.1 ⟨b, hx, hy⟩
  exact ⟨xy, h⟩

/-- A left divisor is at most as long. -/
theorem Pre.len_le {a b : P} (h : G.Pre a b) : G.len a ≤ G.len b := by
  obtain ⟨x, hx⟩ := h
  have := G.len_add hx
  omega

/-- The length of the identity is zero. -/
theorem len_one : G.len G.one = 0 := by
  have := G.len_add (G.one_isMul G.one)
  omega

/-- A left divisor that is not shorter is equal. -/
theorem Pre.eq_of_len_le {a b : P} (h : G.Pre a b) (hl : G.len b ≤ G.len a) : a = b := by
  obtain ⟨x, hx⟩ := h
  have := G.len_add hx
  obtain rfl := G.eq_one (a := x) (by omega)
  exact G.unique (G.isMul_one a) hx

/-- Left divisibility is antisymmetric. -/
theorem Pre.antisymm {a b : P} (h : G.Pre a b) (h' : G.Pre b a) : a = b :=
  h.eq_of_len_le h'.len_le

/-- A product is defined exactly when the second factor divides the complement of the first. -/
theorem exists_mul_iff_pre_rc {a b : P} : (∃ c, G.IsMul a b c) ↔ G.Pre b (G.rc a) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨bc, hbc, h⟩ := G.assoc.1 ⟨c, hc, G.mul_rc c⟩
    exact ⟨G.rc c, rc_eq h ▸ hbc⟩
  · rintro ⟨x, hx⟩
    obtain ⟨ab, hab, -⟩ := G.assoc.2 ⟨G.rc a, hx, G.mul_rc a⟩
    exact ⟨ab, hab⟩

/-- Left multiplication reflects and preserves left divisibility. -/
theorem pre_iff_of_isMul {v x y vx vy : P} (hx : G.IsMul v x vx) (hy : G.IsMul v y vy) :
    G.Pre vx vy ↔ G.Pre x y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨xz, hxz, h⟩ := G.assoc.1 ⟨vx, hx, hz⟩
    exact ⟨z, G.cancel_left h hy ▸ hxz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨vx', hvx, h⟩ := G.assoc.2 ⟨y, hz, hy⟩
    exact ⟨z, G.unique hvx hx ▸ h⟩

/-- Division on the left of a product. -/
theorem exists_mul_of_pre {a b c : P} (h : G.IsMul a b c) {d : P} (hd : G.Pre d b) :
    ∃ ad, G.IsMul a d ad ∧ G.Pre ad c := by
  obtain ⟨z, hz⟩ := hd
  obtain ⟨ad, had, h'⟩ := G.assoc.2 ⟨b, hz, h⟩
  exact ⟨ad, had, z, h'⟩

/-- A divisor of a product that the first factor divides is the first factor times a divisor of
the second. -/
theorem exists_of_pre_of_pre {a b c d : P} (h : G.IsMul a b c) (hd : G.Pre d c)
    (ha : G.Pre a d) : ∃ x, G.IsMul a x d ∧ G.Pre x b := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, hx, (pre_iff_of_isMul hx h).1 hd⟩

/-! ### Conjugation by the top -/

variable (G) in
/-- The right complement of the right complement, `Δ⁻¹ a Δ`. -/
noncomputable def conj (a : P) : P := G.rc (G.rc a)

/-- The conjugation preserves lengths. -/
theorem len_conj (a : P) : G.len (G.conj a) = G.len a := by
  have h1 := G.len_add (G.mul_rc a)
  have h2 := G.len_add (G.mul_rc (G.rc a))
  rw [conj]
  omega

/-- The conjugation is a bijection. -/
theorem conj_bijective : Function.Bijective G.conj :=
  Function.bijective_iff_has_inverse.2 ⟨fun a => G.lc (G.lc a),
    fun a => by simp [conj, lc_rc], fun a => by simp [conj, rc_lc]⟩

/-- The complement of a product times the conjugate of the first factor is the complement of the
second factor. -/
theorem rc_mul_conj {a b c : P} (h : G.IsMul a b c) :
    G.IsMul b (G.rc c) (G.rc a) ∧ G.IsMul (G.rc c) (G.conj a) (G.rc b) := by
  obtain ⟨bc, hbc, ha⟩ := G.assoc.1 ⟨c, h, G.mul_rc c⟩
  obtain rfl := rc_eq ha
  obtain ⟨y, hy, hb⟩ := G.assoc.1 ⟨_, hbc, G.mul_rc _⟩
  exact ⟨hbc, rc_eq hb ▸ hy⟩

/-- The conjugation preserves products. -/
theorem conj_mul {a b c : P} (h : G.IsMul a b c) : G.IsMul (G.conj a) (G.conj b) (G.conj c) := by
  obtain ⟨y, hy, hc⟩ := G.assoc.1 ⟨_, (rc_mul_conj h).2, G.mul_rc (G.rc b)⟩
  exact (show G.conj c = y from rc_eq hc) ▸ hy

/-- The inverse of the conjugation preserves products. -/
theorem conj_symm_mul {a b c : P} (h : G.IsMul a b c) :
    G.IsMul (G.lc (G.lc a)) (G.lc (G.lc b)) (G.lc (G.lc c)) := by
  obtain ⟨y, hy, hb⟩ := G.assoc.2 ⟨c, h, G.lc_mul c⟩
  obtain rfl := lc_eq hb
  obtain ⟨z, hz, ha⟩ := G.assoc.2 ⟨_, hy, G.lc_mul _⟩
  obtain rfl := lc_eq ha
  obtain ⟨x, hx, hc⟩ := G.assoc.2 ⟨_, hz, G.lc_mul _⟩
  exact (show G.lc (G.lc c) = x from lc_eq hc) ▸ hx

/-- The conjugation reflects products. -/
theorem isMul_of_conj {a b z : P} (h : G.IsMul (G.conj a) (G.conj b) z) :
    ∃ c, G.IsMul a b c ∧ G.conj c = z := by
  refine ⟨G.lc (G.lc z), ?_, by rw [conj, rc_lc, rc_lc]⟩
  simpa [conj, lc_rc] using conj_symm_mul h

/-! ### Suffixes -/

/-- Suffixes correspond to prefixes of the left complements, in reverse. -/
theorem exists_mul_iff_pre_lc {a b : P} : (∃ x, G.IsMul x a b) ↔ G.Pre (G.lc b) (G.lc a) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, h⟩ := G.assoc.2 ⟨b, hx, G.lc_mul b⟩
    exact ⟨x, lc_eq h ▸ hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, h⟩ := G.assoc.1 ⟨_, hx, G.lc_mul a⟩
    exact ⟨x, G.cancel_left h (G.lc_mul b) ▸ hy⟩

end PreGerm

namespace GarsideGerm

open PreGerm

variable {P : Type*} {G : GarsideGerm P}

/-! ### Meets and joins -/

variable (G) in
/-- The greatest common left divisor. -/
noncomputable def meet (a b : P) : P := (G.exists_meet a b).choose

variable (G) in
/-- The meet divides the first element. -/
theorem meet_left (a b : P) : G.Pre (G.meet a b) a := (G.exists_meet a b).choose_spec.1

variable (G) in
/-- The meet divides the second element. -/
theorem meet_right (a b : P) : G.Pre (G.meet a b) b := (G.exists_meet a b).choose_spec.2.1

/-- The meet is the greatest common divisor. -/
theorem pre_meet {e a b : P} (ha : G.Pre e a) (hb : G.Pre e b) : G.Pre e (G.meet a b) :=
  (G.exists_meet a b).choose_spec.2.2 e ha hb

variable (G) in
/-- Two elements have a least common right multiple. -/
theorem exists_join (a b : P) :
    ∃ c, G.Pre a c ∧ G.Pre b c ∧ ∀ e, G.Pre a e → G.Pre b e → G.Pre c e := by
  classical
  have h : ∃ n, ∃ c, G.Pre a c ∧ G.Pre b c ∧ G.len c = n :=
    ⟨_, G.top, G.pre_top a, G.pre_top b, rfl⟩
  obtain ⟨c, hac, hbc, hc⟩ := Nat.find_spec h
  refine ⟨c, hac, hbc, fun e hae hbe => ?_⟩
  have hmin := Nat.find_min' h ⟨G.meet c e, pre_meet hac hae, pre_meet hbc hbe, rfl⟩
  have he := (G.meet_left c e).eq_of_len_le (hc ▸ hmin)
  exact he ▸ G.meet_right c e

variable (G) in
/-- The least common right multiple. -/
noncomputable def join (a b : P) : P := (G.exists_join a b).choose

variable (G) in
/-- The join is a multiple of the first element. -/
theorem left_pre_join (a b : P) : G.Pre a (G.join a b) := (G.exists_join a b).choose_spec.1

variable (G) in
/-- The join is a multiple of the second element. -/
theorem right_pre_join (a b : P) : G.Pre b (G.join a b) := (G.exists_join a b).choose_spec.2.1

/-- The join is the least common multiple. -/
theorem join_pre {a b e : P} (ha : G.Pre a e) (hb : G.Pre b e) : G.Pre (G.join a b) e :=
  (G.exists_join a b).choose_spec.2.2 e ha hb

/-! ### The opposite germ -/

variable (G) in
/-- The germ with the products reversed. -/
def mirror : GarsideGerm P where
  one := G.one
  top := G.top
  len := G.len
  IsMul a b c := G.IsMul b a c
  unique := G.unique
  cancel_left := G.cancel_right
  cancel_right := G.cancel_left
  one_isMul := G.isMul_one
  isMul_one := G.one_isMul
  assoc := G.assoc.symm
  len_add h := by rw [G.len_add h, Nat.add_comm]
  eq_one := G.eq_one
  exists_rc := G.exists_lc
  exists_lc := G.exists_rc
  exists_meet a b := by
    refine ⟨G.rc (G.join (G.lc a) (G.lc b)), ?_, ?_, fun e ha hb => ?_⟩
    · exact exists_mul_iff_pre_lc.2 (by rw [lc_rc]; exact G.left_pre_join _ _)
    · exact exists_mul_iff_pre_lc.2 (by rw [lc_rc]; exact G.right_pre_join _ _)
    · refine exists_mul_iff_pre_lc.2 ?_
      rw [lc_rc]
      exact join_pre (exists_mul_iff_pre_lc.1 ha) (exists_mul_iff_pre_lc.1 hb)

end GarsideGerm

end GarsideBaxter
