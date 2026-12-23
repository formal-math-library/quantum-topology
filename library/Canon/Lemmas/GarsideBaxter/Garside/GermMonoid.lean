import Canon.Lemmas.GarsideBaxter.Garside.Germ
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Group

/-!
# The monoid of a Garside germ

The monoid of a germ is presented by its elements, with the defined products as relations. It
acts on pairs `(a, r)` by `u (a, r) = (u d, (d \ a) r)`, `d` the meet of `a` and the complement
of `u`. This gives every element a greatest simple left divisor, left cancellation and, through
the opposite germ, right cancellation. Least common right multiples and greatest common left
divisors follow by induction on the length.

* `GarsideBaxter.GarsideGerm.PosMonoid`, `GarsideBaxter.GarsideGerm.of`: the monoid, its generators.
* `GarsideBaxter.GarsideGerm.head`: the greatest simple left divisor.
* `GarsideBaxter.GarsideGerm.mul_left_cancel`, `GarsideBaxter.GarsideGerm.mul_right_cancel`.
* `GarsideBaxter.GarsideGerm.exists_lcm`, `GarsideBaxter.GarsideGerm.exists_gcd`.
-/

namespace GarsideBaxter

namespace GarsideGerm

open PreGerm

variable {P : Type*} (G : GarsideGerm P)

/-- The relations of the monoid of a germ: the identity is neutral and defined products hold. -/
def monoidRels (x y : FreeMonoid P) : Prop :=
  (x = FreeMonoid.of G.one ∧ y = 1) ∨
    ∃ a b c, G.IsMul a b c ∧ x = FreeMonoid.of a * FreeMonoid.of b ∧ y = FreeMonoid.of c

/-- The monoid of a germ. -/
abbrev PosMonoid := PresentedMonoid G.monoidRels

/-- The generator of an element of the germ. -/
def of (a : P) : G.PosMonoid := PresentedMonoid.of G.monoidRels a

/-- The generator of the identity is the identity. -/
theorem of_one : G.of G.one = 1 := PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨rfl, rfl⟩)

variable {G}

/-- Generators multiply as in the germ. -/
theorem of_mul_of {a b c : P} (h : G.IsMul a b c) : G.of a * G.of b = G.of c :=
  (map_mul (PresentedMonoid.mk G.monoidRels) _ _).symm.trans
    (PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨a, b, c, h, rfl, rfl⟩))

/-- Induction over words in the generators. -/
theorem monoid_induction {p : G.PosMonoid → Prop} (one : p 1)
    (mul : ∀ u m, p m → p (G.of u * m)) (m : G.PosMonoid) : p m :=
  Submonoid.closure_induction_left (motive := fun x _ => p x) one
    (fun _ hx y _ hy => by obtain ⟨u, rfl⟩ := hx; exact mul u y hy)
    (show m ∈ Submonoid.closure (Set.range (PresentedMonoid.of G.monoidRels)) by simp)

variable (G) in
/-- The length homomorphism. -/
def lenHom : G.PosMonoid →* Multiplicative ℕ :=
  PresentedMonoid.lift (fun a => Multiplicative.ofAdd (G.len a)) fun x y h => by
    obtain ⟨rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩ := h
    · simp [len_one]
    · simp [G.len_add h, ← ofAdd_add]

/-- The length of an element of the monoid. -/
def mlen (m : G.PosMonoid) : ℕ := (G.lenHom m).toAdd

/-- The length of a generator. -/
@[simp] theorem mlen_of (a : P) : G.mlen (G.of a) = G.len a := rfl

/-- The length of the identity. -/
@[simp] theorem mlen_one : G.mlen 1 = 0 := by simp [mlen]

/-- The length is additive. -/
@[simp] theorem mlen_mul (m n : G.PosMonoid) : G.mlen (m * n) = G.mlen m + G.mlen n := by
  simp [mlen]

/-- Only the identity has length zero. -/
theorem eq_one_of_mlen_eq_zero {m : G.PosMonoid} (h : G.mlen m = 0) : m = 1 := by
  induction m using monoid_induction with
  | one => rfl
  | mul u m ih =>
    rw [mlen_mul, mlen_of] at h
    rw [G.eq_one (a := u) (by omega), of_one, ih (by omega), one_mul]

/-- A left divisor is at most as long. -/
theorem mlen_le_of_dvd {m n : G.PosMonoid} (h : m ∣ n) : G.mlen m ≤ G.mlen n := by
  obtain ⟨c, rfl⟩ := h
  simp

/-- A left divisor that is not shorter is equal. -/
theorem eq_of_dvd_of_mlen_le {m n : G.PosMonoid} (h : m ∣ n) (hl : G.mlen n ≤ G.mlen m) :
    m = n := by
  obtain ⟨c, rfl⟩ := h
  rw [mlen_mul] at hl
  rw [eq_one_of_mlen_eq_zero (m := c) (by omega), mul_one]

/-! ### The greedy action -/

/-- The common part of the carried element and of the complement of the new factor. -/
theorem exists_greedyStep (u a : P) : ∃ c e,
    G.IsMul u (G.meet a (G.rc u)) c ∧ G.IsMul (G.meet a (G.rc u)) e a :=
  have ⟨c, hc⟩ := exists_mul_iff_pre_rc.2 (G.meet_right a (G.rc u))
  have ⟨e, he⟩ := G.meet_left a (G.rc u)
  ⟨c, e, hc, he⟩

variable (G) in
/-- One step of the greedy form. -/
noncomputable def greedyStep (u : P) : Function.End (P × G.PosMonoid) := fun p =>
  ((exists_greedyStep (G := G) u p.1).choose,
    G.of (exists_greedyStep (G := G) u p.1).choose_spec.choose * p.2)

/-- The value of a step. -/
theorem greedyStep_apply {u a c e : P} (r : G.PosMonoid)
    (hc : G.IsMul u (G.meet a (G.rc u)) c) (he : G.IsMul (G.meet a (G.rc u)) e a) :
    G.greedyStep u (a, r) = (c, G.of e * r) := by
  obtain ⟨h1, h2⟩ := (exists_greedyStep (G := G) u a).choose_spec.choose_spec
  exact Prod.ext (G.unique h1 hc) (congrArg (G.of · * r) (G.cancel_left h2 he))

/-- The step of the identity is the identity. -/
theorem greedyStep_one : G.greedyStep G.one = 1 := by
  funext ⟨a, r⟩
  have h : G.meet a (G.rc G.one) = a := by
    rw [rc_eq (G.one_isMul G.top)]
    exact (G.meet_left a _).antisymm (pre_meet (G.pre_refl a) (G.pre_top a))
  rw [greedyStep_apply (c := a) (e := G.one) r (h.symm ▸ G.one_isMul a) (h.symm ▸ G.isMul_one a),
    of_one, one_mul]
  rfl

/-- The steps multiply as in the germ. -/
theorem greedyStep_mul {u v w : P} (huv : G.IsMul u v w) :
    G.greedyStep u * G.greedyStep v = G.greedyStep w := by
  funext ⟨a, r⟩
  obtain ⟨c₁, e₁, hc₁, he₁⟩ := exists_greedyStep (G := G) v a
  obtain ⟨c₂, e₂, hc₂, he₂⟩ := exists_greedyStep (G := G) u c₁
  obtain ⟨c, e, hc, he⟩ := exists_greedyStep (G := G) w a
  change G.greedyStep u (G.greedyStep v (a, r)) = _
  rw [greedyStep_apply r hc₁ he₁, greedyStep_apply _ hc₂ he₂, greedyStep_apply r hc he]
  set d₁ := G.meet a (G.rc v)
  set d₂ := G.meet c₁ (G.rc u)
  set d := G.meet a (G.rc w)
  have hv : G.IsMul v (G.rc w) (G.rc u) := (rc_mul_conj huv).1
  have hdd₁ : G.Pre d d₁ :=
    pre_meet (G.meet_left _ _) ((G.meet_right _ _).trans ⟨_, (rc_mul_conj huv).2⟩)
  obtain ⟨x, hx, hxd⟩ :=
    exists_of_pre_of_pre hc₁ (G.meet_left c₁ (G.rc u)) (pre_meet ⟨_, hc₁⟩ ⟨_, hv⟩)
  obtain ⟨x', hx', hxr⟩ :=
    exists_of_pre_of_pre hv (G.meet_right c₁ (G.rc u)) (pre_meet ⟨_, hc₁⟩ ⟨_, hv⟩)
  obtain rfl := G.cancel_left hx hx'
  obtain ⟨vd, hvd, hvd₁⟩ := exists_mul_of_pre hc₁ hdd₁
  have hxeq : x = d := by
    refine (pre_meet (hxd.trans (G.meet_left _ _)) hxr).antisymm ?_
    refine (pre_iff_of_isMul hvd hx).1 (pre_meet hvd₁ ?_)
    exact (pre_iff_of_isMul hvd hv).2 (G.meet_right _ _)
  subst hxeq
  obtain ⟨ud, hud, h1⟩ := G.assoc.2 ⟨d₂, hx, hc₂⟩
  obtain ⟨de, hde, h2⟩ := G.assoc.1 ⟨d₂, hx, he₂⟩
  obtain rfl := G.cancel_left h2 hc₁
  obtain ⟨ee, hee, h3⟩ := G.assoc.1 ⟨d₁, hde, he₁⟩
  rw [G.unique hud huv] at h1
  rw [G.unique h1 hc, ← mul_assoc, of_mul_of hee, G.cancel_left h3 he]

variable (G) in
/-- The greedy action. -/
noncomputable def greedy : G.PosMonoid →* Function.End (P × G.PosMonoid) :=
  PresentedMonoid.lift G.greedyStep fun x y h => by
    obtain ⟨rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩ := h
    · simp [greedyStep_one]
    · simp [greedyStep_mul h]

/-- The action preserves the product of a pair. -/
theorem greedy_prod (m : G.PosMonoid) (p : P × G.PosMonoid) :
    G.of (G.greedy m p).1 * (G.greedy m p).2 = m * (G.of p.1 * p.2) := by
  induction m using monoid_induction generalizing p with
  | one => simp only [map_one, one_mul]; rfl
  | mul u m ih =>
    rw [map_mul, mul_assoc, ← ih p]
    change G.of (G.greedyStep u (G.greedy m p)).1 * (G.greedyStep u (G.greedy m p)).2 = _
    obtain ⟨a, r⟩ := G.greedy m p
    obtain ⟨c, e, hc, he⟩ := exists_greedyStep (G := G) u a
    rw [greedyStep_apply r hc he]
    change G.of c * (G.of e * r) = G.of u * (G.of a * r)
    rw [← of_mul_of hc, ← of_mul_of he]
    simp only [mul_assoc]

variable (G) in
/-- The greatest simple left divisor. -/
noncomputable def head (m : G.PosMonoid) : P := (G.greedy m (G.one, 1)).1

variable (G) in
/-- The element left when the head is removed. -/
noncomputable def tail (m : G.PosMonoid) : G.PosMonoid := (G.greedy m (G.one, 1)).2

/-- An element is the product of its head and its tail. -/
theorem head_mul_tail (m : G.PosMonoid) : G.of (G.head m) * G.tail m = m := by
  simpa [head, tail, of_one] using greedy_prod m (G.one, 1)

/-- The head and the tail of a product with a generator. -/
theorem head_tail_of_mul (u : P) (m : G.PosMonoid) {c e : P}
    (hc : G.IsMul u (G.meet (G.head m) (G.rc u)) c)
    (he : G.IsMul (G.meet (G.head m) (G.rc u)) e (G.head m)) :
    G.head (G.of u * m) = c ∧ G.tail (G.of u * m) = G.of e * G.tail m := by
  have h : G.greedy (G.of u * m) (G.one, 1) = G.greedyStep u (G.head m, G.tail m) := by
    rw [map_mul]; rfl
  simp only [head, tail, h] at hc he ⊢
  rw [greedyStep_apply _ hc he]
  exact ⟨rfl, rfl⟩

/-- A generator divides exactly the elements whose head it divides. -/
theorem of_dvd_iff {u : P} {m : G.PosMonoid} : G.of u ∣ m ↔ G.Pre u (G.head m) := by
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨c, e, hc, he⟩ := exists_greedyStep (G := G) u (G.head n)
    rw [(head_tail_of_mul u n hc he).1]
    exact ⟨_, hc⟩
  · rintro ⟨x, hx⟩
    exact ⟨G.of x * G.tail m, by rw [← mul_assoc, of_mul_of hx, head_mul_tail]⟩

/-- A generator can be cancelled on the left. -/
theorem of_mul_left_cancel {u : P} {m m' : G.PosMonoid} (h : G.of u * m = G.of u * m') :
    m = m' := by
  obtain ⟨c, e, hc, he⟩ := exists_greedyStep (G := G) u (G.head m)
  obtain ⟨c', e', hc', he'⟩ := exists_greedyStep (G := G) u (G.head m')
  obtain ⟨h1, h2⟩ := head_tail_of_mul u m hc he
  obtain ⟨h1', h2'⟩ := head_tail_of_mul u m' hc' he'
  rw [h] at h1 h2
  obtain rfl := h1.symm.trans h1'
  rw [← head_mul_tail m, ← head_mul_tail m', ← of_mul_of he, ← of_mul_of he', mul_assoc,
    mul_assoc, ← h2, ← h2', G.cancel_left hc hc']

/-- The monoid of a germ is left cancellative. -/
theorem mul_left_cancel {x m m' : G.PosMonoid} (h : x * m = x * m') : m = m' := by
  induction x using monoid_induction generalizing m m' with
  | one => simpa using h
  | mul u x ih => exact ih (of_mul_left_cancel (by simpa [mul_assoc] using h))

variable (G) in
/-- The map to the opposite monoid of the opposite germ. -/
def toMirror : G.PosMonoid →* G.mirror.PosMonoidᵐᵒᵖ :=
  PresentedMonoid.lift (fun a => MulOpposite.op (G.mirror.of a)) fun x y h => by
    obtain ⟨rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩ := h
    · simp [show G.one = G.mirror.one from rfl, of_one]
    · simp only [map_mul, FreeMonoid.lift_eval_of, ← MulOpposite.op_mul]
      rw [of_mul_of (G := G.mirror) h]

variable (G) in
/-- The map back from the monoid of the opposite germ. -/
def ofMirror : G.mirror.PosMonoid →* G.PosMonoidᵐᵒᵖ := G.mirror.toMirror

/-- The map back on a generator. -/
theorem ofMirror_of (a : P) : (G.ofMirror (G.mirror.of a)).unop = G.of a := rfl

/-- The maps to and from the opposite germ are inverse. -/
theorem ofMirror_toMirror (m : G.PosMonoid) : (G.ofMirror (G.toMirror m).unop).unop = m := by
  induction m using monoid_induction (G := G) with
  | one => simp
  | mul u m ih =>
    rw [map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ih]
    exact congrArg (· * m) (ofMirror_of u)

/-- The map to the opposite germ is injective. -/
theorem toMirror_injective : Function.Injective G.toMirror := fun m n h => by
  rw [← ofMirror_toMirror m, h, ofMirror_toMirror]

/-- The monoid of a germ is right cancellative. -/
theorem mul_right_cancel {x m m' : G.PosMonoid} (h : m * x = m' * x) : m = m' :=
  toMirror_injective (MulOpposite.unop_injective (mul_left_cancel (G := G.mirror)
    (x := (G.toMirror x).unop) (by rw [← MulOpposite.unop_mul, ← MulOpposite.unop_mul,
      ← map_mul, ← map_mul, h])))

/-- The head of a left divisor divides the head. -/
theorem head_pre_head {a m : G.PosMonoid} (h : a ∣ m) : G.Pre (G.head a) (G.head m) :=
  of_dvd_iff.1 ((Dvd.intro _ (head_mul_tail a)).trans h)

/-- Left factors can be cancelled from left divisibility. -/
theorem mul_dvd_mul_left_iff {x m n : G.PosMonoid} : x * m ∣ x * n ↔ m ∣ n :=
  ⟨fun ⟨c, hc⟩ => ⟨c, mul_left_cancel (hc.trans (mul_assoc x m c))⟩, mul_dvd_mul_left x⟩

/-- Only the identity has trivial head. -/
theorem head_eq_one_iff {m : G.PosMonoid} : G.head m = G.one ↔ m = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ by simp [head]; rfl⟩
  induction m using monoid_induction with
  | one => rfl
  | mul u m ih =>
    obtain ⟨c, e, hc, he⟩ := exists_greedyStep (G := G) u (G.head m)
    rw [(head_tail_of_mul u m hc he).1] at h
    have := G.len_add hc
    rw [h, len_one] at this
    obtain rfl := G.eq_one (a := u) (by omega)
    rw [of_one, one_mul] at *
    refine ih ?_
    have hm : G.meet (G.head m) (G.rc G.one) = G.head m := by
      rw [rc_eq (G.one_isMul G.top)]
      exact (G.meet_left _ _).antisymm (pre_meet (G.pre_refl _) (G.pre_top _))
    rw [hm] at hc
    exact (G.unique (G.one_isMul _) hc).trans h

/-! ### Least common multiples and greatest common divisors -/

/-- Two elements with a common right multiple have a least one. -/
theorem exists_lcm {a b m : G.PosMonoid} (ha : a ∣ m) (hb : b ∣ m) :
    ∃ c, a ∣ c ∧ b ∣ c ∧ c ∣ m ∧ ∀ n, a ∣ n → b ∣ n → c ∣ n := by
  induction hm : G.mlen m using Nat.strong_induction_on generalizing a b m with
  | _ k ih =>
    subst hm
    by_cases hp : G.len (G.head a) = 0
    · have : a = 1 := head_eq_one_iff.1 (G.eq_one hp)
      exact ⟨b, this ▸ one_dvd b, dvd_rfl, hb, fun n _ h => h⟩
    set j := G.join (G.head a) (G.head b)
    obtain ⟨m₂, hm₂⟩ : G.of j ∣ m := of_dvd_iff.2 (join_pre (head_pre_head ha) (head_pre_head hb))
    have hjn : ∀ n, a ∣ n → b ∣ n → G.of j ∣ n := fun n h1 h2 =>
      of_dvd_iff.2 (join_pre (head_pre_head h1) (head_pre_head h2))
    have hjpos : 0 < G.len j := (Nat.pos_of_ne_zero hp).trans_le (G.left_pre_join _ _).len_le
    have step : ∀ c : G.PosMonoid, G.Pre (G.head c) j → c ∣ m → 0 < G.len j →
        ∃ u, c ∣ G.of j * u ∧ u ∣ m₂ ∧ ∀ n, c ∣ G.of j * n → u ∣ n := by
      intro c hcj hcm _
      by_cases hh : G.len (G.head c) = 0
      · refine ⟨1, ?_, one_dvd _, fun n _ => one_dvd n⟩
        rw [show c = 1 from (head_eq_one_iff.1 (G.eq_one hh))]
        exact one_dvd _
      obtain ⟨x, hx⟩ := hcj
      have e : ∀ n, G.of j * n = G.of (G.head c) * (G.of x * n) := fun n => by
        rw [← mul_assoc, of_mul_of hx]
      have h1 : G.tail c ∣ G.of x * m₂ := by
        rw [← mul_dvd_mul_left_iff (x := G.of (G.head c)), head_mul_tail, ← e, ← hm₂]
        exact hcm
      obtain ⟨v, ⟨v', hv'⟩, hv2, hv3, hv4⟩ :=
        ih _ (by rw [hm₂, mlen_mul, mlen_mul, mlen_of, mlen_of, G.len_add hx]; omega)
          (⟨m₂, rfl⟩ : G.of x ∣ G.of x * m₂) h1 rfl
      refine ⟨v', ?_, mul_dvd_mul_left_iff.1 (hv' ▸ hv3), fun n hn => ?_⟩
      · rw [e, ← hv']
        simpa [head_mul_tail] using mul_dvd_mul_left (G.of (G.head c)) hv2
      · replace hn : G.of (G.head c) * G.tail c ∣ G.of (G.head c) * (G.of x * n) := by
          rwa [head_mul_tail, ← e]
        rw [mul_dvd_mul_left_iff] at hn
        have := hv4 _ ⟨n, rfl⟩ hn
        rwa [hv', mul_dvd_mul_left_iff] at this
    obtain ⟨u, hu1, hu2, hu3⟩ := step a (G.left_pre_join _ _) ha hjpos
    obtain ⟨v, hv1, hv2, hv3⟩ := step b (G.right_pre_join _ _) hb hjpos
    obtain ⟨w, hw1, hw2, hw3, hw4⟩ :=
      ih _ (by rw [hm₂, mlen_mul, mlen_of]; omega) hu2 hv2 rfl
    refine ⟨G.of j * w, hu1.trans (mul_dvd_mul_left _ hw1), hv1.trans (mul_dvd_mul_left _ hw2),
      hm₂ ▸ mul_dvd_mul_left _ hw3, fun n h1 h2 => ?_⟩
    obtain ⟨n', rfl⟩ := hjn n h1 h2
    exact mul_dvd_mul_left _ (hw4 n' (hu3 n' h1) (hv3 n' h2))

/-- Two elements have a greatest common left divisor. -/
theorem exists_gcd (a b : G.PosMonoid) :
    ∃ d, d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (d ∣ a ∧ d ∣ b) ∧ ∀ c, c ∣ a → c ∣ b → G.mlen c ≤ G.mlen d := by
    let s : Set ℕ := {n | ∃ d, d ∣ a ∧ d ∣ b ∧ G.mlen d = n}
    have hne : s.Nonempty := ⟨0, 1, one_dvd a, one_dvd b, mlen_one⟩
    have hbdd : BddAbove s := ⟨G.mlen a, fun n ⟨d, h, _, e⟩ => e ▸ mlen_le_of_dvd h⟩
    obtain ⟨d, h1, h2, h3⟩ := Nat.sSup_mem hne hbdd
    exact ⟨d, ⟨h1, h2⟩, fun c hc hc' => h3 ▸ le_csSup hbdd ⟨c, hc, hc', rfl⟩⟩
  refine ⟨d, hd.1.1, hd.1.2, fun c hca hcb => ?_⟩
  obtain ⟨l, hdl, hcl, hla, hl⟩ := exists_lcm hd.1.1 hca
  have := eq_of_dvd_of_mlen_le hdl (hd.2 l hla (hl b hd.1.2 hcb))
  exact this ▸ hcl

end GarsideGerm

end GarsideBaxter
