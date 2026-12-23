/-
The monoid of a Garside germ.
-/
import Canon.Lemmas.Links3.Garside.GermMonoid
import Canon.Published3.Garside.GarsideMonoid
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The monoid of a Garside germ

The divisors of a Garside element of a Garside monoid form a finite Garside germ. Conversely every
finite Garside germ arises in this way from its monoid.

For two elements `u` and `s` of a Garside germ let `u (u \ s) = s (s \ u)` be their least common
multiple. The monoid of the germ acts from the right on the pairs `(x, u)` of an element of the
monoid and one of the germ, by `(x, u) s = (x (u \ s), s \ u)`. As `(1, u) (u m) = (m, 1)`, factors
can be cancelled on the left, and as `(1, u) m = (u \ m, m \ u)` with `u (u \ m) = m (m \ u)`, there
are least common multiples.

## Main results

* `Published3.Germ.IsGarside.mul_of_eq_of_iff`: the products of the germ are those of its monoid.
* `Published3.Germ.IsGarside.dvd_of_iff`: the divisors of the bound are the elements of the germ.
* `Published3.Germ.IsGarside.isGarsideMonoid`: the monoid of a finite Garside germ is a Garside
  monoid.
* `Published3.Germ.isGarside_iff`: the finite Garside germs are those of the divisors of a Garside
  element.
-/

namespace Published3.Germ

open EnvelopingMonoid MulOpposite

universe u

variable {S : Type*} {G : Germ S} {Δ : S}

/-! ### Complements -/

/-- Brackets can be moved to the right. -/
private theorem assoc_right {a b c ab d : S} (h1 : G.mul a b = some ab)
    (h2 : G.mul ab c = some d) : ∃ bc, G.mul b c = some bc ∧ G.mul a bc = some d := by
  have h := G.mul_assoc a b c
  rw [h1, Option.bind_some, h2] at h
  exact Option.bind_eq_some_iff.1 h.symm

/-- Brackets can be moved to the left. -/
private theorem assoc_left {a b c bc d : S} (h1 : G.mul b c = some bc)
    (h2 : G.mul a bc = some d) : ∃ ab, G.mul a b = some ab ∧ G.mul ab c = some d := by
  have h := G.mul_assoc a b c
  rw [h1, Option.bind_some, h2] at h
  exact Option.bind_eq_some_iff.1 h

/-- Divisibility is transitive. -/
private theorem trans {a b c : S} (h1 : G.LeftDvd a b) (h2 : G.LeftDvd b c) : G.LeftDvd a c :=
  let ⟨_, hx⟩ := h1
  let ⟨_, hy⟩ := h2
  let ⟨z, _, hz⟩ := assoc_right hx hy
  ⟨z, hz⟩

/-- Common factors on the left do not matter for divisibility. -/
private theorem IsCancellative.mul_dvd_mul_iff (hc : G.IsCancellative) {s a b sa sb : S}
    (ha : G.mul s a = some sa) (hb : G.mul s b = some sb) :
    G.LeftDvd sa sb ↔ G.LeftDvd a b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨ax, h1, h2⟩ := assoc_right ha hx
    exact ⟨x, hc.left h2 hb ▸ h1⟩
  · rintro ⟨x, hx⟩
    obtain ⟨_, h1, h2⟩ := assoc_left hx hb
    exact ⟨x, Option.some.inj (ha.symm.trans h1) ▸ h2⟩

/-- Two elements that divide each other are equal. -/
private theorem IsGarside.antisymm (h : G.IsGarside Δ) {a b : S} (hab : G.LeftDvd a b)
    (hba : G.LeftDvd b a) : a = b := by
  obtain ⟨ν, h0, hν⟩ := h.exists_norm
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hba
  have h1 := hν a x b hx
  have h2 := hν b y a hy
  rw [h0 x (by omega), G.mul_one] at hx
  exact Option.some.inj hx

variable (G) in
/-- The elements `x` and `y` are the **complements** of `u` and `s`: `u x = s y` is a least common
right multiple of `u` and `s`. -/
def IsComplement (u s x y : S) : Prop :=
  ∃ m, G.mul u x = some m ∧ G.mul s y = some m ∧
    ∀ c, G.LeftDvd u c → G.LeftDvd s c → G.LeftDvd m c

/-- Complements are unique. -/
theorem IsGarside.complement_unique (h : G.IsGarside Δ) {u s x y x' y' : S}
    (hxy : G.IsComplement u s x y) (hxy' : G.IsComplement u s x' y') : x = x' ∧ y = y' := by
  obtain ⟨m, h1, h2, h3⟩ := hxy
  obtain ⟨m', h1', h2', h3'⟩ := hxy'
  obtain rfl := h.antisymm (h3 _ ⟨_, h1'⟩ ⟨_, h2'⟩) (h3' _ ⟨_, h1⟩ ⟨_, h2⟩)
  exact ⟨h.left h1 h1', h.left h2 h2'⟩

/-- The complements of the elements `u` and `s` of a Garside germ. -/
theorem IsGarside.exists_isComplement (h : G.IsGarside Δ) (u s : S) :
    ∃ p : S × S, G.IsComplement u s p.1 p.2 :=
  let ⟨m, ⟨x, hx⟩, ⟨y, hy⟩, hm⟩ := h.exists_lcm u s
  ⟨(x, y), m, hx, hy, hm⟩

/-- The complements of `u` and a product `a b` are computed in two steps. -/
theorem IsGarside.isComplement_mul (h : G.IsGarside Δ) {u a b c x y x' y' : S}
    (h1 : G.IsComplement u a x y) (h2 : G.IsComplement y b x' y') (hab : G.mul a b = some c) :
    ∃ z, G.mul x x' = some z ∧ G.IsComplement u c z y' := by
  obtain ⟨j, hux, hay, hj⟩ := h1
  obtain ⟨k, hyx, hby, hk⟩ := h2
  obtain ⟨r, hr⟩ := h.leftDvd a
  have hdvd {b c : S} (hab : G.mul a b = some c) : G.LeftDvd b r :=
    (h.mul_dvd_mul_iff hab hr).1 (h.leftDvd c)
  obtain ⟨z, hz⟩ := hk r (hdvd hay) (hdvd hab)
  obtain ⟨w, haw, -⟩ := assoc_left hz hr
  obtain ⟨j', hj', hjw⟩ := assoc_left hyx haw
  obtain rfl : j' = j := Option.some.inj (hj'.symm.trans hay)
  obtain ⟨c', hc', hcw⟩ := assoc_left hby haw
  obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hab)
  obtain ⟨v, hxv, huv⟩ := assoc_right hux hjw
  refine ⟨v, hxv, w, huv, hcw, fun d hu hd => ?_⟩
  obtain ⟨e, he⟩ := trans ⟨b, hab⟩ hd
  exact (h.mul_dvd_mul_iff haw he).2 (hk e ((h.mul_dvd_mul_iff hay he).1 (hj d hu ⟨e, he⟩))
    ((h.mul_dvd_mul_iff hab he).1 hd))

/-! ### The action on pairs -/

/-- Induction on the number of factors from the germ. -/
private theorem induction {p : G.EnvelopingMonoid → Prop} (one : p 1)
    (mul : ∀ s m, p m → p (of G s * m)) (m : G.EnvelopingMonoid) : p m := by
  have hm : m ∈ Submonoid.closure (Set.range (of G)) := closure_range_of.ge (Submonoid.mem_top m)
  induction hm using Submonoid.closure_induction_left with
  | one => exact one
  | mul_left _ hs m _ ih =>
    obtain ⟨s, rfl⟩ := hs
    exact mul s m ih

/-- The unit has the complement `u` in `u`. -/
private theorem isComplement_one (u : S) : G.IsComplement u G.one G.one u :=
  ⟨u, G.mul_one u, G.one_mul u, fun _ h _ => h⟩

variable (h : G.IsGarside Δ)

/-- The action of an element of the germ on pairs: `(x, u) s = (x (u \ s), s \ u)`. -/
private noncomputable def step (s : S) : Function.End (G.EnvelopingMonoid × S) := fun p =>
  (p.1 * of G (h.exists_isComplement p.2 s).choose.1, (h.exists_isComplement p.2 s).choose.2)

include h in
/-- The value of a step. -/
private theorem step_apply {u s x y : S} (hu : G.IsComplement u s x y) (m : G.EnvelopingMonoid) :
    step h s (m, u) = (m * of G x, y) := by
  obtain ⟨h1, h2⟩ := h.complement_unique (h.exists_isComplement u s).choose_spec hu
  exact Prod.ext (congrArg (m * of G ·) h1) h2

/-- The action of the monoid on pairs, from the right. -/
private noncomputable def act :
    G.EnvelopingMonoid →* (Function.End (G.EnvelopingMonoid × S))ᵐᵒᵖ :=
  lift G (fun s => op (step h s))
    (congrArg op <| funext fun ⟨m, u⟩ => by
      rw [step_apply h (isComplement_one u), of_one, mul_one]
      rfl)
    fun a b c hab => congrArg op <| funext fun ⟨m, u⟩ => by
      obtain ⟨⟨x, y⟩, h1⟩ := h.exists_isComplement u a
      obtain ⟨⟨x', y'⟩, h2⟩ := h.exists_isComplement y b
      obtain ⟨z, hz, h3⟩ := h.isComplement_mul h1 h2 hab
      change step h b (step h a (m, u)) = _
      rw [step_apply h h1, step_apply h h2, step_apply h h3, mul_assoc, of_mul_of hz]

/-- The action of a product. -/
private theorem act_of_mul (s : S) (m : G.EnvelopingMonoid) (p : G.EnvelopingMonoid × S) :
    (act h (of G s * m)).unop p = (act h m).unop (step h s p) := by
  rw [map_mul, unop_mul]
  rfl

/-- The pair `(1, u) m = (y, v)` satisfies `u y = m v`. -/
private theorem exists_act (m : G.EnvelopingMonoid) (u : S) :
    ∃ y v, (∀ x, (act h m).unop (x, u) = (x * y, v)) ∧ of G u * y = m * of G v := by
  induction m using induction generalizing u with
  | one => exact ⟨1, u, fun x => by rw [map_one, mul_one]; rfl, by rw [mul_one, one_mul]⟩
  | mul s m ih =>
    obtain ⟨⟨a, b⟩, hab⟩ := h.exists_isComplement u s
    obtain ⟨y, v, h1, h2⟩ := ih b
    refine ⟨of G a * y, v, fun x => ?_, ?_⟩
    · rw [act_of_mul, step_apply h hab, h1, mul_assoc]
    · obtain ⟨j, hu, hs, -⟩ := hab
      rw [← mul_assoc, of_mul_of hu, ← of_mul_of hs, mul_assoc, h2, mul_assoc]

/-- The monoid acts on the pairs `(x, 1)` by multiplication. -/
private theorem act_one (m x : G.EnvelopingMonoid) :
    (act h m).unop (x, G.one) = (x * m, G.one) := by
  induction m using induction generalizing x with
  | one => rw [map_one, mul_one]; rfl
  | mul s m ih =>
    obtain ⟨j, h1, h2, h3⟩ := isComplement_one (G := G) s
    rw [act_of_mul, step_apply h ⟨j, h2, h1, fun c hc hs => h3 c hs hc⟩, ih, mul_assoc]

/-- The factor `u` is removed from `u m`. -/
private theorem act_of_mul_self (u : S) (m : G.EnvelopingMonoid) :
    (act h (of G u * m)).unop (1, u) = (m, G.one) := by
  rw [act_of_mul, step_apply h ⟨u, G.mul_one u, G.mul_one u, fun _ hc _ => hc⟩, act_one, of_one,
    one_mul, one_mul]

/-! ### Cancellation and divisibility -/

include h in
/-- The monoid is cancellative on the left. -/
private theorem mul_left_cancel {x m m' : G.EnvelopingMonoid} (hm : x * m = x * m') : m = m' := by
  induction x using induction generalizing m m' with
  | one => rwa [one_mul, one_mul] at hm
  | mul u x ih =>
    have h1 := act_of_mul_self h u (x * m)
    rw [← mul_assoc, hm, mul_assoc, act_of_mul_self h] at h1
    exact ih (congrArg Prod.fst h1).symm

include h in
/-- Common factors on the left do not matter for divisibility in the monoid. -/
private theorem dvd_of_mul_dvd_mul {x m n : G.EnvelopingMonoid} (hm : x * m ∣ x * n) : m ∣ n :=
  let ⟨c, hc⟩ := hm
  ⟨c, mul_left_cancel h (hc.trans (mul_assoc x m c))⟩

include h in
/-- An element of the germ and one of the monoid have a least common right multiple. -/
private theorem exists_lcm_of (u : S) (m : G.EnvelopingMonoid) :
    ∃ v, of G u ∣ m * of G v ∧ ∀ n, of G u ∣ n → m ∣ n → m * of G v ∣ n := by
  obtain ⟨y, v, hact, hv⟩ := exists_act h m u
  refine ⟨v, ⟨y, hv.symm⟩, ?_⟩
  rintro _ ⟨t, ht⟩ ⟨k, rfl⟩
  obtain ⟨y', v', hact', hv'⟩ := exists_act h k v
  have h1 := act_of_mul_self h u t
  rw [← ht, map_mul, unop_mul] at h1
  replace h1 : (act h k).unop ((act h m).unop (1, u)) = (t, G.one) := h1
  rw [hact, hact'] at h1
  obtain rfl : v' = G.one := congrArg Prod.snd h1
  exact mul_dvd_mul_left m ⟨y', by rw [hv', of_one, mul_one]⟩

include h in
/-- Two elements of the monoid have a least common right multiple. -/
private theorem exists_lcm_monoid (a b : G.EnvelopingMonoid) :
    ∃ m, a ∣ m ∧ b ∣ m ∧ ∀ n, a ∣ n → b ∣ n → m ∣ n := by
  induction a using induction generalizing b with
  | one => exact ⟨b, one_dvd b, dvd_rfl, fun n _ hn => hn⟩
  | mul s a ih =>
    obtain ⟨v, ⟨c, hc⟩, hv⟩ := exists_lcm_of h s b
    obtain ⟨m, h1, h2, h3⟩ := ih c
    refine ⟨of G s * m, mul_dvd_mul_left _ h1, (Dvd.intro _ hc).trans (mul_dvd_mul_left _ h2), ?_⟩
    rintro _ ⟨k, rfl⟩ hb
    rw [mul_assoc] at hb ⊢
    have h4 := hv _ (dvd_mul_right _ _) hb
    rw [hc] at h4
    exact mul_dvd_mul_left _ (h3 _ (dvd_mul_right a k) (dvd_of_mul_dvd_mul h h4))

include h in
/-- Divisibility in the germ is that in its monoid. -/
theorem IsGarside.of_dvd_of_iff {a b : S} : of G a ∣ of G b ↔ G.LeftDvd a b := by
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨c, hc⟩ => ⟨of G c, (of_mul_of hc).symm⟩⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := h.exists_isComplement a b
  have h1 := act_of_mul_self h a m
  rw [← hm, ← mul_one (of G b), act_of_mul, step_apply h hxy, map_one] at h1
  obtain rfl : y = G.one := congrArg Prod.snd h1
  obtain ⟨j, h2, h3, -⟩ := hxy
  exact ⟨x, h2.trans (h3.symm.trans (G.mul_one b))⟩

include h in
/-- The germ is embedded in its monoid. -/
theorem IsGarside.of_injective : Function.Injective (of G) := fun _ _ hab =>
  h.antisymm (h.of_dvd_of_iff.1 (dvd_of_eq hab)) (h.of_dvd_of_iff.1 (dvd_of_eq hab.symm))

include h in
/-- **The products of a Garside germ are those of its monoid.** -/
theorem IsGarside.mul_of_eq_of_iff {a b c : S} :
    of G a * of G b = of G c ↔ G.mul a b = some c := by
  refine ⟨fun hc => ?_, of_mul_of⟩
  obtain ⟨x, hx⟩ := h.of_dvd_of_iff.1 (Dvd.intro _ hc)
  rwa [h.of_injective (mul_left_cancel h (hc.trans (of_mul_of hx).symm))]

include h in
/-- The factors of an element of the germ are elements of the germ. -/
private theorem exists_eq_of {m n : G.EnvelopingMonoid} {a : S} (hm : m * n = of G a) :
    ∃ b, of G b = m := by
  induction m using induction generalizing a with
  | one => exact ⟨G.one, of_one⟩
  | mul s m ih =>
    obtain ⟨x, hx⟩ := h.of_dvd_of_iff.1 ((mul_assoc _ _ _).symm.trans hm ▸ dvd_mul_right _ _)
    have hmn : m * n = of G x :=
      mul_left_cancel h ((mul_assoc _ _ _).symm.trans (hm.trans (of_mul_of hx).symm))
    obtain ⟨b, rfl⟩ := ih hmn
    obtain ⟨c, hc⟩ := h.of_dvd_of_iff.1 (Dvd.intro _ hmn)
    obtain ⟨d, hd, -⟩ := assoc_left hc hx
    exact ⟨d, (of_mul_of hd).symm⟩

include h in
/-- **The divisors of the bound of a Garside germ are the elements of the germ.** -/
theorem IsGarside.dvd_of_iff {m : G.EnvelopingMonoid} : m ∣ of G Δ ↔ m ∈ Set.range (of G) := by
  refine ⟨fun ⟨_, hn⟩ => exists_eq_of h hn.symm, ?_⟩
  rintro ⟨a, rfl⟩
  exact h.of_dvd_of_iff.2 (h.leftDvd a)

/-! ### The opposite germ -/

/-- Right divisibility is reversed left divisibility of the left complements. -/
private theorem rightDvd_iff {a b : S} : G.opposite.LeftDvd a b ↔
    G.LeftDvd (leftComplement h.toIsCancellative h.toIsBounded b)
      (leftComplement h.toIsCancellative h.toIsBounded a) := by
  have hl (x : S) : G.mul (leftComplement h.toIsCancellative h.toIsBounded x) x = some Δ :=
    (h.toIsCancellative.opposite.existsUnique_mul_eq (h.toIsBounded.opposite.leftDvd x)
      ).choose_spec.1
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd, hda⟩ := assoc_left (G := G) hc (hl b)
    exact ⟨c, hd.trans (congrArg some (h.right hda (hl a)))⟩
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd, hbd⟩ := assoc_right hc (hl a)
    exact ⟨c, hd.trans (congrArg some (h.left hbd (hl b)))⟩

include h in
/-- The opposite germ is a Garside germ. -/
private theorem isGarside_opposite : G.opposite.IsGarside Δ where
  toIsCancellative := h.toIsCancellative.opposite
  toIsBounded := h.toIsBounded.opposite
  exists_norm := h.exists_norm.imp fun ν hν =>
    ⟨hν.1, fun a b c hc => add_comm (ν b) (ν a) ▸ hν.2 b a c hc⟩
  exists_gcd a b := by
    simp only [rightDvd_iff h]
    obtain ⟨m, ha, hb, hm⟩ := h.exists_lcm (leftComplement h.toIsCancellative h.toIsBounded a)
      (leftComplement h.toIsCancellative h.toIsBounded b)
    obtain ⟨d, hd⟩ := h.leftDvd m
    obtain rfl : leftComplement h.toIsCancellative h.toIsBounded d = m :=
      h.right (h.toIsCancellative.opposite.existsUnique_mul_eq (h.toIsBounded.opposite.leftDvd d)
        ).choose_spec.1 hd
    exact ⟨d, ha, hb, fun c hac hbc => hm _ hac hbc⟩

/-- Words read backwards twice. -/
private theorem toOpposite_toOpposite (m : G.EnvelopingMonoid) :
    (toOpposite G.opposite (toOpposite G m).unop).unop = m := by
  induction m using induction with
  | one => rfl
  | mul s m ih =>
    rw [map_mul, unop_mul, map_mul, unop_mul, ih]
    rfl

/-- Right divisibility in the monoid is left divisibility in the monoid of the opposite germ. -/
private theorem toOpposite_dvd_iff {a b : G.EnvelopingMonoid} :
    (toOpposite G a).unop ∣ (toOpposite G b).unop ↔ ∃ c, b = c * a := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(toOpposite G.opposite c).unop, ?_⟩
    rw [← toOpposite_toOpposite b, hc, map_mul, unop_mul, toOpposite_toOpposite]
    rfl
  · rintro ⟨c, rfl⟩
    rw [map_mul, unop_mul]
    exact dvd_mul_right _ _

include h in
/-- The monoid is cancellative on the right. -/
private theorem mul_right_cancel {x m m' : G.EnvelopingMonoid} (hm : m * x = m' * x) : m = m' := by
  have h1 := congrArg (fun m => (toOpposite G m).unop) hm
  simp only [map_mul, unop_mul] at h1
  rw [← toOpposite_toOpposite m, mul_left_cancel (isGarside_opposite h) h1, toOpposite_toOpposite]

/-! ### The lattice -/

include h in
/-- The monoid has no units but `1`. -/
private theorem eq_one_of_mul_eq_one {a b : G.EnvelopingMonoid} (hab : a * b = 1) : a = 1 := by
  obtain ⟨c, rfl⟩ := exists_eq_of h (hab.trans of_one.symm)
  rw [h.antisymm (h.of_dvd_of_iff.1 (Dvd.intro _ (hab.trans of_one.symm))) ⟨c, G.one_mul c⟩, of_one]

include h in
/-- The bound of a Garside germ is a Garside element of its monoid. -/
theorem IsGarside.isGarsideElement : IsGarsideElement (of G Δ) where
  dvd_iff a := by
    rw [h.dvd_of_iff, ← toOpposite_dvd_iff]
    refine Iff.trans ⟨?_, ?_⟩ (isGarside_opposite h).dvd_of_iff.symm
    · rintro ⟨b, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, (congrArg (fun m => (toOpposite G.opposite m).unop) hb).trans
        (toOpposite_toOpposite a)⟩
  closure_divisors := by
    simp only [h.dvd_of_iff]
    exact closure_range_of

variable [Finite S]

include h in
/-- In the monoid of a finite Garside germ every element has finitely many divisors. -/
private theorem finite_dvd (m : G.EnvelopingMonoid) : {a | a ∣ m}.Finite := by
  induction m using induction with
  | one => exact (Set.finite_singleton 1).subset fun a ⟨b, hb⟩ => eq_one_of_mul_eq_one h hb.symm
  | mul s m ih =>
    refine (Set.finite_iUnion fun v : S => ih.biUnion fun c _ =>
      (show {a | a * of G v = of G s * c}.Subsingleton from fun a ha b hb =>
        mul_right_cancel h (ha.trans hb.symm)).finite).subset fun a ha => ?_
    obtain ⟨v, ⟨c, hc⟩, hv⟩ := exists_lcm_of h s a
    exact Set.mem_iUnion.2 ⟨v, Set.mem_biUnion
      (dvd_of_mul_dvd_mul h (hc ▸ hv _ (dvd_mul_right _ _) ha)) hc⟩

include h in
/-- The monoid of a finite Garside germ is atomic: the number of divisors other than `1` is a
norm. -/
private theorem isAtomicMonoid : IsAtomicMonoid G.EnvelopingMonoid := by
  have hfin (m : G.EnvelopingMonoid) : {d | d ∣ m ∧ d ≠ 1}.Finite :=
    (finite_dvd h m).subset fun _ hd => hd.1
  refine ⟨fun m => {d | d ∣ m ∧ d ≠ 1}.ncard, fun m => ?_, fun a b => ?_⟩
  · rw [Set.ncard_eq_zero (hfin m), Set.eq_empty_iff_forall_notMem]
    refine ⟨fun hm => not_not.1 fun h1 => hm m ⟨dvd_rfl, h1⟩, ?_⟩
    rintro rfl d ⟨⟨c, hc⟩, hd⟩
    exact hd (eq_one_of_mul_eq_one h hc.symm)
  · have hdisj : Disjoint {d | d ∣ a ∧ d ≠ 1} ((a * ·) '' {d | d ∣ b ∧ d ≠ 1}) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨c, hc⟩, -⟩ ⟨d, hd, rfl⟩
      refine hd.2 (eq_one_of_mul_eq_one h (b := c) (mul_left_cancel h (x := a) ?_))
      rw [mul_one, ← mul_assoc, ← hc]
    change Set.ncard _ + Set.ncard _ ≤ Set.ncard _
    rw [← Set.ncard_image_of_injective {d | d ∣ b ∧ d ≠ 1} fun x y hxy => mul_left_cancel h hxy,
      ← Set.ncard_union_eq hdisj (hfin a) ((hfin b).image _)]
    refine Set.ncard_le_ncard ?_ (hfin _)
    rintro _ (hd | ⟨d, hd, rfl⟩)
    · exact ⟨hd.1.mul_right b, hd.2⟩
    · refine ⟨mul_dvd_mul_left a hd.1, fun hd' => hd.2 ?_⟩
      obtain rfl := eq_one_of_mul_eq_one h hd'
      exact (one_mul d).symm.trans hd'

include h in
/-- The monoid of a finite Garside germ is a lattice for left divisibility. -/
private theorem exists_lattice :
    ∃ _ : Lattice G.EnvelopingMonoid, ∀ a b : G.EnvelopingMonoid, a ≤ b ↔ a ∣ b := by
  have hanti {a b : G.EnvelopingMonoid} (hab : a ∣ b) (hba : b ∣ a) : a = b := by
    obtain ⟨c, rfl⟩ := hab
    obtain ⟨d, hd⟩ := hba
    obtain rfl : c = 1 := eq_one_of_mul_eq_one h (b := d) (mul_left_cancel h (x := a) (by
      rw [mul_one, ← mul_assoc, ← hd]))
    exact (mul_one a).symm
  choose s hs₁ hs₂ hs₃ using exists_lcm_monoid h
  have hi (a b : G.EnvelopingMonoid) : ∃ d, d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d := by
    obtain ⟨ν, h0, hν⟩ := isAtomicMonoid h
    obtain ⟨d, ⟨ha, hb⟩, hd⟩ := Set.exists_max_image {d | d ∣ a ∧ d ∣ b} ν
      ((finite_dvd h a).subset fun _ hd => hd.1) ⟨1, one_dvd a, one_dvd b⟩
    refine ⟨d, ha, hb, fun c hca hcb => ?_⟩
    obtain ⟨e, he⟩ := hs₁ d c
    have h1 := hd (s d c) ⟨hs₃ _ _ _ ha hca, hs₃ _ _ _ hb hcb⟩
    have h2 := hν d e
    rw [← he] at h2
    rw [(h0 e).1 (by omega), mul_one] at he
    exact he ▸ hs₂ d c
  choose i hi₁ hi₂ hi₃ using hi
  exact ⟨{ le := (· ∣ ·), le_refl := dvd_refl, le_trans := fun _ _ _ => dvd_trans,
           le_antisymm := fun _ _ => hanti, sup := s, le_sup_left := hs₁, le_sup_right := hs₂,
           sup_le := fun a b c => hs₃ a b c, inf := i, inf_le_left := hi₁, inf_le_right := hi₂,
           le_inf := fun a b c => hi₃ b c a }, fun _ _ => Iff.rfl⟩

include h in
/-- **The monoid of a finite Garside germ is a Garside monoid.** -/
theorem IsGarside.isGarsideMonoid : IsGarsideMonoid G.EnvelopingMonoid where
  atomic := isAtomicMonoid h
  fg := ⟨(Set.finite_range (of G)).toFinset, by simpa using closure_range_of⟩
  cancel _ _ _ _ hc := mul_left_cancel h (mul_right_cancel h hc)
  left_lattice := exists_lattice h
  right_lattice := by
    obtain ⟨L, hL⟩ := exists_lattice (isGarside_opposite h)
    let e : G.EnvelopingMonoid ≃ G.opposite.EnvelopingMonoid :=
      ⟨fun m => (toOpposite G m).unop, fun m => (toOpposite G.opposite m).unop,
        toOpposite_toOpposite, toOpposite_toOpposite⟩
    refine ⟨{ le a b := e a ≤ e b, le_refl a := le_refl (e a), le_trans a b c := le_trans,
              le_antisymm a b hab hba := e.injective (le_antisymm hab hba)
              sup a b := e.symm (e a ⊔ e b), inf a b := e.symm (e a ⊓ e b)
              le_sup_left := ?_, le_sup_right := ?_, sup_le := ?_
              inf_le_left := ?_, inf_le_right := ?_, le_inf := ?_ },
      fun a b => (hL _ _).trans toOpposite_dvd_iff⟩
    all_goals simp +contextual
  exists_isGarsideElement := ⟨_, h.isGarsideElement⟩

omit h [Finite S] in
/-- The divisors of a Garside element form a Garside germ. -/
private theorem isGarside_of_divisors {M : Type*} [Monoid M] (hM : IsGarsideMonoid M) {f : S → M}
    (hΔ : IsGarsideElement (f Δ)) (hf : Function.Injective f)
    (hr : ∀ a, a ∣ f Δ ↔ a ∈ Set.range f)
    (hmul : ∀ a b c, f a * f b = f c ↔ G.mul a b = some c) : G.IsGarside Δ := by
  obtain ⟨ν, h0, hν⟩ := hM.atomic
  obtain ⟨L, hL⟩ := hM.left_lattice
  have hl {a b c : M} (h : a * b = a * c) : b = c := hM.cancel a b c 1 (by simpa using h)
  have hr' {a b c : M} (h : b * a = c * a) : b = c := hM.cancel 1 b c a (by simpa using h)
  have h1 : f G.one = 1 := hl (((hmul _ _ _).2 (G.one_mul _)).trans (mul_one _).symm)
  have hright {a b : M} (h : a * b ∣ f Δ) : b ∈ Set.range f := by
    obtain ⟨c, hc⟩ := (hΔ.dvd_iff _).1 h
    exact (hr b).1 ((hΔ.dvd_iff b).2 ⟨c * a, hc.trans (mul_assoc c a b).symm⟩)
  have hdvd {a b : S} : G.LeftDvd a b ↔ f a ∣ f b := by
    refine ⟨fun ⟨c, hc⟩ => ⟨f c, ((hmul a c b).2 hc).symm⟩, fun ⟨m, hm⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := hright (hm ▸ (hr _).2 ⟨b, rfl⟩)
    exact ⟨c, (hmul a c b).1 hm.symm⟩
  refine ⟨⟨fun h h' => hf (hl (((hmul _ _ _).2 h).trans ((hmul _ _ _).2 h').symm)),
    fun h h' => hf (hr' (((hmul _ _ _).2 h).trans ((hmul _ _ _).2 h').symm))⟩,
    ⟨fun a => hdvd.2 ((hr _).2 ⟨a, rfl⟩), fun a => ?_⟩, ⟨ν ∘ f, fun a ha => ?_, fun a b c h => ?_⟩,
    fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (hΔ.dvd_iff _).1 ((hr _).2 ⟨a, rfl⟩)
    obtain ⟨b, rfl⟩ := (hr m).1 ⟨f a, hm⟩
    exact ⟨b, (hmul b a Δ).1 hm.symm⟩
  · exact hf (((h0 _).1 ha).trans h1.symm)
  · exact (hν _ _).trans_eq (congrArg ν ((hmul a b c).2 h))
  · obtain ⟨d, hd⟩ := (hr _).1 (((hL _ _).1 (inf_le_left : f a ⊓ f b ≤ f a)).trans
      ((hr _).2 ⟨a, rfl⟩))
    simp only [hdvd, ← hL]
    exact ⟨d, hd ▸ inf_le_left, hd ▸ inf_le_right, fun c ha hb => hd ▸ le_inf ha hb⟩

/-- **Finite Garside germs.** A finite germ is a Garside germ bounded by `Δ` exactly when it
consists of the divisors of a Garside element `Δ` of a Garside monoid, with the products that lie
among them. -/
theorem isGarside_iff {S : Type u} [Finite S] {G : Germ S} {Δ : S} : G.IsGarside Δ ↔
    ∃ (M : Type u) (_ : Monoid M) (f : S → M), IsGarsideMonoid M ∧ IsGarsideElement (f Δ) ∧
      Function.Injective f ∧ (∀ a, a ∣ f Δ ↔ a ∈ Set.range f) ∧
        ∀ a b c, f a * f b = f c ↔ G.mul a b = some c :=
  ⟨fun h => ⟨_, _, of G, h.isGarsideMonoid, h.isGarsideElement, h.of_injective,
    fun _ => h.dvd_of_iff, fun _ _ _ => h.mul_of_eq_of_iff⟩,
    fun ⟨_, _, _, hM, hΔ, hf, hr, hmul⟩ => isGarside_of_divisors hM hΔ hf hr hmul⟩

end Published3.Germ
