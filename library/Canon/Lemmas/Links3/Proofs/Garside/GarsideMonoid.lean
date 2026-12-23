import Canon.Other.Proofs.Lemmas.Braid.Garside.Group
import Canon.Published3.Garside.GarsideMonoid
import Mathlib.Data.Set.Card

/-!
# Two definitions of Garside monoids and Garside groups

`Canon.Garside.IsGarsideMonoid Δ` lists properties of a monoid with an element `Δ`: it is
cancellative, has no unit but `1`, every element has finitely many divisors, least common multiples
and greatest common divisors exist, and `Δ` is quasi-central with a power that is a multiple of any
given element. These properties hold exactly in the official Garside monoids
`Published3.IsGarsideMonoid M` with the Garside element `Δ`.

`Canon.Garside.IsGarsideSubmonoid P Δ` lists such properties for the order of a group with the
positive cone `P`. They hold exactly in the official Garside groups `Published3.IsGarsideGroup P Δ`.

## Main results

* `Published3.Links.Garside.isGarsideMonoid_iff`: the two definitions of a Garside monoid agree.
* `Published3.Links.Garside.isGarsideSubmonoid_iff`: the two definitions of a Garside group agree.
-/

namespace Published3.Links.Garside

open Canon.Garside

section Monoid

variable {M : Type*} [Monoid M] {Δ : M}

/-- Every element passes a power of `Δ` from the left to the right. -/
theorem exists_mul_pow_eq' (h : Canon.Garside.IsGarsideMonoid Δ) (k : ℕ) (a : M) :
    ∃ b, a * Δ ^ k = Δ ^ k * b := by
  induction k generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := h.exists_mul_eq a
    obtain ⟨c, hc⟩ := ih b
    exact ⟨c, by rw [pow_succ', ← mul_assoc, hb, mul_assoc, hc, mul_assoc]⟩

/-- The left divisors of a power of `Δ` are its right divisors. -/
theorem dvd_pow_iff (h : Canon.Garside.IsGarsideMonoid Δ) (k : ℕ) (a : M) :
    a ∣ Δ ^ k ↔ ∃ b, Δ ^ k = b * a := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := h.exists_mul_pow_eq k c
    exact ⟨b, h.mul_right_cancel c _ _ (by rw [mul_assoc, ← hc, hb])⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := exists_mul_pow_eq' h k b
    exact ⟨c, h.mul_left_cancel b _ _ (by rw [hc, hb, mul_assoc])⟩

/-- The number of divisors other than `1`. -/
noncomputable def divisorCount (a : M) : ℕ :=
  {d : M | d ∣ a ∧ d ≠ 1}.ncard

/-- Only `1` has no divisor other than `1`. -/
theorem divisorCount_eq_zero_iff (h : Canon.Garside.IsGarsideMonoid Δ) (a : M) :
    divisorCount a = 0 ↔ a = 1 := by
  rw [divisorCount, Set.ncard_eq_zero ((h.finite_dvd a).subset fun _ hd => hd.1)]
  refine ⟨fun ha => ?_, ?_⟩
  · by_contra ha'
    exact ha.subset (⟨dvd_rfl, ha'⟩ : a ∈ {d : M | d ∣ a ∧ d ≠ 1})
  · rintro rfl
    refine Set.eq_empty_of_forall_notMem fun d hd => hd.2 ?_
    obtain ⟨c, hc⟩ := hd.1
    exact h.eq_one_of_mul_eq_one d c hc.symm

/-- The number of divisors other than `1` is superadditive. -/
theorem divisorCount_add_le (h : Canon.Garside.IsGarsideMonoid Δ) (a b : M) :
    divisorCount a + divisorCount b ≤ divisorCount (a * b) := by
  have hfin (x : M) : {d : M | d ∣ x ∧ d ≠ 1}.Finite :=
    (h.finite_dvd x).subset fun _ hd => hd.1
  have hinj : Function.Injective (a * ·) := fun x y hxy => h.mul_left_cancel a x y hxy
  have hdisj : Disjoint {d : M | d ∣ a ∧ d ≠ 1} ((a * ·) '' {d : M | d ∣ b ∧ d ≠ 1}) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨c, hc⟩, -⟩ ⟨d, hd, rfl⟩
    refine hd.2 (h.eq_one_of_mul_eq_one d c (h.mul_left_cancel a _ _ ?_))
    rw [mul_one, ← mul_assoc, ← hc]
  rw [divisorCount, divisorCount, ← Set.ncard_image_of_injective {d : M | d ∣ b ∧ d ≠ 1} hinj,
    ← Set.ncard_union_eq hdisj (hfin a) ((hfin b).image _)]
  refine Set.ncard_le_ncard ?_ (hfin _)
  rintro d (hd | ⟨d, hd, rfl⟩)
  · exact ⟨hd.1.mul_right b, hd.2⟩
  · refine ⟨mul_dvd_mul_left a hd.1, fun hd' => hd.2 ?_⟩
    have ha := h.eq_one_of_mul_eq_one a d hd'
    subst ha
    simpa using hd'

/-- An element that is no product of two others divides `Δ` when it divides a power of `Δ`. -/
theorem dvd_of_dvd_pow (h : Canon.Garside.IsGarsideMonoid Δ) (k : ℕ) {a : M} (ha : a ≠ 1)
    (hirr : ∀ u v, a = u * v → u = 1 ∨ v = 1) (hdvd : a ∣ Δ ^ k) : a ∣ Δ := by
  induction k generalizing a with
  | zero =>
    obtain ⟨c, hc⟩ := hdvd
    exact absurd (h.eq_one_of_mul_eq_one a c (by rw [← hc, pow_zero])) ha
  | succ k ih =>
    obtain ⟨b, hb⟩ := h.exists_mul_eq a
    obtain ⟨m, ham, ⟨y, rfl⟩, hm⟩ := h.exists_lcm a Δ
    obtain ⟨z, hz⟩ := hm (a * Δ) (dvd_mul_right a Δ) ⟨b, hb⟩
    have hbyz : b = y * z := h.mul_left_cancel Δ _ _ (by rw [← hb, hz, mul_assoc])
    have hb1 : b ≠ 1 := by
      rintro rfl
      exact ha (h.mul_right_cancel Δ _ _ (by rw [hb, mul_one, one_mul]))
    have hirr' (u v : M) (huv : b = u * v) : u = 1 ∨ v = 1 := by
      obtain ⟨u', hu⟩ := h.exists_eq_mul u
      obtain ⟨v', hv⟩ := h.exists_eq_mul v
      refine (hirr u' v' (h.mul_right_cancel Δ _ _ ?_)).imp (fun e => ?_) fun e => ?_
      · rw [hb, huv, mul_assoc, hv, ← mul_assoc, ← mul_assoc, hu]
      · exact h.mul_left_cancel Δ _ _ (by rw [← hu, e, one_mul, mul_one])
      · exact h.mul_left_cancel Δ _ _ (by rw [← hv, e, one_mul, mul_one])
    obtain rfl | rfl := hirr' y z hbyz
    · rwa [mul_one] at ham
    · rw [mul_one] at hbyz
      subst hbyz
      obtain ⟨w, hw⟩ := hm _ hdvd (dvd_pow_self Δ k.succ_ne_zero)
      obtain ⟨c, hc⟩ := ih hb1 hirr'
        ⟨w, h.mul_left_cancel Δ _ _ (by rw [← pow_succ', hw, mul_assoc])⟩
      obtain ⟨c', hc'⟩ := h.exists_eq_mul c
      refine ⟨c', h.mul_right_cancel Δ _ _ ?_⟩
      rw [mul_assoc, hc', ← mul_assoc, hb, mul_assoc, ← hc]

/-- The divisors of `Δ` generate the monoid. -/
theorem closure_divisors (h : Canon.Garside.IsGarsideMonoid Δ) :
    Submonoid.closure {a : M | a ∣ Δ} = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  induction hn : divisorCount x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    by_cases hx : x = 1
    · exact hx ▸ one_mem _
    by_cases hirr : ∀ u v, x = u * v → u = 1 ∨ v = 1
    · obtain ⟨k, b, hb⟩ := h.exists_mul_eq_pow x
      exact Submonoid.subset_closure
        (dvd_of_dvd_pow h k hx hirr ((dvd_pow_iff h k x).2 ⟨b, hb.symm⟩))
    · push Not at hirr
      obtain ⟨u, v, rfl, hu, hv⟩ := hirr
      have h₁ := divisorCount_add_le h u v
      have hu' := mt (divisorCount_eq_zero_iff h u).1 hu
      have hv' := mt (divisorCount_eq_zero_iff h v).1 hv
      exact mul_mem (ih _ (by omega) u trivial rfl) (ih _ (by omega) v trivial rfl)

/-- The element `Δ` is a Garside element. -/
theorem isGarsideElement (h : Canon.Garside.IsGarsideMonoid Δ) : IsGarsideElement Δ :=
  ⟨fun a => by simpa using dvd_pow_iff h 1 a, closure_divisors h⟩

omit [Monoid M] in
/-- The order of a lattice from least upper and greatest lower bounds. -/
theorem exists_lattice {r : M → M → Prop} (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
    (ha : ∀ a b, r a b → r b a → a = b)
    (hs : ∀ a b, ∃ m, r a m ∧ r b m ∧ ∀ c, r a c → r b c → r m c)
    (hi : ∀ a b, ∃ m, r m a ∧ r m b ∧ ∀ c, r c a → r c b → r c m) :
    ∃ _ : Lattice M, ∀ a b : M, a ≤ b ↔ r a b := by
  choose s hs₁ hs₂ hs₃ using hs
  choose i hi₁ hi₂ hi₃ using hi
  exact ⟨{ le := r, le_refl := hr, le_trans := ht, le_antisymm := ha, sup := s,
           le_sup_left := hs₁, le_sup_right := hs₂, sup_le := fun a b c => hs₃ a b c,
           inf := i, inf_le_left := hi₁, inf_le_right := hi₂,
           le_inf := fun a b c => hi₃ b c a }, fun _ _ => Iff.rfl⟩

/-- Two elements divide a common power of `Δ` on the right. -/
theorem exists_mul_eq_pow₂ (h : Canon.Garside.IsGarsideMonoid Δ) (a b : M) :
    ∃ (k : ℕ) (a' b' : M), a' * a = Δ ^ k ∧ b' * b = Δ ^ k := by
  obtain ⟨k, a', ha⟩ := h.exists_mul_eq_pow a
  obtain ⟨l, b', hb⟩ := h.exists_mul_eq_pow b
  exact ⟨l + k, Δ ^ l * a', Δ ^ k * b', by rw [mul_assoc, ha, pow_add],
    by rw [mul_assoc, hb, ← pow_add, add_comm]⟩

/-- Two elements have a least common left multiple. -/
theorem exists_lcm_right (h : Canon.Garside.IsGarsideMonoid Δ) (a b : M) :
    ∃ m, (∃ c, m = c * a) ∧ (∃ c, m = c * b) ∧
      ∀ d, (∃ c, d = c * a) → (∃ c, d = c * b) → ∃ c, d = c * m := by
  obtain ⟨k, a', b', ha, hb⟩ := exists_mul_eq_pow₂ h a b
  obtain ⟨g, ⟨p, hp⟩, ⟨q, hq⟩, hg⟩ := h.exists_gcd a' b'
  have hpq : p * a = q * b := h.mul_left_cancel g _ _ (by
    rw [← mul_assoc, ← mul_assoc, ← hp, ← hq, ha, hb])
  refine ⟨p * a, ⟨p, rfl⟩, ⟨q, hpq⟩, ?_⟩
  rintro d ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨l, e, he⟩ := h.exists_mul_eq_pow (u * a)
  have he' : Δ ^ k * e * (u * a) = Δ ^ l * (g * (p * a)) := by
    rw [mul_assoc, he, ← mul_assoc g, ← hp, ha, ← pow_add, ← pow_add, add_comm]
  obtain ⟨m, ⟨s, hs⟩, ⟨t, ht⟩, hm⟩ := h.exists_gcd (Δ ^ l * a') (Δ ^ l * b')
  obtain ⟨m', rfl⟩ := hm (Δ ^ l) (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := hg m' ⟨s, h.mul_left_cancel (Δ ^ l) _ _ (by rw [hs, mul_assoc])⟩
    ⟨t, h.mul_left_cancel (Δ ^ l) _ _ (by rw [ht, mul_assoc])⟩
  obtain ⟨w, hw⟩ := hm (Δ ^ k * e)
    ⟨u, h.mul_right_cancel a _ _ (by rw [mul_assoc _ u, he', ← mul_assoc g, ← hp, mul_assoc])⟩
    ⟨v, h.mul_right_cancel b _ _ (by
      rw [mul_assoc _ v, ← hv, he', hpq, ← mul_assoc g, ← hq, mul_assoc])⟩
  refine ⟨w * r, h.mul_left_cancel (Δ ^ k * e) _ _ ?_⟩
  rw [he', hr, ← mul_assoc, ← mul_assoc, ← mul_assoc, hw]
  simp only [mul_assoc]

/-- Two elements have a greatest common right divisor. -/
theorem exists_gcd_right (h : Canon.Garside.IsGarsideMonoid Δ) (a b : M) :
    ∃ m, (∃ c, a = c * m) ∧ (∃ c, b = c * m) ∧
      ∀ d, (∃ c, a = c * d) → (∃ c, b = c * d) → ∃ c, m = c * d := by
  obtain ⟨k, a', b', ha, hb⟩ := exists_mul_eq_pow₂ h a b
  obtain ⟨m, ⟨p, hp⟩, ⟨q, hq⟩, hm⟩ := h.exists_lcm a' b'
  obtain ⟨g, hg⟩ := hm (Δ ^ k) ⟨a, ha.symm⟩ ⟨b, hb.symm⟩
  refine ⟨g, ⟨p, h.mul_left_cancel a' _ _ ?_⟩, ⟨q, h.mul_left_cancel b' _ _ ?_⟩, ?_⟩
  · rw [ha, hg, hp, mul_assoc]
  · rw [hb, hg, hq, mul_assoc]
  rintro d ⟨u, rfl⟩ ⟨v, rfl⟩
  obtain ⟨t, ht⟩ := hm (a' * u) (dvd_mul_right _ _)
    ⟨v, h.mul_right_cancel d _ _ (by rw [mul_assoc, ha, mul_assoc, hb])⟩
  exact ⟨t, h.mul_left_cancel m _ _ (by rw [← hg, ← ha, ← mul_assoc, ht, mul_assoc])⟩

/-- The monoid is a Garside monoid. -/
theorem isGarsideMonoid (h : Canon.Garside.IsGarsideMonoid Δ) :
    Published3.IsGarsideMonoid M where
  atomic := ⟨divisorCount, divisorCount_eq_zero_iff h, divisorCount_add_le h⟩
  fg := ⟨(h.finite_dvd Δ).toFinset, by simpa using closure_divisors h⟩
  cancel a b b' c hbc := h.mul_left_cancel a _ _ (h.mul_right_cancel c _ _ hbc)
  left_lattice := by
    refine exists_lattice dvd_refl (fun _ _ _ => dvd_trans) ?_ h.exists_lcm h.exists_gcd
    rintro a _ ⟨b, rfl⟩ ⟨c, hc⟩
    rw [h.eq_one_of_mul_eq_one b c (h.mul_left_cancel a _ _ (by rw [← mul_assoc, ← hc, mul_one])),
      mul_one]
  right_lattice := by
    refine exists_lattice (fun a => ⟨1, (one_mul a).symm⟩) ?_ ?_ (exists_lcm_right h)
      (exists_gcd_right h)
    · rintro a _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨d * c, (mul_assoc _ _ _).symm⟩
    · rintro a _ ⟨b, rfl⟩ ⟨c, hc⟩
      have hcb : c * b = 1 := h.mul_right_cancel a _ _ (by rw [mul_assoc, ← hc, one_mul])
      have hc1 := h.eq_one_of_mul_eq_one c b hcb
      subst hc1
      rw [← one_mul b, hcb, one_mul]
  exists_isGarsideElement := ⟨Δ, isGarsideElement h⟩

/-- In a finitely generated monoid with a norm there are finitely many elements of bounded norm. -/
theorem finite_norm_le (hfg : Monoid.FG M) {ν : M → ℕ} (h₀ : ∀ a, ν a = 0 ↔ a = 1)
    (h₁ : ∀ a b, ν a + ν b ≤ ν (a * b)) (n : ℕ) : {a | ν a ≤ n}.Finite := by
  obtain ⟨S, hS⟩ := hfg
  have hcase (x : M) : x = 1 ∨ ∃ s ∈ S, ∃ y, s ≠ 1 ∧ x = s * y := by
    induction x using Submonoid.induction_of_closure_eq_top_left hS with
    | one => exact .inl rfl
    | mul_left s hs y hy =>
      by_cases hs1 : s = 1
      · rwa [hs1, one_mul]
      · exact .inr ⟨s, hs, y, hs1, rfl⟩
  induction n with
  | zero => exact (Set.finite_singleton (1 : M)).subset fun x hx => (h₀ x).1 (Nat.le_zero.1 hx)
  | succ n ih =>
    refine ((Set.finite_singleton (1 : M)).union
      (S.finite_toSet.image2 (fun s y => s * y) ih)).subset fun x hx => ?_
    obtain rfl | ⟨s, hs, y, hs1, rfl⟩ := hcase x
    · exact .inl rfl
    · refine .inr ⟨s, hs, y, ?_, rfl⟩
      have h₂ := mt (h₀ s).1 hs1
      have h₃ := h₁ s y
      simp only [Set.mem_ofPred_eq] at hx ⊢
      omega

/-- Every element passes a Garside element from the left to the right and back. -/
theorem exists_mul_eq_mul (h : IsGarsideElement Δ) (x : M) :
    (∃ y, x * Δ = Δ * y) ∧ ∃ y, y * Δ = Δ * x := by
  have hx : x ∈ Submonoid.closure {a : M | a ∣ Δ} := h.closure_divisors ▸ Submonoid.mem_top x
  induction hx using Submonoid.closure_induction with
  | mem a ha =>
    constructor
    · obtain ⟨b, hb⟩ := ha
      obtain ⟨c, hc⟩ := (h.dvd_iff b).2 ⟨a, hb⟩
      exact ⟨c, by rw [hc, ← mul_assoc, ← hb, hc]⟩
    · obtain ⟨b, hb⟩ := (h.dvd_iff a).1 ha
      obtain ⟨c, hc⟩ := (h.dvd_iff b).1 ⟨a, hb⟩
      exact ⟨c, by rw [hb, ← mul_assoc, ← hc, ← hb]⟩
  | one => exact ⟨⟨1, by rw [one_mul, mul_one]⟩, ⟨1, by rw [one_mul, mul_one]⟩⟩
  | mul a b _ _ ha hb =>
    obtain ⟨⟨a₁, ha₁⟩, a₂, ha₂⟩ := ha
    obtain ⟨⟨b₁, hb₁⟩, b₂, hb₂⟩ := hb
    exact ⟨⟨a₁ * b₁, by rw [mul_assoc, hb₁, ← mul_assoc, ha₁, mul_assoc]⟩,
      ⟨a₂ * b₂, by rw [mul_assoc, hb₂, ← mul_assoc, ha₂, mul_assoc]⟩⟩

/-- Every element divides a power of a Garside element on the right. -/
theorem exists_mul_eq_pow (h : IsGarsideElement Δ) (x : M) : ∃ (k : ℕ) (y : M), y * x = Δ ^ k := by
  induction x using Submonoid.induction_of_closure_eq_top_left h.closure_divisors with
  | one => exact ⟨0, 1, by rw [mul_one, pow_zero]⟩
  | mul_left s hs x ih =>
    obtain ⟨k, y, hy⟩ := ih
    obtain ⟨c, hc⟩ := (h.dvd_iff s).1 hs
    obtain ⟨z, hz⟩ := (exists_mul_eq_mul h y).2
    exact ⟨k + 1, z * c, by rw [mul_assoc, ← mul_assoc c, ← hc, ← mul_assoc, hz, mul_assoc, hy,
      pow_succ']⟩

/-- **The two definitions of a Garside monoid agree.** -/
theorem isGarsideMonoid_iff :
    Canon.Garside.IsGarsideMonoid Δ ↔ Published3.IsGarsideMonoid M ∧ IsGarsideElement Δ := by
  refine ⟨fun h => ⟨isGarsideMonoid h, isGarsideElement h⟩, fun ⟨hM, hΔ⟩ => ?_⟩
  obtain ⟨ν, h₀, h₁⟩ := hM.atomic
  obtain ⟨L, hL⟩ := hM.left_lattice
  exact
    { mul_left_cancel a b c h := hM.cancel a b c 1 (by rw [mul_one, mul_one, h])
      mul_right_cancel a b c h := hM.cancel 1 b c a (by rw [one_mul, one_mul, h])
      eq_one_of_mul_eq_one a b h := (h₀ a).1 (by
        have := h₁ a b
        rw [h, (h₀ 1).2 rfl] at this
        omega)
      finite_dvd a := (finite_norm_le hM.fg h₀ h₁ (ν a)).subset (by
        rintro d ⟨c, rfl⟩
        exact (Nat.le_add_right _ _).trans (h₁ d c))
      exists_lcm a b := ⟨a ⊔ b, (hL _ _).1 le_sup_left, (hL _ _).1 le_sup_right,
        fun c ha hb => (hL _ _).1 (sup_le ((hL _ _).2 ha) ((hL _ _).2 hb))⟩
      exists_gcd a b := ⟨a ⊓ b, (hL _ _).1 inf_le_left, (hL _ _).1 inf_le_right,
        fun c ha hb => (hL _ _).1 (le_inf ((hL _ _).2 ha) ((hL _ _).2 hb))⟩
      exists_mul_eq_pow := exists_mul_eq_pow hΔ
      exists_mul_eq x := (exists_mul_eq_mul hΔ x).1
      exists_eq_mul x := (exists_mul_eq_mul hΔ x).2 }

end Monoid

section Group

variable {G : Type*} [Group G] {P : Submonoid G} {Δ : G}

/-- The positive cone of a Garside group is a Garside monoid. -/
theorem isGarsideMonoid_cone (h : IsGarsideSubmonoid P Δ) :
    Canon.Garside.IsGarsideMonoid (⟨Δ, h.delta_mem⟩ : P) := by
  have hdvd (a b : P) : a ∣ b ↔ (a : G)⁻¹ * b ∈ P := by
    refine ⟨?_, fun hab => ⟨⟨_, hab⟩, Subtype.ext (by simp)⟩⟩
    rintro ⟨c, rfl⟩
    simp
  have hpos (a b : P) (hab : a * b = 1) : a = 1 :=
    Subtype.ext (h.eq_one_of_inv_mem _ a.2 (by
      rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val hab)]
      exact b.2))
  refine
    { mul_left_cancel a b c := mul_left_cancel
      mul_right_cancel a b c := mul_right_cancel
      eq_one_of_mul_eq_one := hpos
      finite_dvd a := ?_
      exists_lcm a b := ?_
      exists_gcd a b := ?_
      exists_mul_eq_pow a := ?_
      exists_mul_eq a := ⟨⟨_, h.conj_mem a a.2⟩, Subtype.ext (by simp [mul_assoc])⟩
      exists_eq_mul a := ⟨⟨_, h.conj_mem' a a.2⟩, Subtype.ext (by simp)⟩ }
  · refine Set.Finite.of_finite_image ((h.finite_interval 1 a).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨by simp, (hdvd d a).1 hd⟩
  · obtain ⟨m, ham, hbm, hm⟩ := h.exists_lub a b
    have hmP : m ∈ P := by simpa using mul_mem a.2 ham
    exact ⟨⟨m, hmP⟩, (hdvd _ _).2 ham, (hdvd _ _).2 hbm, fun c hac hbc =>
      (hdvd _ _).2 (hm c ((hdvd _ _).1 hac) ((hdvd _ _).1 hbc))⟩
  · obtain ⟨m, ham, hbm, hm⟩ := h.exists_glb a b
    have hmP : m ∈ P := by simpa using hm 1 (by simp) (by simp)
    exact ⟨⟨m, hmP⟩, (hdvd _ _).2 ham, (hdvd _ _).2 hbm, fun c hac hbc =>
      (hdvd _ _).2 (hm c ((hdvd _ _).1 hac) ((hdvd _ _).1 hbc))⟩
  · obtain ⟨k, hk⟩ := h.exists_zpow_le (a : G)⁻¹
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · have ha : a * (⟨Δ, h.delta_mem⟩ ^ n * ⟨_, hk⟩) = 1 := Subtype.ext (by simp)
      exact ⟨0, 1, by rw [hpos _ _ ha, mul_one, pow_zero]⟩
    · exact ⟨n, ⟨_, hk⟩, Subtype.ext (by simp)⟩

/-- A Garside group is the group of fractions of its positive cone. -/
theorem exists_mulEquiv (h : IsGarsideSubmonoid P Δ) :
    ∃ e : GroupOfFractions P ≃* G, ∀ a : P, e (GroupOfFractions.of P a) = a := by
  have hrel : ∀ r ∈ {r : FreeGroup P | ∃ a b : P, r = FreeGroup.of a * FreeGroup.of b *
      (FreeGroup.of (a * b))⁻¹}, FreeGroup.lift P.subtype r = 1 := by
    rintro _ ⟨a, b, rfl⟩
    simp
  let f : GroupOfFractions P →* G := PresentedGroup.toGroup hrel
  have hf (a : P) : f (GroupOfFractions.of P a) = a := PresentedGroup.toGroup.of hrel
  have hM := isGarsideMonoid_cone h
  have hinj : Function.Injective (GroupOfFractions.of P) := fun a b hab =>
    Subtype.ext (by rw [← hf, hab, hf])
  have hgen : Subgroup.closure (Set.range (GroupOfFractions.of P)) = ⊤ :=
    PresentedGroup.closure_range_of _
  refine ⟨MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).2 fun x hx => ?_, fun g => ?_⟩, hf⟩
  · obtain ⟨k, p, hp⟩ := (hM.toSubmonoid _ hinj hgen).exists_zpow_le x
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · have hx' : x = GroupOfFractions.of P (⟨Δ, h.delta_mem⟩ ^ n * p) := by
        rw [map_mul, map_pow, hp, zpow_natCast, mul_inv_cancel_left]
      rw [hx', hf] at hx
      rw [hx', show ⟨Δ, h.delta_mem⟩ ^ n * p = 1 from Subtype.ext hx, map_one]
    · rw [zpow_neg, inv_inv, zpow_natCast] at hp
      have hp' : (p : G) = Δ ^ n := by rw [← hf, hp, map_mul, map_pow, hf, hx, mul_one]
      rw [show p = ⟨Δ, h.delta_mem⟩ ^ n from Subtype.ext hp', map_pow] at hp
      exact mul_eq_left.1 hp.symm
  · obtain ⟨k, hk⟩ := h.exists_zpow_le g
    refine ⟨GroupOfFractions.of P ⟨Δ, h.delta_mem⟩ ^ k * GroupOfFractions.of P ⟨_, hk⟩, ?_⟩
    rw [map_mul, map_zpow, hf, hf, mul_inv_cancel_left]

/-- **The two definitions of a Garside group agree.** -/
theorem isGarsideSubmonoid_iff : IsGarsideSubmonoid P Δ ↔ IsGarsideGroup P Δ := by
  refine ⟨fun h => ?_, fun ⟨hP, ⟨hm, hΔ⟩, e, he⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := isGarsideMonoid_iff.1 (isGarsideMonoid_cone h)
    exact ⟨h₁, ⟨h.delta_mem, h₂⟩, exists_mulEquiv h⟩
  · have hgen : Subgroup.closure (Set.range P.subtype) = ⊤ := by
      have h₁ : Subgroup.closure (Set.range (GroupOfFractions.of P)) = ⊤ :=
        PresentedGroup.closure_range_of _
      have h₂ := congrArg (Subgroup.map e.toMonoidHom) h₁
      rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ e.surjective]
        at h₂
      rw [← h₂]
      congr 2
      exact funext fun a => (he a).symm
    have h := (isGarsideMonoid_iff.2 ⟨hP, hΔ⟩).toSubmonoid P.subtype P.subtype_injective hgen
    rwa [Submonoid.mrange_subtype] at h

end Group

end Published3.Links.Garside
