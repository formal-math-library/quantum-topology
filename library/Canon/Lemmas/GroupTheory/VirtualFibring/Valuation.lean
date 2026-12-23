/-
The valuation of a division closure given by a real character.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.CosetSpan
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Analysis.Real.Cardinality

/-!
# Valuations from real characters

A real character `ψ` of a subgroup `H` grades the span of `H` over the division closure of its
kernel by the values of `ψ`.  As the division closure of `H` consists of quotients, this gives a
valuation on it with leading parts.  Over the common kernel of all characters the valuation of a
fixed element is a difference of two minima of finitely many evaluations.

## Main results

* `VirtualFibring.val_mul`, `VirtualFibring.min_val_le_val_add`: it is a valuation.
* `VirtualFibring.val_sub_lead`: removing the leading part raises the valuation.
* `VirtualFibring.exists_expansion`: how valuation and leading part depend on the character.
-/

open Set
open scoped Pointwise

namespace VirtualFibring

variable {Γ D : Type*} [Group Γ] [DivisionRing D]

/-- The real characters of a subgroup, with the topology of pointwise convergence. -/
abbrev RealChars (H : Subgroup Γ) : Type _ :=
  {f : H → ℝ // ∀ a b, f (a * b) = f a + f b}

variable {H : Subgroup Γ}

theorem RealChars.map_mul (ψ : RealChars H) (a b : H) : ψ.1 (a * b) = ψ.1 a + ψ.1 b :=
  ψ.2 a b

theorem RealChars.map_one (ψ : RealChars H) : ψ.1 1 = 0 := by
  have := ψ.2 1 1
  rw [one_mul] at this
  linarith

theorem RealChars.map_inv (ψ : RealChars H) (a : H) : ψ.1 a⁻¹ = -ψ.1 a := by
  have := ψ.2 a⁻¹ a
  rw [inv_mul_cancel, ψ.map_one] at this
  linarith

/-- The kernel of a character, as a subgroup of the ambient group. -/
def charKer (ψ : RealChars H) : Subgroup Γ where
  carrier := {g | ∃ hg : g ∈ H, ψ.1 ⟨g, hg⟩ = 0}
  one_mem' := ⟨H.one_mem, ψ.map_one⟩
  mul_mem' := fun ⟨ha, ha0⟩ ⟨hb, hb0⟩ => ⟨H.mul_mem ha hb, by
    rw [show (⟨_, H.mul_mem ha hb⟩ : H) = ⟨_, ha⟩ * ⟨_, hb⟩ from rfl, ψ.map_mul, ha0, hb0,
      add_zero]⟩
  inv_mem' := fun ⟨ha, ha0⟩ => ⟨H.inv_mem ha, by
    rw [show (⟨_, H.inv_mem ha⟩ : H) = (⟨_, ha⟩ : H)⁻¹ from rfl, ψ.map_inv, ha0, neg_zero]⟩

/-- The common kernel of all characters of a subgroup. -/
def charRadical (H : Subgroup Γ) : Subgroup Γ :=
  ⨅ ψ : RealChars H, charKer ψ

theorem charRadical_le_charKer (ψ : RealChars H) : charRadical H ≤ charKer ψ :=
  iInf_le _ ψ

theorem mem_charRadical_iff {g : Γ} :
    g ∈ charRadical H ↔ ∀ ψ : RealChars H, g ∈ charKer ψ :=
  Subgroup.mem_iInf

theorem charKer_le (ψ : RealChars H) : charKer ψ ≤ H :=
  fun _ hg => hg.1

theorem charRadical_le (H : Subgroup Γ) : charRadical H ≤ H :=
  fun _ hg => (mem_charRadical_iff.1 hg ⟨0, fun _ _ => by simp⟩).1

theorem normalisedBy_charKer (ψ : RealChars H) : NormalisedBy (charKer ψ) H :=
  fun h hh n hn => by
    refine ⟨H.mul_mem (H.mul_mem hh hn.1) (H.inv_mem hh), ?_⟩
    rw [show (⟨h * n * h⁻¹, _⟩ : H) = ⟨h, hh⟩ * ⟨n, hn.1⟩ * (⟨h, hh⟩ : H)⁻¹ from rfl,
      ψ.map_mul, ψ.map_mul, ψ.map_inv, hn.2]
    ring

theorem commutator_mem_charKer (ψ : RealChars H) :
    ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ charKer ψ := fun a ha b hb => by
  refine ⟨H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb), ?_⟩
  rw [show (⟨a * b * a⁻¹ * b⁻¹, _⟩ : H) = ⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : H)⁻¹ * (⟨b, hb⟩ : H)⁻¹
    from rfl, ψ.map_mul, ψ.map_mul, ψ.map_mul, ψ.map_inv, ψ.map_inv]
  ring

theorem normalisedBy_charRadical (H : Subgroup Γ) : NormalisedBy (charRadical H) H :=
  fun h hh n hn => mem_charRadical_iff.2 fun ψ =>
    normalisedBy_charKer ψ h hh n (charRadical_le_charKer ψ hn)

theorem commutator_mem_charRadical (H : Subgroup Γ) :
    ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ charRadical H := fun a ha b hb =>
  mem_charRadical_iff.2 fun ψ => commutator_mem_charKer ψ a ha b hb

/-- The elements of `H` where the character takes a value in `J`. -/
def charPreimage (ψ : RealChars H) (J : Set ℝ) : Set Γ :=
  {g | ∃ hg : g ∈ H, ψ.1 ⟨g, hg⟩ ∈ J}

variable (ι : Γ →* D)

/-- The part of the span with values of the character in `J`. -/
def gradedPart (ψ : RealChars H) (J : Set ℝ) : AddSubgroup D :=
  AddSubgroup.closure (cosetTerms ι (charKer ψ) (charPreimage ψ J))

variable {ι} {ψ : RealChars H}

theorem gradedPart_mono {J J' : Set ℝ} (h : J ⊆ J') : gradedPart ι ψ J ≤ gradedPart ι ψ J' :=
  AddSubgroup.closure_mono fun _ ⟨g, ⟨hg, hgJ⟩, a, ha, e⟩ => ⟨g, ⟨hg, h hgJ⟩, a, ha, e⟩

theorem gradedPart_le_cosetSpan (J : Set ℝ) :
    gradedPart ι ψ J ≤ cosetSpan ι (charKer ψ) H :=
  AddSubgroup.closure_mono fun _ ⟨g, ⟨hg, _⟩, a, ha, e⟩ => ⟨g, hg, a, ha, e⟩

theorem mem_gradedPart_univ {x : D} (hx : x ∈ cosetSpan ι (charKer ψ) H) :
    x ∈ gradedPart ι ψ univ := by
  refine AddSubgroup.closure_mono ?_ hx
  rintro _ ⟨g, hg, a, ha, rfl⟩
  exact ⟨g, ⟨hg, mem_univ _⟩, a, ha, rfl⟩

theorem mul_mem_gradedPart {J J' K : Set ℝ} (hK : J + J' ⊆ K) {x y : D}
    (hx : x ∈ gradedPart ι ψ J) (hy : y ∈ gradedPart ι ψ J') : x * y ∈ gradedPart ι ψ K := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨h, ⟨hh, hhJ⟩, b, hb, rfl⟩ := hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, ⟨hg, hgJ⟩, a, ha, rfl⟩ := hx
      obtain ⟨a', ha', e⟩ := exists_mul_comm_of_normalisedBy (normalisedBy_charKer ψ) hh ha
      refine AddSubgroup.subset_closure ⟨g * h, ⟨H.mul_mem hg hh, hK ?_⟩, a' * b,
        mul_mem ha' hb, ?_⟩
      · rw [show (⟨g * h, _⟩ : H) = ⟨g, hg⟩ * ⟨h, hh⟩ from rfl, ψ.map_mul]
        exact Set.add_mem_add hgJ hhJ
      · rw [mul_assoc, ← mul_assoc a, e, map_mul, mul_assoc, mul_assoc]
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
    | neg u _ hu => rw [neg_mul]; exact neg_mem hu
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | neg u _ hu => rw [mul_neg]; exact neg_mem hu

/-- Parts with disjoint values meet in zero. -/
theorem eq_zero_of_mem_gradedPart (hι : CosetIndependent ι) {J J' : Set ℝ} (hd : Disjoint J J')
    {x : D} (hx : x ∈ gradedPart ι ψ J) (hx' : x ∈ gradedPart ι ψ J') : x = 0 := by
  classical
  obtain ⟨s, a, hs, ha, hd₁, rfl⟩ := exists_sum_eq hx
  obtain ⟨t, b, ht, hb, hd₂, he⟩ := exists_sum_eq hx'
  have hne : ∀ g ∈ s, ∀ h ∈ t, g⁻¹ * h ∉ charKer ψ := fun g hg h hh ⟨hm, h0⟩ => by
    obtain ⟨hg', hgJ⟩ := hs g hg
    obtain ⟨hh', hhJ⟩ := ht h hh
    have e : ψ.1 ⟨h, hh'⟩ = ψ.1 ⟨g, hg'⟩ := by
      rw [show (⟨h, hh'⟩ : H) = ⟨g, hg'⟩ * ⟨g⁻¹ * h, hm⟩ from Subtype.ext (by simp), ψ.map_mul,
        h0, add_zero]
    exact Set.disjoint_left.1 hd hgJ (e ▸ hhJ)
  have hst : Disjoint s t := Finset.disjoint_left.2 fun g hg hgt =>
    hne g hg g hgt (by simp)
  let c : Γ → D := fun g => if g ∈ s then a g else -b g
  have hsum : ∑ g ∈ s ∪ t, ι g * c g = 0 := by
    have e1 : ∑ g ∈ s, ι g * c g = ∑ g ∈ s, ι g * a g :=
      Finset.sum_congr rfl fun g hg => by simp [c, hg]
    have e2 : ∑ g ∈ t, ι g * c g = ∑ g ∈ t, -(ι g * b g) :=
      Finset.sum_congr rfl fun g hg => by simp [c, Finset.disjoint_right.1 hst hg]
    rw [Finset.sum_union hst, e1, e2, Finset.sum_neg_distrib, he, add_neg_cancel]
  refine Finset.sum_eq_zero fun g hg => ?_
  have := hι (charKer ψ) (s ∪ t) c (fun k hk => ?_) (fun k hk k' hk' hkk => ?_) hsum g
    (Finset.mem_union_left _ hg)
  · simp only [c, if_pos hg] at this
    rw [this, mul_zero]
  · simp only [c]
    split_ifs with hks
    · exact ha k hks
    · exact neg_mem (hb k ((Finset.mem_union.1 hk).resolve_left hks))
  · rcases Finset.mem_union.1 hk with h | h <;> rcases Finset.mem_union.1 hk' with h' | h'
    · exact hd₁ k h k' h' hkk
    · exact absurd hkk (hne k h k' h')
    · refine absurd ?_ (hne k' h' k h)
      simpa using inv_mem hkk
    · exact hd₂ k h k' h' hkk

/-- An element of one degree is a translate of an element of the closure of the kernel. -/
theorem exists_eq_of_mem_gradedPart_singleton {r : ℝ} {g : Γ} (hg : g ∈ charPreimage ψ {r})
    {x : D} (hx : x ∈ gradedPart ι ψ {r}) : ∃ a ∈ divClosure ι (charKer ψ), x = ι g * a := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, ⟨hh, hhr⟩, a, ha, rfl⟩ := hx
    obtain ⟨hg', hgr⟩ := hg
    refine ⟨ι (g⁻¹ * h) * a, mul_mem (map_mem_divClosure ⟨H.mul_mem (H.inv_mem hg') hh, ?_⟩) ha,
      by rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]⟩
    rw [show (⟨g⁻¹ * h, _⟩ : H) = (⟨g, hg'⟩ : H)⁻¹ * ⟨h, hh⟩ from rfl, ψ.map_mul, ψ.map_inv,
      mem_singleton_iff.1 hgr, mem_singleton_iff.1 hhr]
    ring
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    exact ⟨a + b, add_mem ha hb, (mul_add _ _ _).symm⟩
  | neg u _ hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    exact ⟨-a, neg_mem ha, (mul_neg _ _).symm⟩

theorem inv_mem_gradedPart_singleton {r : ℝ} {x : D} (hx : x ∈ gradedPart ι ψ {r}) :
    x⁻¹ ∈ gradedPart ι ψ {-r} := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨s, c, hs, -, -, he⟩ := exists_sum_eq hx
  obtain ⟨g, hg⟩ : s.Nonempty := by
    by_contra h
    simp only [Finset.not_nonempty_iff_eq_empty] at h
    exact hx0 (by simpa [h] using he.symm)
  obtain ⟨hg', hgr⟩ := hs g hg
  obtain ⟨a, ha, rfl⟩ := exists_eq_of_mem_gradedPart_singleton (hs g hg) hx
  obtain ⟨b, hb, e⟩ :=
    exists_mul_comm_of_normalisedBy (normalisedBy_charKer ψ) (H.inv_mem hg') (inv_mem ha)
  rw [mul_inv_rev, inv_map_eq, e]
  refine AddSubgroup.subset_closure ⟨g⁻¹, ⟨H.inv_mem hg', ?_⟩, b, hb, rfl⟩
  rw [show (⟨g⁻¹, _⟩ : H) = (⟨g, hg'⟩ : H)⁻¹ from rfl, ψ.map_inv, mem_singleton_iff.1 hgr]
  exact mem_singleton _

variable (ι) in
/-- The element `y` is the lowest part of `p` in the grading, of degree `r`. -/
def IsLow (ψ : RealChars H) (p : D) (r : ℝ) (y : D) : Prop :=
  y ∈ gradedPart ι ψ {r} ∧ y ≠ 0 ∧ p - y ∈ gradedPart ι ψ (Ioi r)

theorem IsLow.mem_Ici {p y : D} {r : ℝ} (h : IsLow ι ψ p r y) :
    p ∈ gradedPart ι ψ (Ici r) := by
  have := add_mem (gradedPart_mono (singleton_subset_iff.2 self_mem_Ici) h.1)
    (gradedPart_mono Ioi_subset_Ici_self h.2.2)
  simpa using this

theorem IsLow.mem_cosetSpan {p y : D} {r : ℝ} (h : IsLow ι ψ p r y) :
    p ∈ cosetSpan ι (charKer ψ) H :=
  gradedPart_le_cosetSpan _ h.mem_Ici

theorem IsLow.ne_zero (hι : CosetIndependent ι) {p y : D} {r : ℝ} (h : IsLow ι ψ p r y) :
    p ≠ 0 := fun hp => h.2.1 (eq_zero_of_mem_gradedPart hι
      ((disjoint_singleton_left (s := Ioi r)).2 (lt_irrefl r)) h.1 (by simpa [hp] using h.2.2))

/-- An element of the parts of degree at least `r` has lowest degree at least `r`. -/
theorem IsLow.le_of_mem (hι : CosetIndependent ι) {p y : D} {r r₀ : ℝ}
    (h : IsLow ι ψ p r y) (hp : p ∈ gradedPart ι ψ (Ici r₀)) : r₀ ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  refine h.2.1 (eq_zero_of_mem_gradedPart hι ((disjoint_singleton_left (s := Ioi r)).2 (lt_irrefl r)) h.1 ?_)
  have := sub_mem (gradedPart_mono (Ici_subset_Ioi.2 hlt) hp) h.2.2
  simpa using this

theorem IsLow.unique (hι : CosetIndependent ι) {p y y' : D} {r r' : ℝ} (h : IsLow ι ψ p r y)
    (h' : IsLow ι ψ p r' y') : r = r' ∧ y = y' := by
  obtain rfl := le_antisymm (h'.le_of_mem hι h.mem_Ici) (h.le_of_mem hι h'.mem_Ici)
  refine ⟨rfl, sub_eq_zero.1 (eq_zero_of_mem_gradedPart hι
    ((disjoint_singleton_left (s := Ioi r)).2 (lt_irrefl r)) (sub_mem h.1 h'.1) ?_)⟩
  simpa using sub_mem h'.2.2 h.2.2

theorem IsLow.mul {p q y z : D} {r s : ℝ} (hp : IsLow ι ψ p r y)
    (hq : IsLow ι ψ q s z) : IsLow ι ψ (p * q) (r + s) (y * z) := by
  refine ⟨mul_mem_gradedPart (by simp) hp.1 hq.1, mul_ne_zero hp.2.1 hq.2.1, ?_⟩
  have e : p * q - y * z = (p - y) * q + y * (q - z) := by
    rw [sub_mul, mul_sub]
    abel
  rw [e]
  refine add_mem (mul_mem_gradedPart ?_ hp.2.2 hq.mem_Ici) (mul_mem_gradedPart ?_ hp.1 hq.2.2)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have hb : s ≤ b := hb
    simp only [mem_Ioi] at ha ⊢
    linarith
  · rintro _ ⟨a, rfl, b, hb, rfl⟩
    simp only [mem_Ioi] at hb ⊢
    linarith

theorem exists_isLow {p : D} (hp : p ∈ cosetSpan ι (charKer ψ) H) (hp0 : p ≠ 0) :
    ∃ r y, IsLow ι ψ p r y := by
  classical
  obtain ⟨s, a, hs, ha, hd, he⟩ := exists_sum_eq (mem_gradedPart_univ hp)
  let s' := s.filter fun g => a g ≠ 0
  have hs' : s'.Nonempty := by
    by_contra h
    refine hp0 (he ▸ Finset.sum_eq_zero fun g hg => ?_)
    simp only [s', Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, not_not] at h
    rw [h hg, mul_zero]
  let f : Γ → ℝ := fun g => if hg : g ∈ H then ψ.1 ⟨g, hg⟩ else 0
  obtain ⟨g₀, hg₀, hmin⟩ := s'.exists_min_image f hs'
  have hg₀s := (Finset.mem_filter.1 hg₀).1
  have hf : ∀ g (hg : g ∈ H), f g = ψ.1 ⟨g, hg⟩ := fun g hg => dif_pos hg
  refine ⟨f g₀, ι g₀ * a g₀, ?_, mul_ne_zero (map_ne_zero_of_group g₀) (Finset.mem_filter.1 hg₀).2,
    ?_⟩
  · exact AddSubgroup.subset_closure
      ⟨g₀, ⟨(hs g₀ hg₀s).1, (hf _ _).symm⟩, a g₀, ha g₀ hg₀s, rfl⟩
  · rw [← he, ← Finset.add_sum_erase s _ hg₀s, add_sub_cancel_left]
    refine AddSubgroup.sum_mem _ fun g hg => ?_
    rcases eq_or_ne (a g) 0 with h | h
    · simp [h]
    obtain ⟨hne, hgs⟩ := Finset.mem_erase.1 hg
    have hg' := (hs g hgs).1
    refine AddSubgroup.subset_closure ⟨g, ⟨hg', ?_⟩, a g, ha g hgs, rfl⟩
    have hle : f g₀ ≤ f g := hmin g (Finset.mem_filter.2 ⟨hgs, h⟩)
    refine lt_of_le_of_ne (hf g hg' ▸ hle) fun e => hne (hd g hgs g₀ hg₀s ?_)
    refine ⟨H.mul_mem (H.inv_mem hg') (hs g₀ hg₀s).1, ?_⟩
    rw [show (⟨g⁻¹ * g₀, _⟩ : H) = (⟨g, hg'⟩ : H)⁻¹ * ⟨g₀, (hs g₀ hg₀s).1⟩ from rfl, ψ.map_mul,
      ψ.map_inv, ← hf g₀, e]
    ring

variable (ι) in
/-- The element `y` of degree `r` is the leading part of `x` in the division closure of `H`. -/
def IsLead (ψ : RealChars H) (x : D) (r : ℝ) (y : D) : Prop :=
  ∃ p q u v, ∃ a b : ℝ, IsLow ι ψ p a u ∧ IsLow ι ψ q b v ∧ x = p * q⁻¹ ∧ r = a - b ∧
    y = u * v⁻¹

theorem IsLead.unique (hι : CosetIndependent ι) {x y y' : D} {r r' : ℝ}
    (h : IsLead ι ψ x r y) (h' : IsLead ι ψ x r' y') : r = r' ∧ y = y' := by
  obtain ⟨p, q, u, v, a, b, hp, hq, hx, rfl, rfl⟩ := h
  obtain ⟨p', q', u', v', a', b', hp', hq', hx', rfl, rfl⟩ := h'
  obtain ⟨c, hc, d, hd, hc0, he⟩ := exists_mul_eq_mul hι (normalisedBy_charKer ψ)
    (commutator_mem_charKer ψ) hq.mem_cosetSpan hq'.mem_cosetSpan (hq'.ne_zero hι)
  have hd0 : d ≠ 0 := fun h => mul_ne_zero (hq.ne_zero hι) hc0 (by rw [he, h, mul_zero])
  have hpc : p * c = p' * d := by
    have h1 : p = x * q := by rw [hx, inv_mul_cancel_right₀ (hq.ne_zero hι)]
    have h2 : p' = x * q' := by rw [hx', inv_mul_cancel_right₀ (hq'.ne_zero hι)]
    rw [h1, h2, mul_assoc, he, mul_assoc]
  obtain ⟨k, w, hw⟩ := exists_isLow hc hc0
  obtain ⟨l, z, hz⟩ := exists_isLow hd hd0
  obtain ⟨e1, e2⟩ := (hp.mul hw).unique hι (hpc ▸ hp'.mul hz)
  obtain ⟨e3, e4⟩ := (hq.mul hw).unique hι (he ▸ hq'.mul hz)
  refine ⟨by linarith, ?_⟩
  calc u * v⁻¹ = u * w * (v * w)⁻¹ := by
        rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ hw.2.1]
    _ = u' * z * (v' * z)⁻¹ := by rw [e2, e4]
    _ = u' * v'⁻¹ := by rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ hz.2.1]

theorem exists_isLead (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H) (hx0 : x ≠ 0) :
    ∃ r y, IsLead ι ψ x r y := by
  obtain ⟨p, hp, q, hq, hq0, rfl⟩ :=
    exists_eq_mul_inv hι (normalisedBy_charKer ψ) (commutator_mem_charKer ψ) hx
  obtain ⟨a, u, hu⟩ := exists_isLow hp (left_ne_zero_of_mul hx0)
  obtain ⟨b, v, hv⟩ := exists_isLow hq hq0
  exact ⟨_, _, p, q, u, v, a, b, hu, hv, rfl, rfl, rfl⟩

open Classical in
variable (ι) in
/-- The valuation given by a character; it is `⊤` at zero and outside the division closure. -/
noncomputable def val (ψ : RealChars H) (x : D) : WithTop ℝ :=
  if h : ∃ r y, IsLead ι ψ x r y then (h.choose : WithTop ℝ) else ⊤

theorem IsLead.val_eq (hι : CosetIndependent ι) {x y : D} {r : ℝ} (h : IsLead ι ψ x r y) :
    val ι ψ x = r := by
  have he : ∃ r y, IsLead ι ψ x r y := ⟨r, y, h⟩
  rw [val, dif_pos he, WithTop.coe_eq_coe]
  exact (he.choose_spec.choose_spec.unique hι h).1

theorem IsLead.ne_zero (hι : CosetIndependent ι) {x y : D} {r : ℝ} (h : IsLead ι ψ x r y) :
    x ≠ 0 := by
  obtain ⟨p, q, u, v, a, b, hp, hq, rfl, -, -⟩ := h
  exact mul_ne_zero (hp.ne_zero hι) (inv_ne_zero (hq.ne_zero hι))

theorem IsLead.lead_ne_zero {x y : D} {r : ℝ} (h : IsLead ι ψ x r y) : y ≠ 0 := by
  obtain ⟨p, q, u, v, a, b, hp, hq, -, -, rfl⟩ := h
  exact mul_ne_zero hp.2.1 (inv_ne_zero hq.2.1)

theorem IsLead.lead_mem {x y : D} {r : ℝ} (h : IsLead ι ψ x r y) :
    y ∈ gradedPart ι ψ {r} := by
  obtain ⟨p, q, u, v, a, b, hp, hq, -, rfl, rfl⟩ := h
  exact mul_mem_gradedPart (by simp [sub_eq_add_neg]) hp.1 (inv_mem_gradedPart_singleton hq.1)

theorem val_zero (hι : CosetIndependent ι) : val ι ψ (0 : D) = ⊤ :=
  dif_neg fun ⟨_, _, h⟩ => h.ne_zero hι rfl

theorem val_ne_top (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H) (hx0 : x ≠ 0) :
    val ι ψ x ≠ ⊤ := by
  obtain ⟨r, y, h⟩ := exists_isLead (ψ := ψ) hι hx hx0
  simp [h.val_eq hι]

theorem val_eq_top_iff (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H) :
    val ι ψ x = ⊤ ↔ x = 0 :=
  ⟨fun h => by_contra fun h0 => val_ne_top hι hx h0 h, fun h => h ▸ val_zero hι⟩

theorem isLead_map {g : Γ} (hg : g ∈ H) : IsLead ι ψ (ι g) (ψ.1 ⟨g, hg⟩) (ι g) := by
  have h1 : ∀ k (hk : k ∈ H), IsLow ι ψ (ι k) (ψ.1 ⟨k, hk⟩) (ι k) := fun k hk =>
    ⟨AddSubgroup.subset_closure ⟨k, ⟨hk, rfl⟩, 1, one_mem _, (mul_one _).symm⟩,
      map_ne_zero_of_group k, by simp⟩
  have h11 : IsLow ι ψ 1 0 (1 : D) := by
    have := h1 1 H.one_mem
    rwa [map_one, show (⟨1, H.one_mem⟩ : H) = 1 from rfl, ψ.map_one] at this
  exact ⟨ι g, 1, ι g, 1, _, 0, h1 g hg, h11, by simp, by simp, by simp⟩

theorem val_map (hι : CosetIndependent ι) {g : Γ} (hg : g ∈ H) :
    val ι ψ (ι g) = ψ.1 ⟨g, hg⟩ :=
  (isLead_map hg).val_eq hι

/-- Quotients of the span multiply with their leading parts. -/
theorem IsLead.mul (hι : CosetIndependent ι) {x x' y y' : D} {r r' : ℝ}
    (h : IsLead ι ψ x r y) (h' : IsLead ι ψ x' r' y') :
    IsLead ι ψ (x * x') (r + r') (y * y') := by
  obtain ⟨p, q, u, v, a, b, hp, hq, rfl, rfl, rfl⟩ := h
  obtain ⟨p', q', u', v', a', b', hp', hq', rfl, rfl, rfl⟩ := h'
  obtain ⟨c, hc, d, hd, hc0, he⟩ := exists_mul_eq_mul hι (normalisedBy_charKer ψ)
    (commutator_mem_charKer ψ) hp'.mem_cosetSpan hq.mem_cosetSpan (hq.ne_zero hι)
  have hd0 : d ≠ 0 := fun h => mul_ne_zero (hp'.ne_zero hι) hc0 (by rw [he, h, mul_zero])
  obtain ⟨k, w, hw⟩ := exists_isLow hc hc0
  obtain ⟨l, z, hz⟩ := exists_isLow hd hd0
  obtain ⟨e1, e2⟩ := (hp'.mul hw).unique hι (he ▸ hq.mul hz)
  refine ⟨p * d, q' * c, u * z, v' * w, a + l, b' + k, hp.mul hz, hq'.mul hw, ?_, by linarith, ?_⟩
  · have hmid : q⁻¹ * p' = d * c⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hc0, mul_assoc, he, inv_mul_cancel_left₀ (hq.ne_zero hι)]
    rw [mul_inv_rev, mul_assoc p, ← mul_assoc q⁻¹, hmid, mul_assoc p, mul_assoc d]
  · have hmid : v⁻¹ * u' = z * w⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hw.2.1, mul_assoc, e2, inv_mul_cancel_left₀ hq.2.1]
    rw [mul_inv_rev, mul_assoc u, ← mul_assoc v⁻¹, hmid, mul_assoc u, mul_assoc z]

theorem val_mul (hι : CosetIndependent ι) {x x' : D} (hx : x ∈ divClosure ι H)
    (hx' : x' ∈ divClosure ι H) : val ι ψ (x * x') = val ι ψ x + val ι ψ x' := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero hι]
  rcases eq_or_ne x' 0 with rfl | h0'
  · simp [val_zero hι]
  obtain ⟨r, y, h⟩ := exists_isLead hι hx h0
  obtain ⟨r', y', h'⟩ := exists_isLead hι hx' h0'
  rw [(h.mul hι h').val_eq hι, h.val_eq hι, h'.val_eq hι, WithTop.coe_add]

theorem val_neg (hι : CosetIndependent ι) (x : D) : val ι ψ (-x) = val ι ψ x := by
  have key : ∀ {x y : D} {r : ℝ}, IsLead ι ψ x r y → IsLead ι ψ (-x) r (-y) :=
    fun ⟨p, q, u, v, a, b, ⟨h1, h2, h3⟩, hq, hx, hr, hy⟩ =>
      ⟨-p, q, -u, v, a, b, ⟨neg_mem h1, neg_ne_zero.2 h2, by
        rw [show -p - -u = -(p - u) by abel]; exact neg_mem h3⟩, hq,
        by rw [hx, neg_mul], hr, by rw [hy, neg_mul]⟩
  by_cases h : ∃ r y, IsLead ι ψ x r y
  · obtain ⟨r, y, h⟩ := h
    rw [h.val_eq hι, (key h).val_eq hι]
  · rw [val, val, dif_neg h, dif_neg fun ⟨r, y, h'⟩ => h ⟨r, -y, neg_neg x ▸ key h'⟩]

/-- Reading a bound on the valuation of a quotient off its numerator. -/
theorem le_val_mul_inv_iff (hι : CosetIndependent ι) {p q v : D} {b r : ℝ}
    (hp : p ∈ cosetSpan ι (charKer ψ) H) (hq : IsLow ι ψ q b v) :
    (r : WithTop ℝ) ≤ val ι ψ (p * q⁻¹) ↔ p ∈ gradedPart ι ψ (Ici (r + b)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [val_zero hι]
  obtain ⟨a, u, hu⟩ := exists_isLow hp hp0
  have hL : IsLead ι ψ (p * q⁻¹) (a - b) _ := ⟨p, q, u, v, a, b, hu, hq, rfl, rfl, rfl⟩
  rw [hL.val_eq hι, WithTop.coe_le_coe]
  refine ⟨fun h => gradedPart_mono (Ici_subset_Ici.2 (by linarith)) hu.mem_Ici, fun h => ?_⟩
  linarith [hu.le_of_mem hι h]

theorem min_val_le_val_add (hι : CosetIndependent ι) {x x' : D} (hx : x ∈ divClosure ι H)
    (hx' : x' ∈ divClosure ι H) : min (val ι ψ x) (val ι ψ x') ≤ val ι ψ (x + x') := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rcases eq_or_ne x' 0 with rfl | h0'
  · simp
  obtain ⟨p, hp, q, hq, hq0, rfl⟩ :=
    exists_eq_mul_inv hι (normalisedBy_charKer ψ) (commutator_mem_charKer ψ) hx
  obtain ⟨p', hp', q', hq', hq'0, rfl⟩ :=
    exists_eq_mul_inv hι (normalisedBy_charKer ψ) (commutator_mem_charKer ψ) hx'
  obtain ⟨c, hc, d, hd, hc0, he⟩ := exists_mul_eq_mul hι (normalisedBy_charKer ψ)
    (commutator_mem_charKer ψ) hq hq' hq'0
  have hd0 : d ≠ 0 := fun h => mul_ne_zero hq0 hc0 (by rw [he, h, mul_zero])
  obtain ⟨b, v, hv⟩ := exists_isLow (mul_mem_cosetSpan (normalisedBy_charKer ψ) hq hc)
    (mul_ne_zero hq0 hc0)
  have e1 : p * q⁻¹ = p * c * (q * c)⁻¹ := by
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ hc0]
  have e2 : p' * q'⁻¹ = p' * d * (q * c)⁻¹ := by
    rw [he, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ hd0]
  have hpc := mul_mem_cosetSpan (normalisedBy_charKer ψ) hp hc
  have hpd := mul_mem_cosetSpan (normalisedBy_charKer ψ) hp' hd
  refine WithTop.forall_coe_le_iff_le.1 fun r hr => ?_
  rw [le_min_iff, e1, e2, le_val_mul_inv_iff hι hpc hv, le_val_mul_inv_iff hι hpd hv] at hr
  rw [e1, e2, ← add_mul, le_val_mul_inv_iff hι (add_mem hpc hpd) hv]
  exact add_mem hr.1 hr.2

/-- Removing the leading part raises the valuation. -/
theorem IsLead.val_sub_lead (hι : CosetIndependent ι) {x y : D} {r : ℝ}
    (h : IsLead ι ψ x r y) : (r : WithTop ℝ) < val ι ψ (x - y) := by
  rcases eq_or_ne (x - y) 0 with h0 | h0
  · simp [h0, val_zero hι]
  have hy := h.lead_mem
  obtain ⟨p, q, u, v, a, b, hp, hq, hx, hr, he⟩ := h
  have hz : x - y = (p - y * q) * q⁻¹ := by
    rw [sub_mul, mul_inv_cancel_right₀ (hq.ne_zero hι), hx]
  have hmem : p - y * q ∈ gradedPart ι ψ (Ioi a) := by
    have e : p - y * q = (p - u) - y * (q - v) := by
      rw [mul_sub, he, inv_mul_cancel_right₀ hq.2.1]
      abel
    rw [e]
    refine sub_mem hp.2.2 (mul_mem_gradedPart ?_ hy hq.2.2)
    rintro _ ⟨k, rfl, l, hl, rfl⟩
    simp only [mem_Ioi] at hl ⊢
    linarith
  obtain ⟨c, w, hw⟩ := exists_isLow (ι := ι) (ψ := ψ) (gradedPart_le_cosetSpan _ hmem)
    (by rintro e; rw [hz, e, zero_mul] at h0; exact h0 rfl)
  have hL : IsLead ι ψ ((p - y * q) * q⁻¹) (c - b) _ :=
    ⟨_, q, w, v, c, b, hw, hq, rfl, rfl, rfl⟩
  rw [hz, hL.val_eq hι, WithTop.coe_lt_coe]
  have hca : a < c := by
    by_contra hle
    rw [not_lt] at hle
    refine hw.2.1 (eq_zero_of_mem_gradedPart hι ((disjoint_singleton_left (s := Ioi c)).2 (lt_irrefl c)) hw.1 ?_)
    simpa using sub_mem (gradedPart_mono (Ioi_subset_Ioi hle) hmem) hw.2.2
  linarith

section Restrict

variable {H' : Subgroup Γ} {ψ' : RealChars H'}

/-- The valuation of a restricted character is the restricted valuation. -/
theorem IsLead.of_restrict (hle : H' ≤ H) (hψ : ∀ g : H', ψ'.1 g = ψ.1 ⟨g, hle g.2⟩) {x y : D}
    {r : ℝ} (h : IsLead ι ψ' x r y) : IsLead ι ψ x r y := by
  have hker : charKer ψ' ≤ charKer ψ := fun g hg => ⟨hle hg.1, (hψ ⟨g, hg.1⟩).symm.trans hg.2⟩
  have hpart : ∀ J, gradedPart ι ψ' J ≤ gradedPart ι ψ J := fun J =>
    AddSubgroup.closure_mono fun _ ⟨g, ⟨hg, hgJ⟩, a, ha, e⟩ =>
      ⟨g, ⟨hle hg, hψ ⟨g, hg⟩ ▸ hgJ⟩, a, divClosure_mono hker ha, e⟩
  obtain ⟨p, q, u, v, a, b, hp, hq, hx, hr, hy⟩ := h
  exact ⟨p, q, u, v, a, b, ⟨hpart _ hp.1, hp.2.1, hpart _ hp.2.2⟩,
    ⟨hpart _ hq.1, hq.2.1, hpart _ hq.2.2⟩, hx, hr, hy⟩

theorem val_restrict (hι : CosetIndependent ι) (hle : H' ≤ H)
    (hψ : ∀ g : H', ψ'.1 g = ψ.1 ⟨g, hle g.2⟩) {x : D} (hx : x ∈ divClosure ι H') :
    val ι ψ' x = val ι ψ x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero hι]
  obtain ⟨r, y, h⟩ := exists_isLead hι hx h0
  rw [h.val_eq hι, (h.of_restrict hle hψ).val_eq hι]

/-- Conjugation carries leading parts along. -/
theorem IsLead.conj {g : Γ} (hg : ∀ h ∈ H', g * h * g⁻¹ ∈ H)
    (hψ : ∀ h : H', ψ'.1 h = ψ.1 ⟨g * h * g⁻¹, hg h h.2⟩) {x y : D} {r : ℝ}
    (h : IsLead ι ψ' x r y) :
    IsLead ι ψ (ι g * x * ι g⁻¹) r (ι g * y * ι g⁻¹) := by
  have hker : ∀ n ∈ charKer ψ', g * n * g⁻¹ ∈ charKer ψ := fun n hn =>
    ⟨hg n hn.1, (hψ ⟨n, hn.1⟩).symm.trans hn.2⟩
  have hgg : ι g⁻¹ * ι g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hcan : ∀ z w : D, ι g * z * ι g⁻¹ * (ι g * w * ι g⁻¹) = ι g * (z * w) * ι g⁻¹ :=
    fun z w => by
      simp only [mul_assoc]
      rw [← mul_assoc (ι g⁻¹) (ι g), hgg, one_mul]
  have hpart : ∀ J, ∀ z ∈ gradedPart ι ψ' J, ι g * z * ι g⁻¹ ∈ gradedPart ι ψ J := by
    intro J z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨k, ⟨hk, hkJ⟩, a, ha, rfl⟩ := hz
      refine AddSubgroup.subset_closure ⟨g * k * g⁻¹, ⟨hg k hk, hψ ⟨k, hk⟩ ▸ hkJ⟩,
        ι g * a * ι g⁻¹, conj_mem_divClosure hker ha, ?_⟩
      rw [map_mul, map_mul, hcan]
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add, add_mul]; exact add_mem hu hv
    | neg u _ hu => rw [mul_neg, neg_mul]; exact neg_mem hu
  have hlow : ∀ {p u : D} {a : ℝ}, IsLow ι ψ' p a u →
      IsLow ι ψ (ι g * p * ι g⁻¹) a (ι g * u * ι g⁻¹) := fun {p u a} h =>
    ⟨hpart _ _ h.1, mul_ne_zero (mul_ne_zero (map_ne_zero_of_group g) h.2.1)
      (map_ne_zero_of_group g⁻¹), by
        have := hpart _ _ h.2.2
        rwa [mul_sub, sub_mul] at this⟩
  have hinv : ∀ z : D, (ι g * z * ι g⁻¹)⁻¹ = ι g * z⁻¹ * ι g⁻¹ := fun z => by
    rw [mul_inv_rev, mul_inv_rev, inv_map_eq g⁻¹, inv_inv, inv_map_eq g, mul_assoc]
  obtain ⟨p, q, u, v, a, b, hp, hq, rfl, hr, rfl⟩ := h
  exact ⟨_, _, _, _, a, b, hlow hp, hlow hq, by rw [hinv, hcan], hr, by rw [hinv, hcan]⟩

theorem val_conj (hι : CosetIndependent ι) {g : Γ} (hg : ∀ h ∈ H', g * h * g⁻¹ ∈ H)
    (hψ : ∀ h : H', ψ'.1 h = ψ.1 ⟨g * h * g⁻¹, hg h h.2⟩) {x : D}
    (hx : x ∈ divClosure ι H') : val ι ψ (ι g * x * ι g⁻¹) = val ι ψ' x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero hι]
  obtain ⟨r, y, h⟩ := exists_isLead hι hx h0
  rw [h.val_eq hι, (h.conj hg hψ).val_eq hι]

end Restrict

open Classical in
/-- The value of a character, extended by zero to the ambient group. -/
noncomputable def charEval (ψ : RealChars H) (g : Γ) : ℝ :=
  if hg : g ∈ H then ψ.1 ⟨g, hg⟩ else 0

theorem charEval_of_mem (ψ : RealChars H) {g : Γ} (hg : g ∈ H) :
    charEval ψ g = ψ.1 ⟨g, hg⟩ :=
  dif_pos hg

theorem continuous_charEval (g : Γ) : Continuous fun ψ : RealChars H => charEval ψ g := by
  by_cases hg : g ∈ H
  · simp only [charEval_of_mem _ hg]
    exact (continuous_apply (⟨g, hg⟩ : H)).comp continuous_subtype_val
  · simp only [charEval, dif_neg hg]
    exact continuous_const

/-- **Dependence on the character.**  A nonzero element has finite expansions of numerator and
denominator over the common kernel, such that for every character the valuation is the difference
of the two least values, and where these are taken once each the leading part is the quotient of
the two terms. -/
theorem exists_expansion (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H)
    (hx0 : x ≠ 0) :
    ∃ (s t : Finset Γ) (_ : s.Nonempty) (_ : t.Nonempty) (a b : Γ → D),
      (∀ g ∈ s, g ∈ H ∧ a g ≠ 0 ∧ a g ∈ divClosure ι (charRadical H)) ∧
      (∀ g ∈ t, g ∈ H ∧ b g ≠ 0 ∧ b g ∈ divClosure ι (charRadical H)) ∧
      (∀ g ∈ s, ∀ g' ∈ s, g⁻¹ * g' ∈ charRadical H → g = g') ∧
      (∀ g ∈ t, ∀ g' ∈ t, g⁻¹ * g' ∈ charRadical H → g = g') ∧
      ∀ (ψ : RealChars H), ∀ g ∈ s, ∀ h ∈ t, (∀ g' ∈ s, charEval ψ g ≤ charEval ψ g') →
        (∀ h' ∈ t, charEval ψ h ≤ charEval ψ h') →
        val ι ψ x = (charEval ψ g - charEval ψ h : ℝ) ∧
        ((∀ g' ∈ s, g' ≠ g → charEval ψ g < charEval ψ g') →
          (∀ h' ∈ t, h' ≠ h → charEval ψ h < charEval ψ h') →
          IsLead ι ψ x (charEval ψ g - charEval ψ h) (ι g * a g * (ι h * b h)⁻¹)) := by
  classical
  obtain ⟨p, hp, q, hq, hq0, rfl⟩ :=
    exists_eq_mul_inv hι (normalisedBy_charRadical H) (commutator_mem_charRadical H) hx
  obtain ⟨s₀, a, hs, ha, hds, hep⟩ := exists_sum_eq hp
  obtain ⟨t₀, b, ht, hb, hdt, heq⟩ := exists_sum_eq hq
  -- terms with zero coefficient are left out
  have hfilter : ∀ (u : Finset Γ) (c : Γ → D) (z : D), ∑ g ∈ u, ι g * c g = z → z ≠ 0 →
      (u.filter fun g => c g ≠ 0).Nonempty ∧
        ∑ g ∈ u.filter (fun g => c g ≠ 0), ι g * c g = z := fun u c z e hz => by
    have h1 : ∑ g ∈ u.filter (fun g => c g ≠ 0), ι g * c g = z :=
      (Finset.sum_filter_of_ne fun g _ h => right_ne_zero_of_mul h).trans e
    refine ⟨?_, h1⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at h1
    exact hz h1.symm
  obtain ⟨hsne, hep⟩ := hfilter s₀ a p hep (left_ne_zero_of_mul hx0)
  obtain ⟨htne, heq⟩ := hfilter t₀ b q heq hq0
  set s := s₀.filter fun g => a g ≠ 0
  set t := t₀.filter fun g => b g ≠ 0
  refine ⟨s, t, hsne, htne, a, b, fun g hg => ?_, fun g hg => ?_, fun g hg g' hg' =>
    hds g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1, fun g hg g' hg' =>
    hdt g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1, ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    exact ⟨hs g h1, h2, ha g h1⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    exact ⟨ht g h1, h2, hb g h1⟩
  intro ψ g hg h hh hgmin hhmin
  -- the lowest part of a sum over distinct cosets of the common kernel
  have hlow : ∀ (u : Finset Γ) (c : Γ → D),
      (∀ k ∈ u, k ∈ H ∧ c k ≠ 0 ∧ c k ∈ divClosure ι (charRadical H)) →
      (∀ k ∈ u, ∀ k' ∈ u, k⁻¹ * k' ∈ charRadical H → k = k') →
      ∀ k ∈ u, (∀ k' ∈ u, charEval ψ k ≤ charEval ψ k') →
      IsLow ι ψ (∑ i ∈ u, ι i * c i) (charEval ψ k)
        (∑ i ∈ u.filter (fun i => charEval ψ i = charEval ψ k), ι i * c i) := by
    intro u c hu hd k hk hmin
    have hterm : ∀ i ∈ u, ∀ J : Set ℝ, charEval ψ i ∈ J → ι i * c i ∈ gradedPart ι ψ J :=
      fun i hi J hiJ => AddSubgroup.subset_closure ⟨i, ⟨(hu i hi).1,
        by rwa [charEval_of_mem ψ (hu i hi).1] at hiJ⟩, c i,
        divClosure_mono (charRadical_le_charKer ψ) (hu i hi).2.2, rfl⟩
    refine ⟨AddSubgroup.sum_mem _ fun i hi => hterm i (Finset.mem_filter.1 hi).1 _
      (Finset.mem_filter.1 hi).2, fun h0 => (hu k hk).2.1 ?_, ?_⟩
    · exact hι (charRadical H) _ c (fun i hi => (hu i (Finset.mem_filter.1 hi).1).2.2)
        (fun i hi i' hi' => hd i (Finset.mem_filter.1 hi).1 i' (Finset.mem_filter.1 hi').1) h0 k
        (Finset.mem_filter.2 ⟨hk, rfl⟩)
    · rw [← Finset.sum_filter_add_sum_filter_not u (fun i => charEval ψ i = charEval ψ k),
        add_sub_cancel_left]
      exact AddSubgroup.sum_mem _ fun i hi => hterm i (Finset.mem_filter.1 hi).1 _
        (lt_of_le_of_ne (hmin i (Finset.mem_filter.1 hi).1) (Ne.symm (Finset.mem_filter.1 hi).2))
  have hls := hlow s a (fun k hk => ⟨hs k (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2,
    ha k (Finset.mem_filter.1 hk).1⟩) (fun k hk k' hk' =>
    hds k (Finset.mem_filter.1 hk).1 k' (Finset.mem_filter.1 hk').1) g hg hgmin
  have hlt := hlow t b (fun k hk => ⟨ht k (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2,
    hb k (Finset.mem_filter.1 hk).1⟩) (fun k hk k' hk' =>
    hdt k (Finset.mem_filter.1 hk).1 k' (Finset.mem_filter.1 hk').1) h hh hhmin
  rw [hep] at hls
  rw [heq] at hlt
  have hlead : IsLead ι ψ (p * q⁻¹) (charEval ψ g - charEval ψ h) _ :=
    ⟨p, q, _, _, _, _, hls, hlt, rfl, rfl, rfl⟩
  refine ⟨hlead.val_eq hι, fun hg' hh' => ?_⟩
  have hone : ∀ (u : Finset Γ) k, k ∈ u → (∀ k' ∈ u, k' ≠ k → charEval ψ k < charEval ψ k') →
      u.filter (fun i => charEval ψ i = charEval ψ k) = {k} := fun u k hk hu => by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi, he⟩ => by_contra fun hne => (hu i hi hne).ne' he, fun e => by rw [e]; exact ⟨hk, rfl⟩⟩
  rwa [hone s g hg hg', hone t h hh hh', Finset.sum_singleton, Finset.sum_singleton] at hlead

/-- The valuation of a fixed nonzero element is a continuous function of the character. -/
theorem exists_continuous_val (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H)
    (hx0 : x ≠ 0) :
    ∃ F : RealChars H → ℝ, Continuous F ∧ ∀ ψ, val ι ψ x = F ψ := by
  obtain ⟨s, t, hs, ht, a, b, -, -, -, -, h⟩ := exists_expansion hι hx hx0
  refine ⟨fun ψ => s.inf' hs (charEval ψ) - t.inf' ht (charEval ψ),
    (Continuous.finset_inf'_apply hs fun g _ => continuous_charEval g).sub
      (Continuous.finset_inf'_apply ht fun g _ => continuous_charEval g), fun ψ => ?_⟩
  obtain ⟨g, hg, hge⟩ := s.exists_mem_eq_inf' hs (charEval ψ)
  obtain ⟨k, hk, hke⟩ := t.exists_mem_eq_inf' ht (charEval ψ)
  rw [(h ψ g hg k hk (fun g' hg' => hge ▸ Finset.inf'_le _ hg')
    (fun k' hk' => hke ▸ Finset.inf'_le _ hk')).1, ← hge, ← hke]

/-- The set of characters where the valuation exceeds a bound is open. -/
theorem isOpen_lt_val (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H) (c : ℝ) :
    IsOpen {ψ : RealChars H | (c : WithTop ℝ) < val ι ψ x} := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero hι]
  obtain ⟨F, hF, hv⟩ := exists_continuous_val hι hx h0
  simpa [hv, Set.preimage] using (isOpen_Ioi (a := c)).preimage hF

end VirtualFibring
