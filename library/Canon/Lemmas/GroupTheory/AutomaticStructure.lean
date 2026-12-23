import Canon.GroupTheory.Biautomatic
import Canon.Lemmas.Computability.PaddedLanguage
import Mathlib.Computability.NFA
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Group

/-!
# Biautomatic structures through automata

Epstein, Cannon, Holt, Levy, Paterson and Thurston define automatic groups by automata. An
automatic structure is a regular language `L` of words in the generators that represents every
element of the group, such that for every generator `g`, and for `g = 1`, an automaton with two
tapes recognises the pairs `(w, v)` of words of `L` with `w * g = v`. A biautomatic structure asks
the same of multiplication on the left, or of the language of the inverse words. The library
defines biautomatic structures by the fellow traveller property; here the two are compared.

## Main definitions

* `Group.comparisonLanguage π L x y`: the padded pairs `(w, v)` of words of `L` whose values
  satisfy `x * w * y = v`.
* `Group.IsAutomaticStructure π L`: the language `L` is an automatic structure.
* `Group.inverseLanguage ι L`: the formal inverses of the words of `L`.

## Main results

* `Group.isBiautomaticStructure_iff_isRegular`: a language is a biautomatic structure exactly when
  it is an automatic structure and automata recognise multiplication by a generator on the left.
* `Group.isBiautomaticStructure_of_isAutomaticStructure`: if a language and the language of its
  inverse words are automatic structures, then it is a biautomatic structure.
* `Group.isBiautomaticStructure_iff_isAutomaticStructure`: the converse holds when every element
  has finitely many words.
* `Group.isBiautomatic_iff_isAutomaticStructure`: a group is biautomatic exactly when it has a
  language such that the language and its inverse words are automatic structures.
-/

namespace Group

variable {G : Type*} [Group G] {α β : Type*}

/-! ### Definitions -/

/-- The padded pairs `(w, v)` of words of `L` whose values satisfy `x * w * y = v`. -/
def comparisonLanguage (π : α → G) (L : Language α) (x y : G) :
    Language (Option α × Option α) :=
  {p | ∃ w ∈ L, ∃ v ∈ L, x * (w.map π).prod * y = (v.map π).prod ∧
    List.zipWithAll Prod.mk w v = p}

/-- An automatic structure: a regular language `L` of words in the generators that represents every
element, such that automata with two tapes recognise the pairs of words of `L` with the same value
and those whose values differ by a given generator on the right (Epstein et al., Word Processing in
Groups, Definition 2.3.1). -/
def IsAutomaticStructure (π : α → G) (L : Language α) : Prop :=
  L.IsRegular ∧ (∀ x : G, ∃ w ∈ L, (w.map π).prod = x) ∧
    ∀ g ∈ insert (1 : G) (Set.range π), (comparisonLanguage π L 1 g).IsRegular

/-- The language of the formal inverses of the words of `L`, when `ι a` is the letter for the
inverse of the letter `a`. -/
def inverseLanguage (ι : α → α) (L : Language α) : Language α :=
  (Language.map ι L).reverse

theorem mem_inverseLanguage {ι : α → α} {L : Language α} {u : List α} :
    u ∈ inverseLanguage ι L ↔ ∃ w ∈ L, (w.map ι).reverse = u := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, List.reverse_eq_iff.2 h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, List.reverse_eq_iff.1 h⟩

theorem isRegular_inverseLanguage {L : Language α} (h : L.IsRegular) (ι : α → α) :
    (inverseLanguage ι L).IsRegular :=
  (h.map ι).reverse

/-! ### Paths of words -/

theorem prod_map_inverse {π : α → G} {ι : α → α} (hι : ∀ a, π (ι a) = (π a)⁻¹) (w : List α) :
    (((w.map ι).reverse).map π).prod = ((w.map π).prod)⁻¹ := by
  rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun a _ => hι a

/-- The values of the beginnings of a formal inverse. -/
theorem prod_take_inverse {π : α → G} {ι : α → α} (hι : ∀ a, π (ι a) = (π a)⁻¹) (w : List α)
    (t : ℕ) : ((((w.map ι).reverse).take t).map π).prod =
      ((w.map π).prod)⁻¹ * ((w.take (w.length - t)).map π).prod := by
  have h := congrArg (fun u => (u.map π).prod) (List.take_append_drop (w.length - t) w)
  simp only [List.map_append, List.prod_append] at h
  rw [List.take_reverse, List.length_map, ← List.map_drop, prod_map_inverse hι, ← h]
  group

theorem exists_word_trans {π : α → G} {a b : ℕ} {x y z : G}
    (h : ∃ r : List α, r.length ≤ a ∧ x * (r.map π).prod = y)
    (h' : ∃ r : List α, r.length ≤ b ∧ y * (r.map π).prod = z) :
    ∃ r : List α, r.length ≤ a + b ∧ x * (r.map π).prod = z := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := h'
  exact ⟨r ++ s, by rw [List.length_append]; omega, by
    rw [List.map_append, List.prod_append, mul_assoc]⟩

theorem exists_word_symm {π : α → G} {ι : α → α} (hι : ∀ a, π (ι a) = (π a)⁻¹) {a : ℕ} {x y : G}
    (h : ∃ r : List α, r.length ≤ a ∧ x * (r.map π).prod = y) :
    ∃ r : List α, r.length ≤ a ∧ y * (r.map π).prod = x := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨(r.map ι).reverse, by simpa using hr, by rw [prod_map_inverse hι, mul_inv_cancel_right]⟩

theorem finite_setOf_exists_word [Finite α] (π : α → G) (k : ℕ) :
    {d : G | ∃ r : List α, r.length ≤ k ∧ (r.map π).prod = d}.Finite := by
  refine ((List.finite_length_le α k).image fun r => (r.map π).prod).subset ?_
  rintro d ⟨r, hr, rfl⟩
  exact ⟨r, hr, rfl⟩

/-- Two beginnings of a word whose lengths differ by at most `N` are at distance at most `N`. -/
theorem exists_prod_take_mul_eq_prod_take {π : α → G} {ι : α → α} (hι : ∀ a, π (ι a) = (π a)⁻¹)
    (v : List α) {i j N : ℕ} (hij : min i v.length ≤ min j v.length + N)
    (hji : min j v.length ≤ min i v.length + N) :
    ∃ r : List α, r.length ≤ N ∧
      ((v.take i).map π).prod * (r.map π).prod = ((v.take j).map π).prod := by
  wlog h : i ≤ j generalizing i j
  · exact exists_word_symm hι (this hji hij (le_of_not_ge h))
  refine ⟨(v.take j).drop i, by rw [List.length_drop, List.length_take]; omega, ?_⟩
  conv_rhs => rw [← List.take_append_drop i (v.take j)]
  rw [List.take_take, min_eq_left h, List.map_append, List.prod_append]

/-- A word of a language that runs through a loop: its beginnings of length `i < j` have the same
value and the same continuations. The loop can be repeated any number of times. -/
theorem exists_loop {π : α → G} {K : Language α} {v : List α} (hv : v ∈ K) {i j : ℕ} (hij : i < j)
    (hj : j ≤ v.length) (hquot : K.leftQuotient (v.take i) = K.leftQuotient (v.take j))
    (hval : ((v.take i).map π).prod = ((v.take j).map π).prod) (n : ℕ) :
    ∃ u : List α, u.length = i + n * (j - i) ∧ (u.map π).prod = ((v.take i).map π).prod ∧
      u ++ v.drop i ∈ K := by
  set s := (v.take j).drop i with hs
  have hsplit : v.take i ++ s = v.take j := by
    have h := List.take_append_drop i (v.take j)
    rwa [List.take_take, min_eq_left hij.le] at h
  have hlen : s.length = j - i := by
    rw [hs, List.length_drop, List.length_take, min_eq_left hj]
  suffices h : ∃ u : List α, u.length = i + n * (j - i) ∧
      (u.map π).prod = ((v.take i).map π).prod ∧ K.leftQuotient u = K.leftQuotient (v.take i) by
    obtain ⟨u, h₁, h₂, h₃⟩ := h
    refine ⟨u, h₁, h₂, ?_⟩
    rw [← Language.mem_leftQuotient, h₃, Language.mem_leftQuotient, List.take_append_drop]
    exact hv
  induction n with
  | zero => exact ⟨v.take i, by simp [hij.le.trans hj], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u, h₁, h₂, h₃⟩ := ih
    refine ⟨u ++ s, ?_, ?_, ?_⟩
    · rw [List.length_append, h₁, hlen, Nat.succ_mul, add_assoc]
    · rw [List.map_append, List.prod_append, h₂, ← List.prod_append, ← List.map_append, hsplit,
        hval]
    · rw [Language.leftQuotient_append, h₃, ← Language.leftQuotient_append, hsplit, hquot]

/-! ### Automata and fellow travellers -/

/-- If an automaton recognises the pairs of words with `x * w * y = v`, then these words are fellow
travellers: a pair of beginnings can be completed by short words to a pair that is recognised. -/
theorem exists_fellowTraveller_of_isRegular {π : α → G} {ι : α → α} (hι : ∀ a, π (ι a) = (π a)⁻¹)
    {L : Language α} {x y : G} (hy : ∃ r : List α, (r.map π).prod = y)
    (h : (comparisonLanguage π L x y).IsRegular) :
    ∃ k : ℕ, ∀ w ∈ L, ∀ v ∈ L, x * (w.map π).prod * y = (v.map π).prod → ∀ t : ℕ,
      ∃ r : List α, r.length ≤ k ∧
        x * ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod := by
  obtain ⟨u, rfl⟩ := hy
  have hshort : ∀ K ∈ Set.range (comparisonLanguage π L x (u.map π).prod).leftQuotient,
      ∃ n : ℕ, ∀ p ∈ K, ∃ q ∈ K, q.length ≤ n := by
    rintro K -
    by_cases hK : ∃ q, q ∈ K
    · obtain ⟨q, hq⟩ := hK
      exact ⟨q.length, fun _ _ => ⟨q, hq, le_rfl⟩⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ hK⟩
  choose! n hn using hshort
  obtain ⟨N, hN⟩ := (h.finite_range_leftQuotient.image n).bddAbove
  refine ⟨N + u.length + N, fun w hw v hv hwv t => ?_⟩
  obtain ⟨q, ⟨w', hw', v', hv', hwv', heq⟩, hqn⟩ := hn _ ⟨(List.zipWithAll Prod.mk w v).take t, rfl⟩
    ((List.zipWithAll Prod.mk w v).drop t) (by
      rw [Language.mem_leftQuotient, List.take_append_drop]
      exact ⟨w, hw, v, hv, hwv, rfl⟩)
  replace hqn : q.length ≤ N := hqn.trans (hN ⟨_, ⟨_, rfl⟩, rfl⟩)
  set s := ((List.zipWithAll Prod.mk w v).take t).length with hs
  have htake : List.zipWithAll Prod.mk (w'.take s) (v'.take s) =
      List.zipWithAll Prod.mk (w.take t) (v.take t) := by
    rw [← List.take_zipWithAll, heq, List.take_left' hs.symm, List.take_zipWithAll]
  have hdrop : List.zipWithAll Prod.mk (w'.drop s) (v'.drop s) = q := by
    rw [← List.drop_zipWithAll, heq, List.drop_left' hs.symm]
  obtain ⟨h₁, h₂⟩ := List.zipWithAll_mk_injective htake
  have hlen := congrArg List.length hdrop
  rw [List.length_zipWithAll] at hlen
  refine ⟨w'.drop s ++ u ++ ((v'.drop s).map ι).reverse, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_map]
    omega
  · rw [← List.take_append_drop s w', ← List.take_append_drop s v', h₁, h₂] at hwv'
    simp only [List.map_append, List.prod_append] at hwv' ⊢
    rw [prod_map_inverse hι, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← hwv']
    simp only [mul_assoc]

/-- If the words of a regular language with `x * w * y = v` are fellow travellers, then an automaton
recognises them: it remembers how the two words can be continued in the language, which of them has
ended, and the difference of their values, which takes finitely many values. -/
theorem isRegular_comparisonLanguage [Finite α] {π : α → G} {L : Language α} (hL : L.IsRegular)
    {x y : G} {k : ℕ}
    (h : ∀ w ∈ L, ∀ v ∈ L, x * (w.map π).prod * y = (v.map π).prod → ∀ t : ℕ,
      ∃ r : List α, r.length ≤ k ∧
        x * ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod) :
    (comparisonLanguage π L x y).IsRegular := by
  refine Language.IsRegular.of_finite_range_leftQuotient ?_
  let Φ : (Language α × Language α) × G × Prop × Prop → Language (Option α × Option α) :=
    fun s => {q | ∃ w ∈ s.1.1, ∃ v ∈ s.1.2, (w.map π).prod * y = s.2.1 * (v.map π).prod ∧
      (s.2.2.1 → w = []) ∧ (s.2.2.2 → v = []) ∧ List.zipWithAll Prod.mk w v = q}
  have hfin := (((hL.finite_range_leftQuotient.prod hL.finite_range_leftQuotient).prod
    ((finite_setOf_exists_word π k).prod (Set.finite_univ (α := Prop × Prop)))).image Φ).insert 0
  refine hfin.subset ?_
  rintro _ ⟨p, rfl⟩
  by_cases hp : ∃ q, q ∈ (comparisonLanguage π L x y).leftQuotient p
  swap
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.2 fun q hq => hp ⟨q, hq⟩)
  obtain ⟨q₀, w₀, hw₀, v₀, hv₀, hwv₀, heq₀⟩ := hp
  right
  have hsplit : ∀ {w v : List α} {q : List (Option α × Option α)},
      List.zipWithAll Prod.mk w v = p ++ q →
        List.zipWithAll Prod.mk (w.take p.length) (v.take p.length) = p ∧
          List.zipWithAll Prod.mk (w.drop p.length) (v.drop p.length) = q := by
    intro w v q h
    rw [← List.take_zipWithAll, ← List.drop_zipWithAll, h]
    exact ⟨List.take_left, List.drop_left⟩
  obtain ⟨r, hr, hd⟩ := h w₀ hw₀ v₀ hv₀ hwv₀ p.length
  have hp₀ := (hsplit heq₀).1
  set u₁ := w₀.take p.length with hu₁
  set u₂ := v₀.take p.length with hu₂
  have hle₁ : u₁.length ≤ p.length := by rw [hu₁, List.length_take]; omega
  have hle₂ : u₂.length ≤ p.length := by rw [hu₂, List.length_take]; omega
  refine ⟨((L.leftQuotient u₁, L.leftQuotient u₂), (r.map π).prod, u₁.length < p.length,
    u₂.length < p.length), ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ⟨r, hr, rfl⟩, Set.mem_univ _⟩, ?_⟩
  ext q
  constructor
  · rintro ⟨w, hw, v, hv, hwv, hw0, hv0, rfl⟩
    refine ⟨u₁ ++ w, hw, u₂ ++ v, hv, ?_, ?_⟩
    · simp only [List.map_append, List.prod_append]
      rw [← hd, mul_assoc _ _ (v.map π).prod, ← hwv]
      simp only [mul_assoc]
    · have key : ∀ {u z : List α}, u.length ≤ p.length → (u.length < p.length → z = []) →
          (u ++ z).take p.length = u ∧ (u ++ z).drop p.length = z := by
        intro u z hu hz
        rcases hu.lt_or_eq with hlt | heq
        · rw [hz hlt, List.append_nil]
          exact ⟨List.take_of_length_le hu, List.drop_eq_nil_of_le hu⟩
        · exact ⟨List.take_left' heq, List.drop_left' heq⟩
      rw [← List.take_append_drop p.length (List.zipWithAll Prod.mk (u₁ ++ w) (u₂ ++ v)),
        List.take_zipWithAll, List.drop_zipWithAll, (key hle₁ hw0).1, (key hle₁ hw0).2,
        (key hle₂ hv0).1, (key hle₂ hv0).2, hp₀]
  · rintro ⟨w, hw, v, hv, hwv, heq⟩
    obtain ⟨h₁, h₂⟩ := hsplit heq
    obtain ⟨h₃, h₄⟩ := List.zipWithAll_mk_injective (h₁.trans hp₀.symm)
    have hw' : u₁ ++ w.drop p.length = w := by rw [← h₃, List.take_append_drop]
    have hv' : u₂ ++ v.drop p.length = v := by rw [← h₄, List.take_append_drop]
    refine ⟨w.drop p.length, ?_, v.drop p.length, ?_, ?_, fun hlt => ?_, fun hlt => ?_, h₂⟩
    · change u₁ ++ w.drop p.length ∈ L
      rwa [hw']
    · change u₂ ++ v.drop p.length ∈ L
      rwa [hv']
    · rw [← hw', ← hv'] at hwv
      simp only [List.map_append, List.prod_append] at hwv
      rw [← hd] at hwv
      simp only [mul_assoc] at hwv ⊢
      exact mul_left_cancel (mul_left_cancel hwv)
    · have := congrArg List.length h₃
      rw [List.length_take] at this
      exact List.drop_eq_nil_of_le (by simp only at hlt; omega)
    · have := congrArg List.length h₄
      rw [List.length_take] at this
      exact List.drop_eq_nil_of_le (by simp only at hlt; omega)

theorem exists_forall_mem_of_finite {S : Set β} (hS : S.Finite) {P : β → ℕ → Prop}
    (hmono : ∀ b j k, j ≤ k → P b j → P b k) (h : ∀ b ∈ S, ∃ k, P b k) :
    ∃ k, ∀ b ∈ S, P b k := by
  choose! f hf using h
  obtain ⟨N, hN⟩ := (hS.image f).bddAbove
  exact ⟨N, fun b hb => hmono b _ _ (hN ⟨b, hb, rfl⟩) (hf b hb)⟩

/-- A regular language that represents every element is an automatic structure exactly when words
whose values differ by a generator on the right, or not at all, are fellow travellers. -/
theorem isAutomaticStructure_iff [Finite α] {π : α → G} {ι : α → α}
    (hι : ∀ a, π (ι a) = (π a)⁻¹) {L : Language α} : IsAutomaticStructure π L ↔
      L.IsRegular ∧ (∀ x : G, ∃ w ∈ L, (w.map π).prod = x) ∧
        ∃ k : ℕ, ∀ g ∈ insert (1 : G) (Set.range π), ∀ w ∈ L, ∀ v ∈ L,
          (w.map π).prod * g = (v.map π).prod → ∀ t : ℕ, ∃ r : List α, r.length ≤ k ∧
            ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod := by
  refine and_congr_right fun hL => and_congr_right fun hsurj => ⟨fun h => ?_, ?_⟩
  · refine exists_forall_mem_of_finite ((Set.finite_range π).insert 1) (fun g j k hjk h => ?_)
      fun g hg => ?_
    · intro w hw v hv hwv t
      obtain ⟨r, hr, hrt⟩ := h w hw v hv hwv t
      exact ⟨r, hr.trans hjk, hrt⟩
    · obtain ⟨u, -, hu⟩ := hsurj g
      simpa using exists_fellowTraveller_of_isRegular hι ⟨u, hu⟩ (h g hg)
  · rintro ⟨k, hk⟩ g hg
    exact isRegular_comparisonLanguage hL (k := k) (by simpa using hk g hg)

/-- A language is a biautomatic structure exactly when the generators are closed under taking
inverses, the language is an automatic structure, and automata with two tapes recognise the pairs of
its words whose values differ by a given generator on the left. -/
theorem isBiautomaticStructure_iff {m : ℕ} {π : Fin m → G} {L : Language (Fin m)} :
    IsBiautomaticStructure π L ↔ (∀ a, ∃ b, π b = (π a)⁻¹) ∧ IsAutomaticStructure π L ∧
      ∀ g ∈ Set.range π, (comparisonLanguage π L g 1).IsRegular := by
  refine and_congr_right fun hinv => ?_
  choose ι hι using hinv
  rw [isAutomaticStructure_iff hι, and_assoc, and_assoc]
  refine and_congr_right fun hL => and_congr_right fun hsurj => ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, fun g hg w hw v hv => (hk w hw v hv g hg).1⟩, fun g hg => ?_⟩
    exact isRegular_comparisonLanguage hL (k := k) fun w hw v hv hwv =>
      (hk w hw v hv g (Or.inr hg)).2 (by simpa using hwv)
  · rintro ⟨⟨k₁, hk₁⟩, hleft⟩
    obtain ⟨k₂, hk₂⟩ := exists_forall_mem_of_finite (Set.finite_range π)
      (P := fun g k => ∀ w ∈ L, ∀ v ∈ L, g * (w.map π).prod = (v.map π).prod → ∀ t : ℕ,
        ∃ r : List (Fin m), r.length ≤ k ∧
          g * ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod)
      (fun g j k hjk h w hw v hv hwv t => by
        obtain ⟨r, hr, hrt⟩ := h w hw v hv hwv t
        exact ⟨r, hr.trans hjk, hrt⟩)
      (fun g hg => by
        simpa using exists_fellowTraveller_of_isRegular hι ⟨[], rfl⟩ (hleft g hg))
    refine ⟨k₁ + k₂, fun w hw v hv g hg => ⟨fun hwv t => ?_, fun hwv t => ?_⟩⟩
    · obtain ⟨r, hr, hrt⟩ := hk₁ g hg w hw v hv hwv t
      exact ⟨r, hr.trans (Nat.le_add_right _ _), hrt⟩
    · rcases hg with rfl | hg
      · obtain ⟨r, hr, hrt⟩ := hk₁ 1 (Or.inl rfl) w hw v hv (by simpa using hwv) t
        exact ⟨r, hr.trans (Nat.le_add_right _ _), by rwa [one_mul]⟩
      · obtain ⟨r, hr, hrt⟩ := hk₂ g hg w hw v hv hwv t
        exact ⟨r, hr.trans (Nat.le_add_left _ _), hrt⟩

/-- **Biautomatic structures through automata.** A language `L` is a biautomatic structure exactly
when the generators are closed under taking inverses, `L` is regular and represents every element,
and for every generator `g`, and for `g = 1`, the padded pairs of words `w` and `v` of `L` with the
values `w * g = v` form a regular language, and those with `g * w = v` form one, too. -/
theorem isBiautomaticStructure_iff_isRegular {m : ℕ} {π : Fin m → G} {L : Language (Fin m)} :
    IsBiautomaticStructure π L ↔ (∀ a, ∃ b, π b = (π a)⁻¹) ∧ L.IsRegular ∧
      (∀ x, ∃ w ∈ L, (w.map π).prod = x) ∧ ∀ g ∈ insert 1 (Set.range π),
        Language.IsRegular {p | ∃ w ∈ L, ∃ v ∈ L, (w.map π).prod * g = (v.map π).prod ∧
          List.zipWithAll Prod.mk w v = p} ∧
        Language.IsRegular {p | ∃ w ∈ L, ∃ v ∈ L, g * (w.map π).prod = (v.map π).prod ∧
          List.zipWithAll Prod.mk w v = p} := by
  have hr : ∀ g, comparisonLanguage π L 1 g = {p | ∃ w ∈ L, ∃ v ∈ L,
      (w.map π).prod * g = (v.map π).prod ∧ List.zipWithAll Prod.mk w v = p} := fun g => by
    unfold comparisonLanguage
    simp only [one_mul]
    rfl
  have hl : ∀ g, comparisonLanguage π L g 1 = {p | ∃ w ∈ L, ∃ v ∈ L,
      g * (w.map π).prod = (v.map π).prod ∧ List.zipWithAll Prod.mk w v = p} := fun g => by
    unfold comparisonLanguage
    simp only [mul_one]
    rfl
  simp only [← hr, ← hl, isBiautomaticStructure_iff, IsAutomaticStructure, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine ⟨fun h g hg => ⟨h.1 g hg, ?_⟩, fun h => ⟨fun g hg => (h g hg).1, fun g hg =>
    (h g (Or.inr hg)).2⟩⟩
  rcases hg with rfl | hg
  exacts [h.1 1 (Or.inl rfl), h.2 g hg]

/-! ### Inverse words -/

/-- If `g * w = v` and the two words stay together from the beginning, after a translation of the
first one by `g`, then their inverse words stay together too, as long as the lengths of the words
are nearly the same. -/
theorem exists_prod_take_inverse_mul_eq {π : α → G} {ι : α → α} (hι : ∀ a, π (ι a) = (π a)⁻¹)
    {w v : List α} {g : G} {k N : ℕ} (hwv : g * (w.map π).prod = (v.map π).prod)
    (hle : v.length ≤ w.length + N) (hge : w.length ≤ v.length + N)
    (h : ∀ t : ℕ, ∃ r : List α, r.length ≤ k ∧
      g * ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod) (t : ℕ) :
    ∃ r : List α, r.length ≤ k + N ∧
      ((((w.map ι).reverse).take t).map π).prod * (r.map π).prod =
        ((((v.map ι).reverse).take t).map π).prod := by
  obtain ⟨r, hr, hrt⟩ := exists_word_trans (h (w.length - t))
    (exists_prod_take_mul_eq_prod_take hι v (j := v.length - t) (N := N) (by omega) (by omega))
  refine ⟨r, hr, ?_⟩
  rw [prod_take_inverse hι, prod_take_inverse hι, ← hrt, ← hwv]
  group

/-- The inverse words of `w` and `v` stay together; here it is read off for the words themselves. -/
theorem exists_mul_prod_take_sub_mul_eq {π : α → G} {ι : α → α} (hι : ∀ a, π (ι a) = (π a)⁻¹)
    {w v : List α} {g : G} {k : ℕ} (hwv : g * (w.map π).prod = (v.map π).prod)
    (h : ∀ t : ℕ, ∃ r : List α, r.length ≤ k ∧
      ((((w.map ι).reverse).take t).map π).prod * (r.map π).prod =
        ((((v.map ι).reverse).take t).map π).prod) (t : ℕ) :
    ∃ r : List α, r.length ≤ k ∧
      g * ((w.take (w.length - t)).map π).prod * (r.map π).prod =
        ((v.take (v.length - t)).map π).prod := by
  obtain ⟨r, hr, hrt⟩ := h t
  rw [prod_take_inverse hι, prod_take_inverse hι, mul_assoc, inv_mul_eq_iff_eq_mul, ← hwv] at hrt
  refine ⟨r, hr, ?_⟩
  rw [mul_assoc, hrt]
  group

/-- The two-sided fellow traveller property with the constant `k`, for any alphabet; for a regular
language that represents every element, it is what makes a biautomatic structure. -/
def IsTwoSidedFellow (π : α → G) (L : Language α) (k : ℕ) : Prop :=
  ∀ w ∈ L, ∀ v ∈ L, ∀ g ∈ insert (1 : G) (Set.range π),
    ((w.map π).prod * g = (v.map π).prod → ∀ t : ℕ, ∃ r : List α, r.length ≤ k ∧
      ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod) ∧
    (g * (w.map π).prod = (v.map π).prod → ∀ t : ℕ, ∃ r : List α, r.length ≤ k ∧
      g * ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod)

theorem IsTwoSidedFellow.map {π : α → G} {L : Language α} {k : ℕ} (h : IsTwoSidedFellow π L k)
    {π' : β → G} (f : α → β) (hf : ∀ a, π' (f a) = π a) (hr : ∀ b, ∃ a, π a = π' b) :
    IsTwoSidedFellow π' (Language.map f L) k := by
  have hprod : ∀ w : List α, ((w.map f).map π').prod = (w.map π).prod := fun w => by
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => hf a)
  rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ g hg
  have hg' : g ∈ insert (1 : G) (Set.range π) := by
    rcases hg with rfl | ⟨b, rfl⟩
    exacts [Or.inl rfl, Or.inr (hr b)]
  obtain ⟨h₁, h₂⟩ := h w hw v hv g hg'
  simp only [← List.map_take, hprod]
  constructor
  · intro hwv t
    obtain ⟨r, hr, hrt⟩ := h₁ hwv t
    exact ⟨r.map f, by rwa [List.length_map], by rw [hprod, hrt]⟩
  · intro hwv t
    obtain ⟨r, hr, hrt⟩ := h₂ hwv t
    exact ⟨r.map f, by rwa [List.length_map], by rw [hprod, hrt]⟩

/-- When a language and the language of its inverse words are automatic structures, the language has
the two-sided fellow traveller property. Words of nearly the same length stay together because their
inverse words do. If one word is much longer, it begins with a long path near one point, hence with
a loop that can be repeated; then both words stay near one point all the time. -/
theorem exists_isTwoSidedFellow [Finite α] {π : α → G} {ι : α → α}
    (hι : ∀ a, π (ι a) = (π a)⁻¹) {L : Language α} (h : IsAutomaticStructure π L)
    (h' : IsAutomaticStructure π (inverseLanguage ι L)) : ∃ k, IsTwoSidedFellow π L k := by
  have hgen : ∀ g ∈ insert (1 : G) (Set.range π), g⁻¹ ∈ insert (1 : G) (Set.range π) := by
    rintro g (rfl | ⟨a, rfl⟩)
    exacts [Or.inl inv_one, Or.inr ⟨ι a, hι a⟩]
  obtain ⟨hL, -, k₁, hk₁⟩ := (isAutomaticStructure_iff hι).1 h
  obtain ⟨-, -, k₂, hk₂⟩ := (isAutomaticStructure_iff hι).1 h'
  have hcard := hL.finite_range_leftQuotient.prod (finite_setOf_exists_word π k₂)
  set N := hcard.toFinset.card with hN
  have key : ∀ w ∈ L, ∀ v ∈ L, ∀ g ∈ insert (1 : G) (Set.range π),
      g * (w.map π).prod = (v.map π).prod → w.length ≤ v.length → ∀ t : ℕ,
        ∃ r : List α, r.length ≤ k₂ + (k₁ + N) + (k₁ + N) ∧
          g * ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod := by
    intro w hw v hv g hg hwv hle t
    have hnear := exists_mul_prod_take_sub_mul_eq hι hwv (hk₂ g⁻¹ (hgen g hg) _
      (mem_inverseLanguage.2 ⟨w, hw, rfl⟩) _ (mem_inverseLanguage.2 ⟨v, hv, rfl⟩)
      (by rw [prod_map_inverse hι, prod_map_inverse hι, ← hwv, mul_inv_rev]))
    have hfar := hnear (w.length - t)
    have hw : w.take (w.length - (w.length - t)) = w.take t := by
      rcases le_total t w.length with h | h
      · rw [Nat.sub_sub_self h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero, List.take_length, List.take_of_length_le h]
    rw [hw] at hfar
    rcases le_total v.length (w.length + N) with hD | hD
    · obtain ⟨r, hr, hrt⟩ := exists_word_trans hfar
        (exists_prod_take_mul_eq_prod_take hι v (j := t) (N := N) (by omega) (by omega))
      exact ⟨r, by omega, hrt⟩
    have hstart : ∀ j ≤ N, ∃ r : List α, r.length ≤ k₂ ∧
        g * (r.map π).prod = ((v.take j).map π).prod := by
      intro j hj
      obtain ⟨r, hr, hrs⟩ := hnear (v.length - j)
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_sub_self (by omega)] at hrs
      exact ⟨r, hr, by simpa using hrs⟩
    choose! R hR hRv using hstart
    obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := hcard.toFinset) (by rw [Finset.card_range]; omega)
      (f := fun t => (L.leftQuotient (v.take t), ((R t).map π).prod)) (fun t ht => by
        rw [hcard.coe_toFinset]
        exact ⟨⟨_, rfl⟩, R t, hR t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)), rfl⟩)
    wlog hij' : i < j generalizing i j
    · exact this j hj i hi hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hij') hij.symm)
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hval : ((v.take i).map π).prod = ((v.take j).map π).prod := by
      rw [← hRv i hi, ← hRv j hj, h2]
    have hstay : ∀ t : ℕ, ∃ r : List α, r.length ≤ k₁ + N ∧
        ((v.take i).map π).prod * (r.map π).prod = ((v.take t).map π).prod := by
      intro t
      obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_loop hv hij' (by omega) h1 hval ((t - i) / (j - i))
      have hloop := hk₁ 1 (Or.inl rfl) _ hu₃ v hv (by
        rw [mul_one, List.map_append, List.prod_append, hu₂, ← List.prod_append, ← List.map_append,
          List.take_append_drop]) u.length
      rw [List.take_left, hu₂] at hloop
      have hdiv := Nat.div_add_mod' (t - i) (j - i)
      have hmod := Nat.mod_lt (t - i) (Nat.sub_pos_of_lt hij')
      exact exists_word_trans hloop (exists_prod_take_mul_eq_prod_take hι v (by omega) (by omega))
    exact exists_word_trans (exists_word_trans hfar (exists_word_symm hι (hstay _))) (hstay t)
  refine ⟨k₁ + (k₂ + (k₁ + N) + (k₁ + N)), fun w hw v hv g hg =>
    ⟨fun hwv t => ?_, fun hwv t => ?_⟩⟩
  · obtain ⟨r, hr, hrt⟩ := hk₁ g hg w hw v hv hwv t
    exact ⟨r, hr.trans (Nat.le_add_right _ _), hrt⟩
  · rcases le_total w.length v.length with hle | hle
    · obtain ⟨r, hr, hrt⟩ := key w hw v hv g hg hwv hle t
      exact ⟨r, hr.trans (Nat.le_add_left _ _), hrt⟩
    · obtain ⟨r, hr, hrt⟩ := exists_word_symm hι (key v hv w hw g⁻¹ (hgen g hg)
        (by rw [← hwv, inv_mul_cancel_left]) hle t)
      refine ⟨r, hr.trans (Nat.le_add_left _ _), ?_⟩
      rw [mul_assoc, hrt, mul_inv_cancel_left]

/-- If a language and the language of its inverse words are automatic structures, then the language
is a biautomatic structure. -/
theorem isBiautomaticStructure_of_isAutomaticStructure {m : ℕ} {π : Fin m → G}
    {ι : Fin m → Fin m} (hι : ∀ a, π (ι a) = (π a)⁻¹) {L : Language (Fin m)}
    (h : IsAutomaticStructure π L) (h' : IsAutomaticStructure π (inverseLanguage ι L)) :
    IsBiautomaticStructure π L :=
  ⟨fun a => ⟨ι a, hι a⟩, h.1, h.2.1, exists_isTwoSidedFellow hι h h'⟩

/-- In a regular language with finitely many words for every value, fellow travellers have nearly
the same length: otherwise the longer word would run through a loop that can be repeated. -/
theorem exists_length_le_add [Finite α] {π : α → G} {K : Language α} (hK : K.IsRegular)
    (hfin : ∀ x : G, {w | w ∈ K ∧ (w.map π).prod = x}.Finite) (k : ℕ) :
    ∃ N : ℕ, ∀ (x : G) (w v : List α), v ∈ K →
      (∀ t : ℕ, ∃ r : List α, r.length ≤ k ∧
        x * ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod) →
      v.length ≤ w.length + N := by
  have hcard := hK.finite_range_leftQuotient.prod (finite_setOf_exists_word π k)
  refine ⟨hcard.toFinset.card, fun x w v hv h => ?_⟩
  by_contra! hlt
  choose r hr hrv using h
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Icc w.length v.length) (t := hcard.toFinset) (by rw [Nat.card_Icc]; omega)
    (f := fun t => (K.leftQuotient (v.take t), ((r t).map π).prod)) (fun t _ => by
      rw [hcard.coe_toFinset]
      exact ⟨⟨_, rfl⟩, r t, hr t, rfl⟩)
  wlog hij' : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hij') hij.symm)
  rw [Finset.mem_Icc] at hi hj
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  have hval : ((v.take i).map π).prod = ((v.take j).map π).prod := by
    rw [← hrv i, ← hrv j, h2, List.take_of_length_le hi.1, List.take_of_length_le hj.1]
  choose u hu₁ hu₂ hu₃ using exists_loop hv hij' hj.2 h1 hval
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => u n ++ v.drop i) ?_
    (fun n => ?_) (hfin (v.map π).prod)
  · intro a b hab
    have hlen := congrArg List.length hab
    simp only [List.length_append, hu₁] at hlen
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hij') (by omega)
  · refine ⟨hu₃ n, ?_⟩
    rw [List.map_append, List.prod_append, hu₂, ← List.prod_append, ← List.map_append,
      List.take_append_drop]

/-- A regular language with the two-sided fellow traveller property that represents every element,
with finitely many words each, is an automatic structure, and so is the language of its inverse
words. -/
theorem IsTwoSidedFellow.isAutomaticStructure [Finite α] {π : α → G} {ι : α → α}
    (hι : ∀ a, π (ι a) = (π a)⁻¹) {L : Language α} {k : ℕ} (h : IsTwoSidedFellow π L k)
    (hL : L.IsRegular) (hsurj : ∀ x : G, ∃ w ∈ L, (w.map π).prod = x)
    (hfin : ∀ x : G, {w | w ∈ L ∧ (w.map π).prod = x}.Finite) :
    IsAutomaticStructure π L ∧ IsAutomaticStructure π (inverseLanguage ι L) := by
  have hgen : ∀ g ∈ insert (1 : G) (Set.range π), g⁻¹ ∈ insert (1 : G) (Set.range π) := by
    rintro g (rfl | ⟨a, rfl⟩)
    exacts [Or.inl inv_one, Or.inr ⟨ι a, hι a⟩]
  obtain ⟨N, hN⟩ := exists_length_le_add hL hfin k
  refine ⟨(isAutomaticStructure_iff hι).2
    ⟨hL, hsurj, k, fun g hg w hw v hv => (h w hw v hv g hg).1⟩, (isAutomaticStructure_iff hι).2
      ⟨isRegular_inverseLanguage hL ι, fun x => ?_, k + N, fun g hg u hu u' hu' huu' => ?_⟩⟩
  · obtain ⟨w, hw, hwx⟩ := hsurj x⁻¹
    exact ⟨_, mem_inverseLanguage.2 ⟨w, hw, rfl⟩, by rw [prod_map_inverse hι, hwx, inv_inv]⟩
  · obtain ⟨w, hw, rfl⟩ := mem_inverseLanguage.1 hu
    obtain ⟨v, hv, rfl⟩ := mem_inverseLanguage.1 hu'
    rw [prod_map_inverse hι, prod_map_inverse hι] at huu'
    have hwv : g⁻¹ * (w.map π).prod = (v.map π).prod := by
      rw [← inv_inj, ← huu']
      group
    have h₁ := (h w hw v hv g⁻¹ (hgen g hg)).2 hwv
    have h₂ := (h v hv w hw g hg).2 (by rw [← hwv, mul_inv_cancel_left])
    exact exists_prod_take_inverse_mul_eq hι hwv (hN _ w v hv h₁) (hN _ v w hw h₂) h₁

/-- **Biautomatic structures through inverse words.** A language with finitely many words for every
element is a biautomatic structure exactly when it is an automatic structure and the language of its
inverse words is one, too. -/
theorem isBiautomaticStructure_iff_isAutomaticStructure {m : ℕ} {π : Fin m → G}
    {ι : Fin m → Fin m} (hι : ∀ a, π (ι a) = (π a)⁻¹) {L : Language (Fin m)}
    (hfin : ∀ x : G, {w | w ∈ L ∧ (w.map π).prod = x}.Finite) :
    IsBiautomaticStructure π L ↔
      IsAutomaticStructure π L ∧ IsAutomaticStructure π (inverseLanguage ι L) :=
  ⟨fun ⟨_, hL, hsurj, _, hk⟩ => IsTwoSidedFellow.isAutomaticStructure hι hk hL hsurj hfin,
    fun h => isBiautomaticStructure_of_isAutomaticStructure hι h.1 h.2⟩

/-! ### Biautomatic groups -/

/-- An automatic structure contains a regular language with exactly one word for every element: the
words that come first in the shortlex order. -/
theorem exists_unique_sublanguage [Finite α] {π : α → G} {L : Language α} (hL : L.IsRegular)
    (hR : (comparisonLanguage π L 1 1).IsRegular) :
    ∃ K : Language α, K ≤ L ∧ K.IsRegular ∧
      (∀ w ∈ K, ∀ v ∈ K, (w.map π).prod = (v.map π).prod → w = v) ∧
      ∀ w ∈ L, ∃ v ∈ K, (v.map π).prod = (w.map π).prod := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let _ : LinearOrder α := LinearOrder.lift' e e.injective
  let bad : Language α := {w | w.map some ∈
    Language.map Prod.fst (comparisonLanguage π L 1 1 ⊓ (Language.shortlexDFA α).accepts)}
  have hbad : bad.IsRegular := by
    have h1 : (Language.shortlexDFA α).accepts.IsRegular := ⟨_, inferInstance, _, rfl⟩
    obtain ⟨σ, hσ, M, hM⟩ := (hR.inf h1).map Prod.fst
    refine ⟨σ, hσ, M.comap some, ?_⟩
    rw [DFA.accepts_comap, hM]
    rfl
  have hmem : ∀ w : List α, w ∈ bad ↔
      w ∈ L ∧ ∃ v ∈ L, (w.map π).prod = (v.map π).prod ∧ List.Shortlex (· < ·) v w := by
    intro w
    constructor
    · rintro ⟨p, ⟨⟨w', hw', v, hv, hwv, rfl⟩, hacc⟩, heq⟩
      have hlt := (Language.zipWithAll_mem_accepts_shortlexDFA w' v).1 hacc
      have hle : v.length ≤ w'.length := by
        rcases List.shortlex_def.1 hlt with h | h
        exacts [h.le, h.1.le]
      obtain rfl : w' = w := List.map_injective_iff.2 (Option.some_injective α)
        ((List.map_fst_zipWithAll hle).symm.trans heq)
      exact ⟨hw', v, hv, by simpa using hwv, hlt⟩
    · rintro ⟨hw, v, hv, hwv, hlt⟩
      have hle : v.length ≤ w.length := by
        rcases List.shortlex_def.1 hlt with h | h
        exacts [h.le, h.1.le]
      exact ⟨List.zipWithAll Prod.mk w v, ⟨⟨w, hw, v, hv, by simpa using hwv, rfl⟩,
        (Language.zipWithAll_mem_accepts_shortlexDFA w v).2 hlt⟩, List.map_fst_zipWithAll hle⟩
  refine ⟨L ⊓ badᶜ, inf_le_left, hL.inf hbad.compl, ?_, ?_⟩
  · rintro w ⟨hw, hwb⟩ v ⟨hv, hvb⟩ hwv
    have h1 : ¬List.Shortlex (· < ·) v w := fun h => hwb ((hmem w).2 ⟨hw, v, hv, hwv, h⟩)
    have h2 : ¬List.Shortlex (· < ·) w v := fun h => hvb ((hmem v).2 ⟨hv, w, hw, hwv.symm, h⟩)
    exact Std.Trichotomous.trichotomous _ _ h2 h1
  · intro w hw
    have hwf : WellFounded (List.Shortlex ((· < ·) : α → α → Prop)) :=
      List.Shortlex.wf wellFounded_lt
    obtain ⟨v, ⟨hv, hvw⟩, hmin⟩ := hwf.has_min {v | v ∈ L ∧ (v.map π).prod = (w.map π).prod}
      ⟨w, hw, rfl⟩
    refine ⟨v, ⟨hv, fun hvb => ?_⟩, hvw⟩
    obtain ⟨-, u, hu, huv, hlt⟩ := (hmem v).1 hvb
    exact hmin u ⟨hu, huv.symm.trans hvw⟩ hlt

/-- A biautomatic structure gives, over every alphabet with formal inverses that has a letter for
each of its generators and no others, an automatic structure with exactly one word for every element
such that the inverse words form an automatic structure, too. -/
theorem IsBiautomaticStructure.exists_isAutomaticStructure {m : ℕ} {π : Fin m → G}
    {L : Language (Fin m)} (h : IsBiautomaticStructure π L) [Finite β] {π' : β → G} {ι : β → β}
    (hι : ∀ b, π' (ι b) = (π' b)⁻¹) (f : Fin m → β) (hf : ∀ a, π' (f a) = π a)
    (hr : ∀ b, ∃ a, π a = π' b) :
    ∃ K : Language β, (∀ w ∈ K, ∀ v ∈ K, (w.map π').prod = (v.map π').prod → w = v) ∧
      IsAutomaticStructure π' K ∧ IsAutomaticStructure π' (inverseLanguage ι K) := by
  obtain ⟨-, ⟨hL, hsurj, haut⟩, -⟩ := isBiautomaticStructure_iff.1 h
  obtain ⟨-, -, -, k, hk⟩ := h
  obtain ⟨K, hKL, hK, huniq, hKsurj⟩ := exists_unique_sublanguage hL (haut 1 (Or.inl rfl))
  have hprod : ∀ w : List (Fin m), ((w.map f).map π').prod = (w.map π).prod := fun w => by
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => hf a)
  have huniq' : ∀ w ∈ Language.map f K, ∀ v ∈ Language.map f K,
      (w.map π').prod = (v.map π').prod → w = v := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩ hwv
    rw [hprod, hprod] at hwv
    rw [huniq w hw v hv hwv]
  refine ⟨Language.map f K, huniq', IsTwoSidedFellow.isAutomaticStructure hι
    (IsTwoSidedFellow.map (fun w hw v hv => hk w (hKL hw) v (hKL hv)) f hf hr) (hK.map f)
    (fun x => ?_) fun x => Set.Subsingleton.finite fun w hw v hv =>
      huniq' w hw.1 v hv.1 (hw.2.trans hv.2.symm)⟩
  obtain ⟨w, hw, hwx⟩ := hsurj x
  obtain ⟨v, hv, hvw⟩ := hKsurj w hw
  exact ⟨_, ⟨v, hv, rfl⟩, by rw [hprod, hvw, hwx]⟩

/-- A group is biautomatic if it has, over some finite alphabet with formal inverses, an automatic
structure such that the inverse words form an automatic structure, too. -/
theorem isBiautomatic_of_isAutomaticStructure [Finite α] {π : α → G} {ι : α → α}
    (hι : ∀ a, π (ι a) = (π a)⁻¹) {L : Language α} (h : IsAutomaticStructure π L)
    (h' : IsAutomaticStructure π (inverseLanguage ι L)) : IsBiautomatic G := by
  obtain ⟨k, hk⟩ := exists_isTwoSidedFellow hι h h'
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨m, fun i => π (e.symm i), Language.map e L, fun i => ⟨e (ι (e.symm i)), ?_⟩, h.1.map e,
    fun x => ?_, k, hk.map e (fun a => ?_) fun i => ⟨_, rfl⟩⟩
  · beta_reduce
    rw [Equiv.symm_apply_apply, hι]
  · obtain ⟨w, hw, hwx⟩ := h.2.1 x
    refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
    rw [← hwx, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => by simp)
  · rw [Equiv.symm_apply_apply]

/-- **Biautomatic groups through automata.** A group is biautomatic exactly when it has, over some
finite alphabet with formal inverses, an automatic structure such that the inverse words form an
automatic structure, too. -/
theorem isBiautomatic_iff_isAutomaticStructure : IsBiautomatic G ↔
    ∃ (α : Type) (_ : Finite α) (π : α → G) (ι : α → α) (L : Language α), ι.Involutive ∧
      (∀ a, π (ι a) = (π a)⁻¹) ∧ IsAutomaticStructure π L ∧
        IsAutomaticStructure π (inverseLanguage ι L) := by
  constructor
  · rintro ⟨m, π, L, h⟩
    have hι : ∀ a : Fin m × Bool,
        cond (!a.2) (π a.1) (π a.1)⁻¹ = (cond a.2 (π a.1) (π a.1)⁻¹)⁻¹ := by
      rintro ⟨i, _ | _⟩ <;> simp
    obtain ⟨K, -, hK, hK'⟩ := h.exists_isAutomaticStructure (β := Fin m × Bool)
      (π' := fun a => cond a.2 (π a.1) (π a.1)⁻¹) (ι := fun a => (a.1, !a.2)) hι
      (fun i => (i, true)) (fun i => rfl) (by
        rintro ⟨i, _ | _⟩
        exacts [h.1 i, ⟨i, rfl⟩])
    exact ⟨Fin m × Bool, inferInstance, _, _, K, fun a => by simp, hι, hK, hK'⟩
  · rintro ⟨α, _, π, ι, L, -, hι, h, h'⟩
    exact isBiautomatic_of_isAutomaticStructure hι h h'

end Group
