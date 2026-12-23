import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Canon.Lemmas.GroupTheory.AutomaticStructure
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Biautomatic groups through the word length

Paris's survey of the braid groups defines biautomatic groups by the word length of a finite
generating set `S`: there are a regular language `L` of words in the elements of `S` and their
inverses that represents every element, and a constant `c`, such that the beginnings of length `t`
of two words of `L` are at distance at most `c` times the distance of the words, and the same holds
for the language of the inverse words. Here this is compared with the definition of the library.

## Main definitions

* `Group.HasFellowTravellers S L c`: the fellow traveller property of a language `L` of words in
  `S` and the inverses, with the constant `c`.

## Main results

* `Group.isBiautomatic_iff_hasFellowTravellers`: a group is biautomatic exactly when there are such
  a finite generating set, language and constant.
-/

namespace Group

variable {G : Type*} [Group G] {α : Type*}

open FockGoncharov (wordLength)

/-- The fellow traveller property with the constant `c` of a language of words in the generators `S`
and their inverses: the elements represented by the beginnings of length `t` of two words `u` and
`v` are at distance at most `c` times the distance of the elements represented by `u` and `v`
(Paris, Braid groups and Artin groups, p. 26). The distance of `x` and `y` is the word length of
`x⁻¹ * y`. -/
def HasFellowTravellers (S : Set G) (L : Language (S × Bool)) (c : ℕ) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, ∀ t : ℕ,
    wordLength S ((FreeGroup.lift (↑) (FreeGroup.mk (u.take t)))⁻¹ *
        FreeGroup.lift (↑) (FreeGroup.mk (v.take t))) ≤
      c * wordLength S ((FreeGroup.lift (↑) (FreeGroup.mk u))⁻¹ *
        FreeGroup.lift (↑) (FreeGroup.mk v))

/-- The value of a letter or of its formal inverse. -/
def signedLetter (S : Set G) (a : S × Bool) : G :=
  cond a.2 (a.1 : G) (a.1 : G)⁻¹

theorem signedLetter_not {S : Set G} (a : S × Bool) :
    signedLetter S (a.1, !a.2) = (signedLetter S a)⁻¹ := by
  obtain ⟨s, _ | _⟩ := a <;> simp [signedLetter]

theorem lift_mk_eq_prod {S : Set G} (w : List (S × Bool)) :
    FreeGroup.lift (↑) (FreeGroup.mk w) = (w.map (signedLetter S)).prod :=
  FreeGroup.lift_mk

/-- The word length is at most `n` when the element is the value of a word of length at most `n`
in the generators and their inverses. -/
theorem wordLength_le_iff {S : Set G} (hS : Subgroup.closure S = ⊤) {x : G} {n : ℕ} :
    wordLength S x ≤ n ↔
      ∃ r : List (S × Bool), r.length ≤ n ∧ (r.map (signedLetter S)).prod = x := by
  have hword : ∀ l : List G, (∀ y ∈ l, y ∈ S ∨ y⁻¹ ∈ S) →
      ∃ r : List (S × Bool), r.map (signedLetter S) = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons y l ih =>
      intro hl
      obtain ⟨r, hr⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
      rcases hl y List.mem_cons_self with hy | hy
      · exact ⟨(⟨y, hy⟩, true) :: r, by simp [hr, signedLetter]⟩
      · exact ⟨(⟨y⁻¹, hy⟩, false) :: r, by simp [hr, signedLetter]⟩
  constructor
  · intro h
    have hne : {k | ∃ l : List G, l.length = k ∧ (∀ y ∈ l, y ∈ S ∨ y⁻¹ ∈ S) ∧
        l.prod = x}.Nonempty := by
      obtain ⟨l, hl, hlx⟩ := Submonoid.exists_list_of_mem_closure
        (show x ∈ Submonoid.closure (S ∪ S⁻¹) by
          rw [← Subgroup.closure_toSubmonoid, hS]
          exact Submonoid.mem_top x)
      exact ⟨_, l, rfl, fun y hy => by simpa using hl y hy, hlx⟩
    obtain ⟨l, hlen, hl, hlx⟩ := Nat.sInf_mem hne
    obtain ⟨r, rfl⟩ := hword l hl
    exact ⟨r, by rwa [← List.length_map (signedLetter S), hlen], hlx⟩
  · rintro ⟨r, hr, rfl⟩
    refine le_trans (Nat.sInf_le ⟨r.map (signedLetter S), rfl, fun y hy => ?_, rfl⟩)
      ((List.length_map _).trans_le hr)
    obtain ⟨⟨s, _ | _⟩, -, rfl⟩ := List.mem_map.1 hy
    · exact Or.inr (by simp [signedLetter])
    · exact Or.inl s.2

/-- Words of a language with exactly one word for every element stay together in proportion to
the distance of their values, when they do so for neighbouring values. -/
theorem exists_prod_take_mul_eq_of_chain {π : α → G} {K : Language α} {k : ℕ}
    (hsurj : ∀ x : G, ∃ w ∈ K, (w.map π).prod = x)
    (huniq : ∀ w ∈ K, ∀ v ∈ K, (w.map π).prod = (v.map π).prod → w = v)
    (hk : ∀ g ∈ insert (1 : G) (Set.range π), ∀ w ∈ K, ∀ v ∈ K,
      (w.map π).prod * g = (v.map π).prod → ∀ t : ℕ, ∃ r : List α, r.length ≤ k ∧
        ((w.take t).map π).prod * (r.map π).prod = ((v.take t).map π).prod)
    {w v : List α} (hw : w ∈ K) (hv : v ∈ K) (r : List α)
    (hr : (w.map π).prod * (r.map π).prod = (v.map π).prod) (t : ℕ) :
    ∃ s : List α, s.length ≤ k * r.length ∧
      ((w.take t).map π).prod * (s.map π).prod = ((v.take t).map π).prod := by
  induction r generalizing w with
  | nil =>
    obtain rfl := huniq w hw v hv (by simpa using hr)
    exact ⟨[], by simp, by simp⟩
  | cons a r ih =>
    obtain ⟨u, hu, hux⟩ := hsurj ((w.map π).prod * π a)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact exists_word_trans (hk (π a) (Or.inr ⟨a, rfl⟩) w hw u hu hux.symm t)
      (ih hu (by rw [hux, mul_assoc, ← hr, List.map_cons, List.prod_cons]))

/-- An automatic structure with exactly one word for every element has the fellow traveller property
for all large constants. -/
theorem exists_hasFellowTravellers {S : Set G} [Finite S] (hS : Subgroup.closure S = ⊤)
    {K : Language (S × Bool)} (hK : IsAutomaticStructure (signedLetter S) K)
    (huniq : ∀ w ∈ K, ∀ v ∈ K,
      (w.map (signedLetter S)).prod = (v.map (signedLetter S)).prod → w = v) :
    ∃ k : ℕ, ∀ c, k ≤ c → HasFellowTravellers S K c := by
  obtain ⟨-, hsurj, k, hk⟩ := (isAutomaticStructure_iff signedLetter_not).1 hK
  refine ⟨k, fun c hc u hu v hv t => ?_⟩
  simp only [lift_mk_eq_prod]
  obtain ⟨r, hr, hrx⟩ := (wordLength_le_iff hS).1 (le_refl (wordLength S
    ((u.map (signedLetter S)).prod⁻¹ * (v.map (signedLetter S)).prod)))
  obtain ⟨s, hs, hst⟩ := exists_prod_take_mul_eq_of_chain hsurj huniq hk hu hv r
    (eq_inv_mul_iff_mul_eq.1 hrx) t
  exact (wordLength_le_iff hS).2 ⟨s, hs.trans (Nat.mul_le_mul hc hr),
    eq_inv_mul_iff_mul_eq.2 hst⟩

/-- A regular language that represents every element and has the fellow traveller property is an
automatic structure. -/
theorem HasFellowTravellers.isAutomaticStructure {S : Set G} [Finite S]
    (hS : Subgroup.closure S = ⊤) {K : Language (S × Bool)} {c : ℕ} (h : HasFellowTravellers S K c)
    (hK : K.IsRegular) (hsurj : ∀ x : G, ∃ w ∈ K, (w.map (signedLetter S)).prod = x) :
    IsAutomaticStructure (signedLetter S) K := by
  refine (isAutomaticStructure_iff signedLetter_not).2
    ⟨hK, hsurj, c, fun g hg w hw v hv hwv t => ?_⟩
  have hone : wordLength S ((FreeGroup.lift (↑) (FreeGroup.mk w))⁻¹ *
      FreeGroup.lift (↑) (FreeGroup.mk v)) ≤ 1 := by
    rw [lift_mk_eq_prod, lift_mk_eq_prod, ← hwv, inv_mul_cancel_left, wordLength_le_iff hS]
    rcases hg with rfl | ⟨a, rfl⟩
    · exact ⟨[], Nat.zero_le _, rfl⟩
    · exact ⟨[a], le_rfl, by simp⟩
  obtain ⟨r, hr, hrt⟩ := (wordLength_le_iff hS).1 ((h w hw v hv t).trans
    (Nat.mul_le_mul_left c hone))
  exact ⟨r, by simpa using hr, eq_inv_mul_iff_mul_eq.1 hrt⟩

/-- Biautomatic groups through the word length, with the fellow traveller property as a notion. -/
private theorem isBiautomatic_iff_exists : IsBiautomatic G ↔
    ∃ (S : Set G) (L : Language (S × Bool)) (c : ℕ), S.Finite ∧ Subgroup.closure S = ⊤ ∧
      L.IsRegular ∧ (∀ x : G, ∃ w ∈ L, FreeGroup.lift (↑) (FreeGroup.mk w) = x) ∧ 0 < c ∧
        HasFellowTravellers S L c ∧ HasFellowTravellers S (FreeGroup.invRev '' L) c := by
  have hinvRev : ∀ {S : Set G} (L : Language (S × Bool)), (FreeGroup.invRev '' L) =
      inverseLanguage (fun a : S × Bool => (a.1, !a.2)) L := fun L =>
    Set.ext fun u => mem_inverseLanguage.symm
  constructor
  · rintro ⟨m, π, L, h⟩
    have hgen : Subgroup.closure (Set.range π) = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨w, -, rfl⟩ := h.2.2.1 x
      refine Subgroup.list_prod_mem _ fun y hy => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact Subgroup.subset_closure (Set.mem_range_self i)
    obtain ⟨K, huniq, hK, hK'⟩ := h.exists_isAutomaticStructure
      (signedLetter_not (S := Set.range π)) (fun i => (⟨π i, i, rfl⟩, true)) (fun i => rfl) (by
        rintro ⟨⟨_, i, rfl⟩, _ | _⟩
        exacts [h.1 i, ⟨i, rfl⟩])
    obtain ⟨k, hk⟩ := exists_hasFellowTravellers hgen hK huniq
    obtain ⟨k', hk'⟩ := exists_hasFellowTravellers hgen hK' (by
      intro u hu u' hu' huu'
      obtain ⟨w, hw, rfl⟩ := mem_inverseLanguage.1 hu
      obtain ⟨v, hv, rfl⟩ := mem_inverseLanguage.1 hu'
      rw [prod_map_inverse signedLetter_not, prod_map_inverse signedLetter_not, inv_inj] at huu'
      rw [huniq w hw v hv huu'])
    refine ⟨Set.range π, K, k + k' + 1, Set.finite_range π, hgen, hK.1, hK.2.1, Nat.succ_pos _,
      hk _ (by omega), ?_⟩
    rw [hinvRev]
    exact hk' _ (by omega)
  · rintro ⟨S, L, c, hS, hgen, hL, hsurj, -, h, h'⟩
    have := hS.to_subtype
    rw [hinvRev] at h'
    refine isBiautomatic_of_isAutomaticStructure signedLetter_not
      (h.isAutomaticStructure hgen hL hsurj)
      (h'.isAutomaticStructure hgen (isRegular_inverseLanguage hL _) fun x => ?_)
    obtain ⟨w, hw, hwx⟩ := hsurj x⁻¹
    refine ⟨_, mem_inverseLanguage.2 ⟨w, hw, rfl⟩, ?_⟩
    rw [prod_map_inverse signedLetter_not, inv_eq_iff_eq_inv]
    exact hwx

/-- **Biautomatic groups through the word length.** A group is biautomatic exactly when it has a
finite generating set `S`, a regular language `L` of words in `S` and the inverses that represents
every element, and a constant `c > 0` with the fellow traveller property: for two words `u` and `v`
of `L`, or of the language of the inverse words, the elements represented by their beginnings of
length `t` are at distance at most `c` times the distance of those represented by `u` and `v`.  Here
`val w` is the element that the word `w` represents, and the distance of `x` and `y` is the word
length of `x⁻¹ * y`. -/
theorem isBiautomatic_iff_hasFellowTravellers : IsBiautomatic G ↔
    ∃ (S : Set G) (L : Language (S × Bool)) (val : List (S × Bool) → G) (c : ℕ),
      (∀ w, val w = FreeGroup.lift (↑) (FreeGroup.mk w)) ∧ S.Finite ∧ Subgroup.closure S = ⊤ ∧
        L.IsRegular ∧ (∀ x, ∃ w ∈ L, val w = x) ∧ 0 < c ∧
        ∀ K ∈ ({L, FreeGroup.invRev '' L} : Set (Set (List (S × Bool)))), ∀ u ∈ K, ∀ v ∈ K, ∀ t,
          wordLength S ((val (u.take t))⁻¹ * val (v.take t)) ≤
            c * wordLength S ((val u)⁻¹ * val v) := by
  refine isBiautomatic_iff_exists.trans (exists_congr fun S => exists_congr fun L => ?_)
  constructor
  · rintro ⟨c, hS, hgen, hL, hx, hc, h, h'⟩
    exact ⟨_, c, fun _ => rfl, hS, hgen, hL, hx, hc, by rintro K (rfl | rfl); exacts [h, h']⟩
  · rintro ⟨val, c, hval, hS, hgen, hL, hx, hc, h⟩
    obtain rfl : val = fun w => FreeGroup.lift (↑) (FreeGroup.mk w) := funext hval
    exact ⟨c, hS, hgen, hL, hx, hc, h _ (Or.inl rfl), h _ (Or.inr rfl)⟩

end Group
