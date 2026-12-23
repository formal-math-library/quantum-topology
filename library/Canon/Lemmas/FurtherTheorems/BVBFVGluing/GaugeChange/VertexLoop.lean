/-
Unimodularity for the fields at one of two collapsing vertices.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.GraphSums
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairBracket

/-!
# A conjugate pair at one vertex

The fields of a monomial are spread over places of a word.  If two letters of the word are a
conjugate pair, summed over its components, the monomials at places with both letters cancel for a
unimodular interaction, also next to the coefficient of another vertex.

## Main definitions

* `FurtherTheorems.BVBFVGluing.Spread`: a monomial with its fields at places of a word.
* `FurtherTheorems.BVBFVGluing.withPair`: the word with a conjugate pair.

## Main results

* `FurtherTheorems.BVBFVGluing.sum_blockSign_eq_zero`: **the pair at one vertex contributes zero.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {ι : Type} {V : Interaction n M ι} {N : ℕ}

variable (V N) in
/-- A monomial with its fields at places of a word. -/
abbrev Spread : Type :=
  Σ t : V.Monomial, Fin (V.arity t) → Fin N

/-- The fields of the monomial are the letters of the word at the places `L`. -/
def IsSpread (w : Fin N → ι ⊕ ι) (L : Finset (Fin N)) (a : Spread V N) : Prop :=
  Enumerates a.2 (· ∈ L) ∧ ∀ p, V.field a.1 p = w (a.2 p)

/-- The word with a conjugate pair at two places. -/
def withPair (w : Fin N → ι ⊕ ι) (c c' : Fin N) (i : ι) : Fin N → ι ⊕ ι :=
  update (update w c (Sum.inl i)) c' (Sum.inr i)

/-- The coefficient and the places of the fields. -/
def spreadItems (a : Spread V N) : List (Option (Fin N)) :=
  none :: (List.finRange (V.arity a.1)).map fun p => some (a.2 p)

/-- The degrees of the coefficient and of the fields. -/
def itemDegrees (n : ℕ) (w : Fin N → ι ⊕ ι) (L : Finset (Fin N)) (o : Option (Fin N)) : ℤ :=
  o.elim ((n : ℤ) + 1 - ∑ c ∈ L, fieldDegree n (w c)) fun c => fieldDegree n (w c)

/-- The degrees do not depend on the component of the pair. -/
theorem fieldDegree_withPair (w : Fin N → ι ⊕ ι) (c c' d : Fin N) (i j : ι) :
    fieldDegree n (withPair w c c' i d) = fieldDegree n (withPair w c c' j d) := by
  rw [withPair, withPair]
  by_cases h' : d = c'
  · subst h'; simp [fieldDegree]
  by_cases h : d = c
  · subst h; simp [update_of_ne h', fieldDegree]
  · simp [update_of_ne h', update_of_ne h]

/-- The degree of the coefficient is determined by the places. -/
theorem IsSpread.coeffDegree_eq {w : Fin N → ι ⊕ ι} {L : Finset (Fin N)} {a : Spread V N}
    (ha : IsSpread w L a) :
    (V.coeffDegree a.1 : ℤ) = (n : ℤ) + 1 - ∑ c ∈ L, fieldDegree n (w c) := by
  have h := V.degree_eq a.1
  have hs : ∑ c ∈ L, fieldDegree n (w c) = ∑ p, fieldDegree n (V.field a.1 p) := by
    symm
    refine Finset.sum_nbij a.2 (fun p _ => (ha.1.2 _).2 ⟨p, rfl⟩) ha.1.1.injOn
      (fun c hc => ?_) fun p _ => by rw [ha.2 p]
    obtain ⟨p, rfl⟩ := (ha.1.2 c).1 hc
    exact ⟨p, by simp, rfl⟩
  omega

/-- Two monomials at the same places have the same items up to order. -/
theorem IsSpread.perm {w w' : Fin N → ι ⊕ ι} {L : Finset (Fin N)} {a a' : Spread V N}
    (ha : IsSpread w L a) (ha' : IsSpread w' L a') : (spreadItems a).Perm (spreadItems a') := by
  refine List.Perm.cons _ ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun o => ?_)
  · exact (List.nodup_finRange _).map ((Option.some_injective _).comp ha.1.1)
  · exact (List.nodup_finRange _).map ((Option.some_injective _).comp ha'.1.1)
  · simp only [List.mem_map, List.mem_finRange, true_and]
    constructor <;> rintro ⟨p, rfl⟩
    · obtain ⟨p', h⟩ := (ha'.1.2 _).1 ((ha.1.2 _).2 ⟨p, rfl⟩)
      exact ⟨p', congrArg some h⟩
    · obtain ⟨p', h⟩ := (ha.1.2 _).1 ((ha'.1.2 _).2 ⟨p, rfl⟩)
      exact ⟨p', congrArg some h⟩

theorem IsSpread.nodup {w : Fin N → ι ⊕ ι} {L : Finset (Fin N)} {a : Spread V N}
    (ha : IsSpread w L a) : (spreadItems a).Nodup :=
  List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map ((Option.some_injective _).comp ha.1.1)⟩

/-- The block of a vertex. -/
theorem IsSpread.termList_eq {w : Fin N → ι ⊕ ι} {L : Finset (Fin N)} {a : Spread V N}
    (ha : IsSpread w L a) (k : ℕ) (K : Fin N → ℕ) :
    V.termList a.1 k (fun p => K (a.2 p)) =
      keyed (itemDegrees n w L) (fun o => o.elim k K) (spreadItems a) := by
  rw [Interaction.termList, spreadItems, keyed, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (Prod.ext ha.coeffDegree_eq rfl) (List.map_congr_left fun p _ => ?_)
  exact Prod.ext (congrArg (fieldDegree n) (ha.2 p)) rfl


/-- The degrees of the items do not depend on the component of the pair. -/
theorem itemDegrees_withPair (w : Fin N → ι ⊕ ι) (c c' : Fin N) (L : Finset (Fin N)) (i j : ι) :
    itemDegrees n (withPair w c c' i) L = itemDegrees n (withPair w c c' j) L := by
  funext o
  rcases o with _ | d
  · exact congrArg (fun s : ℤ => (n : ℤ) + 1 - s)
      (Finset.sum_congr rfl fun d _ => fieldDegree_withPair w c c' d i j)
  · exact fieldDegree_withPair w c c' d i j

/-- The order of a loop at `c` and `c'`: the loop, the coefficient, the other fields. -/
def loopOrder (c c' : Fin N) (o : Option (Fin N)) : ℕ :=
  o.elim 2 fun d => if d = c then 0 else if d = c' then 1 else 3 + d.1

theorem loopOrder_injective {c c' : Fin N} (hne : c ≠ c') : Injective (loopOrder c c') := by
  have h : ∀ d : Fin N, (d = c ∧ loopOrder c c' (some d) = 0) ∨
      (d = c' ∧ loopOrder c c' (some d) = 1) ∨ loopOrder c c' (some d) = 3 + d.1 := fun d => by
    by_cases h1 : d = c
    · exact Or.inl ⟨h1, by simp [loopOrder, h1]⟩
    by_cases h2 : d = c'
    · exact Or.inr (Or.inl ⟨h2, by simp [loopOrder, h2, hne.symm]⟩)
    · exact Or.inr (Or.inr (by simp [loopOrder, h1, h2]))
  have h0 : loopOrder c c' none = 2 := rfl
  rintro (_ | d) (_ | e) hde
  · rfl
  · rcases h e with h | h | h <;> omega
  · rcases h d with h | h | h <;> omega
  · refine congrArg some ?_
    rcases h d with hd | hd | hd <;> rcases h e with he | he | he <;>
      omega

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- Unimodularity for the fields at one vertex. -/
theorem sum_loopOrder_eq_zero (hV : V.IsUnimodular) (w : Fin N → ι ⊕ ι) {L : Finset (Fin N)}
    {c c' : Fin N} (hc : c ∈ L) (hc' : c' ∈ L) (hne : c ≠ c') (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ z ∈ Finset.univ.filter (fun z : ι × Spread V N => IsSpread (withPair w c c' z.1) L z.2),
      signValue (sortingSign (keyed (itemDegrees n (withPair w c c' z.1) L) (loopOrder c c')
        (spreadItems z.2))) * wedgeValue [V.coeffAt z.2.1 x] v = 0 := by
  set L' := (L.erase c).erase c' with hL'
  let f : Fin L'.card → ι ⊕ ι := fun j => w (L'.orderEmbOfFin rfl j)
  set word := List.ofFn f with hword
  have hlen : word.length = L'.card := List.length_ofFn
  let pl : Fin word.length → Fin N := fun j => L'.orderEmbOfFin rfl (Fin.cast hlen j)
  have hpl : StrictMono pl := fun i j h => (L'.orderEmbOfFin rfl).strictMono h
  have hget : ∀ j, word.get j = w (pl j) := fun j => List.get_ofFn f j
  have hmem : ∀ d, d ∈ L' ↔ ∃ j, pl j = d := fun d => by
    have h : (d ∈ (L' : Set (Fin N))) ↔ d ∈ Set.range (L'.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
    rw [Finset.mem_coe] at h
    rw [h]
    exact ⟨fun ⟨j, hj⟩ => ⟨Fin.cast hlen.symm j, hj⟩, fun ⟨j, hj⟩ => ⟨_, hj⟩⟩
  have hplL : ∀ j, pl j ∈ L ∧ pl j ≠ c ∧ pl j ≠ c' := fun j => by
    have h := (hmem (pl j)).2 ⟨j, rfl⟩
    rw [hL', Finset.mem_erase, Finset.mem_erase] at h
    exact ⟨h.2.2, h.2.1, h.1⟩
  let T := Σ (_ : ι) (s : V.Monomial) (a : Fin (V.arity s)) (b : Fin (V.arity s)),
    {p // p ≠ a ∧ p ≠ b} → Fin word.length
  let cond : T → Prop := fun T =>
    V.field T.2.1 T.2.2.1 = Sum.inl T.1 ∧ V.field T.2.1 T.2.2.2.1 = Sum.inr T.1 ∧
      Function.Bijective T.2.2.2.2 ∧
        ∀ p, word.get (T.2.2.2.2 p) = V.field T.2.1 p.1
  let val : T → ℝ := fun T =>
    ((sortingSign (α := WithBot (WithBot (WithBot (Fin word.length))))
      (((V.coeffDegree T.2.1 : ℤ), WithBot.some (WithBot.some ⊥)) ::
        (List.finRange (V.arity T.2.1)).map fun p => (fieldDegree n (V.field T.2.1 p),
          if h : p ≠ T.2.2.1 ∧ p ≠ T.2.2.2.1 then
            WithBot.some (WithBot.some (WithBot.some (T.2.2.2.2 ⟨p, h⟩)))
          else if p = T.2.2.1 then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ) *
      wedgeValue [V.coeffAt T.2.1 x] v
  have hzero : ∑ T ∈ Finset.univ.filter cond, val T = 0 := by
    refine Eq.trans ?_ (hV word x _ v)
    rw [Finset.sum_filter, Interaction.loopCoefficient]
    simp only [T, Fintype.sum_sigma, val]
  have hpair : ∀ (i : ι) (d : Fin N), withPair w c c' i d =
      if d = c then Sum.inl i else if d = c' then Sum.inr i else w d := fun i d => by
    by_cases h1 : d = c
    · subst h1; simp [withPair, update_of_ne hne]
    by_cases h2 : d = c'
    · subst h2; simp [withPair, h1]
    · simp [withPair, h1, h2]
  let num : ∀ T : T, Fin (V.arity T.2.1) → Fin N := fun T p =>
    if h : p ≠ T.2.2.1 ∧ p ≠ T.2.2.2.1 then pl (T.2.2.2.2 ⟨p, h⟩)
    else if p = T.2.2.1 then c else c'
  have hab : ∀ T, cond T → T.2.2.1 ≠ T.2.2.2.1 := fun T hT he => by
    obtain ⟨ha, hb, -⟩ := hT
    rw [he, hb] at ha
    cases ha
  have hcases : ∀ T p, cond T → (p = T.2.2.1 ∧ num T p = c) ∨ (p = T.2.2.2.1 ∧ num T p = c') ∨
      ∃ h : p ≠ T.2.2.1 ∧ p ≠ T.2.2.2.1, num T p = pl (T.2.2.2.2 ⟨p, h⟩) := fun T p hT => by
    by_cases h1 : p = T.2.2.1
    · exact Or.inl ⟨h1, by simp [num, h1]⟩
    by_cases h2 : p = T.2.2.2.1
    · exact Or.inr (Or.inl ⟨h2, by simp [num, h2, (hab T hT).symm]⟩)
    · exact Or.inr (Or.inr ⟨⟨h1, h2⟩, dif_pos ⟨h1, h2⟩⟩)
  have hspread : ∀ T, cond T → IsSpread (withPair w c c' T.1) L (⟨T.2.1, num T⟩ : Spread V N) := by
    intro T hT
    refine ⟨⟨fun p p' h => ?_, fun d => ⟨fun hd => ?_, ?_⟩⟩, fun p => ?_⟩
    · rcases hcases T p hT with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases hcases T p' hT with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        simp only [h1', h2'] at h
      · exact h1.trans h2.symm
      · exact absurd h hne
      · exact absurd h.symm (hplL _).2.1
      · exact absurd h.symm hne
      · exact h1.trans h2.symm
      · exact absurd h.symm (hplL _).2.2
      · exact absurd h (hplL _).2.1
      · exact absurd h (hplL _).2.2
      · exact congrArg Subtype.val (hT.2.2.1.1 (hpl.injective h))
    · by_cases h1 : d = c
      · exact ⟨T.2.2.1, by simp [num, h1]⟩
      by_cases h2 : d = c'
      · exact ⟨T.2.2.2.1, by simp [num, h2, (hab T hT).symm]⟩
      obtain ⟨j, hj⟩ := (hmem d).1 (by simp [hL', h1, h2, hd])
      obtain ⟨p, rfl⟩ := hT.2.2.1.2 j
      exact ⟨p.1, (dif_pos p.2).trans hj⟩
    · rintro ⟨p, rfl⟩
      rcases hcases T p hT with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [h]
      exacts [hc, hc', (hplL _).1]
    · show V.field T.2.1 p = withPair w c c' T.1 (num T p)
      rw [hpair]
      rcases hcases T p hT with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h]
      · rw [if_pos rfl, h1]; exact hT.1
      · rw [if_neg hne.symm, if_pos rfl, h1]; exact hT.2.1
      · rw [if_neg (hplL _).2.1, if_neg (hplL _).2.2, ← hget]
        exact (hT.2.2.2 ⟨p, h1⟩).symm
  refine Eq.trans (Finset.sum_bij (fun T _ => (T.1, (⟨T.2.1, num T⟩ : Spread V N)))
    (fun T hT => ?_) (fun T hT T' hT' he => ?_) (fun z hz => ?_) fun T hT => ?_).symm hzero
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspread T (Finset.mem_filter.1 hT).2⟩
  · have hT := (Finset.mem_filter.1 hT).2
    have hT' := (Finset.mem_filter.1 hT').2
    have h1 := fun p => hcases T p hT
    have h2 := fun p => hcases T' p hT'
    obtain ⟨i, s, a, b, σ⟩ := T
    obtain ⟨i', s', a', b', σ'⟩ := T'
    obtain rfl : i = i' := congrArg Prod.fst he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj (congrArg Prod.snd he)
    have he : ∀ p, num ⟨i, s, a, b, σ⟩ p = num ⟨i, s, a', b', σ'⟩ p := congrFun (eq_of_heq he)
    simp only [← he] at h2
    obtain rfl : a = a' := by
      have ha : num ⟨i, s, a, b, σ⟩ a = c := by simp [num]
      rcases h2 a with ⟨h, -⟩ | ⟨-, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd (ha.symm.trans h) hne
      · exact absurd (h.symm.trans ha) (hplL _).2.1
    obtain rfl : b = b' := by
      have hb : num ⟨i, s, a, b, σ⟩ b = c' := by simp [num, (hab _ hT).symm]
      rcases h2 b with ⟨-, h⟩ | ⟨h, -⟩ | ⟨_, h⟩
      · exact absurd (h.symm.trans hb) hne
      · exact h
      · exact absurd (h.symm.trans hb) (hplL _).2.2
    obtain rfl : σ = σ' := by
      funext p
      have h := he p.1
      simp only [num] at h
      rw [dif_pos p.2, dif_pos p.2] at h
      exact hpl.injective h
    rfl
  · obtain ⟨i, s, z⟩ := z
    have hz : IsSpread (withPair w c c' i) L (⟨s, z⟩ : Spread V N) := (Finset.mem_filter.1 hz).2
    obtain ⟨a, ha⟩ := (hz.1.2 c).1 hc
    obtain ⟨b, hb⟩ := (hz.1.2 c').1 hc'
    simp only at ha hb
    have hin : ∀ p : {p // p ≠ a ∧ p ≠ b}, ∃ j, pl j = z p.1 := fun p => (hmem _).1 (by
      rw [hL', Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => p.2.2 (hz.1.1 (h.trans hb.symm)), fun h => p.2.1 (hz.1.1 (h.trans ha.symm)),
        (hz.1.2 _).2 ⟨p.1, rfl⟩⟩)
    choose σ hσ using hin
    have hT : cond ⟨i, s, a, b, σ⟩ := by
      refine ⟨?_, ?_, ⟨fun p p' h => ?_, fun j => ?_⟩, fun p => ?_⟩
      · have := hz.2 a
        simp only [ha, hpair] at this
        simpa using this
      · have := hz.2 b
        simp only [hb, hpair] at this
        simpa [hne.symm] using this
      · exact Subtype.ext (hz.1.1 ((hσ p).symm.trans ((congrArg pl h).trans (hσ p'))))
      · obtain ⟨p, hp⟩ := (hz.1.2 (pl j)).1 (hplL j).1
        simp only at hp
        refine ⟨⟨p, fun h => (hplL j).2.1 ?_, fun h => (hplL j).2.2 ?_⟩, hpl.injective ?_⟩
        · rw [← hp, h, ha]
        · rw [← hp, h, hb]
        · rw [hσ, hp]
      · rw [hget, hσ]
        have := hz.2 p.1
        simp only [hpair] at this
        rw [if_neg, if_neg] at this
        · exact this.symm
        · exact fun h => p.2.2 (hz.1.1 (h.trans hb.symm))
        · exact fun h => p.2.1 (hz.1.1 (h.trans ha.symm))
    refine ⟨⟨i, s, a, b, σ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩, ?_⟩
    refine congrArg (fun z => (i, (⟨s, z⟩ : Spread V N))) (funext fun p => ?_)
    rcases hcases _ p hT with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h]
    · rw [← ha]; exact congrArg z h1.symm
    · rw [← hb]; exact congrArg z h1.symm
    · exact hσ _
  · have hT := (Finset.mem_filter.1 hT).2
    have hs := hspread T hT
    let items : List (Option (Fin (V.arity T.2.1))) := none :: (List.finRange _).map some
    let dg : Option (Fin (V.arity T.2.1)) → ℤ := fun o =>
      o.elim (V.coeffDegree T.2.1 : ℤ) fun p => fieldDegree n (V.field T.2.1 p)
    let f : Option (Fin (V.arity T.2.1)) → WithBot (WithBot (WithBot (Fin word.length))) := fun o =>
      o.elim (WithBot.some (WithBot.some ⊥)) fun p => if h : p ≠ T.2.2.1 ∧ p ≠ T.2.2.2.1 then
        WithBot.some (WithBot.some (WithBot.some (T.2.2.2.2 ⟨p, h⟩)))
        else if p = T.2.2.1 then ⊥ else WithBot.some ⊥
    have e1 : keyed dg f items = ((V.coeffDegree T.2.1 : ℤ), WithBot.some (WithBot.some ⊥)) ::
        (List.finRange (V.arity T.2.1)).map fun p => (fieldDegree n (V.field T.2.1 p),
          if h : p ≠ T.2.2.1 ∧ p ≠ T.2.2.2.1 then
            WithBot.some (WithBot.some (WithBot.some (T.2.2.2.2 ⟨p, h⟩)))
          else if p = T.2.2.1 then ⊥ else WithBot.some ⊥) := by
      simp only [keyed, items, List.map_cons, List.map_map]
      rfl
    have e2 : keyed dg (fun o => loopOrder c c' (o.map (num T))) items =
        keyed (itemDegrees n (withPair w c c' T.1) L) (loopOrder c c')
          (spreadItems (⟨T.2.1, num T⟩ : Spread V N)) := by
      simp only [keyed, items, spreadItems, List.map_cons, List.map_map]
      refine congrArg₂ List.cons (Prod.ext hs.coeffDegree_eq rfl)
        (List.map_congr_left fun p _ => ?_)
      exact Prod.ext (congrArg (fieldDegree n) (hs.2 p)) rfl
    simp only [val]
    rw [← e1, ← e2, sortingSign_congr_key dg (f := f)
      (g := fun o => loopOrder c c' (o.map (num T))) items ?_]
    · rfl
    have hval : ∀ o, (f o = WithBot.some (WithBot.some ⊥) ∧ loopOrder c c' (o.map (num T)) = 2) ∨
        (f o = ⊥ ∧ loopOrder c c' (o.map (num T)) = 0) ∨
        (f o = WithBot.some ⊥ ∧ loopOrder c c' (o.map (num T)) = 1) ∨
        ∃ j, f o = WithBot.some (WithBot.some (WithBot.some j)) ∧
          loopOrder c c' (o.map (num T)) = 3 + (pl j).1 := by
      rintro (_ | p)
      · exact Or.inl ⟨rfl, rfl⟩
      refine Or.inr ?_
      rcases hcases T p hT with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
      · exact Or.inl ⟨by simp [f, h1], by simp [loopOrder, h]⟩
      · exact Or.inr (Or.inl ⟨by simp [f, h1, (hab T hT).symm], by simp [loopOrder, h, hne.symm]⟩)
      · exact Or.inr (Or.inr ⟨_, dif_pos h1, by
          simp [loopOrder, h, (hplL (T.2.2.2.2 ⟨p, h1⟩)).2.1, (hplL (T.2.2.2.2 ⟨p, h1⟩)).2.2]⟩)
    have hj : ∀ j j', j < j' ↔ (pl j).1 < (pl j').1 := fun j j' => hpl.lt_iff_lt.symm
    intro o _ o' _
    rcases hval o with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2⟩ <;>
      rcases hval o' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨j', h3, h4⟩ <;>
      simp only [h1, h2, h3, h4] <;> simp [hj] <;> omega

open Classical in
/-- A relation of unimodularity next to another vertex. -/
theorem sum_blockSign_eq_zero (hV : V.IsUnimodular) (w : Fin N → ι ⊕ ι) {L : Finset (Fin N)}
    {c c' : Fin N} (hc : c ∈ L) (hc' : c' ∈ L) (hne : c ≠ c') (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) {k : ℕ} {K : Fin N → ℕ} (hK : Injective K)
    (hk : ∀ d, K d ≠ k) (R : List (ℤ × ℕ)) (A : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :
    (∑ z ∈ Finset.univ.filter (fun z : ι × Spread V N => IsSpread (withPair w c c' z.1) L z.2),
      signValue (sortingSign (V.termList z.2.1 k (fun p => K (z.2.2 p)) ++ R)) *
        wedgeValue [V.coeffAt z.2.1 x, A] v = 0) ∧
    ∑ z ∈ Finset.univ.filter (fun z : ι × Spread V N => IsSpread (withPair w c c' z.1) L z.2),
      signValue (sortingSign (R ++ V.termList z.2.1 k (fun p => K (z.2.2 p)))) *
        wedgeValue [A, V.coeffAt z.2.1 x] v = 0 := by
  set S := Finset.univ.filter fun z : ι × Spread V N => IsSpread (withPair w c c' z.1) L z.2 with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · simp [h0]
  have hmem : ∀ z ∈ S, IsSpread (withPair w c c' z.1) L z.2 := fun z hz =>
    (Finset.mem_filter.1 hz).2
  set dg := itemDegrees n (withPair w c c' z₀.1) L with hdg
  have hinj : Injective fun o : Option (Fin N) => o.elim k K := by
    rintro (_ | d) (_ | e) h
    · rfl
    · exact absurd h.symm (hk e)
    · exact absurd h (hk d)
    · exact congrArg some (hK h)
  have hterm : ∀ z ∈ S, V.termList z.2.1 k (fun p => K (z.2.2 p)) =
      keyed dg (fun o => o.elim k K) (spreadItems z.2) := fun z hz => by
    rw [(hmem z hz).termList_eq, hdg, itemDegrees_withPair w c c' L z.1 z₀.1]
  have hsign : ∀ z ∈ S, sortingSign (V.termList z.2.1 k fun p => K (z.2.2 p)) *
      sortingSign (keyed (itemDegrees n (withPair w c c' z.1) L) (loopOrder c c')
        (spreadItems z.2)) =
      sortingSign (V.termList z₀.2.1 k fun p => K (z₀.2.2 p)) *
        sortingSign (keyed dg (loopOrder c c') (spreadItems z₀.2)) := fun z hz => by
    rw [hterm z hz, hterm z₀ hz₀, itemDegrees_withPair w c c' L z.1 z₀.1]
    exact sortingSign_mul_sortingSign_perm dg ((hmem z hz).perm (hmem z₀ hz₀))
      ((hmem z hz).nodup.map hinj) ((hmem z hz).nodup.map (loopOrder_injective hne))
  have hperm : ∀ z ∈ S, (V.termList z.2.1 k fun p => K (z.2.2 p)).Perm
      (V.termList z₀.2.1 k fun p => K (z₀.2.2 p)) := fun z hz => by
    rw [hterm z hz, hterm z₀ hz₀]
    exact ((hmem z hz).perm (hmem z₀ hz₀)).map _
  have hdeg : ∀ z ∈ S, V.coeffDegree z.2.1 = V.coeffDegree z₀.2.1 := fun z hz => by
    have h1 := (hmem z hz).coeffDegree_eq
    have h2 := (hmem z₀ hz₀).coeffDegree_eq
    rw [Finset.sum_congr rfl fun d _ => fieldDegree_withPair w c c' d z.1 z₀.1, ← h2] at h1
    exact_mod_cast h1
  have hzero := sum_wedgeValue_append_eq_zero S _ _
    (fun d v' => sum_loopOrder_eq_zero hV w hc hc' hne x v') [A] v
  set C := signValue (sortingSign (V.termList z₀.2.1 k fun p => K (z₀.2.2 p)) *
    sortingSign (keyed dg (loopOrder c c') (spreadItems z₀.2)))
  have hvalue : ∀ z ∈ S, signValue (sortingSign (V.termList z.2.1 k fun p => K (z.2.2 p))) =
      C * signValue (sortingSign (keyed (itemDegrees n (withPair w c c' z.1) L) (loopOrder c c')
        (spreadItems z.2))) := fun z hz => by
    simp only [C]
    rw [← hsign z hz, signValue_mul, mul_assoc, signValue_mul_self, mul_one]
  constructor
  · refine (Finset.sum_congr rfl fun z hz => ?_).trans ((Finset.mul_sum _ _
      (C * signValue (sortingSign R * (crossParity (V.termList z₀.2.1 k fun p => K (z₀.2.2 p))
        R).negOnePow))).symm.trans (mul_eq_zero_of_right _ hzero))
    rw [sortingSign_append, crossParity_perm_left (hperm z hz), mul_assoc, signValue_mul,
      hvalue z hz]
    simp only [List.cons_append, List.nil_append]
    ring
  · refine (Finset.sum_congr rfl fun z hz => ?_).trans ((Finset.mul_sum _ _
      (C * signValue (sortingSign R * (crossParity R (V.termList z₀.2.1 k fun p =>
        K (z₀.2.2 p))).negOnePow) * (-1) ^ (A.1 * V.coeffDegree z₀.2.1))).symm.trans
          (mul_eq_zero_of_right _ hzero))
    rw [sortingSign_append, crossParity_perm_right (hperm z hz), mul_right_comm, signValue_mul,
      hvalue z hz, wedgeValue_swap,
      show (V.coeffAt z.2.1 x).1 = V.coeffDegree z₀.2.1 from hdeg z hz]
    simp only [List.cons_append, List.nil_append]
    ring

end FurtherTheorems.BVBFVGluing

end
