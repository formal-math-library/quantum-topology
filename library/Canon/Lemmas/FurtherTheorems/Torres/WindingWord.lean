/-
A closed braid with one more strand that winds around the others.
-/
import Canon.Lemmas.Alexander.KilledGenerators
import Canon.Lemmas.Braid.ClosedBraid.InnerStrand
import Canon.Lemmas.Braid.StrandConjugator
import Canon.Lemmas.Braid.WordPower
import Canon.Lemmas.Dichromatic.FixedStates

/-!
# One more strand that winds around the others

A braid word `w` extends to a word on one more strand, which closes up on its own and passes the
strand `r` a prescribed number `a r` of times.  Without the new generator the conjugators of the new
word are those of `w`, and in a commutative group the conjugator of the strand `r` is the old one
times the `a r`-th power of the new colour.

## Main results

* `FurtherTheorems.Torres.exists_windingWord`: the word.
-/

open Braid Alexander

namespace FurtherTheorems.Torres

variable {n : ℕ}

/-- The conjugators of a concatenation. -/
theorem strandConjugator_append (u v : List (Fin (n - 1) × Bool)) (k : Fin n) :
    strandConjugator (u ++ v) k =
      artinWordEquiv v (strandConjugator u k) * strandConjugator v (strandPerm u k) := by
  induction u generalizing k with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, strandConjugator_cons, ih, artinWordEquiv_append, strandConjugator_cons,
      map_mul, mul_assoc, strandPerm_cons, Equiv.Perm.mul_apply]

/-- The word `T` on one more strand keeps the slots, leaves the other strands alone when the last
generator is set to one, and passes the strand `r` with the last strand `a r` times. -/
def Winds (T : List (Fin (n + 1 - 1) × Bool)) (a : Fin n → ℤ) : Prop :=
  strandPerm T = 1 ∧
    (∀ r : Fin n, keepGen Fin.castSucc (strandConjugator T r.castSucc) = 1) ∧
    ∀ {A : Type} [CommGroup A] (c : Fin (n + 1) → A),
      (∀ r : Fin n, FreeGroup.lift c (strandConjugator T r.castSucc) = c (Fin.last n) ^ a r) ∧
        FreeGroup.lift c (strandConjugator T (Fin.last n)) = ∏ r : Fin n, c r.castSucc ^ a r

/-- The generators of the other strands are kept. -/
theorem Winds.keepGen_artinWordEquiv {T : List (Fin (n + 1 - 1) × Bool)} {a : Fin n → ℤ}
    (h : Winds T a) (g : FreeGroup (Fin (n + 1))) :
    keepGen Fin.castSucc (artinWordEquiv T g) = keepGen Fin.castSucc g := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((keepGen Fin.castSucc).comp
    (artinWordEquiv T).toMonoidHom) (keepGen Fin.castSucc) fun k => ?_) g
  change keepGen Fin.castSucc (artinWordEquiv T (FreeGroup.of k)) = _
  rw [artinWordEquiv_of_eq_strandConjugator, h.1, Equiv.Perm.one_apply, map_mul, map_mul, map_inv]
  induction k using Fin.lastCases with
  | last => rw [keepGen_of_notMem (by simp), mul_one, mul_inv_cancel]
  | cast r => rw [h.2.1, one_mul, inv_one, mul_one]

/-- The empty word does not wind. -/
theorem Winds.nil : Winds ([] : List (Fin (n + 1 - 1) × Bool)) 0 :=
  ⟨rfl, fun _ => map_one _, fun _ => ⟨fun _ => (map_one _).trans (zpow_zero _).symm,
    (map_one _).trans (Finset.prod_eq_one fun _ _ => zpow_zero _).symm⟩⟩

/-- One word after the other. -/
theorem Winds.append {T T' : List (Fin (n + 1 - 1) × Bool)} {a a' : Fin n → ℤ} (h : Winds T a)
    (h' : Winds T' a') : Winds (T ++ T') (a + a') := by
  have hs : ∀ k, strandConjugator (T ++ T') k =
      artinWordEquiv T' (strandConjugator T k) * strandConjugator T' k := fun k => by
    rw [strandConjugator_append, h.1, Equiv.Perm.one_apply]
  have hl : ∀ {A : Type} [CommGroup A] (c : Fin (n + 1) → A) g,
      FreeGroup.lift c (artinWordEquiv T' g) = FreeGroup.lift c g := fun c g => by
    rw [lift_artinWordEquiv_of_comm, h'.1]
    rfl
  refine ⟨by rw [strandPerm_append, h.1, h'.1, one_mul], fun r => ?_, fun c => ⟨fun r => ?_, ?_⟩⟩
  · rw [hs, map_mul, h'.keepGen_artinWordEquiv, h.2.1, h'.2.1, one_mul]
  · rw [hs, map_mul, hl, (h.2.2 c).1, (h'.2.2 c).1, Pi.add_apply, zpow_add]
  · rw [hs, map_mul, hl, (h.2.2 c).2, (h'.2.2 c).2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by rw [Pi.add_apply, zpow_add]

/-- A letter and its inverse have trivial conjugators. -/
theorem artinLetterEquiv_letterConjugator_mul (l : Fin (n - 1) × Bool) (k : Fin n) :
    artinLetterEquiv (l.1, !l.2) (letterConjugator l k) *
      letterConjugator (l.1, !l.2) (BraidGroup.adjSwap n l.1 k) = 1 := by
  obtain ⟨i, b⟩ := l
  have hl := fun h : k.val = i.val => adjSwap_val_left i h
  have hr := fun h : k.val = i.val + 1 => adjSwap_val_right i h
  have ho := fun h h' => adjSwap_val_other i (k := k) h h'
  by_cases h : k.val = i.val
  · cases b
    · simp [letterConjugator, h, hl h]
    · rw [letterConjugator, if_pos rfl, if_pos h, artinLetterEquiv_of_eq_letterConjugator]
      simp [letterConjugator, h, hl h]
  by_cases h' : k.val = i.val + 1
  · cases b
    · rw [letterConjugator, if_neg Bool.false_ne_true, if_pos h', map_inv,
        artinLetterEquiv_of_eq_letterConjugator]
      simp [letterConjugator, h', hr h']
    · simp [letterConjugator, h', hr h']
  · cases b <;> simp [letterConjugator, h, h', ho h h']

/-- The conjugator of a letter read on one more strand, at an old slot. -/
theorem letterConjugator_liftLetter_castSucc (l : Fin (n - 1) × Bool) (r : Fin n) :
    letterConjugator (liftLetter l) r.castSucc =
      FreeGroup.map Fin.castSucc (letterConjugator l r) := by
  obtain ⟨i, b⟩ := l
  have hp : r.castSucc.val = (liftLetter (i, b)).1.val ↔ r.val = i.val := Iff.rfl
  have hq : r.castSucc.val = (liftLetter (i, b)).1.val + 1 ↔ r.val = i.val + 1 := Iff.rfl
  rw [letterConjugator, letterConjugator, apply_ite (FreeGroup.map _), apply_ite (FreeGroup.map _),
    apply_ite (FreeGroup.map _), map_one, map_inv, FreeGroup.map.of]
  simp only [hp, hq]
  rfl

/-- The conjugator of a letter read on one more strand, at the new slot. -/
theorem letterConjugator_liftLetter_last (l : Fin (n - 1) × Bool) :
    letterConjugator (liftLetter l) (Fin.last n) = 1 := by
  have h := l.1.isLt
  have hp : ¬(Fin.last n).val = (liftLetter l).1.val := by simp [liftLetter]; omega
  have hq : ¬(Fin.last n).val = (liftLetter l).1.val + 1 := by simp [liftLetter]; omega
  rw [letterConjugator, if_neg hp, if_neg hq, ite_self]

/-- The new generator does not occur in the words of the old ones. -/
theorem keepGen_map_castSucc (g : FreeGroup (Fin n)) :
    keepGen Fin.castSucc (FreeGroup.map Fin.castSucc g) = g :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((keepGen Fin.castSucc).comp (FreeGroup.map Fin.castSucc))
    (MonoidHom.id _) fun k => by
      simp [keepGen_of_apply (Fin.castSucc_injective n)]) g

/-- A letter of the old strands and setting the new generator to one commute. -/
theorem keepGen_artinLetterEquiv_liftLetter (l : Fin (n - 1) × Bool)
    (g : FreeGroup (Fin (n + 1))) :
    keepGen Fin.castSucc (artinLetterEquiv (liftLetter l) g) =
      artinLetterEquiv l (keepGen Fin.castSucc g) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((keepGen Fin.castSucc).comp
    (artinLetterEquiv (liftLetter l)).toMonoidHom) ((artinLetterEquiv l).toMonoidHom.comp
      (keepGen Fin.castSucc)) fun k => ?_) g
  change keepGen Fin.castSucc (artinLetterEquiv (liftLetter l) (FreeGroup.of k)) =
    artinLetterEquiv l (keepGen Fin.castSucc (FreeGroup.of k))
  rw [artinLetterEquiv_of_eq_letterConjugator]
  induction k using Fin.lastCases with
  | last =>
    rw [letterConjugator_liftLetter_last, adjSwap_liftLetter_last, inv_one, one_mul, mul_one,
      keepGen_of_notMem (by simp), map_one]
  | cast r =>
    rw [letterConjugator_liftLetter_castSucc, adjSwap_liftLetter_castSucc, map_mul, map_mul,
      map_inv, keepGen_map_castSucc, keepGen_of_apply (Fin.castSucc_injective n),
      keepGen_of_apply (Fin.castSucc_injective n), artinLetterEquiv_of_eq_letterConjugator]

/-- A letter of the other strands, followed by the word and the inverse of the letter. -/
theorem Winds.conj {T : List (Fin (n + 1 - 1) × Bool)} {a : Fin n → ℤ} (h : Winds T a)
    (l : Fin (n - 1) × Bool) :
    Winds (liftLetter l :: (T ++ [liftLetter (l.1, !l.2)])) (a ∘ BraidGroup.adjSwap n l.1) := by
  have hs : ∀ k, strandConjugator (liftLetter l :: (T ++ [liftLetter (l.1, !l.2)])) k =
      artinLetterEquiv (liftLetter (l.1, !l.2)) (artinWordEquiv T
        (letterConjugator (liftLetter l) k) *
          strandConjugator T (BraidGroup.adjSwap (n + 1) (liftLetter l).1 k)) *
        letterConjugator (liftLetter (l.1, !l.2))
          (BraidGroup.adjSwap (n + 1) (liftLetter l).1 k) := fun k => by
    rw [strandConjugator_cons, artinWordEquiv_append, strandConjugator_append, h.1,
      Equiv.Perm.one_apply, artinWordEquiv_cons, artinWordEquiv_nil, artinWordEquiv_cons,
      artinWordEquiv_nil, strandConjugator_cons, strandConjugator_nil, artinWordEquiv_nil, mul_one,
      map_mul, mul_assoc]
  have hinv : ∀ k, BraidGroup.adjSwap (n + 1) (liftLetter l).1
      (BraidGroup.adjSwap (n + 1) (liftLetter l).1 k) = k := fun k => Equiv.swap_apply_self _ _ k
  have hc : ∀ {A : Type} [CommGroup A] (c : Fin (n + 1) → A) g,
      FreeGroup.lift c (artinLetterEquiv (liftLetter (l.1, !l.2)) g) =
        FreeGroup.lift (c ∘ BraidGroup.adjSwap (n + 1) (liftLetter l).1) g := fun c g => by
    have := lift_artinWordEquiv_of_comm c [liftLetter (l.1, !l.2)] g
    rwa [artinWordEquiv_cons, artinWordEquiv_nil] at this
  have hT : ∀ {A : Type} [CommGroup A] (c : Fin (n + 1) → A) g,
      FreeGroup.lift c (artinWordEquiv T g) = FreeGroup.lift c g := fun c g => by
    rw [lift_artinWordEquiv_of_comm, h.1]
    rfl
  refine ⟨?_, fun r => ?_, fun c => ⟨fun r => ?_, ?_⟩⟩
  · rw [strandPerm_cons, strandPerm_append, h.1, mul_one]
    exact Equiv.ext hinv
  · rw [hs, map_mul, keepGen_artinLetterEquiv_liftLetter, map_mul, h.keepGen_artinWordEquiv,
      adjSwap_liftLetter_castSucc, h.2.1, mul_one, letterConjugator_liftLetter_castSucc,
      letterConjugator_liftLetter_castSucc, keepGen_map_castSucc, keepGen_map_castSucc]
    exact artinLetterEquiv_letterConjugator_mul l r
  · have e := congrArg (FreeGroup.lift c)
      (artinLetterEquiv_letterConjugator_mul (liftLetter l) r.castSucc)
    rw [map_mul, map_one] at e
    rw [hs, map_mul, hc, map_mul, hT, ← hc c (letterConjugator _ _), mul_right_comm]
    refine (congrArg (· * _) e).trans ?_
    rw [one_mul, adjSwap_liftLetter_castSucc, (h.2.2 _).1, Function.comp_apply,
      adjSwap_liftLetter_last]
    rfl
  · rw [hs, letterConjugator_liftLetter_last, adjSwap_liftLetter_last,
      letterConjugator_liftLetter_last, map_one, one_mul, mul_one, hc, (h.2.2 _).2]
    refine Fintype.prod_equiv (BraidGroup.adjSwap n l.1) _ _ fun r => ?_
    rw [Function.comp_apply, Function.comp_apply, adjSwap_liftLetter_castSucc]
    congr 2
    exact (Equiv.swap_apply_self _ _ r).symm

/-- Two equal letters at the last strand. -/
theorem winds_pair (b : Bool) : Winds (n := n + 1) [(Fin.last n, b), (Fin.last n, b)]
    (Pi.single (Fin.last n) (if b then 1 else -1)) := by
  let x : Fin (n + 1 + 1 - 1) × Bool := (Fin.last n, b)
  set p : Fin (n + 1 + 1) := (Fin.last n).castSucc
  set q : Fin (n + 1 + 1) := Fin.last (n + 1)
  have hs : ∀ k, strandConjugator [x, x] k = artinLetterEquiv x (letterConjugator x k) *
      letterConjugator x (BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) k) := fun k => by
    rw [strandConjugator_cons, strandConjugator_cons, strandConjugator_nil, artinWordEquiv_nil,
      mul_one, artinWordEquiv_cons, artinWordEquiv_nil]
  have hp : BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) p = q :=
    Fin.ext (adjSwap_val_left (n := n + 1 + 1) _ rfl)
  have hq : BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) q = p :=
    Fin.ext (adjSwap_val_right (n := n + 1 + 1) _ rfl)
  have hlp : letterConjugator x p = if b then FreeGroup.of p else 1 := by
    cases b <;> simp [letterConjugator, x, p]
  have hlq : letterConjugator x q = if b then 1 else (FreeGroup.of q)⁻¹ := by
    cases b <;> simp [letterConjugator, x, q]
  have hP : strandConjugator [x, x] p =
      if b then FreeGroup.of p * FreeGroup.of q * (FreeGroup.of p)⁻¹ else (FreeGroup.of q)⁻¹ := by
    rw [hs, hp, hlp, hlq]
    cases b
    · simp
    · rw [if_pos rfl, if_pos rfl, if_pos rfl, artinLetterEquiv_of_eq_letterConjugator, hlp,
        if_pos rfl, mul_one]
      exact congrArg (_ * FreeGroup.of · * _) hp
  have hQ : strandConjugator [x, x] q =
      if b then FreeGroup.of p else ((FreeGroup.of q)⁻¹ * FreeGroup.of p * FreeGroup.of q)⁻¹ := by
    rw [hs, hq, hlp, hlq]
    cases b
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, map_inv,
        artinLetterEquiv_of_eq_letterConjugator, hlq, if_neg Bool.false_ne_true, inv_inv, mul_one]
      exact congrArg (fun k => (_ * FreeGroup.of k * _)⁻¹) hq
    · simp
  have hO : ∀ r : Fin n, strandConjugator [x, x] r.castSucc.castSucc = 1 := by
    intro r
    have h1 : ¬r.castSucc.castSucc.val = (Fin.last n).val := r.isLt.ne
    have h2 : ¬r.castSucc.castSucc.val = (Fin.last n).val + 1 :=
      (r.isLt.trans_le (Nat.le_succ n)).ne
    have h : letterConjugator x r.castSucc.castSucc = 1 := by
      rw [letterConjugator, if_neg h1, if_neg h2, ite_self]
    rw [hs, show BraidGroup.adjSwap (n + 1 + 1) (Fin.last n) r.castSucc.castSucc = _ from
      Fin.ext (adjSwap_val_other _ h1 h2), h, map_one, one_mul]
  refine ⟨Equiv.ext fun k => Equiv.swap_apply_self _ _ k, fun r => ?_, fun c => ⟨fun r => ?_, ?_⟩⟩
  · induction r using Fin.lastCases with
    | last =>
      refine (congrArg _ hP).trans ?_
      cases b <;> simp [keepGen_of_notMem (a := q) (e := Fin.castSucc) (by simp [q])]
    | cast r => exact (congrArg _ (hO r)).trans (map_one _)
  · induction r using Fin.lastCases with
    | last =>
      refine (congrArg _ hP).trans ?_
      cases b <;> simp [q]
    | cast r =>
      refine (congrArg _ (hO r)).trans ?_
      rw [map_one, Pi.single_eq_of_ne (Fin.castSucc_lt_last r).ne, zpow_zero]
  · refine (congrArg _ hQ).trans ?_
    rw [Finset.prod_eq_single (Fin.last n) (fun r _ h => by rw [Pi.single_eq_of_ne h, zpow_zero])
      (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
    cases b <;> simp [p, mul_comm]

/-- Words on one more strand that pass the other strands given numbers of times. -/
theorem exists_winds (a : Fin n → ℤ) : ∃ T, Winds T a := by
  let S : AddSubmonoid (Fin n → ℤ) :=
    { carrier := {a | ∃ T, Winds T a}
      zero_mem' := ⟨[], Winds.nil⟩
      add_mem' := fun ⟨T, h⟩ ⟨T', h'⟩ => ⟨T ++ T', h.append h'⟩ }
  have h1 : ∀ (r : Fin n) (b : Bool), Pi.single r (if b then 1 else -1) ∈ S := by
    intro r b
    obtain _ | n := n
    · exact r.elim0
    induction r using Fin.reverseInduction with
    | last => exact ⟨_, winds_pair b⟩
    | cast r ih =>
      obtain ⟨T, h⟩ := ih
      refine ⟨_, cast (congrArg _ ?_) (h.conj (r, true))⟩
      have hr : (BraidGroup.adjSwap (n + 1) r).symm r.succ = r.castSucc :=
        Equiv.swap_apply_right r.castSucc r.succ
      rw [← hr]
      exact Pi.single_comp_equiv _ _ _
  have h2 : ∀ (r : Fin n) (z : ℤ), Pi.single r z ∈ S := by
    intro r z
    obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg
    · simpa [← Pi.single_smul] using S.nsmul_mem (h1 r true) k
    · simpa [← Pi.single_smul] using S.nsmul_mem (h1 r false) k
  have h3 : a ∈ S := by
    rw [← Finset.univ_sum_single a]
    exact S.sum_mem fun r _ => h2 r (a r)
  exact h3

/-- The automorphism of a word read on one more strand, on the words of the old generators. -/
theorem artinWordEquiv_map_liftLetter (w : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    artinWordEquiv (w.map liftLetter) (FreeGroup.map Fin.castSucc g) =
      FreeGroup.map Fin.castSucc (artinWordEquiv w g) := by
  induction w generalizing g with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, artinWordEquiv_cons, artinWordEquiv_cons, ← ih]
    congr 1
    refine DFunLike.congr_fun (FreeGroup.ext_hom ((artinLetterEquiv (liftLetter l)).toMonoidHom.comp
      (FreeGroup.map Fin.castSucc)) ((FreeGroup.map Fin.castSucc).comp
        (artinLetterEquiv l).toMonoidHom) fun k => ?_) g
    change artinLetterEquiv (liftLetter l) (FreeGroup.map Fin.castSucc (FreeGroup.of k)) =
      FreeGroup.map Fin.castSucc (artinLetterEquiv l (FreeGroup.of k))
    rw [FreeGroup.map.of, artinLetterEquiv_of_eq_letterConjugator,
      artinLetterEquiv_of_eq_letterConjugator, letterConjugator_liftLetter_castSucc,
      adjSwap_liftLetter_castSucc, map_mul, map_mul, map_inv, FreeGroup.map.of]

/-- The conjugators of a word read on one more strand, at the old slots. -/
theorem strandConjugator_map_liftLetter_castSucc (w : List (Fin (n - 1) × Bool)) (r : Fin n) :
    strandConjugator (w.map liftLetter) r.castSucc =
      FreeGroup.map Fin.castSucc (strandConjugator w r) := by
  induction w generalizing r with
  | nil => exact (map_one _).symm
  | cons l w ih =>
    rw [List.map_cons, strandConjugator_cons, strandConjugator_cons, adjSwap_liftLetter_castSucc,
      ih, letterConjugator_liftLetter_castSucc, artinWordEquiv_map_liftLetter, map_mul]

/-- The conjugators of a word read on one more strand, at the new slot. -/
theorem strandConjugator_map_liftLetter_last (w : List (Fin (n - 1) × Bool)) :
    strandConjugator (w.map liftLetter) (Fin.last n) = 1 := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, strandConjugator_cons, adjSwap_liftLetter_last, ih,
      letterConjugator_liftLetter_last, map_one, one_mul]

/-- **One more strand that winds around the others.**  A braid word `w` extends to a word on one
more strand, which closes up on its own.  Without the new generator its relators and loop words are
those of `w`; read in a commutative group, the new generator occurs in the loop word of a component
as often as the sum of the `a r` over its strands `r`. -/
theorem exists_windingWord (w : List (Fin (n - 1) × Bool)) (a : Fin n → ℤ) :
    ∃ w' : List (Fin (n + 1 - 1) × Bool), strandPerm w' = strandPerm (w.map liftLetter) ∧
      (∀ r : Fin n, keepGen Fin.castSucc (artinRelator w' r.castSucc) = artinRelator w r) ∧
      keepGen Fin.castSucc (artinRelator w' (Fin.last n)) = 1 ∧
      (∀ r : Fin n, keepGen Fin.castSucc (Dichromatic.loopWord w' r.castSucc) =
        Dichromatic.loopWord w r) ∧
      ∀ {A : Type} [CommGroup A] (c : Fin (n + 1) → A),
        (∀ r : Fin n, FreeGroup.lift c (Dichromatic.loopWord w' r.castSucc) =
          FreeGroup.lift (c ∘ Fin.castSucc) (Dichromatic.loopWord w r) *
            ∏ i ∈ Finset.range (Function.minimalPeriod (strandPerm w) r),
              c (Fin.last n) ^ a ((strandPerm w)^[i] r)) ∧
          FreeGroup.lift c (Dichromatic.loopWord w' (Fin.last n)) =
            ∏ r : Fin n, c (strandPerm w r).castSucc ^ a r := by
  obtain ⟨T, hT⟩ := exists_winds a
  set u := w.map liftLetter with hu
  have hσ : strandPerm (T ++ u) = strandPerm u := by rw [strandPerm_append, hT.1, mul_one]
  have hconj : ∀ k, strandConjugator (T ++ u) k =
      artinWordEquiv u (strandConjugator T k) * strandConjugator u k := fun k => by
    rw [strandConjugator_append, hT.1, Equiv.Perm.one_apply]
  have hkeep : ∀ g, keepGen Fin.castSucc (artinWordEquiv u g) =
      artinWordEquiv w (keepGen Fin.castSucc g) := by
    rw [hu]
    clear hu hσ hconj
    induction w with
    | nil => exact fun g => rfl
    | cons l w ih =>
      intro g
      rw [List.map_cons, artinWordEquiv_cons, ih, keepGen_artinLetterEquiv_liftLetter]
      rfl
  have hrel : ∀ g, keepGen Fin.castSucc (artinWordEquiv (T ++ u) g) =
      artinWordEquiv w (keepGen Fin.castSucc g) := fun g => by
    rw [artinWordEquiv_append, hkeep, hT.keepGen_artinWordEquiv]
  have hiter : ∀ (i : ℕ) (r : Fin n), (strandPerm (T ++ u))^[i] r.castSucc =
      ((strandPerm w)^[i] r).castSucc := fun i r => by
    have h := zpow_strandPerm_map_liftLetter_castSucc w i r
    rwa [zpow_natCast, zpow_natCast, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, ← hu, ← hσ] at h
  have hloop : ∀ r : Fin n, Dichromatic.loopWord (T ++ u) r.castSucc =
      ((List.range (Function.minimalPeriod (strandPerm w) r)).map fun i =>
        strandConjugator (T ++ u) ((strandPerm w)^[i] r).castSucc).prod := fun r => by
    rw [Dichromatic.loopWord, hσ, hu, minimalPeriod_map_liftLetter_castSucc, ← hu, ← hσ]
    simp only [hiter]
  have hlast : Dichromatic.loopWord (T ++ u) (Fin.last n) =
      artinWordEquiv u (strandConjugator T (Fin.last n)) := by
    rw [Dichromatic.loopWord, hσ, Function.minimalPeriod_eq_one_iff_isFixedPt.2
      (strandPerm_map_liftLetter_last w), List.range_one, List.map_singleton, List.prod_singleton,
      Function.iterate_zero, id, hconj, strandConjugator_map_liftLetter_last, mul_one]
  refine ⟨T ++ u, hσ, fun r => ?_, ?_, fun r => ?_, fun c => ⟨fun r => ?_, ?_⟩⟩
  · rw [artinRelator, map_mul, map_inv, hrel, keepGen_of_apply (Fin.castSucc_injective n)]
    rfl
  · rw [artinRelator, map_mul, map_inv, hrel, keepGen_of_notMem (by simp), inv_one, one_mul,
      map_one]
  · rw [hloop, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    rw [Function.comp_apply, hconj, map_mul, hkeep, hT.2.1, map_one, one_mul,
      strandConjugator_map_liftLetter_castSucc, keepGen_map_castSucc]
  · rw [hloop, Dichromatic.loopWord, map_list_prod, List.map_map, map_list_prod, List.map_map]
    refine Eq.trans (Finset.prod_congr (s₁ := Finset.range _) rfl fun i _ => ?_)
      Finset.prod_mul_distrib
    rw [Function.comp_apply, hconj, map_mul, lift_artinWordEquiv_of_comm, (hT.2.2 _).1,
      Function.comp_apply, strandPerm_map_liftLetter_last, strandConjugator_map_liftLetter_castSucc,
      mul_comm, FreeGroup.lift_eq_prod_map, FreeGroup.map.comp, ← FreeGroup.lift_eq_prod_map]
    rfl
  · rw [hlast, lift_artinWordEquiv_of_comm, (hT.2.2 _).2]
    exact Finset.prod_congr rfl fun r _ => by
      rw [Function.comp_apply, strandPerm_map_liftLetter_castSucc]

end FurtherTheorems.Torres
