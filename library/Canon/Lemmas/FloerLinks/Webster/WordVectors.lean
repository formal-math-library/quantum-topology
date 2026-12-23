/-
Lemmas only: the standard vector of a triple is the vector of the words between its red strands.
-/
import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FloerLinks.Webster.LatticeModel

/-!
# Standard vectors are vectors of words

The standard vector of a Stendhal triple is zero if a black strand is on the left of all the red
ones; otherwise it is the vector of the words of the black strands that follow the red strands.

## Main results

* `FloerLinks.Webster.standardVector_eq_wordVector`
* `FloerLinks.Webster.standardVector_eq_zero`
* `FloerLinks.Webster.exists_triple_blacksAfter`: every family of words occurs.
-/

universe u

open FoamCat.Webster KLR QuantumGroup QuantumGroup.IntegrableModule
open QuantumGroup.IntegrableModule.RootForm

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u}

/-- The letters of a family of words, each with the number of red strands on its left. -/
def wordLetters {l : ℕ} (b : Fin l → List I) : List (ℕ × I) :=
  (List.ofFn fun m : Fin l => (b m).map fun i => ((m : ℕ) + 1, i)).flatten

/-- A family of one more word has the letters of the family and then those of the word. -/
theorem wordLetters_succ {l : ℕ} (b : Fin (l + 1) → List I) :
    wordLetters b = wordLetters (fun m => b m.castSucc) ++
      (b (Fin.last l)).map fun i => (l + 1, i) := by
  rw [wordLetters, wordLetters, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton]
  rfl

/-- The number of red strands on the left of a letter is at most their number. -/
theorem le_of_mem_wordLetters {l : ℕ} {b : Fin l → List I} {p : ℕ × I}
    (hp : p ∈ wordLetters b) : p.1 ≤ l := by
  obtain ⟨L, hL, hpL⟩ := List.mem_flatten.1 hp
  obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hL
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hpL
  exact m.isLt

variable (C : CartanDatum I)

/-- The vector of words as a fold over their letters. -/
theorem wordVector_eq_foldl : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (b : Fin l → List I),
    wordVector C lam b = (wordLetters b).foldl (fun x p => lowerGen C lam p.1 p.2 x)
      (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
  | 0, lam, b => rfl
  | l + 1, lam, b => by
    have key : ∀ (P : List (ℕ × I)), (∀ p ∈ P, p.1 ≤ l) → ∀ x,
        P.foldl (fun x p => lowerGen C lam p.1 p.2 x) (PiTensorProduct.snocTensor
            (fun m => IntegrableModule.RootForm C (lam m)) x (vector C (lam (Fin.last l)))) =
          PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
            (P.foldl (fun x p => lowerGen C (fun m => lam m.castSucc) p.1 p.2 x) x)
            (vector C (lam (Fin.last l))) := by
      intro P
      induction P with
      | nil => exact fun _ x => rfl
      | cons p P ih =>
        intro hP x
        rw [List.foldl_cons, List.foldl_cons, lowerGen_snocTensor C lam p.2 (hP p List.mem_cons_self),
          ih fun p' hp' => hP p' (List.mem_cons_of_mem _ hp')]
    rw [wordVector, wordVector_eq_foldl, wordLetters_succ, List.foldl_append, List.foldl_map,
      ← key _ (fun p hp => le_of_mem_wordLetters hp), PiTensorProduct.snocTensor_tprod]
    congr 3
    funext m
    cases m using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast m => rw [Fin.snoc_castSucc]

variable {C} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I} (s : StendhalTriple lam ν)

/-- The letters of a triple, each with the number of red strands on its left. -/
def tripleLetters : List (ℕ × I) :=
  List.ofFn fun a : Fin (Multiset.card ν) =>
    (Finset.card {m : Fin l | (s.kappa m).val ≤ a.val}, s.seq.1 a)

variable (C) in
/-- The standard vector as a fold over the letters of the triple. -/
theorem standardVector_eq_foldl :
    Carrier.standardVector C lam s = (tripleLetters s).foldl
      (fun x p => lowerGen C lam p.1 p.2 x)
      (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) := by
  rw [Carrier.standardVector, Fin.foldl_eq_finRange_foldl, tripleLetters, List.ofFn_eq_map,
    List.foldl_map]
  rfl

/-- The places of the red strands increase. -/
theorem kappaOrCard_le_succ (p : ℕ) : kappaOrCard s p ≤ kappaOrCard s (p + 1) := by
  by_cases h : p + 1 < l
  · rw [kappaOrCard, kappaOrCard, dif_pos h, dif_pos (by omega)]
    exact s.kappa.monotone (Nat.le_succ p)
  · rw [kappaOrCard, kappaOrCard, dif_neg h]
    split_ifs with h'
    · exact Nat.le_of_lt_succ (s.kappa ⟨p, h'⟩).isLt
    · exact le_rfl

/-- There are at most as many places as black strands. -/
theorem kappaOrCard_le_card (p : ℕ) : kappaOrCard s p ≤ Multiset.card ν := by
  rw [kappaOrCard]
  split_ifs with h
  · exact Nat.le_of_lt_succ (s.kappa ⟨p, h⟩).isLt
  · exact le_rfl

/-- The black strands after the red strand `p` have `p + 1` red strands on their left. -/
theorem take_tripleLetters_succ {p : ℕ} (hp : p < l) :
    (tripleLetters s).take (kappaOrCard s (p + 1)) =
      (tripleLetters s).take (kappaOrCard s p) ++
        (blacksAfter s p).map fun i => (p + 1, i) := by
  have hle := kappaOrCard_le_succ s p
  have hcard := kappaOrCard_le_card s (p + 1)
  conv_lhs => rw [show kappaOrCard s (p + 1) =
    kappaOrCard s p + (kappaOrCard s (p + 1) - kappaOrCard s p) by omega, List.take_add]
  congr 1
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · simp only [List.length_take, List.length_drop, List.length_map, blacksAfter, tripleLetters,
      List.length_ofFn]
  simp only [List.length_take, List.length_drop, tripleLetters, List.length_ofFn] at h1
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, blacksAfter, tripleLetters,
    List.getElem_ofFn, Prod.mk.injEq, and_true]
  have hfilter : ({m : Fin l | (s.kappa m).val ≤ kappaOrCard s p + j} : Finset (Fin l)) =
      Finset.Iic ⟨p, hp⟩ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hm
      have hlt : p + 1 ≤ m.val := by rw [Fin.le_def] at hm; simp only at hm; omega
      have hp1 : p + 1 < l := lt_of_le_of_lt hlt m.isLt
      have hmon : (s.kappa ⟨p + 1, hp1⟩).val ≤ (s.kappa m).val := s.kappa.monotone hlt
      have he : kappaOrCard s (p + 1) = (s.kappa ⟨p + 1, hp1⟩).val := dif_pos hp1
      omega
    · have hmon : (s.kappa m).val ≤ (s.kappa ⟨p, hp⟩).val := s.kappa.monotone h
      have he : kappaOrCard s p = (s.kappa ⟨p, hp⟩).val := dif_pos hp
      omega
  rw [hfilter, Fin.card_Iic]

/-- The letters of a triple without black strands on the left of all red ones are those of its
words. -/
theorem tripleLetters_eq (h0 : kappaOrCard s 0 = 0) :
    tripleLetters s = wordLetters fun m : Fin l => blacksAfter s m := by
  have key : ∀ p ≤ l, (tripleLetters s).take (kappaOrCard s p) =
      wordLetters fun m : Fin p => blacksAfter s m := by
    intro p
    induction p with
    | zero => intro _; rw [h0, List.take_zero]; rfl
    | succ p ih =>
      intro hp
      rw [take_tripleLetters_succ s (by omega), ih (by omega), wordLetters_succ]
      rfl
  rw [← key l le_rfl, List.take_of_length_le]
  rw [tripleLetters, List.length_ofFn, kappaOrCard, dif_neg (lt_irrefl l)]

variable (C) in
/-- **The standard vector is the vector of the words** between the red strands. -/
theorem standardVector_eq_wordVector (h0 : kappaOrCard s 0 = 0) :
    Carrier.standardVector C lam s = wordVector C lam fun m : Fin l => blacksAfter s m := by
  rw [standardVector_eq_foldl, tripleLetters_eq s h0, wordVector_eq_foldl]

variable (C) in
/-- **The standard vector vanishes** with a black strand on the left of all red ones. -/
theorem standardVector_eq_zero (h0 : kappaOrCard s 0 ≠ 0) :
    Carrier.standardVector C lam s = 0 := by
  have hcard : 0 < Multiset.card ν :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (kappaOrCard_le_card s 0)
  have hnone : ({m : Fin l | (s.kappa m).val ≤ 0} : Finset (Fin l)).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ hm => h0 ?_)
    have hl : 0 < l := m.pos
    have hmon : (s.kappa ⟨0, hl⟩).val ≤ (s.kappa m).val := s.kappa.monotone (Nat.zero_le _)
    rw [kappaOrCard, dif_pos hl]
    omega
  have hP : tripleLetters s = (0, s.seq.1 ⟨0, hcard⟩) :: (tripleLetters s).tail := by
    have hne : tripleLetters s ≠ [] :=
      List.ne_nil_of_length_pos (by rw [tripleLetters, List.length_ofFn]; exact hcard)
    conv_lhs => rw [← List.cons_head_tail hne]
    congr 1
    rw [List.head_eq_getElem]
    simp only [tripleLetters, List.getElem_ofFn, hnone]
  rw [standardVector_eq_foldl, hP, List.foldl_cons]
  simp only [lowerGen_zero, LinearMap.zero_apply]
  generalize (tripleLetters s).tail = P
  induction P with
  | nil => rfl
  | cons p P ih => rw [List.foldl_cons, map_zero, ih]

/-- **Every family of words occurs** in a triple without black strands on the left of all red
ones. -/
theorem exists_triple_blacksAfter (lam : Fin l → I → ℕ) (b : Fin l → List I) :
    ∃ (ν : Multiset I) (t : StendhalTriple lam ν),
      kappaOrCard t 0 = 0 ∧ ∀ m : Fin l, blacksAfter t m = b m := by
  let L := (List.ofFn b).flatten
  let pre : ℕ → ℕ := fun p => ((List.ofFn b).map List.length).take p |>.sum
  have hcard : Multiset.card (L : Multiset I) = L.length := Multiset.coe_card L
  have hpre : ∀ p, pre p ≤ L.length := fun p => by
    rw [List.length_flatten]
    exact List.Sublist.sum_le_sum (List.take_sublist _ _) fun _ _ => Nat.zero_le _
  have hmono : Monotone pre := fun p p' h =>
    List.Sublist.sum_le_sum (List.take_sublist_take_left h) fun _ _ => Nat.zero_le _
  let t : StendhalTriple lam (L : Multiset I) :=
    { seq := seqOfList L rfl
      kappa := ⟨fun m => ⟨pre m, Nat.lt_succ_of_le ((hpre m).trans hcard.ge)⟩,
        fun _ _ h => hmono h⟩ }
  have hk : ∀ p ≤ l, kappaOrCard t p = pre p := fun p hp => by
    rw [kappaOrCard]
    split_ifs with h
    · rfl
    · obtain rfl : p = l := by omega
      show Multiset.card (L : Multiset I) = (((List.ofFn b).map List.length).take p).sum
      rw [hcard, List.take_of_length_le (by simp), ← List.length_flatten]
  refine ⟨_, t, by rw [hk 0 (Nat.zero_le l)]; simp [pre], fun m => ?_⟩
  rw [blacksAfter, hk m m.isLt.le, hk (m + 1) m.isLt]
  have hseq : List.ofFn t.seq.1 = L :=
    List.ext_getElem (by simp [hcard]) fun j _ _ => by simp [t, seqOfList]
  rw [hseq, ← List.drop_take]
  show (L.take (((List.ofFn b).map List.length).take (m + 1)).sum).drop
    (((List.ofFn b).map List.length).take m).sum = b m
  rw [List.drop_take_succ_flatten_eq_getElem (List.ofFn b) m (by simp), List.getElem_ofFn]

end FloerLinks.Webster
