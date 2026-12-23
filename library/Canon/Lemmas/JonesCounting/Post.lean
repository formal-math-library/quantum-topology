import Canon.Lemmas.Complexity.PolyTime.Finite
import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.Complexity.Words
import Canon.Lemmas.JonesApproximation.Reduction

/-!
# The computation on the answer to one question

The reduction of a counting problem to the exact evaluation of the Jones polynomial asks one
question and then computes on two words: a word of bits kept from the input, which writes three
numbers in unary, and the answer of the oracle, which writes a list of integers in binary over
Mathlib's machine alphabet. This file shows that such a computation, given by a function of the
typed layer `Complexity.PolyTime`, is a word function computed in polynomial time on every word
over the sum of the two alphabets.

* `Complexity.polyFun_of_polyTime_pair`: a function of a word of bits and a word over the machine
  alphabet that is computed in polynomial time on codes is computed in polynomial time on the
  words in which the letters of the two are mixed.
* `Complexity.intPairs`, `Complexity.intPairs_intListCode`, `Complexity.polyTime_intPairs`: a
  parser of `Complexity.intListCode` defined on every word, which gives the absolute values and
  the signs of the integers.
* `JonesCounting.exists_polyFun_post`: the computation on the kept word and the answer.
-/

namespace Complexity

open PCode Computability

/-- The letters of Mathlib's machine alphabet, each written as itself. -/
local instance instPCodeMachineLetter : PCode Γ' :=
  PCode.ofFintype Γ'

/-! ### Two words in one -/

/-- The code of a word over the machine alphabet: a separator before each letter. -/
theorem enc_list_machineLetter (u : List Γ') :
    (enc u : List (Option Γ')) = u.flatMap fun x => [none, some x] := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change (none : Option Γ') :: (([x] : List Γ').map some ++ encList u) = _
    rw [List.flatMap_cons]
    exact congrArg (fun v => none :: some x :: v) ih

/-- The letters of the first word of a mixed word, each after a separator, marked as the first
component of a pair. -/
def leftLetterCode : Bool ⊕ Γ' → List (Option Bool ⊕ Option Γ')
  | Sum.inl b => [Sum.inl none, Sum.inl (some b)]
  | Sum.inr _ => []

/-- The letters of the second word of a mixed word, each after a separator, marked as the second
component of a pair. -/
def rightLetterCode : Bool ⊕ Γ' → List (Option Bool ⊕ Option Γ')
  | Sum.inl _ => []
  | Sum.inr x => [Sum.inr none, Sum.inr (some x)]

/-- The code of the pair of the two words of a mixed word: the letters of the first word, then
the letters of the second. -/
theorem enc_filterMap_pair (w : List (Bool ⊕ Γ')) :
    (enc (w.filterMap Sum.getLeft?, w.filterMap Sum.getRight?) :
        List (Option Bool ⊕ Option Γ')) =
      w.flatMap leftLetterCode ++ w.flatMap rightLetterCode := by
  change (enc (w.filterMap Sum.getLeft?)).map Sum.inl ++
    (enc (w.filterMap Sum.getRight?)).map Sum.inr = _
  rw [enc_list_bool, enc_list_machineLetter]
  congr 1
  · induction w with
    | nil => rfl
    | cons x w ih =>
      cases x with
      | inl b =>
        rw [List.flatMap_cons, ← ih]
        rfl
      | inr y =>
        rw [List.flatMap_cons, ← ih]
        rfl
  · induction w with
    | nil => rfl
    | cons x w ih =>
      cases x with
      | inl b =>
        rw [List.flatMap_cons, ← ih]
        rfl
      | inr y =>
        rw [List.flatMap_cons, ← ih]
        rfl

/-- A function of a word of bits and a word over the machine alphabet, with words of bits as
values, that is computed in polynomial time on codes is computed in polynomial time on the mixed
words: the words over the sum of the two alphabets, read as the pair of the word of their letters
of the first kind and the word of their letters of the second kind. -/
theorem polyFun_of_polyTime_pair {F : List Bool × List Γ' → List Bool} (hF : PolyTime F) :
    PolyFun fun w : List (Bool ⊕ Γ') =>
      F (w.filterMap Sum.getLeft?, w.filterMap Sum.getRight?) := by
  obtain ⟨g, hg, hg'⟩ := hF
  have h₁ : PolyFun fun w : List (Bool ⊕ Γ') => w.flatMap leftLetterCode := polyFun_flatMap _
  have h₂ : PolyFun fun w : List (Bool ⊕ Γ') => w.flatMap rightLetterCode := polyFun_flatMap _
  have h₃ : PolyFunOn Set.univ fun w : List (Bool ⊕ Γ') =>
      g (w.flatMap leftLetterCode ++ w.flatMap rightLetterCode) :=
    hg.comp ((h₁.polyFunOn _).append (h₂.polyFunOn _)) fun w _ =>
      ⟨_, enc_filterMap_pair w⟩
  have h₄ : PolyFun (List.filterMap fun x : Option Bool => x) := polyFun_filterMap _
  exact (h₄.comp_polyFunOn h₃).congr fun w _ => by
    rw [← enc_filterMap_pair, hg']
    exact filterMap_enc_list_bool _

/-! ### A parser of lists of integers on all words -/

/-- The bit that a letter of the machine alphabet writes, as a list: empty for the other
letters. -/
def letterBits : Γ' → List Bool
  | Γ'.bit b => [b]
  | _ => []

/-- Whether a letter of the machine alphabet is the comma. -/
def isComma : Γ' → Bool
  | Γ'.comma => true
  | _ => false

/-- One step of the parser of lists of integers. The state holds the pairs read so far, the last
one first, and the bits read since the last comma. A comma closes an integer: the first of these
bits is its sign and the others write its absolute value in binary, highest digit first. A bit is
added to the bits read; the other letters are passed over. -/
def intPairStep (s : List (ℕ × Bool) × List Bool) (x : Γ') : List (ℕ × Bool) × List Bool :=
  bif isComma x then
    ((JonesApproximation.dyadicOfBits.natOfBits s.2.tail, s.2.head?.getD false) :: s.1, [])
  else (s.1, s.2 ++ letterBits x)

/-- The absolute values and the signs, `true` for a negative integer, of the integers that a word
over the machine alphabet writes; the parser of `Complexity.intListCode`, defined on every
word. -/
def intPairs (u : List Γ') : List (ℕ × Bool) :=
  (u.foldl intPairStep ([], [])).1.reverse

/-- Reading bits adds them to the bits read. -/
theorem foldl_intPairStep_bits (bs : List Bool) (acc : List (ℕ × Bool)) (cur : List Bool) :
    (bs.map Γ'.bit).foldl intPairStep (acc, cur) = (acc, cur ++ bs) := by
  induction bs generalizing cur with
  | nil => rw [List.map_nil, List.foldl_nil, List.append_nil]
  | cons b bs ih =>
    rw [List.map_cons, List.foldl_cons]
    change (bs.map Γ'.bit).foldl intPairStep (acc, cur ++ [b]) = _
    rw [ih, List.append_assoc]
    rfl

/-- The binary numeral of a number is a word of bits that writes the number, highest digit
first. -/
theorem exists_binaryNat_eq_map_bit (n : ℕ) :
    ∃ ds : List Bool, binaryNat n = ds.map Γ'.bit ∧
      JonesApproximation.dyadicOfBits.natOfBits ds = n := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨[false], rfl, rfl⟩
  · refine ⟨n.bits.reverse, ?_, ?_⟩
    · rw [binaryNat, if_neg hn, List.map_reverse]
    · rw [natOfBits_eq_bitsVal_reverse, List.reverse_reverse, TM2.bitsVal_bits]

/-- Reading the numeral of an integer and the comma after it adds its absolute value and its
sign to the pairs read. -/
theorem foldl_intPairStep_binaryInt (z : ℤ) (acc : List (ℕ × Bool)) (w : List Γ') :
    (binaryInt z ++ Γ'.comma :: w).foldl intPairStep (acc, []) =
      w.foldl intPairStep ((z.natAbs, decide (z < 0)) :: acc, []) := by
  obtain ⟨ds, hds, hval⟩ := exists_binaryNat_eq_map_bit z.natAbs
  have e : binaryInt z = (decide (z < 0) :: ds).map Γ'.bit := by
    rw [binaryInt, hds, List.map_cons]
  rw [List.foldl_append, e, foldl_intPairStep_bits, List.foldl_cons, List.nil_append]
  change w.foldl intPairStep
    ((JonesApproximation.dyadicOfBits.natOfBits ds, decide (z < 0)) :: acc, []) = _
  rw [hval]

/-- On the word that writes a list of integers, the parser gives the absolute values and the
signs of the integers, in order. -/
theorem intPairs_intListCode (l : List ℤ) :
    intPairs (intListCode l) = l.map fun z => (z.natAbs, decide (z < 0)) := by
  have h : ∀ (l : List ℤ) (acc : List (ℕ × Bool)),
      (intListCode l).foldl intPairStep (acc, []) =
        ((l.map fun z : ℤ => (z.natAbs, decide (z < 0))).reverse ++ acc, []) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons z l ih =>
      intro acc
      have e : intListCode (z :: l) = binaryInt z ++ Γ'.comma :: intListCode l := by
        simp [intListCode]
      rw [e, foldl_intPairStep_binaryInt, ih, List.map_cons, List.reverse_cons,
        List.append_assoc]
      rfl
  rw [intPairs, h, List.append_nil, List.reverse_reverse]

/-- The number that a list of bits writes has at most as many binary digits as the list has
bits. -/
theorem size_natOfBits_le (l : List Bool) :
    (JonesApproximation.dyadicOfBits.natOfBits l).size ≤ l.length := by
  rw [Nat.size_le, JonesApproximation.dyadicOfBits.natOfBits]
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := l.reverse.map Bool.toNat)
    Nat.one_lt_two fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      cases b <;> decide
  rwa [List.length_map, List.length_reverse] at h

/-- A step of the parser adds at most two letters to the code of the state. -/
theorem size_intPairStep_le (s : List (ℕ × Bool) × List Bool) (x : Γ') :
    size (intPairStep s x) ≤ size s + 2 := by
  obtain ⟨acc, cur⟩ := s
  have hb : ∀ b : Bool, size b = 1 := fun _ => rfl
  by_cases hx : isComma x = true
  · have e : intPairStep (acc, cur) x =
        ((JonesApproximation.dyadicOfBits.natOfBits cur.tail, cur.head?.getD false) :: acc,
          []) := by
      rw [intPairStep, hx]
      rfl
    have h₁ := size_natOfBits_le cur.tail
    have h₂ : cur.tail.length ≤ cur.length := by
      rw [List.length_tail]
      exact Nat.sub_le _ _
    rw [e, size_prod, size_prod, size_cons, size_prod, size_nil, size_nat, hb,
      size_list_bool]
    dsimp only
    omega
  · have e : intPairStep (acc, cur) x = (acc, cur ++ letterBits x) := by
      rw [intPairStep, Bool.not_eq_true _ |>.mp hx]
      rfl
    have h₁ : (letterBits x).length ≤ 1 := by
      cases x <;> simp [letterBits]
    rw [e, size_prod, size_prod, size_append, size_list_bool, size_list_bool]
    dsimp only
    omega

/-- The parser of lists of integers is computed in polynomial time. -/
theorem polyTime_intPairs : PolyTime intPairs := by
  have hcur : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' => p.2.1.2 :=
    PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hacc : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' => p.2.1.1 :=
    PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hx : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' => p.2.2 :=
    PolyTime.snd'.comp PolyTime.snd'
  have hc : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' => isComma p.2.2 :=
    (PolyTime.of_finite isComma).comp hx
  have hn : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' =>
      JonesApproximation.dyadicOfBits.natOfBits p.2.1.2.tail :=
    polyTime_natOfBits.comp hcur.tail
  have hs : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' =>
      p.2.1.2.head?.getD false :=
    hcur.head?.getD (polyTime_const false)
  have hb : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' =>
      letterBits p.2.2 :=
    (PolyTime.of_finite letterBits).comp hx
  have hstep : PolyTime fun p : List Γ' × (List (ℕ × Bool) × List Bool) × Γ' =>
      intPairStep p.2.1 p.2.2 :=
    PolyTime.bif hc (((hn.prodMk hs).cons hacc).prodMk (polyTime_const []))
      (hacc.prodMk (hcur.append hb))
  have hfold := PolyTime.foldl_of_size_le_add (f := fun _ : List Γ' => intPairStep)
    (init := fun _ => ([], [])) (l := fun u => u) hstep (polyTime_const _) polyTime_id
    (Polynomial.C 2) fun c b a _ => by
      rw [Polynomial.eval_C]
      exact size_intPairStep_le b a
  exact hfold.fst.reverse

end Complexity

namespace JonesCounting

open Complexity Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **The computation on the kept word and the answer.** Let `dec` be computed in polynomial
time from a list of pairs of a number and a sign and three numbers in unary. Then some function
`Post` of a word of bits and a word over the machine alphabet is computed in polynomial time on
the mixed words, and on the unary code of three numbers `N`, `E`, `e` and the word that writes a
list of integers it gives the binary digits of the value of `dec` at the absolute values and the
signs of the integers and at `N`, `E`, `e`. -/
theorem exists_polyFun_post {dec : List (ℕ × Bool) → ℕ → ℕ → ℕ → ℕ}
    (hdec : PolyTime (fun p : List (ℕ × Bool) × List Unit × List Unit × List Unit =>
      dec p.1 p.2.1.length p.2.2.1.length p.2.2.2.length)) :
    ∃ Post : List Bool → List Γ' → List Bool,
      PolyFun (fun w : List (Bool ⊕ Γ') =>
        Post (w.filterMap Sum.getLeft?) (w.filterMap Sum.getRight?)) ∧
      ∀ (l : List ℤ) (N E e : ℕ),
        Post (JonesApproximation.unaryCodeU [List.replicate N (), List.replicate E (),
          List.replicate e ()]) (intListCode l) =
          encodeNat (dec (l.map fun z => (z.natAbs, decide (z < 0))) N E e) := by
  refine ⟨fun a u => Nat.bits (dec (intPairs u) ((unaryDecode a).getD 0 []).length
    ((unaryDecode a).getD 1 []).length ((unaryDecode a).getD 2 []).length), ?_, ?_⟩
  · have hL : PolyTime fun p : List Bool × List Γ' => unaryDecode p.1 :=
      polyTime_unaryDecode.comp PolyTime.fst'
    have hu : PolyTime fun p : List Bool × List Γ' => intPairs p.2 :=
      polyTime_intPairs.comp PolyTime.snd'
    have h₀ : PolyTime fun p : List Bool × List Γ' => (unaryDecode p.1).getD 0 [] :=
      PolyTime.listGetD hL (polyTime_const (List.replicate 0 ())) (polyTime_const [])
    have h₁ : PolyTime fun p : List Bool × List Γ' => (unaryDecode p.1).getD 1 [] :=
      PolyTime.listGetD hL (polyTime_const (List.replicate 1 ())) (polyTime_const [])
    have h₂ : PolyTime fun p : List Bool × List Γ' => (unaryDecode p.1).getD 2 [] :=
      PolyTime.listGetD hL (polyTime_const (List.replicate 2 ())) (polyTime_const [])
    exact polyFun_of_polyTime_pair
      (hdec.comp (hu.prodMk (h₀.prodMk (h₁.prodMk h₂)))).natBits
  · intro l N E e
    have hd : unaryDecode (JonesApproximation.unaryCodeU
        [List.replicate N (), List.replicate E (), List.replicate e ()]) =
        [List.replicate N (), List.replicate E (), List.replicate e ()] := by
      have h := JonesApproximation.unaryCodeU_map [N, E, e]
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil] at h
      rw [h, unaryDecode_unaryCode]
      rfl
    change Nat.bits _ = _
    rw [hd, intPairs_intListCode, encodeNat_eq_bits]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_replicate]

end JonesCounting
