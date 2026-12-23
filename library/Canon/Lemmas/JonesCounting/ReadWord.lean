import Canon.Lemmas.JonesCounting.Post

/-!
# Reading a list of numbers and the bits after it from a word

The input words of the link polynomial problems are the code of a list of natural numbers
followed by a row of bits. This file gives the parser of such words on the typed layer: one pass
over the word that returns the numbers written before the last comma and the bits written after
it, defined on every word, with its value on the words of that form and its polynomial running
time.
-/

namespace Complexity

open PCode Computability

attribute [local instance] instPCodeMachineLetter

/-- One step of the parser of lists of numbers. The state holds the numbers read so far, the
last one first, and the bits read since the last comma. A comma closes a number, written by
these bits in binary, highest digit first. A bit is added to the bits read; the other letters
are passed over. -/
def natsBitsStep (s : List ℕ × List Bool) (x : Γ') : List ℕ × List Bool :=
  bif isComma x then (JonesApproximation.dyadicOfBits.natOfBits s.2 :: s.1, [])
  else (s.1, s.2 ++ letterBits x)

/-- The numbers that a word over the machine alphabet writes before its last comma, and the
bits that it writes after that comma; the parser of a word `natListCode l` followed by bits,
defined on every word. -/
def readNatsBits (w : List Γ') : List ℕ × List Bool :=
  ((w.foldl natsBitsStep ([], [])).1.reverse, (w.foldl natsBitsStep ([], [])).2)

/-- Reading bits adds them to the bits read. -/
theorem foldl_natsBitsStep_bits (bs : List Bool) (acc : List ℕ) (cur : List Bool) :
    (bs.map Γ'.bit).foldl natsBitsStep (acc, cur) = (acc, cur ++ bs) := by
  induction bs generalizing cur with
  | nil => rw [List.map_nil, List.foldl_nil, List.append_nil]
  | cons b bs ih =>
    rw [List.map_cons, List.foldl_cons]
    change (bs.map Γ'.bit).foldl natsBitsStep (acc, cur ++ [b]) = _
    rw [ih, List.append_assoc]
    rfl

/-- Reading the numeral of a number and the comma after it adds the number to the numbers
read. -/
theorem foldl_natsBitsStep_binaryNat (n : ℕ) (acc : List ℕ) (w : List Γ') :
    (binaryNat n ++ Γ'.comma :: w).foldl natsBitsStep (acc, []) =
      w.foldl natsBitsStep (n :: acc, []) := by
  obtain ⟨ds, hds, hval⟩ := exists_binaryNat_eq_map_bit n
  rw [List.foldl_append, hds, foldl_natsBitsStep_bits, List.foldl_cons, List.nil_append]
  change w.foldl natsBitsStep (JonesApproximation.dyadicOfBits.natOfBits ds :: acc, []) = _
  rw [hval]

/-- Reading the word of a list of numbers adds the numbers to the numbers read. -/
theorem foldl_natsBitsStep_natListCode (l : List ℕ) (acc : List ℕ) (w : List Γ') :
    (natListCode l ++ w).foldl natsBitsStep (acc, []) =
      w.foldl natsBitsStep (l.reverse ++ acc, []) := by
  induction l generalizing acc with
  | nil => rfl
  | cons n l ih =>
    have e : natListCode (n :: l) ++ w = binaryNat n ++ Γ'.comma :: (natListCode l ++ w) := by
      simp [natListCode]
    rw [e, foldl_natsBitsStep_binaryNat, ih, List.reverse_cons, List.append_assoc]
    rfl

/-- On the word of a list of numbers followed by a row of bits, the parser gives the list and
the row. -/
theorem readNatsBits_natListCode_append (l : List ℕ) (bs : List Bool) :
    readNatsBits (natListCode l ++ bs.map Γ'.bit) = (l, bs) := by
  rw [readNatsBits, foldl_natsBitsStep_natListCode, foldl_natsBitsStep_bits, List.append_nil,
    List.reverse_reverse, List.nil_append]

/-- On the word of a list of numbers, the parser gives the list and no bits. -/
theorem readNatsBits_natListCode (l : List ℕ) : readNatsBits (natListCode l) = (l, []) := by
  have h := readNatsBits_natListCode_append l []
  rwa [List.map_nil, List.append_nil] at h

/-- A step of the parser adds at most two letters to the code of the state. -/
theorem size_natsBitsStep_le (s : List ℕ × List Bool) (x : Γ') :
    size (natsBitsStep s x) ≤ size s + 2 := by
  obtain ⟨acc, cur⟩ := s
  by_cases hx : isComma x = true
  · have e : natsBitsStep (acc, cur) x =
        (JonesApproximation.dyadicOfBits.natOfBits cur :: acc, []) := by
      rw [natsBitsStep, hx]
      rfl
    have h₁ := size_natOfBits_le cur
    rw [e, size_prod, size_prod, size_cons, size_nil, size_nat, size_list_bool]
    dsimp only
    omega
  · have e : natsBitsStep (acc, cur) x = (acc, cur ++ letterBits x) := by
      rw [natsBitsStep, Bool.not_eq_true _ |>.mp hx]
      rfl
    have h₁ : (letterBits x).length ≤ 1 := by
      cases x <;> simp [letterBits]
    rw [e, size_prod, size_prod, size_append, size_list_bool, size_list_bool]
    dsimp only
    omega

/-- The parser of lists of numbers followed by bits is computed in polynomial time. -/
theorem polyTime_readNatsBits : PolyTime readNatsBits := by
  have hcur : PolyTime fun p : List Γ' × (List ℕ × List Bool) × Γ' => p.2.1.2 :=
    PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hacc : PolyTime fun p : List Γ' × (List ℕ × List Bool) × Γ' => p.2.1.1 :=
    PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hx : PolyTime fun p : List Γ' × (List ℕ × List Bool) × Γ' => p.2.2 :=
    PolyTime.snd'.comp PolyTime.snd'
  have hc : PolyTime fun p : List Γ' × (List ℕ × List Bool) × Γ' => isComma p.2.2 :=
    (PolyTime.of_finite isComma).comp hx
  have hn : PolyTime fun p : List Γ' × (List ℕ × List Bool) × Γ' =>
      JonesApproximation.dyadicOfBits.natOfBits p.2.1.2 :=
    polyTime_natOfBits.comp hcur
  have hb : PolyTime fun p : List Γ' × (List ℕ × List Bool) × Γ' => letterBits p.2.2 :=
    (PolyTime.of_finite letterBits).comp hx
  have hstep : PolyTime fun p : List Γ' × (List ℕ × List Bool) × Γ' =>
      natsBitsStep p.2.1 p.2.2 :=
    PolyTime.bif hc ((hn.cons hacc).prodMk (polyTime_const [])) (hacc.prodMk (hcur.append hb))
  have hfold := PolyTime.foldl_of_size_le_add (f := fun _ : List Γ' => natsBitsStep)
    (init := fun _ => ([], [])) (l := fun u => u) hstep (polyTime_const _) polyTime_id
    (Polynomial.C 2) fun c b a _ => by
      rw [Polynomial.eval_C]
      exact size_natsBitsStep_le b a
  exact hfold.fst.reverse.prodMk hfold.snd

end Complexity
