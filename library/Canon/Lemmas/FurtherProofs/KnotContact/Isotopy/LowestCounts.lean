/-
The lowest parts of counts of discs of a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CutWords
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestParts

/-!
# Lowest parts of counts

The words of discs can be read along the boundary, so those of lowest degree are the words of the
triple.  One degree above, the differential of any element is a relation.

## Main results

* `KnotContact.DiscKind.Count.HasPathWords.pureWords_lowestRing`, `leftWords_lowestLeft`,
  `rightWords_lowestRight`: counts in lowest degree.
* `KnotContact.LinkChoices.HasValues.toCokernelRing_wordDer`: differentials are relations.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

section Chords

variable {c : LinkChord K p}

/-- No chord begins and ends at the point. -/
theorem LinkChord.start_mem_or_finish_mem :
    c.start ∈ unitConormal K ∨ c.finish ∈ unitConormal K := by
  by_contra! h
  have h1 := c.start_mem.resolve_left h.1
  have h2 : c.finish ∈ unitFibre p := c.finish_mem.resolve_left h.2
  have h3 : c.start.1 + c.length • c.start.2 = p := h2.1
  rw [h1.1, add_eq_left, smul_eq_zero] at h3
  exact h3.elim c.length_pos.ne' fun h3 => by simpa [h3] using h1.2

/-- A chord that does not end on the torus goes to the point. -/
theorem LinkChord.isFromKnot_of_notMem (h : c.finish ∉ unitConormal K) : c.IsFromKnot :=
  ⟨c.start_mem_or_finish_mem.resolve_right h, c.finish_mem.resolve_left h⟩

/-- A chord that does not begin on the torus begins at the point. -/
theorem LinkChord.isToKnot_of_notMem (h : c.start ∉ unitConormal K) : c.IsToKnot :=
  ⟨c.start_mem.resolve_left h, c.start_mem_or_finish_mem.resolve_left h⟩

/-- Chords to the point have positive degree. -/
theorem LinkChord.degree_pos_of_notMem (h : c.finish ∉ unitConormal K) : 0 < c.degree := by
  rw [LinkChord.degree, dif_neg fun h' => h h'.2, if_pos (isFromKnot_of_notMem h)]
  split_ifs <;> omega

end Chords

section Composable

variable {s t : Prop} {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
  {b : Fin k → LinkChord K p}

/-- The component where an arc begins, from that where the letter before it ends. -/
theorem IsComposable.start_mem_iff (h : IsComposable s t β b) (i : Fin k) :
    (b i).start ∈ unitConormal K ↔
      (Fin.snoc (fun i => (b i).finish ∈ unitConormal K) t : Fin (k + 1) → Prop) i.succ :=
  iff_of_eq (congrFun h.1 i.succ)

/-- A letter of degree `0` is pure if the next one has degree `0` too, or if the word ends with it
on the torus. -/
theorem IsComposable.isPure (h : IsComposable s t β b) {i : Fin k} (hi : (b i).degree = 0)
    (hi' : ∀ j : Fin k, (j : ℕ) = i + 1 → (b j).degree = 0) (ht : (i : ℕ) + 1 = k → t) :
    (b i).IsPure := by
  have h1 {j : Fin k} (hj : (b j).degree = 0) : (b j).finish ∈ unitConormal K := by
    by_contra h2
    exact (LinkChord.degree_pos_of_notMem h2).ne' hj
  refine ⟨(h.start_mem_iff i).2 ?_, h1 hi⟩
  obtain h2 | h2 := (Nat.succ_le_of_lt i.isLt).eq_or_lt
  · have h3 : i.succ = Fin.last k := Fin.ext h2
    rw [h3, Fin.snoc_last]
    exact ht h2
  · have h3 : i.succ = Fin.castSucc ⟨i + 1, h2⟩ := rfl
    rw [h3, Fin.snoc_castSucc]
    exact h1 (hi' _ rfl)

/-- A word from the torus to the point ends with a chord to the torus from the point. -/
theorem IsComposable.exists_last (h : IsComposable s t β b) (hs : s) (ht : ¬t) :
    ∃ i : Fin k, (i : ℕ) + 1 = k ∧ (b i).start ∉ unitConormal K ∧ β i.succ = 1 := by
  cases k with
  | zero => exact absurd (cast (congrFun h.1 0) hs) ht
  | succ k =>
    have h1 : (b (Fin.last k)).start ∉ unitConormal K := fun h1 => ht (by
      simpa using (h.start_mem_iff (Fin.last k)).1 h1)
    exact ⟨Fin.last k, rfl, h1, (h.2 _).resolve_left h1⟩

/-- A word from the point to the torus begins with a chord to the point from the torus. -/
theorem IsComposable.exists_first (h : IsComposable s t β b) (hs : ¬s) (ht : t) :
    ∃ i : Fin k, (i : ℕ) = 0 ∧ (b i).finish ∉ unitConormal K ∧ β 0 = 1 := by
  cases k with
  | zero => exact absurd (cast (congrFun h.1 0).symm ht) hs
  | succ k => exact ⟨0, rfl, fun h1 => hs (cast (congrFun h.1 0).symm h1), (h.2 0).resolve_left hs⟩

end Composable

/-- The words that are pure of degree `0`. -/
private def fixedWords : Submonoid (ChordWord (LinkChord K p)) :=
  ((((pureWords (K := K) (p := p)).comp lowestRing : _ →+* _) : _ →* _).comp
    (MonoidAlgebra.of ℤ[T;T⁻¹] _)).eqLocusM (MonoidAlgebra.of ℤ[T;T⁻¹] _)

private theorem mem_fixedWords {w : ChordWord (LinkChord K p)} : w ∈ fixedWords ↔
    pureWords (lowestRing (MonoidAlgebra.of ℤ[T;T⁻¹] _ w)) = MonoidAlgebra.of ℤ[T;T⁻¹] _ w :=
  Iff.rfl

private theorem inl_mem_fixedWords (γ : Multiplicative (ℤ × ℤ)) :
    Monoid.Coprod.inl γ ∈ fixedWords (K := K) (p := p) := by
  rw [mem_fixedWords, lowestRing_inl, pureWords_inl]

private theorem chordLetter_mem_fixedWords (c : PureChord K p 0) :
    chordLetter c.1 ∈ fixedWords (K := K) (p := p) := by
  rw [mem_fixedWords, lowestRing_chordLetter, pureWords_chordLetter]

/-- The part of a word before a letter if it has pure letters of degree `0`. -/
private theorem wordBefore_mem {R X : Type} {C : DiscCount R X (LinkChord K p)} {a : X}
    {D : C.disc a} {k : Fin (C.arity D)}
    (h : ∀ j < k, (C.chord D j).IsPure ∧ (C.chord D j).degree = 0) :
    C.wordBefore D k ∈ fixedWords := by
  refine mul_mem (inl_mem_fixedWords _) (list_prod_mem fun x hx => ?_)
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hx
  rw [List.getElem_ofFn]
  exact mul_mem (chordLetter_mem_fixedWords
    ⟨_, h _ (Fin.lt_def.2 (lt_of_lt_of_le hj (min_le_left _ _)))⟩) (inl_mem_fixedWords _)

/-- The part of a word after a letter if it has pure letters of degree `0`. -/
private theorem wordAfter_mem {R X : Type} {C : DiscCount R X (LinkChord K p)} {a : X}
    {D : C.disc a} {k : Fin (C.arity D)}
    (h : ∀ j > k, (C.chord D j).IsPure ∧ (C.chord D j).degree = 0) :
    C.wordAfter D k ∈ fixedWords := by
  refine mul_mem (inl_mem_fixedWords _) (list_prod_mem fun x hx => ?_)
  obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hx
  rw [List.getElem_ofFn]
  exact mul_mem (chordLetter_mem_fixedWords ⟨_, h _ (by rw [gt_iff_lt, Fin.lt_def]; simp; omega)⟩)
    (inl_mem_fixedWords _)

namespace DiscKind.Count

variable {X : Type} {𝒟 : DiscKind X (LinkChord K p)} {C : 𝒟.Count} {s t : X → Prop} {deg : X → ℕ}
  {n : ℕ} {a : X}

/-- The value of a count of discs for which `U` is set to one. -/
theorem HasPathWords.value_eq (h : C.HasPathWords s t deg n) (a : X) :
    C.toDiscCount.value a = ∑ i : C.toDiscCount.disc a, (C.sign i : ℤ) •
      MonoidAlgebra.of ℤ[T;T⁻¹] _ (C.toDiscCount.word i) :=
  Finset.sum_congr rfl fun i _ => by
    have h1 : C.toDiscCount.coeff i = (C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i) := rfl
    rw [h1, (h a i).2.2, LaurentPolynomial.T_zero, smul_assoc, one_smul]

/-- A count in lowest degree from the torus to the torus. -/
theorem HasPathWords.pureWords_lowestRing (h : C.HasPathWords s t deg n) (ht : t a)
    (ha : deg a = n) :
    pureWords (lowestRing (C.toDiscCount.value a)) = C.toDiscCount.value a := by
  rw [h.value_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  refine congrArg _ (mem_fixedWords.1 ?_)
  obtain ⟨h1, h2, -⟩ := h a i
  have h3 (j) : (𝒟.chord (C.disc i) j).degree = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega : ∑ j, (𝒟.chord (C.disc i) j).degree = 0) j
      (Finset.mem_univ j)
  exact mul_mem (inl_mem_fixedWords _) (list_prod_mem (List.forall_mem_ofFn_iff.2 fun j =>
    mul_mem (chordLetter_mem_fixedWords ⟨_, h1.isPure (h3 j) (fun _ _ => h3 _) fun _ => ht, h3 j⟩)
      (inl_mem_fixedWords _)))

/-- A word has no lowest part if a letter is not pure of degree `0`. -/
private theorem lowestRing_word_eq_zero {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin k → LinkChord K p} {i : Fin k} (h : ¬((b i).IsPure ∧ (b i).degree = 0)) :
    lowestRing (MonoidAlgebra.of ℤ[T;T⁻¹] _ (alternatingWord β b)) = 0 := by
  simp only [alternatingWord, map_mul, map_list_prod, List.map_ofFn, Function.comp_def]
  refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_ofFn.2 ⟨i, ?_⟩))
  exact mul_eq_zero_of_left (lowestRing_chordLetter_eq_zero h) _

/-- A count has no lowest part if each word has a letter that is not pure of degree `0`. -/
private theorem lowestRing_value_eq_zero_of_exists (h : C.HasPathWords s t deg n)
    (h1 : ∀ i : C.index a,
      ∃ j, ¬((𝒟.chord (C.disc i) j).IsPure ∧ (𝒟.chord (C.disc i) j).degree = 0)) :
    lowestRing (C.toDiscCount.value a) = 0 := by
  rw [h.value_eq, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨j, hj⟩ := h1 i
  rw [map_zsmul]
  exact (congrArg _ (lowestRing_word_eq_zero hj)).trans (smul_zero _)

/-- A count has no lowest part if its words have positive degree. -/
theorem HasPathWords.lowestRing_value_eq_zero (h : C.HasPathWords s t deg n) (ha : deg a ≠ n) :
    lowestRing (C.toDiscCount.value a) = 0 := by
  refine lowestRing_value_eq_zero_of_exists h fun i => ?_
  by_contra! h1
  have h2 : ∑ j, (𝒟.chord (C.disc i) j).degree = 0 := Finset.sum_eq_zero fun j _ => (h1 j).2
  exact ha (by have := (h a i).2.1; omega)

/-- A count between the two components has no lowest part in the ring. -/
theorem HasPathWords.lowestRing_value_eq_zero_of_not_iff (h : C.HasPathWords s t deg n)
    (ha : ¬(s a ↔ t a)) : lowestRing (C.toDiscCount.value a) = 0 := by
  refine lowestRing_value_eq_zero_of_exists h fun i => ?_
  by_cases hs : s a
  · obtain ⟨j, -, h1, -⟩ := (h a i).1.exists_last hs fun ht => ha (iff_of_true hs ht)
    exact ⟨j, fun h2 => h1 h2.1.1⟩
  · obtain ⟨j, -, h1, -⟩ := (h a i).1.exists_first hs (by tauto)
    exact ⟨j, fun h2 => h1 h2.1.2⟩

/-- The words from the torus to the point end with a chord to the torus from the point. -/
theorem HasPathWords.exists_last (h : C.HasPathWords s t deg n) (hs : s a) (ht : ¬t a)
    (i : C.toDiscCount.disc a) : ∃ k : Fin (C.toDiscCount.arity i),
      (k : ℕ) + 1 = C.toDiscCount.arity i ∧ (C.toDiscCount.chord i k).start ∉ unitConormal K ∧
        C.toDiscCount.word i =
          C.toDiscCount.wordBefore i k * chordLetter (C.toDiscCount.chord i k) := by
  obtain ⟨k, h1, h2, h3⟩ := (h a i).1.exists_last hs ht
  exact ⟨k, h1, h2, C.toDiscCount.word_eq_of_add_one i k h1 h3⟩

/-- The words from the point to the torus begin with a chord to the point from the torus. -/
theorem HasPathWords.exists_first (h : C.HasPathWords s t deg n) (hs : ¬s a) (ht : t a)
    (i : C.toDiscCount.disc a) : ∃ k : Fin (C.toDiscCount.arity i),
      (k : ℕ) = 0 ∧ (C.toDiscCount.chord i k).finish ∉ unitConormal K ∧
        C.toDiscCount.word i =
          chordLetter (C.toDiscCount.chord i k) * C.toDiscCount.wordAfter i k := by
  obtain ⟨k, h1, h2, h3⟩ := (h a i).1.exists_first hs ht
  exact ⟨k, h1, h2, C.toDiscCount.word_eq_of_eq_zero i k h1 h3⟩

/-- The words of lowest degree from the torus to the point. -/
theorem HasPathWords.exists_toKnot (h : C.HasPathWords s t deg n) (hs : s a) (ht : ¬t a)
    (ha : deg a = n) (i : C.toDiscCount.disc a) :
    ∃ (k : Fin (C.toDiscCount.arity i)) (b : ToKnotChord K p 0),
      (k : ℕ) + 1 = C.toDiscCount.arity i ∧ C.toDiscCount.chord i k = b.1 ∧
        C.toDiscCount.word i = C.toDiscCount.wordBefore i k * chordLetter b.1 ∧
          pureWords (lowestRing (MonoidAlgebra.of ℤ[T;T⁻¹] _ (C.toDiscCount.wordBefore i k))) =
            MonoidAlgebra.of ℤ[T;T⁻¹] _ (C.toDiscCount.wordBefore i k) := by
  obtain ⟨k, h1, h2, h3⟩ := h.exists_last hs ht i
  obtain ⟨h4, h5, -⟩ := h a i
  have h6 (j) : (C.toDiscCount.chord i j).degree = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega : ∑ j, (𝒟.chord (C.disc i) j).degree = 0) j
      (Finset.mem_univ j)
  exact ⟨k, ⟨_, LinkChord.isToKnot_of_notMem h2, h6 k⟩, h1, rfl, h3, wordBefore_mem fun j hj =>
    ⟨h4.isPure (h6 j) (fun _ _ => h6 _) fun h7 =>
      absurd (Nat.succ_injective (h7.trans h1.symm)) (Fin.lt_def.1 hj).ne, h6 j⟩⟩

/-- The words of lowest degree from the point to the torus. -/
theorem HasPathWords.exists_fromKnot (h : C.HasPathWords s t deg n) (hs : ¬s a) (ht : t a)
    (ha : deg a = n + 1) (i : C.toDiscCount.disc a) :
    ∃ (k : Fin (C.toDiscCount.arity i)) (c : FromKnotChord K p 1),
      (k : ℕ) = 0 ∧ C.toDiscCount.chord i k = c.1 ∧
        C.toDiscCount.word i = chordLetter c.1 * C.toDiscCount.wordAfter i k ∧
          pureWords (lowestRing (MonoidAlgebra.of ℤ[T;T⁻¹] _ (C.toDiscCount.wordAfter i k))) =
            MonoidAlgebra.of ℤ[T;T⁻¹] _ (C.toDiscCount.wordAfter i k) := by
  obtain ⟨k, h1, h2, h3⟩ := h.exists_first hs ht i
  obtain ⟨h4, h5, -⟩ := h a i
  have h6 := LinkChord.degree_pos_of_notMem h2
  have h7 : ∑ j, (C.toDiscCount.chord i j).degree = 1 := by
    have : ∑ j, (𝒟.chord (C.disc i) j).degree = 1 := by omega
    exact this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h7
  have h8 (j) (hj : j ≠ k) : (C.toDiscCount.chord i j).degree = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega :
      ∑ j ∈ Finset.univ.erase k, (C.toDiscCount.chord i j).degree = 0) j (by simp [hj])
  refine ⟨k, ⟨_, LinkChord.isFromKnot_of_notMem h2, by omega⟩, h1, rfl, h3,
    wordAfter_mem fun j hj => ⟨h4.isPure (h8 j hj.ne') (fun l hl => h8 l ?_) fun _ => ht,
      h8 j hj.ne'⟩⟩
  rintro rfl
  omega

/-- A count in lowest degree from the torus to the point. -/
theorem HasPathWords.leftWords_lowestLeft (h : C.HasPathWords s t deg n) (hs : s a) (ht : ¬t a)
    (ha : deg a = n) :
    leftWords (lowestLeft (C.toDiscCount.value a)) = C.toDiscCount.value a := by
  let L := AddMonoidHom.mk' (leftWords (K := K) (p := p)) leftWords_add
  change L _ = _
  rw [h.value_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, b, -, -, h1, h2⟩ := h.exists_toKnot hs ht ha i
  rw [map_zsmul, map_zsmul, h1, map_mul, lowestLeft_mul_chordLetter]
  refine congrArg _ ((leftWords_single _ _).trans ?_)
  rw [h2]

/-- A count in lowest degree from the point to the torus. -/
theorem HasPathWords.rightWords_lowestRight (h : C.HasPathWords s t deg n) (hs : ¬s a) (ht : t a)
    (ha : deg a = n + 1) :
    rightWords (lowestRight (C.toDiscCount.value a)) = C.toDiscCount.value a := by
  let L := AddMonoidHom.mk' (rightWords (K := K) (p := p)) rightWords_add
  change L _ = _
  rw [h.value_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, b, -, -, h1, h2⟩ := h.exists_fromKnot hs ht ha i
  rw [map_zsmul, map_zsmul, h1, map_mul, lowestRight_chordLetter_mul]
  refine congrArg _ ((rightWords_single _ _).trans ?_)
  rw [h2]

end DiscKind.Count

namespace LinkChoices

open DiscKind.Count

variable {D : LinkChoices K} {hD : D.HasFiniteCounts}
  {𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point)} {C : 𝒞.Count}
  {m : LinkChord K D.point × LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)}

/-- The values of the differential have relations as lowest parts. -/
private theorem toCokernelRing_value (h : HasValues hD C.toDiscCount.value m)
    (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
      LinkChord.degree 1) (x : LinkChord K D.point) :
    toCokernelRing (dA hD) (lowestRing (C.toDiscCount.value x)) = 0 := by
  by_cases h1 : x.degree = 1
  · by_cases h2 : x.finish ∈ unitConormal K ↔ x.start ∈ unitConormal K
    · have h3 : x.IsPure := by
        have := x.start_mem_or_finish_mem
        exact ⟨by tauto, by tauto⟩
      rw [h.pure ⟨x, h3, h1⟩, lowestRing_pureWords]
      exact (RingQuot.mkRingHom_rel ⟨_, rfl, rfl⟩).trans (map_zero _)
    · rw [hC.lowestRing_value_eq_zero_of_not_iff h2, map_zero]
  · rw [hC.lowestRing_value_eq_zero h1, map_zero]

/-- **Differentials are relations** in lowest degree. -/
theorem HasValues.toCokernelRing_wordDer (h : HasValues hD C.toDiscCount.value m)
    (hC : C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
      LinkChord.degree 1) (w : WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)) :
    toCokernelRing (dA hD) (lowestRing (wordDer LinkChord.degree C.toDiscCount.value w)) = 0 := by
  induction w using WordAlgebra.induction with
  | inl γ => rw [wordDer_inl, map_zero, map_zero]
  | letter x => rw [wordDer_chordLetter]; exact toCokernelRing_value h hC x
  | mul a b ha hb =>
    rw [wordDer_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, ha, hb, mul_zero,
      zero_mul, add_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
  | smul r a ha => rw [map_smul, lowestRing_smul, map_zsmul, ha, smul_zero]

end LinkChoices

end KnotContact

end
