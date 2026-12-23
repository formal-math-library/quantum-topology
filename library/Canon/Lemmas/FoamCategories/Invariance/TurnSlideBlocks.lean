/-
A crossing slides through a turn: the blocks.
-/
import Canon.Lemmas.FoamCategories.Invariance.NormalSlides
import Canon.Lemmas.FoamCategories.Invariance.PassageSlides
import Canon.Lemmas.FoamCategories.Invariance.TurnShifts

/-!
# A crossing slides through a turn: the blocks

At three neighbouring uprights let `n`, `0` be the ends of a turn and `c` the label of a third
strand.  The slide of a block through two crossings, one of which is undone, exchanges the turn
beside the strand and a crossing with the turn on the other side and the opposite crossing at the
other node.  The transpositions that move the pair `n`, `0` past `c` are the extremal crossings.

## Main results

* `FoamCat.nonempty_killedRickard_transpose`: extremal crossings are transpositions.
* `FoamCat.nonempty_slide_cupBlock`, `FoamCat.nonempty_slide_capBlock`: the exchanges.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

section Unwind

variable {u₀ u₁ u₂ u₃ v₀ v₁ w₁ w₂ : Fin m → ℤ}

/-- A slide through two crossings with the second undone on the right. -/
theorem nonempty_slide_unwind
    (F : BoundedHomComplex (killedWeight (k := k) n u₀) (killedWeight n u₁))
    (X : BoundedHomComplex (killedWeight (k := k) n u₁) (killedWeight n u₂))
    (Y : BoundedHomComplex (killedWeight (k := k) n u₂) (killedWeight n u₃))
    (Y' : BoundedHomComplex (killedWeight (k := k) n u₃) (killedWeight n u₂))
    (Z : BoundedHomComplex (killedWeight (k := k) n u₀) (killedWeight n v₀))
    (F' : BoundedHomComplex (killedWeight (k := k) n v₀) (killedWeight n u₃))
    (hY : Nonempty (HomotopyEquiv (hcompComplex Y Y').1 (identityComplex _).1)) {φ φ' : ℤ}
    (h : Nonempty (HomotopyEquiv (hcompComplex F (killedShifted (hcompComplex X Y) φ')).1
      (hcompComplex (killedShifted Z φ) F').1)) {s t : ℤ} (hst : s - φ' + φ = t) :
    Nonempty (HomotopyEquiv (hcompComplex F (killedShifted X s)).1
      (hcompComplex (hcompComplex Z F') (killedShifted Y' t)).1) := by
  obtain ⟨hY⟩ := hY
  obtain ⟨h⟩ := h
  obtain ⟨r⟩ := nonempty_hcompComplex_killedIdentity X
  obtain ⟨a₁⟩ := nonempty_killedShifted_congr X (((hcompComplexHomotopyEquiv (.refl _) hY).trans
    r).symm.trans (.ofIso (hcompComplexAssociator X Y Y').symm)) s
  obtain ⟨a₂⟩ := nonempty_hcompComplex_killedShifted_add (hcompComplex X Y) Y' φ' (s - φ')
  rw [sub_add_cancel] at a₂
  obtain ⟨a₃⟩ := nonempty_hcompComplex_killedShifted_left Z F' φ
  obtain ⟨a₄⟩ := nonempty_hcompComplex_killedShifted_add (hcompComplex Z F') Y' φ (s - φ')
  rw [hst] at a₄
  obtain ⟨a₅⟩ := nonempty_hcompComplex_killedShifted_right (hcompComplex Z F') Y' t
  exact ⟨((((hcompComplexHomotopyEquiv (.refl _) (a₁.trans a₂.symm)).trans
    (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
      (hcompComplexHomotopyEquiv (h.trans a₃) (.refl _))).trans a₄).trans a₅.symm⟩

/-- A slide through two crossings with the first undone on the left. -/
theorem nonempty_slide_unwind_left
    (X' : BoundedHomComplex (killedWeight (k := k) n u₀) (killedWeight n v₁))
    (X : BoundedHomComplex (killedWeight (k := k) n v₁) (killedWeight n u₀))
    (Y : BoundedHomComplex (killedWeight (k := k) n u₀) (killedWeight n u₂))
    (E : BoundedHomComplex (killedWeight (k := k) n v₁) (killedWeight n w₁))
    (Z : BoundedHomComplex (killedWeight (k := k) n w₁) (killedWeight n w₂))
    (E' : BoundedHomComplex (killedWeight (k := k) n u₂) (killedWeight n w₂))
    (hX : Nonempty (HomotopyEquiv (hcompComplex X' X).1 (identityComplex _).1)) {φ φ' : ℤ}
    (h : Nonempty (HomotopyEquiv (hcompComplex E (killedShifted Z φ')).1
      (hcompComplex (killedShifted (hcompComplex X Y) φ) E').1)) {s t : ℤ}
    (hst : s + φ - φ' = t) :
    Nonempty (HomotopyEquiv (hcompComplex (killedShifted X' s) (hcompComplex E Z)).1
      (hcompComplex (killedShifted Y t) E').1) := by
  obtain ⟨hX⟩ := hX
  obtain ⟨h⟩ := h
  obtain ⟨b₁⟩ := nonempty_hcompComplex_killedShifted_right E Z φ'
  obtain ⟨b₂⟩ := nonempty_hcompComplex_killedShifted_add X' (hcompComplex E Z) (s - φ') φ'
  rw [add_sub_cancel] at b₂
  obtain ⟨b₃⟩ := nonempty_hcompComplex_killedShifted_left X' (hcompComplex E Z) s
  obtain ⟨b₄⟩ := nonempty_hcompComplex_killedShifted_add X' (hcompComplex X Y) (s - φ') φ
  rw [show φ + (s - φ') = t by omega] at b₄
  obtain ⟨b₅⟩ := nonempty_killedShifted_congr _
    (((HomotopyEquiv.ofIso (hcompComplexAssociator X' X Y).symm).trans
      (hcompComplexHomotopyEquiv hX (.refl _))).trans (.ofIso (hcompComplexLeftUnitor Y))) t
  exact ⟨(((b₃.trans b₂.symm).trans (hcompComplexHomotopyEquiv (.refl _) (b₁.symm.trans h))).trans
    (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
      (hcompComplexHomotopyEquiv (b₄.trans b₅) (.refl _))⟩

end Unwind

/-- **An extremal crossing is a transposition.** -/
theorem nonempty_killedRickard_transpose (A B : List ℕ) (c d : ℕ) (i : Fin (m - 1))
    (hi : A.length = i) (hlen : (A ++ c :: d :: B).length = m)
    (hle : ∀ e ∈ A ++ c :: d :: B, e ≤ n) (hext : c = 0 ∨ c = n ∨ d = 0 ∨ d = n)
    {lam mu : Fin m → ℤ} (hlam : labelsWeight m (A ++ c :: d :: B) = lam)
    (h : glReflect i lam = mu) (inverse : Bool)
    (hw : lam + Udot.wtDiv (glRoot m) (nodeWord m [transposeLetter A.length c d]) = mu) :
    Nonempty (HomotopyEquiv (killedRickard (k := k) n i lam mu h inverse).1
      (singleComplex
        (killedDividedPower k n (nodeWord m [transposeLetter A.length c d]) lam mu hw)).1) := by
  subst hlam
  obtain ⟨i, him⟩ := i
  obtain rfl : A.length = i := hi
  have hb : IsBounded n (labelsWeight m (A ++ c :: d :: B)) := fun z => by
    have hz : (z : ℕ) < (A ++ c :: d :: B).length := lt_of_lt_of_eq z.2 hlen.symm
    refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some]
    exact hle _ (List.getElem_mem _)
  have hext' : IsExtremalAt n ⟨A.length, him⟩ (labelsWeight m (A ++ c :: d :: B)) := by
    have h₀ := labelsWeight_append (m := m) A c (d :: B) (by omega)
    have h₁ := labelsWeight_append_succ (m := m) A c d B (by omega)
    unfold IsExtremalAt
    rcases hext with e | e | e | e
    · exact .inl (h₀.trans (by simp [e]))
    · exact .inr (.inl (h₀.trans (by simp [e])))
    · exact .inr (.inr (.inl (h₁.trans (by simp [e]))))
    · exact .inr (.inr (.inr (h₁.trans (by simp [e]))))
  obtain ⟨e⟩ := nonempty_killedRickard_single (k := k) ⟨A.length, him⟩
    (labelsWeight m (A ++ c :: d :: B)) mu h hb hext' inverse
  have hco : (ReductiveDatum.gl m).coroot ⟨A.length, him⟩ (labelsWeight m (A ++ c :: d :: B)) =
      (c : ℤ) - d := by
    rw [coroot_apply_gl _ _ (x := ⟨A.length, by omega⟩) (y := ⟨A.length + 1, by omega⟩) rfl rfl,
      labelsWeight_append, labelsWeight_append_succ]
  have hword : WordsIso k n (labelsWeight m (A ++ c :: d :: B))
      (crossingWord ⟨A.length, him⟩ (labelsWeight m (A ++ c :: d :: B)) inverse)
      (nodeWord m [transposeLetter A.length c d]) := by
    have hz : ∀ (σ : ℤˣ) (r : ℕ) (τ : ℤˣ),
        WordsIso k n (labelsWeight m (A ++ c :: d :: B))
          [(σ, ⟨A.length, him⟩, r), (τ, ⟨A.length, him⟩, 0)] [(σ, ⟨A.length, him⟩, r)] :=
      fun σ r τ => by
        simpa using WordsIso.congr (k := k) (n := n)
            (u := [(σ, (⟨A.length, him⟩ : Fin (m - 1)), r)])
          (v := []) (lam := labelsWeight m (A ++ c :: d :: B))
          (nu := labelsWeight m (A ++ c :: d :: B)) (by simp [Udot.wtDiv])
          (wordsIso_zero _ τ _)
    have hz' : ∀ (σ : ℤˣ) (r : ℕ) (τ : ℤˣ),
        WordsIso k n (labelsWeight m (A ++ c :: d :: B))
          [(τ, ⟨A.length, him⟩, 0), (σ, ⟨A.length, him⟩, r)] [(σ, ⟨A.length, him⟩, r)] :=
      fun σ r τ => by
        simpa using WordsIso.congr (k := k) (n := n) (u := [])
          (v := [(σ, (⟨A.length, him⟩ : Fin (m - 1)), r)])
          (lam := labelsWeight m (A ++ c :: d :: B)) rfl (wordsIso_zero _ τ _)
    have hlet : nodeWord m [transposeLetter A.length c d] =
        [(if d ≤ c then (-1 : ℤˣ) else 1, ⟨A.length, him⟩, ((c : ℤ) - d).natAbs)] := by
      unfold transposeLetter
      split_ifs with hdc <;> simp [nodeWord, him] <;> omega
    rw [hlet]
    cases inverse
    · have hs : rickardSign ((c : ℤ) - d) = if d ≤ c then -1 else 1 := by
        unfold rickardSign
        split_ifs <;> first | rfl | omega
      simpa [crossingWord, hco, twoBlock, hs] using
        hz (if d ≤ c then -1 else 1) ((c : ℤ) - d).natAbs (-(if d ≤ c then -1 else 1))
    · rcases eq_or_ne c d with rfl | hne
      · simpa [crossingWord, hco, twoBlock] using
          (hz' (-rickardInvSign 0) 0 (rickardInvSign 0)).trans
            ((wordsIso_zero _ _ _).trans (wordsIso_zero _ _ _).symm)
      · have hs : -rickardInvSign ((c : ℤ) - d) = if d ≤ c then -1 else 1 := by
          unfold rickardInvSign
          split_ifs <;> first | rfl | omega
        simpa [crossingWord, hco, twoBlock, hs] using
          hz' (if d ≤ c then -1 else 1) ((c : ℤ) - d).natAbs
            (rickardInvSign ((c : ℤ) - d))
  obtain ⟨f⟩ := hword.nonempty_iso
    (h ▸ add_wtDiv_crossingWord _ (labelsWeight m (A ++ c :: d :: B)) inverse) hw
  exact ⟨e.trans (singleComplexEquiv ((toKilled (k := k) n _ _).mapIso
    (eqToIso (glDividedPower_eq_glDivPowObj _ _ _ _).symm) ≪≫ f))⟩

/-- Two products in degree `0` compose to the product of the concatenation in degree `0`. -/
theorem nonempty_hcompComplex_killedDividedPower (w v : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (hv : lam + Udot.wtDiv (glRoot m) v = mu)
    (hw : mu + Udot.wtDiv (glRoot m) w = nu) (hwv : lam + Udot.wtDiv (glRoot m) (w ++ v) = nu) :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex (killedDividedPower k n v lam mu hv))
        (singleComplex (killedDividedPower k n w mu nu hw))).1
      (singleComplex (killedDividedPower k n (w ++ v) lam nu hwv)).1) := by
  obtain ⟨e⟩ := nonempty_hcompComplex_singleComplex (killedDividedPower k n v lam mu hv)
    (killedDividedPower k n w mu nu hw)
  obtain ⟨f⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) w v hv hw hwv
  exact ⟨e.trans (singleComplexEquiv f)⟩

/-- The shift of two crossings along which the strands at the nodes `a`, `a + 1` slide down. -/
def slideDegreeUp (a : Fin (m - 1)) (ha : (a : ℕ) + 2 < m) (lam : Fin m → ℤ) : ℤ :=
  min (lam ⟨a, by omega⟩) (lam ⟨a + 1, by omega⟩) + min (lam ⟨a, by omega⟩) (lam ⟨a + 2, ha⟩)

/-- The degree of the downward slide changes by the degree of the two half slides. -/
theorem slideDegreeUp_step (a b : Fin (m - 1)) (hab : (a : ℕ) + 1 = b) (ha : (a : ℕ) + 2 < m)
    (nu nu' : Fin m → ℤ) (h : wordAct (act (glRoot m)) [((1 : ℤˣ), b)] nu = nu') :
    slideDegreeUp a ha nu' + ((if (ReductiveDatum.gl m).coroot a nu ≤ 0 then 1 else 0) -
      (if (ReductiveDatum.gl m).coroot b (glReflect a nu') ≤ 0 then 1 else 0)) =
        slideDegreeUp a ha nu := by
  have hn : nu' = nu + glRoot m b := by rw [← h]; simp [act]
  subst hn
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain rfl : a + 1 = b := hab
  simp [slideDegreeUp, glReflect, glRoot, ReductiveDatum.gl, Fin.ext_iff, Nat.add_assoc]
  omega

/-- The degree of the upward slide changes by the degree of the two half slides. -/
theorem slideDegree_step (a b : Fin (m - 1)) (hab : (a : ℕ) + 1 = b) (ha : (a : ℕ) + 2 < m)
    (nu nu' : Fin m → ℤ) (h : wordAct (act (glRoot m)) [((1 : ℤˣ), a)] nu = nu') :
    slideDegree a ha nu' + ((if (ReductiveDatum.gl m).coroot b nu ≤ 0 then 1 else 0) -
      (if (ReductiveDatum.gl m).coroot a (glReflect b nu') ≤ 0 then 1 else 0)) =
        slideDegree a ha nu := by
  have hn : nu' = nu + glRoot m a := by rw [← h]; simp [act]
  subst hn
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain rfl : a + 1 = b := hab
  simp [slideDegree, glReflect, glRoot, ReductiveDatum.gl, Fin.ext_iff, Nat.add_assoc]
  omega

/-- The three labels at the nodes `a`, `a + 1`. -/
theorem labelsWeight_three {A : List ℕ} {a : Fin (m - 1)} (hA : A.length = a)
    (ha : (a : ℕ) + 2 < m) (e f g : ℕ) (B : List ℕ) :
    labelsWeight m (A ++ e :: f :: g :: B) ⟨a, by omega⟩ = e ∧
      labelsWeight m (A ++ e :: f :: g :: B) ⟨a + 1, by omega⟩ = f ∧
      labelsWeight m (A ++ e :: f :: g :: B) ⟨a + 2, ha⟩ = g := by
  obtain ⟨a, _⟩ := a
  obtain rfl : A.length = a := hA
  exact ⟨labelsWeight_append A e _ _, labelsWeight_append_succ A e f _ _,
    labelsWeight_append_add_two A e f g B _⟩

/-- A label `n` right of three labels. -/
theorem exists_labelsWeight_eq (A B : List ℕ) (hB : n ∈ B)
    (hlen : A.length + 3 + B.length = m) :
    ∃ r : Fin m, A.length + 2 < r ∧
      ∀ e f g : ℕ, labelsWeight m (A ++ e :: f :: g :: B) r = n := by
  obtain ⟨j, hj, hjn⟩ := List.getElem_of_mem hB
  refine ⟨⟨A.length + (j + 3), by omega⟩, show A.length + 2 < A.length + (j + 3) by omega,
    fun e f g => ?_⟩
  show ((List.getD _ _ 0 : ℕ) : ℤ) = n
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp [List.getElem?_eq_getElem hj, hjn]

/-- Crossings at the nodes `a`, `a + 1` undo each other left of a label `n`. -/
theorem nonempty_killedRickard_inverse_of_mem (A B : List ℕ) (e f g : ℕ) (hB : n ∈ B)
    (hlen : (A ++ e :: f :: g :: B).length = m) (i : Fin (m - 1)) (hi : (i : ℕ) ≤ A.length + 1)
    (inverse : Bool) {lam mu : Fin m → ℤ} (hlam : labelsWeight m (A ++ e :: f :: g :: B) = lam)
    (h : glReflect i lam = mu) (h' : glReflect i mu = lam) :
    Nonempty (HomotopyEquiv (hcompComplex (killedRickard (k := k) n i lam mu h inverse)
      (killedRickard n i mu lam h' (!inverse))).1 (identityComplex (killedWeight n lam)).1) := by
  simp at hlen
  obtain ⟨r, hr, hrn⟩ := exists_labelsWeight_eq (m := m) A B hB (by omega)
  exact nonempty_killedRickard_inverse crossingPairsCommute i inverse h h' r (by omega)
    (hlam ▸ hrn e f g)

/-- Three bounded labels among bounded labels. -/
theorem le_of_mem_three {A B L : List ℕ} {x y z : ℕ} (hle : ∀ e ∈ A ++ B, e ≤ n) (hx : x ≤ n)
    (hy : y ≤ n) (hz : z ≤ n) (hL : L = A ++ x :: y :: z :: B) : ∀ e ∈ L, e ≤ n := by
  subst hL
  simp only [List.mem_append, List.mem_cons] at hle ⊢
  rintro e (h | rfl | rfl | rfl | h)
  · exact hle e (.inl h)
  · exact hx
  · exact hy
  · exact hz
  · exact hle e (.inr h)

/-- The slide of a block, read between given weights. -/
theorem nonempty_slide_readBlock (a b : Fin (m - 1)) (hab : (glCartan m).cartan a b = -1)
    (hba : (glCartan m).cartan b a = -1) (φ : (Fin m → ℤ) → ℤ)
    (hφ : ∀ nu nu' : Fin m → ℤ, wordAct (act (glRoot m)) [((1 : ℤˣ), a)] nu = nu' →
      φ nu' + ((if (ReductiveDatum.gl m).coroot b nu ≤ 0 then 1 else 0) -
        (if (ReductiveDatum.gl m).coroot a (glReflect b nu') ≤ 0 then 1 else 0)) = φ nu)
    (r : Fin m) (hra : (a : ℕ) + 1 < r) (hrb : (b : ℕ) + 1 < r) (e : ℤˣ) (d : ℕ)
    {p q p₁ q₁ p₂ q₂ : Fin m → ℤ} (hp : p r = n) (g₁ : glReflect b p = p₁)
    (g₂ : glReflect a p₁ = p₂) (g₁' : glReflect b q = q₁) (g₂' : glReflect a q₁ = q₂)
    (hpq : p + Udot.wtDiv (glRoot m) [(e, a, d)] = q)
    (hpq₂ : p₂ + Udot.wtDiv (glRoot m) [(e, b, d)] = q₂) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedDividedPower k n [(e, a, d)] p q hpq))
        (killedShifted (hcompComplex (killedRickard (k := k) n b q q₁ g₁' false)
          (killedRickard n a q₁ q₂ g₂' false)) (φ q))).1
      (hcompComplex (killedShifted (hcompComplex (killedRickard (k := k) n b p p₁ g₁ false)
        (killedRickard n a p₁ p₂ g₂ false)) (φ p))
        (singleComplex (killedDividedPower k n [(e, b, d)] p₂ q₂ hpq₂))).1) := by
  subst g₁ g₂ g₁' g₂'
  simp only [killedDividedPower, glDividedPower_eq_glDivPowObj]
  exact nonempty_slide_normalBlock a b hab hba φ hφ r hra hrb e d p q hp hpq hpq₂ 0

section Blocks

variable (A B : List ℕ) (c l l' : ℕ) (a b : Fin (m - 1)) (hA : A.length = a)
  (hab : (a : ℕ) + 1 = b) (hn : l + l' = n) (hc : c ≤ n)
  (hlen : (A ++ c :: n :: 0 :: B).length = m) (hle : ∀ e ∈ A ++ B, e ≤ n) (hB : n ∈ B)

/-- The transpositions that bring a pair `n`, `0` left of the label `c`. -/
abbrev pairLeftWord (n : ℕ) (i c : ℕ) : List (ℤˣ × ℕ × ℕ) :=
  [transposeLetter (i + 1) c 0, transposeLetter i c n]

/-- The transpositions that bring a pair `n`, `0` right of the label `c`. -/
abbrev pairRightWord (n : ℕ) (i c : ℕ) : List (ℤˣ × ℕ × ℕ) :=
  [transposeLetter i n c, transposeLetter (i + 1) 0 c]

include hA hab hc hlen hle in
/-- The transpositions that bring the pair leftwards are two extremal crossings. -/
theorem nonempty_killedRickard_pairLeft
    (hτ : labelsWeight m (A ++ c :: n :: 0 :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m (pairLeftWord n A.length c)) =
        labelsWeight m (A ++ n :: 0 :: c :: B))
    (h₁ : glReflect a (labelsWeight m (A ++ c :: n :: 0 :: B)) =
      labelsWeight m (A ++ n :: c :: 0 :: B))
    (h₂ : glReflect b (labelsWeight m (A ++ n :: c :: 0 :: B)) =
      labelsWeight m (A ++ n :: 0 :: c :: B)) :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n a _ _ h₁ false) (killedRickard n b _ _ h₂ false)).1
      (singleComplex (killedDividedPower k n (nodeWord m (pairLeftWord n A.length c)) _
          _ hτ)).1) := by
  simp at hlen
  have hb' : (A ++ [n]).length = b := by simp; omega
  have w₁ : labelsWeight m (A ++ c :: n :: 0 :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m [transposeLetter A.length c n]) =
        labelsWeight m (A ++ n :: c :: 0 :: B) :=
    (weight_of_wordLabels (by simp; omega) (by
      rw [wordLabels_cons, wordLabels_nil, Option.bind_some,
        rungLabels_transposeLetter A (0 :: B) c n hc le_rfl])).1.symm
  have w₂ : labelsWeight m (A ++ n :: c :: 0 :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m [transposeLetter (A.length + 1) c 0]) =
        labelsWeight m (A ++ n :: 0 :: c :: B) :=
    (weight_of_wordLabels (by simp; omega) (by
      rw [wordLabels_cons, wordLabels_nil, Option.bind_some]
      simpa using rungLabels_transposeLetter (A ++ [n]) B c 0 hc (Nat.zero_le n))).1.symm
  obtain ⟨e₁⟩ := nonempty_killedRickard_transpose (k := k) A (0 :: B) c n a hA (by simp; omega)
    (le_of_mem_three hle hc le_rfl (Nat.zero_le n) rfl) (.inr (.inr (.inr rfl))) rfl h₁ false w₁
  obtain ⟨e₂⟩ := nonempty_killedRickard_transpose (k := k) (A ++ [n]) B c 0 b hb' (by simp; omega)
    (le_of_mem_three hle le_rfl hc (Nat.zero_le n) (by simp)) (.inr (.inr (.inl rfl)))
    (by simp) h₂ false (by simpa using w₂)
  obtain ⟨e⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n)
    (nodeWord m [transposeLetter (A.length + 1) c 0]) (nodeWord m [transposeLetter A.length c n])
    w₁ w₂ (by rw [← nodeWord_append]; exact hτ)
  refine ⟨(hcompComplexHomotopyEquiv e₁ (e₂.trans (.ofIso (eqToIso ?_)))).trans
    (e.trans (.ofIso (eqToIso ?_)))⟩
  · simp
  · simp only [← nodeWord_append]
    rfl

include hA hab hc hlen hle in
/-- The transpositions that bring the pair rightwards are two extremal crossings. -/
theorem nonempty_killedRickard_pairRight
    (hτ : labelsWeight m (A ++ n :: 0 :: c :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m (pairRightWord n A.length c)) =
        labelsWeight m (A ++ c :: n :: 0 :: B))
    (h₁ : glReflect b (labelsWeight m (A ++ n :: 0 :: c :: B)) =
      labelsWeight m (A ++ n :: c :: 0 :: B))
    (h₂ : glReflect a (labelsWeight m (A ++ n :: c :: 0 :: B)) =
      labelsWeight m (A ++ c :: n :: 0 :: B)) :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n b _ _ h₁ false) (killedRickard n a _ _ h₂ false)).1
      (singleComplex
        (killedDividedPower k n (nodeWord m (pairRightWord n A.length c)) _ _ hτ)).1) := by
  simp at hlen
  have hb' : (A ++ [n]).length = b := by simp; omega
  have w₁ : labelsWeight m (A ++ n :: 0 :: c :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m [transposeLetter (A.length + 1) 0 c]) =
        labelsWeight m (A ++ n :: c :: 0 :: B) :=
    (weight_of_wordLabels (by simp; omega) (by
      rw [wordLabels_cons, wordLabels_nil, Option.bind_some]
      simpa using rungLabels_transposeLetter (A ++ [n]) B 0 c (Nat.zero_le n) hc)).1.symm
  have w₂ : labelsWeight m (A ++ n :: c :: 0 :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m [transposeLetter A.length n c]) =
        labelsWeight m (A ++ c :: n :: 0 :: B) :=
    (weight_of_wordLabels (by simp; omega) (by
      rw [wordLabels_cons, wordLabels_nil, Option.bind_some,
        rungLabels_transposeLetter A (0 :: B) n c le_rfl hc])).1.symm
  obtain ⟨e₁⟩ := nonempty_killedRickard_transpose (k := k) (A ++ [n]) B 0 c b hb' (by simp; omega)
    (le_of_mem_three hle le_rfl (Nat.zero_le n) hc (by simp)) (.inl rfl) (by simp) h₁ false
        (by simpa using w₁)
  obtain ⟨e₂⟩ := nonempty_killedRickard_transpose (k := k) A (0 :: B) n c a hA (by simp; omega)
    (le_of_mem_three hle le_rfl hc (Nat.zero_le n) rfl) (.inr (.inl rfl)) rfl h₂ false w₂
  obtain ⟨e⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n)
    (nodeWord m [transposeLetter A.length n c]) (nodeWord m [transposeLetter (A.length + 1) 0 c])
    w₁ w₂ (by rw [← nodeWord_append]; exact hτ)
  refine ⟨(hcompComplexHomotopyEquiv (e₁.trans (.ofIso (eqToIso ?_))) e₂).trans
    (e.trans (.ofIso (eqToIso ?_)))⟩
  · simp
  · simp only [← nodeWord_append]
    rfl

/-- The passage of the pair past `c`, leftwards. -/
theorem passageWord_pairLeft :
    PassageWord n (pairLeftWord n A.length c) (A ++ c :: n :: 0 :: B) (A ++ n :: 0 :: c :: B) := by
  have h₁ : PassageWord n [transposeLetter A.length c n] (A ++ c :: n :: 0 :: B)
      (A ++ n :: c :: 0 :: B) := .cons A (0 :: B) c n (.nil _) (.inr (.inr (.inr rfl)))
  simpa using PassageWord.cons (n := n) (A ++ [n]) B c 0 (by simpa using h₁)
    (.inr (.inr (.inl rfl)))

/-- The passage of the pair past `c`, rightwards. -/
theorem passageWord_pairRight :
    PassageWord n (pairRightWord n A.length c) (A ++ n :: 0 :: c :: B) (A ++ c :: n :: 0 :: B) := by
  have h₁ : PassageWord n [transposeLetter (A.length + 1) 0 c] (A ++ n :: 0 :: c :: B)
      (A ++ n :: c :: 0 :: B) := by
    simpa using PassageWord.cons (n := n) (A ++ [n]) B 0 c (.nil _) (.inl rfl)
  exact .cons A (0 :: B) n c h₁ (.inr (.inl rfl))

include hA hab hc hlen hle in
/-- The pair brought left and right again is the identity. -/
theorem nonempty_pairLeft_pairRight (hpos : 0 < n)
    (hτ : labelsWeight m (A ++ c :: n :: 0 :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m (pairLeftWord n A.length c)) =
        labelsWeight m (A ++ n :: 0 :: c :: B))
    (hτ' : labelsWeight m (A ++ n :: 0 :: c :: B) +
      Udot.wtDiv (glRoot m) (nodeWord m (pairRightWord n A.length c)) =
        labelsWeight m (A ++ c :: n :: 0 :: B)) :
    Nonempty (HomotopyEquiv
      (hcompComplex
        (singleComplex (killedDividedPower k n (nodeWord m (pairLeftWord n A.length c)) _ _ hτ))
        (singleComplex (killedDividedPower k n
            (nodeWord m (pairRightWord n A.length c)) _ _ hτ'))).1
      (identityComplex (killedWeight n (labelsWeight m (A ++ c :: n :: 0 :: B)))).1) := by
  have := hA
  have := hab
  have hb : ∀ e ∈ A ++ c :: n :: 0 :: B, e ≤ n := le_of_mem_three hle hc le_rfl (Nat.zero_le n) rfl
  have h := PassageWord.labelsIso (k := k) hpos
    ((passageWord_pairLeft (n := n) A B c).append (passageWord_pairRight A B c)) (.nil _) hlen hb
  have hw : labelsWeight m (A ++ c :: n :: 0 :: B) + Udot.wtDiv (glRoot m)
      (nodeWord m (pairRightWord n A.length c) ++ nodeWord m (pairLeftWord n A.length c)) =
        labelsWeight m (A ++ c :: n :: 0 :: B) := by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) _), ← add_assoc, hτ, hτ']
  unfold LabelsIso at h
  rw [nodeWord_append] at h
  obtain ⟨e⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n) _ _ hτ hτ' hw
  obtain ⟨f⟩ := h.nonempty_iso hw (by simp [nodeWord, Udot.wtDiv])
  obtain ⟨g⟩ := nonempty_killedDividedPower_nil (k := k) (n := n)
    (labelsWeight m (A ++ c :: n :: 0 :: B)) (by simp [Udot.wtDiv])
  exact ⟨e.trans (singleComplexEquiv (f ≪≫ g))⟩

include hA hab hn hc hlen hle hB in
/-- **A turn opened beside a strand.**  A block `F^(l')` of the right node followed by a shifted
crossing at the left node is the pair brought left of `c`, the block at the left node and the
opposite shifted crossing at the right node. -/
theorem nonempty_slide_cupBlock (hpos : 0 < n) (over : Bool) (s t : ℤ)
    (hst : turnSign over * (s - t) =
      min (c : ℤ) l + min (c : ℤ) l' - c)
    {w₀ u' v u'' : Fin m → ℤ}
    (hw₀ : labelsWeight m (A ++ c :: n :: 0 :: B) = w₀)
    (hu' : labelsWeight m (A ++ c :: l :: l' :: B) = u')
    (hv : labelsWeight m (A ++ l :: c :: l' :: B) = v)
    (hu'' : labelsWeight m (A ++ l :: l' :: c :: B) = u'')
    (hF : w₀ + Udot.wtDiv (glRoot m) [((-1 : ℤˣ), b, l')] = u')
    (hτF : w₀ + Udot.wtDiv (glRoot m)
      ([((-1 : ℤˣ), a, l')] ++ nodeWord m (pairLeftWord n A.length c)) = u'')
    (h₁ : glReflect a u' = v) (h₂ : glReflect b u'' = v) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedDividedPower k n [((-1 : ℤˣ), b, l')] w₀ u' hF))
        (killedShifted (killedRickard n a u' v h₁ over) s)).1
      (hcompComplex (singleComplex (killedDividedPower k n
          ([((-1 : ℤˣ), a, l')] ++ nodeWord m (pairLeftWord n A.length c)) w₀ u'' hτF))
        (killedShifted (killedRickard n b u'' v h₂ (!over)) t)).1) := by
  subst hw₀ hu' hv hu''
  have hb : ∀ e ∈ A ++ c :: n :: 0 :: B, e ≤ n := le_of_mem_three hle hc le_rfl (Nat.zero_le n) rfl
  have hlen₂ : A.length + 3 + B.length = m := by simp at hlen; omega
  have ha2 : (a : ℕ) + 2 < m := by omega
  obtain ⟨r, hr, hrn⟩ := exists_labelsWeight_eq (m := m) A B hB hlen₂
  obtain ⟨hab', hba'⟩ := glCartan_succ hab
  have swapa : ∀ e f g : ℕ, glReflect a (labelsWeight m (A ++ e :: f :: g :: B)) =
      labelsWeight m (A ++ f :: e :: g :: B) := fun e f g => glReflect_labelsWeight A _ e f hA
  have swapb : ∀ e f g : ℕ, glReflect b (labelsWeight m (A ++ e :: f :: g :: B)) =
      labelsWeight m (A ++ e :: g :: f :: B) := fun e f g => by
    simpa using glReflect_labelsWeight (A ++ [e]) B f g (i := b) (by simp; omega)
  have hτ := (passageWord_pairLeft (n := n) A B c).weight_eq hlen hb
  have hFa : labelsWeight m (A ++ n :: 0 :: c :: B) +
      Udot.wtDiv (glRoot m) [((-1 : ℤˣ), a, l')] = labelsWeight m (A ++ l :: l' :: c :: B) := by
    rw [← hτF, wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) [_]), ← add_assoc, hτ]
  obtain ⟨comp⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n)
    [((-1 : ℤˣ), a, l')] (nodeWord m (pairLeftWord n A.length c)) hτ hFa hτF
  cases over with
  | false =>
    obtain ⟨τ⟩ := nonempty_killedRickard_pairLeft (k := k) A B c a b hA hab hc hlen hle hτ
      (swapa c n 0) (swapb n c 0)
    obtain ⟨H⟩ := nonempty_slide_readBlock (k := k) (n := n) b a hba' hab'
      (slideDegreeUp a ha2) (slideDegreeUp_step a b hab ha2) r (by omega) (by omega) (-1) l'
      (hrn c n 0) (swapa c n 0) (swapb n c 0) h₁ (swapb l c l') hF hFa
    obtain ⟨p₀, p₁, p₂⟩ := labelsWeight_three (m := m) hA ha2 c n 0 B
    obtain ⟨q₀, q₁, q₂⟩ := labelsWeight_three (m := m) hA ha2 c l l' B
    obtain ⟨pair⟩ := nonempty_killedRickard_inverse_of_mem (k := k) A B l c l' hB (by simp; omega) b
      (by omega) false rfl (swapb l c l') h₂
    obtain ⟨U⟩ := nonempty_slide_unwind (k := k) (n := n) _ _ _ _ _ _ ⟨pair⟩ ⟨H⟩ (s := s) (t := t)
        (by
      simp only [slideDegreeUp, p₀, p₁, p₂, q₀, q₁, q₂]
      simp [turnSign] at hst
      omega)
    exact ⟨U.trans (hcompComplexHomotopyEquiv
      ((hcompComplexHomotopyEquiv τ (.refl _)).trans comp) (.refl _))⟩
  | true =>
    have hτ' := (passageWord_pairRight (n := n) A B c).weight_eq (m := m)
      (by simp; omega) (le_of_mem_three hle le_rfl (Nat.zero_le n) hc rfl)
    obtain ⟨τ'⟩ := nonempty_killedRickard_pairRight (k := k) A B c a b hA hab hc hlen hle hτ'
      (swapb n 0 c) (swapa n c 0)
    obtain ⟨one⟩ := nonempty_pairLeft_pairRight (k := k) A B c a b hA hab hc hlen hle hpos hτ hτ'
    obtain ⟨H⟩ := nonempty_slide_readBlock (k := k) (n := n) a b hab' hba'
      (slideDegree a ha2) (slideDegree_step a b hab ha2) r (by omega) (by omega) (-1) l'
      (hrn n 0 c) (swapb n 0 c) (swapa n c 0) h₂ (swapa l c l') hFa hF
    obtain ⟨p₀, p₁, p₂⟩ := labelsWeight_three (m := m) hA ha2 n 0 c B
    obtain ⟨q₀, q₁, q₂⟩ := labelsWeight_three (m := m) hA ha2 l l' c B
    obtain ⟨pair⟩ := nonempty_killedRickard_inverse_of_mem (k := k) A B l c l' hB (by simp; omega) a
      (by omega) false rfl (swapa l c l') h₁
    obtain ⟨U⟩ := nonempty_slide_unwind (k := k) (n := n) _ _ _ _ _ _ ⟨pair⟩ ⟨H⟩ (s := t) (t := s)
        (by
      simp only [slideDegree, p₀, p₁, p₂, q₀, q₁, q₂]
      simp [turnSign] at hst
      omega)
    exact ⟨(((((hcompComplexHomotopyEquiv comp.symm (.refl _)).trans
      (.ofIso (hcompComplexAssociator _ _ _))).trans (hcompComplexHomotopyEquiv (.refl _) U)).trans
        (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
          (hcompComplexHomotopyEquiv
            ((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
              ((hcompComplexHomotopyEquiv
                ((hcompComplexHomotopyEquiv (.refl _) τ').trans one) (.refl _)).trans
                  (.ofIso (hcompComplexLeftUnitor _)))) (.refl _))).symm⟩

include hA hab hn hc hlen hle hB in
/-- **A turn closed beside a strand.**  A shifted crossing at the right node followed by a block
`E^(l')` of the left node and the pair brought right of `c` is the opposite shifted crossing at the
left node followed by the block at the right node. -/
theorem nonempty_slide_capBlock (hpos : 0 < n) (over : Bool) (s t : ℤ)
    (hst : turnSign over * (s - t) =
      min (c : ℤ) l + min (c : ℤ) l' - c)
    {u v v' nu : Fin m → ℤ}
    (hu : labelsWeight m (A ++ l :: c :: l' :: B) = u)
    (hv : labelsWeight m (A ++ l :: l' :: c :: B) = v)
    (hv' : labelsWeight m (A ++ c :: l :: l' :: B) = v')
    (hnu : labelsWeight m (A ++ c :: n :: 0 :: B) = nu)
    (hEτ : v + Udot.wtDiv (glRoot m)
      (nodeWord m (pairRightWord n A.length c) ++ [((1 : ℤˣ), a, l')]) = nu)
    (hE : v' + Udot.wtDiv (glRoot m) [((1 : ℤˣ), b, l')] = nu)
    (h₁ : glReflect b u = v) (h₂ : glReflect a u = v') :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedShifted (killedRickard n b u v h₁ over) s)
        (singleComplex (killedDividedPower k n
          (nodeWord m (pairRightWord n A.length c) ++ [((1 : ℤˣ), a, l')]) v nu hEτ))).1
      (hcompComplex (killedShifted (killedRickard n a u v' h₂ (!over)) t)
        (singleComplex (killedDividedPower k n [((1 : ℤˣ), b, l')] v' nu hE))).1) := by
  subst hu hv hv' hnu
  have hlen₂ : A.length + 3 + B.length = m := by simp at hlen; omega
  have ha2 : (a : ℕ) + 2 < m := by omega
  obtain ⟨r, hr, hrn⟩ := exists_labelsWeight_eq (m := m) A B hB hlen₂
  obtain ⟨hab', hba'⟩ := glCartan_succ hab
  have swapa : ∀ e f g : ℕ, glReflect a (labelsWeight m (A ++ e :: f :: g :: B)) =
      labelsWeight m (A ++ f :: e :: g :: B) := fun e f g => glReflect_labelsWeight A _ e f hA
  have swapb : ∀ e f g : ℕ, glReflect b (labelsWeight m (A ++ e :: f :: g :: B)) =
      labelsWeight m (A ++ e :: g :: f :: B) := fun e f g => by
    simpa using glReflect_labelsWeight (A ++ [e]) B f g (i := b) (by simp; omega)
  have hτ' := (passageWord_pairRight (n := n) A B c).weight_eq (m := m)
    (by simp; omega) (le_of_mem_three hle le_rfl (Nat.zero_le n) hc rfl)
  have hEa : labelsWeight m (A ++ l :: l' :: c :: B) +
      Udot.wtDiv (glRoot m) [((1 : ℤˣ), a, l')] = labelsWeight m (A ++ n :: 0 :: c :: B) :=
    add_right_cancel (b := Udot.wtDiv (glRoot m) (nodeWord m (pairRightWord n A.length c))) (by
      rw [hτ', add_assoc, ← hEτ, wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot m) _)])
  obtain ⟨τ'⟩ := nonempty_killedRickard_pairRight (k := k) A B c a b hA hab hc hlen hle hτ'
    (swapb n 0 c) (swapa n c 0)
  obtain ⟨comp⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n)
    (nodeWord m (pairRightWord n A.length c)) [((1 : ℤˣ), a, l')] hEa hτ' hEτ
  cases over with
  | false =>
    have hb : ∀ e ∈ A ++ c :: n :: 0 :: B, e ≤ n := le_of_mem_three hle hc le_rfl (Nat.zero_le n)
        rfl
    have hτ := (passageWord_pairLeft (n := n) A B c).weight_eq hlen hb
    obtain ⟨τ⟩ := nonempty_killedRickard_pairLeft (k := k) A B c a b hA hab hc hlen hle hτ
      (swapa c n 0) (swapb n c 0)
    obtain ⟨one⟩ := nonempty_pairLeft_pairRight (k := k) A B c a b hA hab hc hlen hle hpos hτ hτ'
    obtain ⟨H⟩ := nonempty_slide_readBlock (k := k) (n := n) b a hba' hab'
      (slideDegreeUp a ha2) (slideDegreeUp_step a b hab ha2) r (by omega) (by omega) 1 l'
      (hrn c l l') (swapa c l l') h₁ (swapa c n 0) (swapb n c 0) hE hEa
    obtain ⟨p₀, p₁, p₂⟩ := labelsWeight_three (m := m) hA ha2 c l l' B
    obtain ⟨q₀, q₁, q₂⟩ := labelsWeight_three (m := m) hA ha2 c n 0 B
    obtain ⟨pair⟩ := nonempty_killedRickard_inverse_of_mem (k := k) A B l c l' hB (by simp; omega) a
      (by omega) true rfl h₂ (swapa c l l')
    obtain ⟨U⟩ := nonempty_slide_unwind_left (k := k) (n := n) _ _ _ _ _ _ ⟨pair⟩ ⟨H⟩ (s := t)
        (t := s) (by
      simp only [slideDegreeUp, p₀, p₁, p₂, q₀, q₁, q₂]
      simp [turnSign] at hst
      omega)
    obtain ⟨ru⟩ := nonempty_hcompComplex_killedIdentity
      (singleComplex (killedDividedPower k n [((1 : ℤˣ), b, l')] _ _ hE))
    exact ⟨((((hcompComplexHomotopyEquiv (.refl _) comp.symm).trans
      (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
        (hcompComplexHomotopyEquiv U.symm (.refl _))).trans
          (.ofIso (hcompComplexAssociator _ _ _))).trans
            (hcompComplexHomotopyEquiv (.refl _)
              (((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans
                (hcompComplexHomotopyEquiv (.refl _)
                  ((hcompComplexHomotopyEquiv τ (.refl _)).trans one))).trans ru))⟩
  | true =>
    obtain ⟨H⟩ := nonempty_slide_readBlock (k := k) (n := n) a b hab' hba'
      (slideDegree a ha2) (slideDegree_step a b hab ha2) r (by omega) (by omega) 1 l'
      (hrn l l' c) (swapb l l' c) h₂ (swapb n 0 c) (swapa n c 0) hEa hE
    obtain ⟨p₀, p₁, p₂⟩ := labelsWeight_three (m := m) hA ha2 l l' c B
    obtain ⟨q₀, q₁, q₂⟩ := labelsWeight_three (m := m) hA ha2 n 0 c B
    obtain ⟨pair⟩ := nonempty_killedRickard_inverse_of_mem (k := k) A B l c l' hB (by simp; omega) b
      (by omega) true rfl h₁ (swapb l l' c)
    obtain ⟨U⟩ := nonempty_slide_unwind_left (k := k) (n := n) _ _ _ _ _ _ ⟨pair⟩ ⟨H⟩ (s := s)
        (t := t) (by
      simp only [slideDegree, p₀, p₁, p₂, q₀, q₁, q₂]
      simp [turnSign] at hst
      omega)
    exact ⟨(hcompComplexHomotopyEquiv (.refl _)
      (comp.symm.trans (hcompComplexHomotopyEquiv (.refl _) τ'.symm))).trans U⟩

end Blocks

end FoamCat

end
