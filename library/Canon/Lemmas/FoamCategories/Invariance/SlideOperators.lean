/-
The idempotents of the divided powers of the half slide, as operators.
-/
import Canon.Lemmas.FoamCategories.Invariance.SlideColumn
import Canon.Lemmas.FoamCategories.Invariance.StringCells

/-!
# The idempotents of the half slide as operators

The four products of divided powers of a column (`FoamCat.slideWord`) are read on the words of a
marked window followed by a block of downward strands.  The diagram of the idempotent of each
gives, after the projection onto its word, the operator `FoamCat.SlideData.idem`
(`FoamCat.SlideData.P_mul_diagOp_seqIdem_slide`).

## Main results

* `FoamCat.slideWord`, `FoamCat.plainWord_slideWord`.
* `FoamCat.P_mul_diagOp_upBlock`, `FoamCat.SlideData.P_mul_diagOp_seqIdem_slide`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra MulOpposite

namespace FoamCat

/-- Products of factors that agree after an idempotent commuting with those of one of the lists
agree after it. -/
theorem idem_mul_prod_congr {A : Type*} [Monoid A] {ι : Type*} (e : A) (f g : ι → A)
    (l : List ι) (hc : ∀ x ∈ l, Commute e (f x)) (h : ∀ x ∈ l, e * g x = e * f x) :
    e * (l.map g).prod = e * (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := hc x (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
      h x (List.mem_cons_self ..), hx.eq, mul_assoc,
      ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) fun y hy =>
        h y (List.mem_cons_of_mem _ hy), ← mul_assoc, ← hx.eq, mul_assoc]

/-- A power of a factor cut by an idempotent commuting with it, after the idempotent. -/
theorem idem_mul_pow_congr {A : Type*} [Monoid A] {e f g : A} (hc : Commute e f)
    (h : e * g = e * f) (m : ℕ) : e * g ^ m = e * f ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]
  | succ m ih =>
    rw [pow_succ', pow_succ', ← mul_assoc, h, hc.eq, mul_assoc, ih, ← mul_assoc, ← hc.eq,
      mul_assoc]

section Words

variable {I : Type*}

/-- The letters `E` of a term of the column. -/
def SlideTerm.letters : SlideTerm → I → I → ℕ → List (ℤˣ × I × ℕ)
  | .srcA, i, j, p => [(1, j, 1), (1, i, 1), (1, i, p)]
  | .srcB, i, j, p => [(1, i, 1), (1, j, 1), (1, i, p)]
  | .lowL, i, j, p => [(1, j, 1), (1, i, p + 1)]
  | .lowW, i, j, p => [(1, i, p + 1), (1, j, 1)]

/-- The word of a term of the column: its letters `E` and the block `F_i ^ (s)`. -/
def slideWord (t : SlideTerm) (i j : I) (p s : ℕ) : List (ℤˣ × I × ℕ) :=
  t.letters i j p ++ [(-1, i, s)]

/-- The plain word of a term of the column is a word of the window before `F_i ^ s`. -/
theorem plainWord_slideWord (t : SlideTerm) (i j : I) (p s : ℕ) :
    plainWord (slideWord t i j p s) =
      upWord (markedWord i j (p + 1) (t.place p)) ++ List.replicate s (-1, i) := by
  cases t <;>
    simp [slideWord, SlideTerm.letters, plainWord, SlideTerm.place, markedWord,
      List.replicate_succ]

end Words

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

/-- The diagram of the idempotent of a block of one strand is empty. -/
theorem blockIdem_one {Ex : Type*} (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    (KacMoody.blockIdem k α lam ε i 1 u v : PreCell k (Letter I) (Gen I X Ex)) = 1 := by
  simp [KacMoody.blockIdem, KacMoody.longCross, KacMoody.stairDots]

noncomputable section

variable {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (a : X) (ur v : List (Letter I))

/-- The diagram of the idempotent of a block of upward strands inside a word of a window gives,
after the projection onto the word, the idempotent of the block. -/
theorem P_mul_diagOp_upBlock {i j : I} {N pos start m : ℕ} {p q : k} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1)
    (hpos : pos ≤ N) (hb : pos < start ∨ start + m ≤ pos) {x₁ x₂ : List I}
    (e : markedWord i j N pos = x₁ ++ List.replicate m i ++ x₂) (hl : x₁.length = start) :
    P a ur (upWord (markedWord i j N pos) ++ v) *
        diagOp α R a (KacMoody.blockIdem k α a 1 i m (ur.reverse ++ upWord x₁) (upWord x₂ ++ v)) =
      kIdem (windowP (α := α) (R := R) hQ0 hQs a ur v i j N) (windowX hQ0 hQs a ur v i j N)
        (windowT hQ0 hQs a ur v i j N) pos start m := by
  have hlen : start + m ≤ N + 1 := by
    have := congrArg List.length e
    simp [markedWord] at this
    omega
  have hM := isLinearMarked_window (α := α) (R := R) hQ0 hQs a ur v N hij hQ
  have hN := hM.isNilHeckeAt (lo := start) (N := m) (by omega) hlen hb
  have hw := whisk_blockIdem (k := k) (Ex := LeftGen I X) (α := α) (lam := a) 1 i m
    (ur.reverse ++ upWord x₁) (upWord x₂ ++ v) [] [] rfl
  simp only [List.append_nil, List.nil_append] at hw
  have hop : diagOp α R a (KacMoody.blockIdem k α a 1 i m (ur.reverse ++ upWord x₁)
      (upWord x₂ ++ v)) =
      blockOp α R a ((upWord x₁).reverse ++ ur) (upWord x₂ ++ v)
        (KacMoody.blockIdem k α (wordAct (act α) (upWord x₂ ++ v) a) 1 i m [] []) := by
    rw [blockOp, List.reverse_append, List.reverse_reverse, hw]
    rfl
  rw [← windowP_eq hQ0 hQs a ur v i j N hpos, hop, KacMoody.blockIdem, if_pos rfl,
      one_smul, blockOp,
    map_mul, map_mul]
  set e₀ := windowP (α := α) (R := R) hQ0 hQs a ur v i j N pos with he₀
  have hcT : ∀ r, r + 1 < m → Commute e₀ (windowT hQ0 hQs a ur v i j N (start + r)) := fun r hr =>
    hN.cross_idem r hr
  have hcX : ∀ r, r < m → Commute e₀ (windowX hQ0 hQs a ur v i j N (start + r)) := fun r hr =>
    hN.dot_idem r hr
  have hL : e₀ * blockOp α R a ((upWord x₁).reverse ++ ur) (upWord x₂ ++ v)
      (KacMoody.longCross k α (wordAct (act α) (upWord x₂ ++ v) a) 1 i m [] []) =
      e₀ * nilLong (fun c => windowT hQ0 hQs a ur v i j N (start + c)) m := by
    rw [← mul_listLong_eq hN (1 : k) (fun c => (one_smul k _).symm) le_rfl, one_pow, one_smul,
      KacMoody.longCross, blockOp_list_prod, List.map_map]
    refine idem_mul_prod_congr _ _ _ _ (fun x hx => Commute.list_prod_right _ _ fun z hz => ?_)
      fun x hx => ?_
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
      exact hcT r (by simp at hx hr; omega)
    rw [Function.comp_apply, blockOp_list_prod, List.map_map]
    refine idem_mul_prod_congr _ _ _ _ (fun r hr => hcT r (by simp at hx hr; omega)) fun r hr => ?_
    simp only [List.mem_reverse, List.mem_range] at hx hr
    have hz : e₀ * windowT hQ0 hQs a ur v i j N (start + r) =
        Zcross a ((List.replicate r (1, i)).reverse ++ ((upWord x₁).reverse ++ ur)) i i
          (List.replicate (m - 2 - r) (1, i) ++ (upWord x₂ ++ v)) := by
      rw [he₀, windowP_mul_windowT hQ0 hQs a ur v i j N hpos (x₁ := x₁ ++ List.replicate r i)
        (x₂ := List.replicate (m - 2 - r) i ++ x₂) (r := i) (r' := i) ?_ (by simp [hl])]
      · simp
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r + 2 ≤ m by omega)
        rw [e, show r + 2 + d = r + (d + 2) by omega, List.replicate_add]
        simp [show r + (d + 2) - 2 - r = d by omega, List.replicate_succ]
    rw [Function.comp_apply, blockOp_strandCross_up, List.nil_append, List.append_nil, ← hz,
        ← mul_assoc, hN.idem]
  have hS : e₀ * blockOp α R a ((upWord x₁).reverse ++ ur) (upWord x₂ ++ v)
      (KacMoody.stairDots k α (wordAct (act α) (upWord x₂ ++ v) a) 1 i m [] []) =
      e₀ * nilStair (fun c => windowX hQ0 hQs a ur v i j N (start + c)) m := by
    rw [← listStair_eq hN, KacMoody.stairDots, blockOp_list_prod, List.map_map]
    refine idem_mul_prod_congr _ _ _ _
      (fun r hr => (hcX r (List.mem_range.1 hr)).pow_right _) fun r hr => ?_
    simp only [List.mem_range] at hr
    rw [Function.comp_apply, blockOp_pow]
    refine idem_mul_pow_congr (hcX r hr) ?_ _
    have hz : e₀ * windowX hQ0 hQs a ur v i j N (start + r) =
        Zdot a ((List.replicate r (1, i)).reverse ++ ((upWord x₁).reverse ++ ur)) i
          (List.replicate (m - 1 - r) (1, i) ++ (upWord x₂ ++ v)) := by
      rw [he₀, windowP_mul_windowX hQ0 hQs a ur v i j N hpos (x₁ := x₁ ++ List.replicate r i)
        (x₂ := List.replicate (m - 1 - r) i ++ x₂) (r := i) ?_ (by simp [hl])]
      · simp
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r + 1 ≤ m by omega)
        rw [e, show r + 1 + d = r + (d + 1) by omega, List.replicate_add]
        simp [List.replicate_succ]
    rw [blockOp_strandDot_up, List.nil_append, List.append_nil, ← hz, ← mul_assoc, hN.idem]
  simp only [blockOp] at hL hS
  have hc : Commute e₀ _ := hN.nilLong_comm (m := m) le_rfl
  rw [← mul_assoc, hL, hc.eq, mul_assoc, hS, ← mul_assoc, ← hc.eq, mul_assoc, kIdem]

namespace SlideData

attribute [local instance] fintypeWordOf

variable (D : SlideData α R Q)

omit [HasCoreRel α Q R] in
/-- The diagram of the idempotent of the block `F_i ^ (s)` after a word of the window gives,
after the projection onto the word, the operator of the block behind the window. -/
theorem P_mul_diagOp_downBlock (hr : D.right = []) {N s : ℕ}
    (y : WordOf (markedLetters D.i D.j N)) :
    P D.base D.left (upWord y.1 ++ D.tail s) *
        diagOp α R D.base
          (KacMoody.blockIdem k α D.base (-1) D.i s (D.left.reverse ++ upWord y.1) []) =
      P D.base D.left (upWord y.1 ++ D.tail s) * D.down N s := by
  rw [down, slideDown, tail, hr, List.append_nil]
  have h := P_mul_besideOp (isSpanOp_downBlockOp (α := α) (R := R) D.base D.i s) D.left [] y
  rw [List.append_nil] at h
  have hw := whisk_blockIdem (k := k) (Ex := LeftGen I X) (α := α) (lam := D.base) (-1) D.i s
    (D.left.reverse ++ upWord y.1) [] [] [] rfl
  simp only [List.append_nil] at hw
  rw [h, downBlockOp, spanOp, List.reverse_append, List.reverse_reverse, hw, List.append_nil]
  refine congrArg (· * _) ?_
  simp only [P, List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- The idempotent of a block in a window only sees its word. -/
theorem winIdem_mul_P {N pos start m : ℕ} (v : List (Letter I)) (hpos : pos ≤ N)
    (hlen : start + m ≤ N + 1) (hb : pos < start ∨ start + m ≤ pos) :
    D.winIdem N v pos start m * P D.base D.left (upWord (markedWord D.i D.j N pos) ++ v) =
      D.winIdem N v pos start m := by
  have hM := D.isLinearMarked N v
  rw [← windowP_eq D.hQ0 D.hQs D.base D.left v D.i D.j N hpos, winIdem, kIdem, mul_assoc]
  have hc : Commute (windowP (α := α) (R := R) D.hQ0 D.hQs D.base D.left v D.i D.j N pos) _ :=
    Commute.mul_right ((hM.isNilHeckeAt (by omega) hlen hb).nilLong_comm le_rfl)
      ((hM.isNilHeckeAt (by omega) hlen hb).isCut_nilStair le_rfl).comm
  rw [← hc.eq, ← mul_assoc, hM.idem pos (by omega)]

/-- The idempotent of the diagram of a term of the column, as an operator. -/
theorem P_mul_diagOp_seqIdem_slide (hl : D.left = []) (hr : D.right = []) (t : SlideTerm)
    (p s : ℕ) :
    P D.base [] (plainWord (slideWord t D.i D.j p s)) *
        diagOp α R D.base (seqIdem k α D.base (slideWord t D.i D.j p s) []) =
      D.idem t p s := by
  have hwd : (((markedWord D.i D.j (p + 1) (t.place p)) : List I) : Multiset I) =
      markedLetters D.i D.j (p + 1) := coe_markedWord _ _ _ (t.place_le p)
  obtain ⟨x₁, x₂, e, hlen, hseq⟩ : ∃ x₁ x₂ : List I,
      markedWord D.i D.j (p + 1) (t.place p) = x₁ ++ List.replicate (t.size p) D.i ++ x₂ ∧
      x₁.length = t.start ∧
      (seqIdem k α D.base (slideWord t D.i D.j p s) [] :
          PreCell k (Letter I) (Gen I X (LeftGen I X))) =
        KacMoody.blockIdem k α D.base 1 D.i (t.size p) (upWord x₁)
            (upWord x₂ ++ List.replicate s (-1, D.i)) *
          KacMoody.blockIdem k α D.base (-1) D.i s
            (upWord (markedWord D.i D.j (p + 1) (t.place p))) [] := by
    cases t
    · refine ⟨[D.j, D.i], [], by simp [markedWord, SlideTerm.place, SlideTerm.size,
        List.replicate_succ], rfl, ?_⟩
      simp [slideWord, SlideTerm.letters, seqIdem, blockIdem_one, plainWord, markedWord,
        SlideTerm.place, SlideTerm.size, List.replicate_succ]
    · refine ⟨[D.i, D.j], [], by simp [markedWord, SlideTerm.place, SlideTerm.size], rfl, ?_⟩
      simp [slideWord, SlideTerm.letters, seqIdem, blockIdem_one, plainWord, markedWord,
        SlideTerm.place, SlideTerm.size]
    · refine ⟨[D.j], [], by simp [markedWord, SlideTerm.place, SlideTerm.size], rfl, ?_⟩
      simp [slideWord, SlideTerm.letters, seqIdem, blockIdem_one, plainWord, markedWord,
        SlideTerm.place, SlideTerm.size]
    · refine ⟨[], [D.j], by simp [markedWord, SlideTerm.place, SlideTerm.size], rfl, ?_⟩
      simp [slideWord, SlideTerm.letters, seqIdem, blockIdem_one, plainWord, markedWord,
        SlideTerm.place, SlideTerm.size]
  have hup := P_mul_diagOp_upBlock (α := α) (R := R) D.hQ0 D.hQs D.base D.left (D.tail s)
    D.hij D.hQ (t.place_le p) (t.place_outside p) e hlen
  have hd := D.P_mul_diagOp_downBlock hr (s := s) ⟨_, hwd⟩
  simp only [hl, List.reverse_nil, List.nil_append, tail, hr, List.append_nil] at hup hd
  have hfix := D.winIdem_mul_P (D.tail s) (t.place_le p) (t.start_add_size_le p)
    (t.place_outside p)
  simp only [winIdem, hl, tail, hr, List.append_nil] at hfix
  rw [plainWord_slideWord, hseq, diagOp, map_mul, ← mul_assoc]
  simp only [diagOp] at hup hd
  rw [hup, ← hfix, mul_assoc, hd, ← mul_assoc, hfix, idem, winIdem, tail, hl, hr, List.append_nil]

end SlideData

end

end FoamCat
