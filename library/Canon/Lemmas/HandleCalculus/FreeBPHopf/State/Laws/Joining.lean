/-
Doubling and erasing a chord of a layered state which a maximum has joined.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Steps
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.PairLaws

/-!
# The laws of doubling and erasing a joined chord

The three shapes are the two chords side by side, nested and linked.  In each a doubled joining is
two joinings of the doubled chords, and an erased joining is the two chords erased.

* `HandleCalculus.FreeBP.OpsData.dbl_merge_separate`, `dbl_merge_nested`, `dbl_merge_linked`.
* `HandleCalculus.FreeBP.OpsData.erase_merge_separate`, `erase_merge_linked`.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- A doubling keeps the positions before the chord. -/
theorem dblShift_of_lt {p q x : ℕ} (h : x < p) : dblShift p q x = x :=
  if_pos h

/-- A doubling moves the positions under the chord by one. -/
theorem dblShift_of_under {p q x : ℕ} (h : p ≤ x) (h' : x < q) : dblShift p q x = x + 1 := by
  rw [dblShift, if_neg (by omega), if_pos h']

/-- A doubling moves the positions after the chord by two. -/
theorem dblShift_of_after {p q x : ℕ} (h : p ≤ x) (h' : q ≤ x) : dblShift p q x = x + 2 := by
  rw [dblShift, if_neg (by omega), if_neg (by omega)]

/-- A maximum keeps the positions before it. -/
theorem genShift_cap_of_lt {i x : ℕ} (h : x < i) : genShift .cap i x = x :=
  if_pos h

/-- A maximum moves the positions after it by two. -/
theorem genShift_cap_of_le {i x : ℕ} (h : i + 2 ≤ x) : genShift .cap i x = x - 2 := by
  simp only [genShift, Gen.arity, Gen.coarity]
  split_ifs <;> omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- The two chords at a maximum which joins, read on top with their far ends. -/
theorem exists_joined (s : d.St A) {i : ℕ} (hi : i + 1 < (d.layeredOps A).size s)
    (hm : (d.layeredOps A).mate s i ≠ i + 1) :
    ∃ a b l x, (d.swapData A).Valid (a :: b :: l, x) ∧
      s.1 = (d.swapData A).cls (a :: b :: l, x) ∧ Has a i ∧ Has b (i + 1) ∧
      farEnd a i = (d.layeredOps A).mate s i ∧
      farEnd b (i + 1) = (d.layeredOps A).mate s (i + 1) := by
  obtain ⟨a, b, l, x, hv, -, e, ha, hb⟩ :=
    s.2.front₂ (Nat.lt_trans (Nat.lt_succ_self i) hi) hi (Nat.ne_of_lt (Nat.lt_succ_self i)) hm
  refine ⟨a, b, l, x, hv, e.symm, ha, hb, ?_, ?_⟩
  · show farEnd a i = (d.swapData A).mate s.1 i
    rw [← e, SwapData.mate_cls, mateIn_of_mem hv.good (by simp) ha]
  · show farEnd b (i + 1) = (d.swapData A).mate s.1 (i + 1)
    rw [← e, SwapData.mate_cls, mateIn_of_mem hv.good (by simp) hb]

/-- A chord, from one end and its far end. -/
theorem chord_eq {u : Chord} {p q : ℕ} (hu : u.1 < u.2) (hp : Has u p) (hq : farEnd u p = q) :
    u = (min p q, max p q) := by
  unfold Has farEnd at *
  refine Prod.ext ?_ ?_ <;> split_ifs at hq <;> simp only <;> omega

/-- A doubled joining, on elements. -/
theorem place_merge_comul (L : OpsLaws d) {i : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1))
    (hs : a.1 = i ∧ (b.2 = i + 1 ∨ b.2 < a.2) ∨ a.2 = i ∧ b.1 = i + 1)
    {x : Elem A X} (h : 2 ≤ x.1) :
    place 0 (splitMap d.comul) (place 0 (joinMap (d.merge i a b)) x) =
      place 1 (joinMap (d.merge i a b)) (place 0 (joinMap (d.merge i a b))
        (place 1 (twoMap (d.exch a b))
          (place 2 (splitMap d.comul) (place 0 (splitMap d.comul) x)))) := by
  let S₁ : pow X 2 ⟶ pow X 3 := atHead (splitMap d.comul) 1
  let S₂ : pow X 3 ⟶ pow X 4 := behind 2 (splitMap d.comul)
  let E : pow X 4 ⟶ pow X 4 := atHead (behind 1 (twoMap (d.exch a b))) 1
  let M₁ : pow X 4 ⟶ pow X 3 := atHead (joinMap (d.merge i a b)) 2
  let M₂ : pow X 3 ⟶ pow X 2 := behind 1 (joinMap (d.merge i a b))
  have n₁ : (place 0 (splitMap d.comul) x).1 = x.1 + 1 := by
    have := place_fst (k := 0) (splitMap d.comul) (x := x) (by omega)
    omega
  have c₁ : place 0 (splitMap d.comul) x = place 0 S₁ x :=
    (place_widen (k := 0) (splitMap d.comul) 1 (by omega)).symm
  have c₂ : ∀ z : Elem A X, 3 ≤ z.1 → place 2 (splitMap d.comul) z = place 0 S₂ z := fun z hz =>
    (place_behind (k := 0) (j := 2) (splitMap d.comul) (by omega)).symm
  have c₃ : ∀ z : Elem A X, 4 ≤ z.1 → place 1 (twoMap (d.exch a b)) z = place 0 E z := fun z hz =>
    ((place_widen (k := 0) (behind 1 (twoMap (d.exch a b))) 1 (by omega)).trans
      (place_behind (k := 0) (j := 1) (twoMap (d.exch a b)) (by omega))).symm
  have c₄ : ∀ z : Elem A X, 4 ≤ z.1 →
      place 0 (joinMap (d.merge i a b)) z = place 0 M₁ z := fun z hz =>
    (place_widen (k := 0) (joinMap (d.merge i a b)) 2 (by omega)).symm
  have c₅ : ∀ z : Elem A X, 3 ≤ z.1 →
      place 1 (joinMap (d.merge i a b)) z = place 0 M₂ z := fun z hz =>
    (place_behind (k := 0) (j := 1) (joinMap (d.merge i a b)) (by omega)).symm
  have key : joinMap (d.merge i a b) ≫ splitMap d.comul = S₁ ≫ S₂ ≫ E ≫ M₁ ≫ M₂ :=
    calc joinMap (d.merge i a b) ≫ splitMap d.comul
        = (powTwo X).hom ≫ (d.merge i a b ≫ d.comul) ≫ (powTwo X).inv := by
          simp [joinMap, splitMap]
      _ = (powTwo X).hom ≫ ((d.comul ⊗ₘ d.comul) ≫ middleMap (d.exch a b) ≫
            (d.merge i a b ⊗ₘ d.merge i a b)) ≫ (powTwo X).inv := by
          rw [L.merge_comul hab ha hb hs]
      _ = S₁ ≫ S₂ ≫ E ≫ M₁ ≫ M₂ := by
        simp only [S₁, S₂, E, M₁, M₂, tensorHom_def, atHead, behind, joinMap, splitMap, twoMap,
          middleMap, frontTwo, powTwo, powOne, powJoin, pow, whiskerLeftIso_hom,
          whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
        monoidal
  have w₁ := place_fst (k := 0) S₁ (x := x) (by omega)
  rw [c₁, c₂ _ (by omega)]
  have w₂ := place_fst (k := 0) S₂ (x := place 0 S₁ x) (by omega)
  rw [c₃ _ (by omega),
    c₄ (place 0 E (place 0 S₂ (place 0 S₁ x))) (by rw [ExchangeData.place_fst_endo]; omega)]
  have w₃ := place_fst (k := 0) M₁ (x := place 0 E (place 0 S₂ (place 0 S₁ x)))
    (by rw [ExchangeData.place_fst_endo]; omega)
  rw [ExchangeData.place_fst_endo] at w₃
  rw [c₅ _ (by omega), place_place _ _ (show 0 + 2 ≤ x.1 by omega),
    place_place S₁ S₂ (show 0 + 2 ≤ x.1 by omega), place_place _ E (show 0 + 2 ≤ x.1 by omega),
    place_place _ M₁ (show 0 + 2 ≤ x.1 by omega), place_place _ M₂ (show 0 + 2 ≤ x.1 by omega),
    key]
  simp only [Category.assoc]

/-- An erased joining, on elements. -/
theorem place_merge_counit (L : OpsLaws d) {i : ℕ} {a b : Chord} (hab : IsPair a b)
    (ha : Has a i) (hb : Has b (i + 1))
    (hs : a.1 = i ∧ (b.2 = i + 1 ∨ b.2 < a.2) ∨ a.2 = i ∧ b.1 = i + 1)
    {x : Elem A X} (h : 2 ≤ x.1) :
    place 0 (removeMap d.counit) (place 0 (joinMap (d.merge i a b)) x) =
      place 0 (removeMap d.counit) (place 0 (removeMap d.counit) x) := by
  rw [← place_widen (k := 0) (removeMap d.counit) 1 (x := x) (by omega),
    place_place _ _ (show 0 + 2 ≤ x.1 by omega), place_place _ _ (show 0 + (1 + 1) ≤ x.1 by omega)]
  congr 1
  rw [atHead_removeMap]
  show ((powTwo X).hom ≫ d.merge i a b ≫ (powOne X).inv) ≫ (powOne X).hom ≫ d.counit =
    ((powTwo X).hom ≫ d.counit ▷ X ≫ (λ_ X).hom ≫ (powOne X).inv) ≫ (powOne X).hom ≫ d.counit
  simp [L.merge_counit hab ha hb hs]

/-- Doubling a joining of two chords side by side. -/
theorem dbl_merge_separate (L : OpsLaws d) (a i : ℕ) (s : d.St A)
    (hi : i + 1 < (d.layeredOps A).size s) (hm : (d.layeredOps A).mate s i = a) (ha : a < i)
    (hb : i + 1 < (d.layeredOps A).mate s (i + 1)) :
    (d.layeredOps A).dbl a ((d.layeredOps A).cap i s) =
      (d.layeredOps A).cap (i + 1) ((d.layeredOps A).cap (i + 2)
        ((d.layeredOps A).dbl (i + 3) ((d.layeredOps A).dbl a s))) := by
  obtain ⟨u, v, l, x, hv, e, hu, hw, hfu, hfv⟩ := d.exists_joined s hi (by omega)
  rw [hm] at hfu
  generalize (d.layeredOps A).mate s (i + 1) = b at hb hfv
  obtain rfl : u = (a, i) := by
    rw [chord_eq (hv.good.lt u (by simp)) hu hfu]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  obtain rfl : v = (i + 1, b) := by
    rw [chord_eq (hv.good.lt v (by simp)) hw hfv]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  refine Subtype.ext ?_
  show (d.dblAct a (d.act .cap i s)).1 =
    (d.act .cap (i + 1) (d.act .cap (i + 2) (d.dblAct (i + 3) (d.dblAct a s)))).1
  obtain ⟨e₁, v₁⟩ := d.capAct_join (pre := []) hu hw hv e
  have hJ : reChord (genShift .cap i) (joinChord i (a, i) (i + 1, b)) = (a, b - 2) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, hJ] at e₁ v₁
  obtain ⟨e₂, -⟩ := d.dblAct_block (pre := []) v₁ e₁
  obtain ⟨f₁, g₁⟩ := d.dblAct_block (pre := []) hv e
  have hB : reChord (dblShift a i) (i + 1, b) = (i + 3, b + 2) := by
    simp only [reChord, dblShift]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, List.map_cons, hB] at f₁ g₁
  obtain ⟨f₂, g₂⟩ := d.dblAct_block (pre := [(a, i + 2), (a + 1, i + 1)]) g₁ f₁
  have hA : reChord (dblShift (i + 3) (b + 2)) (a, i + 2) = (a, i + 2) ∧
      reChord (dblShift (i + 3) (b + 2)) (a + 1, i + 1) = (a + 1, i + 1) := by
    simp only [reChord, dblShift]
    constructor <;> refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, hA.1, hA.2, List.cons_append, List.nil_append] at f₂ g₂
  replace f₂ := f₂.trans ((d.swapData A).cls_exchange (pre := [(a, i + 2)]) g₂)
  have g₂' := SwapData.Valid.exchange _ (pre := [(a, i + 2)]) g₂
  simp only [List.singleton_append] at f₂ g₂'
  obtain ⟨f₃, g₃⟩ := d.capAct_join (pre := []) (i := i + 2) (Or.inr rfl) (Or.inl rfl) g₂' f₂
  have hJ₁ : reChord (genShift .cap (i + 2))
      (joinChord (i + 2) (a, i + 2) (i + 3, b + 2 + 2)) = (a, b + 2) ∧
      reChord (genShift .cap (i + 2)) (a + 1, i + 1) = (a + 1, i + 1) ∧
      reChord (genShift .cap (i + 2)) (i + 3 + 1, b + 2 + 1) = (i + 2, b + 1) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, List.nil_append, hJ₁.1, hJ₁.2.1, hJ₁.2.2] at f₃ g₃
  obtain ⟨f₄, -⟩ := d.capAct_join (pre := [(a, b + 2)]) (i := i + 1) (Or.inr rfl) (Or.inl rfl)
    g₃ f₃
  rw [e₂, f₄]
  have hP := hv.good.lt (i + 1, b) (by simp)
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.nil_append, List.map_cons, List.map_map, List.cons_append]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ ?_)
    · simp only [reChord, genShift, Gen.arity, Gen.coarity]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · have key : ∀ z, z ≠ a → z ≠ i → z ≠ i + 1 → z ≠ b →
          dblShift a (b - 2) (genShift .cap i z) =
            genShift .cap (i + 1) (genShift .cap (i + 2)
              (dblShift (i + 3) (b + 2) (dblShift a i z))) := by
        intro z h₁ h₂ h₃ h₄
        rcases (by omega : z < a ∨ (a < z ∧ z < i) ∨ (i + 1 < z ∧ z < b) ∨ b < z) with
          h | ⟨h, h'⟩ | ⟨h, h'⟩ | h <;>
          simp (discharger := omega) only [dblShift_of_lt, dblShift_of_under, dblShift_of_after,
            genShift_cap_of_lt, genShift_cap_of_le] <;> omega
      refine List.map_congr_left fun w hw => ?_
      have h₁ := hv.good.avoid (List.mem_cons_of_mem _ hw)
      have h₂ := (SwapData.good_tail hv.good).avoid hw
      exact Prod.ext (key _ h₁.1.1 h₁.2.1.1 h₂.1.1 h₂.2.1.1)
        (key _ h₁.1.2 h₁.2.1.2 h₂.1.2 h₂.2.1.2)
  · have hab : IsPair ((a, i) : Chord) (i + 1, b) := SwapData.good_head hv.good
    have hlen : 2 ≤ x.1 := by
      have : x.1 = _ := hv.len
      simp only [List.length_cons] at this
      omega
    have p₁ : IsPair ((a + 1, i + 1) : Chord) (i + 3, b + 2 + 2) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    have p₂ : IsPair ((a, i + 2) : Chord) (i + 3, b + 2 + 2) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    have p₃ : IsPair ((a + 1, i + 1) : Chord) (i + 2, b + 1) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    show place 0 (splitMap d.comul) (place 0 (joinMap (d.merge i (a, i) (i + 1, b))) x) =
      place 1 (joinMap (d.merge (i + 1) (a + 1, i + 1) (i + 2, b + 1)))
        (place 0 (joinMap (d.merge (i + 2) (a, i + 2) (i + 3, b + 2 + 2)))
          (place 1 (twoMap (d.exch (a + 1, i + 1) (i + 3, b + 2 + 2)))
            (place 2 (splitMap d.comul) (place 0 (splitMap d.comul) x))))
    rw [d.merge_congr p₂ hab (Or.inr rfl) (Or.inl rfl) hu hw (by simp only; omega)
        (by simp) (by simp only [SameConfig]; omega),
      d.merge_congr p₃ hab (Or.inr rfl) (Or.inl rfl) hu hw (by simp only; omega)
        (by simp) (by simp only [SameConfig]; omega),
      d.exch_congr p₁ hab (by simp only [SameConfig]; omega),
      d.place_merge_comul L hab hu hw (Or.inr ⟨rfl, rfl⟩) hlen]

/-- Doubling a joining of two nested chords. -/
theorem dbl_merge_nested (L : OpsLaws d) (i : ℕ) (s : d.St A)
    (hi : i + 1 < (d.layeredOps A).size s) (hb : i + 1 < (d.layeredOps A).mate s (i + 1))
    (hba : (d.layeredOps A).mate s (i + 1) < (d.layeredOps A).mate s i) :
    (d.layeredOps A).dbl ((d.layeredOps A).mate s (i + 1) - 2) ((d.layeredOps A).cap i s) =
      (d.layeredOps A).cap i ((d.layeredOps A).cap (i + 1)
        ((d.layeredOps A).dbl (i + 2) ((d.layeredOps A).dbl i s))) := by
  obtain ⟨u, v, l, x, hv, e, hu, hw, hfu, hfv⟩ := d.exists_joined s hi (by omega)
  generalize (d.layeredOps A).mate s (i + 1) = b at hb hba hfv ⊢
  generalize (d.layeredOps A).mate s i = a at hba hfu
  obtain rfl : u = (i, a) := by
    rw [chord_eq (hv.good.lt u (by simp)) hu hfu]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  obtain rfl : v = (i + 1, b) := by
    rw [chord_eq (hv.good.lt v (by simp)) hw hfv]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  refine Subtype.ext ?_
  show (d.dblAct (b - 2) (d.act .cap i s)).1 =
    (d.act .cap i (d.act .cap (i + 1) (d.dblAct (i + 2) (d.dblAct i s)))).1
  obtain ⟨e₁, v₁⟩ := d.capAct_join (pre := []) hu hw hv e
  have hJ : reChord (genShift .cap i) (joinChord i (i, a) (i + 1, b)) = (b - 2, a - 2) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, hJ] at e₁ v₁
  obtain ⟨e₂, -⟩ := d.dblAct_block (pre := []) v₁ e₁
  obtain ⟨f₁, g₁⟩ := d.dblAct_block (pre := []) hv e
  have hB : reChord (dblShift i a) (i + 1, b) = (i + 2, b + 1) := by
    simp only [reChord, dblShift]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, List.map_cons, hB] at f₁ g₁
  obtain ⟨f₂, g₂⟩ := d.dblAct_block (pre := [(i, a + 2), (i + 1, a + 1)]) g₁ f₁
  have hA : reChord (dblShift (i + 2) (b + 1)) (i, a + 2) = (i, a + 4) ∧
      reChord (dblShift (i + 2) (b + 1)) (i + 1, a + 1) = (i + 1, a + 3) := by
    simp only [reChord, dblShift]
    constructor <;> refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, hA.1, hA.2, List.cons_append, List.nil_append] at f₂ g₂
  replace f₂ := f₂.trans ((d.swapData A).cls_exchange (pre := [(i, a + 4), (i + 1, a + 3)]) g₂)
  replace g₂ := SwapData.Valid.exchange _ (pre := [(i, a + 4), (i + 1, a + 3)]) g₂
  have hlen : 2 ≤ x.1 := by
    have : x.1 = _ := hv.len
    simp only [List.length_cons] at this
    omega
  have n₁ : (place 0 (splitMap d.comul) x).1 + 1 = x.1 + 2 :=
    place_fst (k := 0) (splitMap d.comul) (by omega)
  have tw : (d.swapData A).swap (i + 2, b + 1 + 2) (i + 2 + 1, b + 1 + 1) 2
      (place 2 (splitMap d.comul) (place 0 (splitMap d.comul) x)) =
      place 2 (splitMap d.comul) (place 0 (splitMap d.comul) x) := by
    show place 2 (twoMap (d.exch (i + 2, b + 1 + 2) (i + 2 + 1, b + 1 + 1)))
      (place 2 (splitMap d.comul) (place 0 (splitMap d.comul) x)) = _
    rw [place_place _ _ (show 2 + 1 ≤ _ by omega)]
    congr 1
    simp only [splitMap, twoMap, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% L.comul_twist (show i + 2 < b + 1 by omega)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.cons_append,
    List.nil_append] at f₂ g₂
  rw [show (1 : ℕ) + 1 = 2 from rfl, tw] at f₂ g₂
  replace f₂ := f₂.trans ((d.swapData A).cls_exchange (pre := [(i, a + 4)]) g₂)
  replace g₂ := SwapData.Valid.exchange _ (pre := [(i, a + 4)]) g₂
  simp only [List.singleton_append] at f₂ g₂
  obtain ⟨f₃, g₃⟩ := d.capAct_join (pre := [(i, a + 4), (i + 2 + 1, b + 1 + 1)]) (i := i + 1)
    (Or.inl rfl) (Or.inl rfl) g₂ f₂
  have hJ₁ : reChord (genShift .cap (i + 1))
      (joinChord (i + 1) (i + 1, a + 3) (i + 2, b + 1 + 2)) = (b + 1, a + 1) ∧
      reChord (genShift .cap (i + 1)) (i, a + 4) = (i, a + 2) ∧
      reChord (genShift .cap (i + 1)) (i + 2 + 1, b + 1 + 1) = (i + 1, b) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hJ₁.1, hJ₁.2.1,
    hJ₁.2.2] at f₃ g₃
  obtain ⟨f₄, -⟩ := d.capAct_join (pre := []) (i := i) (Or.inl rfl) (Or.inl rfl) g₃ f₃
  rw [e₂, f₄]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.nil_append, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ ?_)
    · simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · simp only [reChord, genShift, Gen.arity, Gen.coarity]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · have key : ∀ z, z ≠ i → z ≠ a → z ≠ i + 1 → z ≠ b →
          dblShift (b - 2) (a - 2) (genShift .cap i z) =
            genShift .cap i (genShift .cap (i + 1)
              (dblShift (i + 2) (b + 1) (dblShift i a z))) := by
        intro z h₁ h₂ h₃ h₄
        rcases (by omega : z < i ∨ (i + 1 < z ∧ z < b) ∨ (b < z ∧ z < a) ∨ a < z) with
          h | ⟨h, h'⟩ | ⟨h, h'⟩ | h <;>
          simp (discharger := omega) only [dblShift_of_lt, dblShift_of_under, dblShift_of_after,
            genShift_cap_of_lt, genShift_cap_of_le] <;> omega
      refine List.map_congr_left fun w hw => ?_
      have h₁ := hv.good.avoid (List.mem_cons_of_mem _ hw)
      have h₂ := (SwapData.good_tail hv.good).avoid hw
      exact Prod.ext (key _ h₁.1.1 h₁.2.1.1 h₂.1.1 h₂.2.1.1)
        (key _ h₁.1.2 h₁.2.1.2 h₂.1.2 h₂.2.1.2)
  · have hab : IsPair ((i, a) : Chord) (i + 1, b) := SwapData.good_head hv.good
    have p₁ : IsPair ((i + 1, a + 3) : Chord) (i + 2 + 1, b + 1 + 1) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    have p₂ : IsPair ((i + 1, a + 3) : Chord) (i + 2, b + 1 + 2) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    have p₃ : IsPair ((i, a + 2) : Chord) (i + 1, b) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    show place 0 (splitMap d.comul) (place 0 (joinMap (d.merge i (i, a) (i + 1, b))) x) =
      place 0 (joinMap (d.merge i (i, a + 2) (i + 1, b)))
        (place 2 (joinMap (d.merge (i + 1) (i + 1, a + 3) (i + 2, b + 1 + 2)))
          (place 1 (twoMap (d.exch (i + 1, a + 3) (i + 2 + 1, b + 1 + 1)))
            (place 2 (splitMap d.comul) (place 0 (splitMap d.comul) x))))
    rw [d.merge_congr p₂ hab (Or.inl rfl) (Or.inl rfl) hu hw (by simp) (by simp)
        (by simp only [SameConfig]; omega),
      d.merge_congr p₃ hab (Or.inl rfl) (Or.inl rfl) hu hw (by simp) (by simp)
        (by simp only [SameConfig, true_and]; omega),
      d.exch_congr p₁ hab (by simp only [SameConfig]; omega)]
    have n₂ := place_fst (k := 2) (splitMap d.comul) (x := place 0 (splitMap d.comul) x) (by omega)
    refine (d.place_merge_comul L hab hu hw (Or.inl ⟨rfl, Or.inr hba⟩) hlen).trans ?_
    exact (place_comm (i := 0) (j := 0) (joinMap (d.merge i (i, a) (i + 1, b)))
      (joinMap (d.merge i (i, a) (i + 1, b)))
      (by rw [ExchangeData.place_fst_endo]; omega)).symm

/-- Doubling a joining of two linked chords. -/
theorem dbl_merge_linked (L : OpsLaws d) (b i : ℕ) (s : d.St A)
    (hi : i + 1 < (d.layeredOps A).size s) (hm : (d.layeredOps A).mate s (i + 1) = b) (hb : b < i)
    (ha : i + 1 < (d.layeredOps A).mate s i) :
    (d.layeredOps A).dbl b ((d.layeredOps A).cap i s) =
      (d.layeredOps A).cap (i + 1) ((d.layeredOps A).cap (i + 2)
        ((d.layeredOps A).dbl (i + 1) ((d.layeredOps A).dbl b s))) := by
  obtain ⟨u, v, l, x, hv, e, hu, hw, hfu, hfv⟩ := d.exists_joined s hi (by omega)
  rw [hm] at hfv
  generalize (d.layeredOps A).mate s i = a at ha hfu
  obtain rfl : u = (i, a) := by
    rw [chord_eq (hv.good.lt u (by simp)) hu hfu]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  obtain rfl : v = (b, i + 1) := by
    rw [chord_eq (hv.good.lt v (by simp)) hw hfv]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  refine Subtype.ext ?_
  show (d.dblAct b (d.act .cap i s)).1 =
    (d.act .cap (i + 1) (d.act .cap (i + 2) (d.dblAct (i + 1) (d.dblAct b s)))).1
  obtain ⟨e₁, v₁⟩ := d.capAct_join (pre := []) hu hw hv e
  have hJ : reChord (genShift .cap i) (joinChord i (i, a) (b, i + 1)) = (b, a - 2) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, hJ] at e₁ v₁
  obtain ⟨e₂, -⟩ := d.dblAct_block (pre := []) v₁ e₁
  obtain ⟨f₁, g₁⟩ := d.dblAct_block (pre := [(i, a)]) hv e
  have hA : reChord (dblShift b (i + 1)) (i, a) = (i + 1, a + 2) := by
    simp only [reChord, dblShift]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.map_cons, List.singleton_append, hA] at f₁ g₁
  obtain ⟨f₂, g₂⟩ := d.dblAct_block (pre := []) g₁ f₁
  have hB : reChord (dblShift (i + 1) (a + 2)) (b, i + 1 + 2) = (b, i + 4) ∧
      reChord (dblShift (i + 1) (a + 2)) (b + 1, i + 1 + 1) = (b + 1, i + 3) := by
    simp only [reChord, dblShift]
    constructor <;> refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, hB.1, hB.2, List.nil_append] at f₂ g₂
  replace f₂ := f₂.trans ((d.swapData A).cls_exchange (pre := [(i + 1, a + 2 + 2)]) g₂)
  replace g₂ := SwapData.Valid.exchange _ (pre := [(i + 1, a + 2 + 2)]) g₂
  simp only [List.singleton_append] at f₂ g₂
  obtain ⟨f₃, g₃⟩ := d.capAct_join (pre := [(i + 1, a + 2 + 2), (b, i + 4)]) (i := i + 2)
    (Or.inl rfl) (Or.inr rfl) g₂ f₂
  have hJ₁ : reChord (genShift .cap (i + 2))
      (joinChord (i + 2) (i + 1 + 1, a + 2 + 1) (b + 1, i + 3)) = (b + 1, a + 1) ∧
      reChord (genShift .cap (i + 2)) (i + 1, a + 2 + 2) = (i + 1, a + 2) ∧
      reChord (genShift .cap (i + 2)) (b, i + 4) = (b, i + 2) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hJ₁.1, hJ₁.2.1,
    hJ₁.2.2] at f₃ g₃
  obtain ⟨f₄, -⟩ := d.capAct_join (pre := []) (i := i + 1) (Or.inl rfl) (Or.inr rfl) g₃ f₃
  rw [e₂, f₄]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.nil_append, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ ?_)
    · simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · simp only [reChord, genShift, Gen.arity, Gen.coarity]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · have key : ∀ z, z ≠ i → z ≠ a → z ≠ b → z ≠ i + 1 →
          dblShift b (a - 2) (genShift .cap i z) =
            genShift .cap (i + 1) (genShift .cap (i + 2)
              (dblShift (i + 1) (a + 2) (dblShift b (i + 1) z))) := by
        intro z h₁ h₂ h₃ h₄
        rcases (by omega : z < b ∨ (b < z ∧ z < i) ∨ (i + 1 < z ∧ z < a) ∨ a < z) with
          h | ⟨h, h'⟩ | ⟨h, h'⟩ | h <;>
          simp (discharger := omega) only [dblShift_of_lt, dblShift_of_under, dblShift_of_after,
            genShift_cap_of_lt, genShift_cap_of_le] <;> omega
      refine List.map_congr_left fun w hw => ?_
      have h₁ := hv.good.avoid (List.mem_cons_of_mem _ hw)
      have h₂ := (SwapData.good_tail hv.good).avoid hw
      exact Prod.ext (key _ h₁.1.1 h₁.2.1.1 h₂.1.1 h₂.2.1.1)
        (key _ h₁.1.2 h₁.2.1.2 h₂.1.2 h₂.2.1.2)
  · have hab : IsPair ((i, a) : Chord) (b, i + 1) := SwapData.good_head hv.good
    have hlen : 2 ≤ x.1 := by
      have : x.1 = _ := hv.len
      simp only [List.length_cons] at this
      omega
    have p₁ : IsPair ((i + 1 + 1, a + 2 + 1) : Chord) (b, i + 4) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    have p₂ : IsPair ((i + 1 + 1, a + 2 + 1) : Chord) (b + 1, i + 3) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    have p₃ : IsPair ((i + 1, a + 2) : Chord) (b, i + 2) :=
      ⟨by simp only; omega, by simp only; omega, by simp only [ChordApart]; omega⟩
    show place 0 (splitMap d.comul) (place 0 (joinMap (d.merge i (i, a) (b, i + 1))) x) =
      place 0 (joinMap (d.merge (i + 1) (i + 1, a + 2) (b, i + 2)))
        (place 2 (joinMap (d.merge (i + 2) (i + 1 + 1, a + 2 + 1) (b + 1, i + 3)))
          (place 1 (twoMap (d.exch (i + 1 + 1, a + 2 + 1) (b, i + 4)))
            (place 0 (splitMap d.comul) (place 1 (splitMap d.comul) x))))
    rw [d.merge_congr p₂ hab (Or.inl rfl) (Or.inr rfl) hu hw (by simp)
        (by simp only; omega) (by simp only [SameConfig]; omega),
      d.merge_congr p₃ hab (Or.inl rfl) (Or.inr rfl) hu hw (by simp)
        (by simp only; omega) (by simp only [SameConfig]; omega),
      d.exch_congr p₁ hab (by simp only [SameConfig]; omega)]
    have e₀ : place 0 (splitMap d.comul) (place 1 (splitMap d.comul) x) =
        place 2 (splitMap d.comul) (place 0 (splitMap d.comul) x) :=
      place_comm (i := 0) (j := 0) (splitMap d.comul) (splitMap d.comul)
        (show 0 + 1 + 0 + 1 ≤ _ by omega)
    rw [e₀]
    have n₁ := place_fst (k := 0) (splitMap d.comul) (x := x) (by omega)
    have n₂ := place_fst (k := 2) (splitMap d.comul) (x := place 0 (splitMap d.comul) x) (by omega)
    refine (d.place_merge_comul L hab hu hw (Or.inl ⟨rfl, Or.inl rfl⟩) hlen).trans ?_
    exact (place_comm (i := 0) (j := 0) (joinMap (d.merge i (i, a) (b, i + 1)))
      (joinMap (d.merge i (i, a) (b, i + 1)))
      (by rw [ExchangeData.place_fst_endo]; omega)).symm

/-- Erasing a joining of two chords side by side. -/
theorem erase_merge_separate (L : OpsLaws d) (a i : ℕ) (s : d.St A)
    (hi : i + 1 < (d.layeredOps A).size s) (hm : (d.layeredOps A).mate s i = a) (ha : a < i)
    (hb : i + 1 < (d.layeredOps A).mate s (i + 1)) :
    (d.layeredOps A).erase a ((d.layeredOps A).cap i s) =
      (d.layeredOps A).erase (i - 1) ((d.layeredOps A).erase a s) := by
  obtain ⟨u, v, l, x, hv, e, hu, hw, hfu, hfv⟩ := d.exists_joined s hi (by omega)
  rw [hm] at hfu
  generalize (d.layeredOps A).mate s (i + 1) = b at hb hfv
  obtain rfl : u = (a, i) := by
    rw [chord_eq (hv.good.lt u (by simp)) hu hfu]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  obtain rfl : v = (i + 1, b) := by
    rw [chord_eq (hv.good.lt v (by simp)) hw hfv]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  refine Subtype.ext ?_
  show (d.eraseAct a (d.act .cap i s)).1 = (d.eraseAct (i - 1) (d.eraseAct a s)).1
  obtain ⟨e₁, v₁⟩ := d.capAct_join (pre := []) hu hw hv e
  have hJ : reChord (genShift .cap i) (joinChord i (a, i) (i + 1, b)) = (a, b - 2) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, hJ] at e₁ v₁
  obtain ⟨e₂, -⟩ := d.eraseAct_block (pre := []) v₁ e₁
  obtain ⟨f₁, g₁⟩ := d.eraseAct_block (pre := []) hv e
  have hB : reChord (eraseShift a i) (i + 1, b) = (i - 1, b - 2) := by
    simp only [reChord, eraseShift]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, List.map_cons, hB] at f₁ g₁
  obtain ⟨f₂, -⟩ := d.eraseAct_block (pre := []) g₁ f₁
  rw [e₂, f₂]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.nil_append, List.map_map]
    refine List.map_congr_left fun w hw => ?_
    have h₁ := hv.good.avoid (List.mem_cons_of_mem _ hw)
    have h₂ := (SwapData.good_tail hv.good).avoid hw
    simp only [Function.comp, reChord, eraseShift, genShift, Gen.arity, Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only at * <;> split_ifs <;> omega
  · exact d.place_merge_counit L (SwapData.good_head hv.good) hu hw (Or.inr ⟨rfl, rfl⟩)
      (by have : x.1 = _ := hv.len; simp only [List.length_cons] at this; omega)

/-- Erasing a joining of two linked chords. -/
theorem erase_merge_linked (L : OpsLaws d) (b i : ℕ) (s : d.St A)
    (hi : i + 1 < (d.layeredOps A).size s) (hm : (d.layeredOps A).mate s (i + 1) = b) (hb : b < i)
    (ha : i + 1 < (d.layeredOps A).mate s i) :
    (d.layeredOps A).erase b ((d.layeredOps A).cap i s) =
      (d.layeredOps A).erase (i - 1) ((d.layeredOps A).erase b s) := by
  obtain ⟨u, v, l, x, hv, e, hu, hw, hfu, hfv⟩ := d.exists_joined s hi (by omega)
  rw [hm] at hfv
  generalize (d.layeredOps A).mate s i = a at ha hfu
  obtain rfl : u = (i, a) := by
    rw [chord_eq (hv.good.lt u (by simp)) hu hfu]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  obtain rfl : v = (b, i + 1) := by
    rw [chord_eq (hv.good.lt v (by simp)) hw hfv]
    refine Prod.ext ?_ ?_ <;> simp only <;> omega
  refine Subtype.ext ?_
  show (d.eraseAct b (d.act .cap i s)).1 = (d.eraseAct (i - 1) (d.eraseAct b s)).1
  obtain ⟨e₁, v₁⟩ := d.capAct_join (pre := []) hu hw hv e
  have hJ : reChord (genShift .cap i) (joinChord i (i, a) (b, i + 1)) = (b, a - 2) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity, joinChord, farEnd]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, hJ] at e₁ v₁
  obtain ⟨e₂, -⟩ := d.eraseAct_block (pre := []) v₁ e₁
  obtain ⟨f₁, g₁⟩ := d.eraseAct_block (pre := [(i, a)]) hv e
  have hA : reChord (eraseShift b (i + 1)) (i, a) = (i - 1, a - 2) := by
    simp only [reChord, eraseShift]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.map_cons, List.singleton_append, hA] at f₁ g₁
  obtain ⟨f₂, -⟩ := d.eraseAct_block (pre := []) g₁ f₁
  rw [e₂, f₂]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.nil_append, List.map_map]
    refine List.map_congr_left fun w hw => ?_
    have h₁ := hv.good.avoid (List.mem_cons_of_mem _ hw)
    have h₂ := (SwapData.good_tail hv.good).avoid hw
    simp only [Function.comp, reChord, eraseShift, genShift, Gen.arity, Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only at * <;> split_ifs <;> omega
  · have hlen : 2 ≤ x.1 := by
      have : x.1 = _ := hv.len
      simp only [List.length_cons] at this
      omega
    exact (d.place_merge_counit L (SwapData.good_head hv.good) hu hw (Or.inl ⟨rfl, Or.inl rfl⟩)
      hlen).trans (place_comm (i := 0) (j := 0) (removeMap d.counit) (removeMap d.counit)
        (show 0 + 1 + 0 + 1 ≤ _ by omega)).symm

end OpsData

end HandleCalculus.FreeBP
