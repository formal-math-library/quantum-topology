/-
Inserting, removing, doubling and joining chords on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Block
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Layered

/-!
# Chord operations on layered states

Each operation is a block rule whose morphism is passed by every other chord, so that it can be
computed wherever the block stands.

* `HandleCalculus.FreeBP.OpsData`: the morphisms of the operations with their sinking identities.
* `insertRule`, `removeRule`, `mergeRule`, `doubleRule`, `eraseRule`: the rules.
* `insert_cls`, `remove_cls`, `merge_cls`, `double_cls`, `erase_cls`: their values on layouts.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The chord with both ends renamed by `f`. -/
def reChord (f : ℕ → ℕ) (u : Chord) : Chord := (f u.1, f u.2)

/-- The other end of a chord. -/
def farEnd (u : Chord) (i : ℕ) : ℕ := if u.1 = i then u.2 else u.1

/-- The chord formed by the far ends of two chords with ends at `i` and `i + 1`. -/
def joinChord (i : ℕ) (a b : Chord) : Chord :=
  (min (farEnd a i) (farEnd b (i + 1)), max (farEnd a i) (farEnd b (i + 1)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- A morphism into one factor, among powers. -/
def insertMap (e : 𝟙_ C ⟶ X) : pow X 0 ⟶ pow X 1 :=
  e ≫ (powOne X).inv

/-- A morphism out of one factor, among powers. -/
def removeMap (f : X ⟶ 𝟙_ C) : pow X 1 ⟶ pow X 0 :=
  (powOne X).hom ≫ f

/-- A morphism of two factors into one, among powers. -/
def joinMap (f : X ⊗ X ⟶ X) : pow X 2 ⟶ pow X 1 :=
  (powTwo X).hom ≫ f ≫ (powOne X).inv

/-- A morphism of one factor into two, among powers. -/
def splitMap (f : X ⟶ X ⊗ X) : pow X 1 ⟶ pow X 2 :=
  (powOne X).hom ≫ f ≫ (powTwo X).inv

/-- The morphisms of the chord operations, with the identities by which a chord descends past
them. -/
structure OpsData (X : C) extends ExchangeData X where
  /-- The element of a minimum. -/
  unit : 𝟙_ C ⟶ X
  /-- The element of a minimum with an integral element. -/
  integral : 𝟙_ C ⟶ X
  /-- The closing of a chord with neighbouring ends. -/
  close : X ⟶ 𝟙_ C
  /-- The joining of two chords at the neighbouring positions `i` and `i + 1`, the chord at `i`
  being higher. -/
  merge : ℕ → Chord → Chord → (X ⊗ X ⟶ X)
  /-- The doubling, the outer copy being higher. -/
  comul : X ⟶ X ⊗ X
  /-- The erasing. -/
  counit : X ⟶ 𝟙_ C
  merge_congr : ∀ {i a b i' a' b'}, IsPair a b → IsPair a' b' → Has a i → Has b (i + 1) →
    Has a' i' → Has b' (i' + 1) → (a.1 = i ↔ a'.1 = i') → (b.1 = i + 1 ↔ b'.1 = i' + 1) →
    SameConfig a b a' b' → merge i a b = merge i' a' b'
  unit_exch : ∀ {i c}, IsPair c (i, i + 1) →
    (ρ_ X).inv ≫ X ◁ unit ≫ exch c (i, i + 1) = (λ_ X).inv ≫ unit ▷ X
  integral_exch : ∀ {i c}, IsPair c (i, i + 1) →
    (ρ_ X).inv ≫ X ◁ integral ≫ exch c (i, i + 1) = (λ_ X).inv ≫ integral ▷ X
  close_exch : ∀ {i c}, IsPair c (i, i + 1) →
    exch c (i, i + 1) ≫ close ▷ X ≫ (λ_ X).hom = X ◁ close ≫ (ρ_ X).hom
  merge_exch : ∀ {i a b c}, IsPair a b → IsPair c a → IsPair c b → Has a i → Has b (i + 1) →
    frontTwo (exch c a) ≫ X ◁ exch c b ≫ (α_ X X X).inv ≫ merge i a b ▷ X =
      X ◁ merge i a b ≫ exch c (joinChord i a b)
  comul_exch : ∀ {c u}, IsPair c u →
    exch c u ≫ comul ▷ X ≫ (α_ X X X).hom = X ◁ comul ≫ frontTwo (exch c u) ≫ X ◁ exch c u
  counit_exch : ∀ {c u}, IsPair c u →
    exch c u ≫ counit ▷ X ≫ (λ_ X).hom = X ◁ counit ≫ (ρ_ X).hom

/-- The rule inserting a chord with neighbouring ends. -/
def insertRule (i : ℕ) (e : 𝟙_ C ⟶ X) : BlockRule X 0 1 where
  ends := []
  out _ := [(i, i + 1)]
  shift _ := reChord (genShift .cup i)
  map _ := insertMap e

/-- The rule removing a chord with neighbouring ends. -/
def removeRule (i : ℕ) (f : X ⟶ 𝟙_ C) : BlockRule X 1 0 where
  ends := [i]
  out _ := []
  shift _ := reChord (genShift .cap i)
  map _ := removeMap f

/-- The rule joining two chords at neighbouring positions. -/
def mergeRule (i : ℕ) (m : Chord → Chord → (X ⊗ X ⟶ X)) : BlockRule X 2 1 where
  ends := [i, i + 1]
  out B := [reChord (genShift .cap i) (joinChord i B.headI B.tail.headI)]
  shift _ := reChord (genShift .cap i)
  map B := joinMap (m B.headI B.tail.headI)

/-- The rule doubling the chord with left end `p`. -/
def doubleRule (p : ℕ) (f : X ⟶ X ⊗ X) : BlockRule X 1 2 where
  ends := [p]
  out B := [(p, B.headI.2 + 2), (p + 1, B.headI.2 + 1)]
  shift B := reChord (dblShift p B.headI.2)
  map _ := splitMap f

/-- The rule erasing the chord with left end `p`. -/
def eraseRule (p : ℕ) (f : X ⟶ 𝟙_ C) : BlockRule X 1 0 where
  ends := [p]
  out _ := []
  shift B := reChord (eraseShift p B.headI.2)
  map _ := removeMap f

/-- A renaming that keeps the order of the ends in use keeps relative positions. -/
theorem sameConfig_reChord {f : ℕ → ℕ} {P : ℕ → Prop}
    (hf : ∀ x y, P x → P y → x < y → f x < f y) {u v : Chord} (hu : P u.1 ∧ P u.2)
    (hv : P v.1 ∧ P v.2) : SameConfig u v (reChord f u) (reChord f v) := by
  have key : ∀ x y, P x → P y → (x < y ↔ f x < f y) := fun x y hx hy => by
    refine ⟨hf x y hx hy, fun h => ?_⟩
    rcases lt_trichotomy x y with h' | h' | h'
    · exact h'
    · subst h'
      omega
    · have := hf y x hy hx h'
      omega
  exact ⟨key _ _ hv.1 hu.1, key _ _ hv.1 hu.2, key _ _ hv.2 hu.1, key _ _ hv.2 hu.2⟩

/-- A renaming that keeps the order of the ends in use keeps layouts. -/
theorem good_reChord {f : ℕ → ℕ} {P : ℕ → Prop}
    (hf : ∀ x y, P x → P y → x < y → f x < f y) {l : List Chord} (hl : Good l)
    (hP : ∀ u ∈ l, P u.1 ∧ P u.2) : Good (l.map (reChord f)) := by
  have inj : ∀ x y, P x → P y → x ≠ y → f x ≠ f y := fun x y hx hy h => by
    rcases Nat.lt_or_gt_of_ne h with h' | h'
    · have := hf x y hx hy h'
      omega
    · have := hf y x hy hx h'
      omega
  refine ⟨fun u hu => ?_, List.pairwise_map.2 (hl.apart.imp_of_mem fun {u v} hu hv h => ?_)⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    exact hf _ _ (hP w hw).1 (hP w hw).2 (hl.lt w hw)
  · exact ⟨inj _ _ (hP u hu).1 (hP v hv).1 h.1, inj _ _ (hP u hu).1 (hP v hv).2 h.2.1,
      inj _ _ (hP u hu).2 (hP v hv).1 h.2.2.1, inj _ _ (hP u hu).2 (hP v hv).2 h.2.2.2⟩

/-- Inserting two positions keeps the order. -/
theorem genShift_cup_lt (i x y : ℕ) (h : x < y) : genShift .cup i x < genShift .cup i y := by
  simp only [genShift, Gen.coarity, Gen.arity]
  split_ifs <;> omega

/-- Removing two positions keeps the order of the others. -/
theorem genShift_cap_lt (i x y : ℕ) (hx : x ≠ i ∧ x ≠ i + 1) (hy : y ≠ i ∧ y ≠ i + 1)
    (h : x < y) : genShift .cap i x < genShift .cap i y := by
  simp only [genShift, Gen.coarity, Gen.arity]
  split_ifs <;> omega

/-- Doubling keeps the order of the other positions. -/
theorem dblShift_lt (p q x y : ℕ) (h : x < y) : dblShift p q x < dblShift p q y := by
  simp only [dblShift]
  split_ifs <;> omega

/-- Erasing keeps the order of the other positions. -/
theorem eraseShift_lt (p q x y : ℕ) (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q) (hpq : p < q)
    (h : x < y) : eraseShift p q x < eraseShift p q y := by
  simp only [eraseShift]
  split_ifs <;> omega

/-- The other chords of a layout avoid the ends of a given one. -/
theorem Good.avoid {a : Chord} {l : List Chord} (h : Good (a :: l)) {c : Chord} (hc : c ∈ l) :
    (c.1 ≠ a.1 ∧ c.2 ≠ a.1) ∧ (c.1 ≠ a.2 ∧ c.2 ≠ a.2) ∧ c.1 < c.2 := by
  have := (List.pairwise_cons.1 h.apart).1 c hc
  refine ⟨?_, ?_, h.lt c (List.mem_cons_of_mem a hc)⟩ <;> unfold ChordApart at this <;> omega

/-- An inserted factor with one untouched factor behind. -/
theorem atHead_insertMap (e : 𝟙_ C ⟶ X) :
    atHead (insertMap e) 1 = (powOne X).hom ≫ (λ_ X).inv ≫ e ▷ X ≫ (powTwo X).inv := by
  simp only [atHead, insertMap, powTwo, powOne, powJoin, pow,
    whiskerLeftIso_inv, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- An inserted factor behind an untouched one. -/
theorem behind_insertMap (e : 𝟙_ C ⟶ X) :
    behind 1 (insertMap e) = (powOne X).hom ≫ (ρ_ X).inv ≫ X ◁ e ≫ (powTwo X).inv := by
  simp only [behind, insertMap, powTwo, powOne, pow, whiskerLeftIso_inv]
  monoidal

/-- A removed factor with one untouched factor behind. -/
theorem atHead_removeMap (f : X ⟶ 𝟙_ C) :
    atHead (removeMap f) 1 = (powTwo X).hom ≫ f ▷ X ≫ (λ_ X).hom ≫ (powOne X).inv := by
  simp only [atHead, removeMap, powTwo, powOne, powJoin, pow, whiskerLeftIso_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- A removed factor behind an untouched one. -/
theorem behind_removeMap (f : X ⟶ 𝟙_ C) :
    behind 1 (removeMap f) = (powTwo X).hom ≫ X ◁ f ≫ (ρ_ X).hom ≫ (powOne X).inv := by
  simp only [behind, removeMap, powTwo, powOne, pow, whiskerLeftIso_hom]
  monoidal

/-- Two joined factors with one untouched factor behind. -/
theorem atHead_joinMap (f : X ⊗ X ⟶ X) :
    atHead (joinMap f) 1 = (powThree X).hom ≫ (α_ X X X).inv ≫ f ▷ X ≫ (powTwo X).inv := by
  simp only [atHead, joinMap, powThree, powTwo, powOne, powJoin, pow, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- Two joined factors behind an untouched one. -/
theorem behind_joinMap (f : X ⊗ X ⟶ X) :
    behind 1 (joinMap f) = (powThree X).hom ≫ X ◁ f ≫ (powTwo X).inv := by
  simp only [behind, joinMap, powThree, powTwo, powOne, pow, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

/-- A doubled factor with one untouched factor behind. -/
theorem atHead_splitMap (f : X ⟶ X ⊗ X) :
    atHead (splitMap f) 1 = (powTwo X).hom ≫ f ▷ X ≫ (α_ X X X).hom ≫ (powThree X).inv := by
  simp only [atHead, splitMap, powThree, powTwo, powOne, powJoin, pow, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- A doubled factor behind an untouched one. -/
theorem behind_splitMap (f : X ⟶ X ⊗ X) :
    behind 1 (splitMap f) = (powTwo X).hom ≫ X ◁ f ≫ (powThree X).inv := by
  simp only [behind, splitMap, powThree, powTwo, powOne, pow, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

namespace OpsData

variable (d : OpsData X) {A : C}

/-- An inserted chord is passed by every other chord. -/
theorem fits_insert {e : 𝟙_ C ⟶ X}
    (he : ∀ {i c}, IsPair c (i, i + 1) →
      (ρ_ X).inv ≫ X ◁ e ≫ d.exch c (i, i + 1) = (λ_ X).inv ≫ e ▷ X)
    (i : ℕ) {rest : List Chord} (hg : Good rest) :
    d.toExchangeData.Fits (insertRule i e) A [] rest := by
  have hgood : Good ((i, i + 1) :: rest.map (reChord (genShift .cup i))) := by
    have hg' := good_reChord (P := fun _ => True) (fun x y _ _ => genShift_cup_lt i x y) hg
      fun _ _ => ⟨trivial, trivial⟩
    refine ⟨?_, List.pairwise_cons.2 ⟨?_, hg'.apart⟩⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Nat.lt_succ_self i
      · exact hg'.lt u hu
    · intro u hu
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
      simp only [ChordApart, reChord, genShift, Gen.coarity, Gen.arity]
      split_ifs <;> omega
  refine
    { length := rfl
      out_length := rfl
      key_block := List.Pairwise.nil
      key_rest := fun u hu => absurd hu List.not_mem_nil
      good := hgood
      config := fun u _ v _ _ =>
        sameConfig_reChord (P := fun _ => True) (fun x y _ _ => genShift_cup_lt i x y)
          ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      sink := fun c hc k x hk => ?_ }
  have hp : IsPair (reChord (genShift .cup i) c) (i, i + 1) :=
    ((hgood.isPair (by simp) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc, rfl⟩))
      (fun h => ((List.pairwise_cons.1 hgood.apart).1 _ (List.mem_map.2 ⟨c, hc, rfl⟩)).ne h))).symm
  simp only [insertRule, SwapData.sink, ExchangeData.swapData, ExchangeData.swapElem]
  rw [← place_widen (insertMap e) 1 (x := x) (show k + (1 + 0) ≤ x.1 by omega),
    show k + 1 = 1 + k from Nat.add_comm k 1,
    ← place_behind (insertMap e) (x := x) (show 1 + k + 0 ≤ x.1 by omega),
    place_place _ _ (show k + 1 ≤ x.1 by omega), atHead_insertMap, behind_insertMap]
  congr 1
  simp only [twoMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% (he hp)]

/-- A removed chord with neighbouring ends is passed by every other chord. -/
theorem fits_remove (i : ℕ) {rest : List Chord} (hg : Good ((i, i + 1) :: rest)) :
    d.toExchangeData.Fits (removeRule i d.close) A [(i, i + 1)] rest := by
  have hP : ∀ u ∈ rest, (u.1 ≠ i ∧ u.1 ≠ i + 1) ∧ (u.2 ≠ i ∧ u.2 ≠ i + 1) := fun u hu => by
    obtain ⟨h₁, h₂, -⟩ := hg.avoid hu
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  refine
    { length := rfl
      out_length := rfl
      key_block := List.pairwise_singleton _ _
      key_rest := fun u hu v hv => ?_
      good := good_reChord (genShift_cap_lt i) (SwapData.good_tail hg) hP
      config := fun u hu v hv _ => sameConfig_reChord (genShift_cap_lt i) (hP u hu) (hP v hv)
      sink := fun c hc k x hk => ?_ }
  · obtain rfl := List.mem_singleton.1 hu
    have := hP v hv
    simp only [removeRule]
    rw [posKey_cons_of_has (show Has ((i, i + 1) : Chord) i from Or.inl rfl),
      posKey_cons_of_not (show ¬ Has v i by unfold Has; omega)]
    omega
  have hp : IsPair c (i, i + 1) :=
    (hg.isPair (List.mem_cons_of_mem _ hc) (by simp)
      ((List.pairwise_cons.1 hg.apart).1 c hc).symm.ne)
  simp only [removeRule, SwapData.sink, ExchangeData.swapData, ExchangeData.swapElem]
  rw [show k + 1 = 1 + k from Nat.add_comm k 1,
    ← place_behind (removeMap d.close) (x := x) (show 1 + k + 1 ≤ x.1 by omega),
    ← place_widen (removeMap d.close) 1 (x := place k (twoMap (d.exch c (i, i + 1))) x)
      (by rw [ExchangeData.place_fst_endo]; omega),
    place_place _ _ (show k + 2 ≤ x.1 by omega), atHead_removeMap, behind_removeMap]
  congr 1
  simp only [twoMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (d.close_exch hp)]

/-- An erased chord is passed by every other chord. -/
theorem fits_erase {p q : ℕ} {rest : List Chord} (hg : Good ((p, q) :: rest)) :
    d.toExchangeData.Fits (eraseRule p d.counit) A [(p, q)] rest := by
  have hpq : p < q := hg.lt (p, q) (by simp)
  have hP : ∀ u ∈ rest, (u.1 ≠ p ∧ u.1 ≠ q) ∧ (u.2 ≠ p ∧ u.2 ≠ q) := fun u hu => by
    obtain ⟨h₁, h₂, -⟩ := hg.avoid hu
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  have hf := fun x y hx hy => eraseShift_lt p q x y hx hy hpq
  refine
    { length := rfl
      out_length := rfl
      key_block := List.pairwise_singleton _ _
      key_rest := fun u hu v hv => ?_
      good := good_reChord hf (SwapData.good_tail hg) hP
      config := fun u hu v hv _ => sameConfig_reChord hf (hP u hu) (hP v hv)
      sink := fun c hc k x hk => ?_ }
  · obtain rfl := List.mem_singleton.1 hu
    have := hP v hv
    simp only [eraseRule]
    rw [posKey_cons_of_has (show Has ((p, q) : Chord) p from Or.inl rfl),
      posKey_cons_of_not (show ¬ Has v p by unfold Has; omega)]
    omega
  have hp : IsPair c (p, q) :=
    hg.isPair (List.mem_cons_of_mem _ hc) (by simp) ((List.pairwise_cons.1 hg.apart).1 c hc).symm.ne
  simp only [eraseRule, SwapData.sink, ExchangeData.swapData, ExchangeData.swapElem]
  rw [show k + 1 = 1 + k from Nat.add_comm k 1,
    ← place_behind (removeMap d.counit) (x := x) (show 1 + k + 1 ≤ x.1 by omega),
    ← place_widen (removeMap d.counit) 1 (x := place k (twoMap (d.exch c (p, q))) x)
      (by rw [ExchangeData.place_fst_endo]; omega),
    place_place _ _ (show k + 2 ≤ x.1 by omega), atHead_removeMap, behind_removeMap]
  congr 1
  simp only [twoMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (d.counit_exch hp)]

/-- A doubled chord is passed by every other chord. -/
theorem fits_double {p q : ℕ} {rest : List Chord} (hg : Good ((p, q) :: rest)) :
    d.toExchangeData.Fits (doubleRule p d.comul) A [(p, q)] rest := by
  have hpq : p < q := hg.lt (p, q) (by simp)
  have hP : ∀ u ∈ rest, (u.1 ≠ p ∧ u.1 ≠ q) ∧ (u.2 ≠ p ∧ u.2 ≠ q) := fun u hu => by
    obtain ⟨h₁, h₂, -⟩ := hg.avoid hu
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  have hgood : Good ((p, q + 2) :: (p + 1, q + 1) :: rest.map (reChord (dblShift p q))) := by
    have hg' := good_reChord (P := fun _ => True) (fun x y _ _ => dblShift_lt p q x y)
      (SwapData.good_tail hg) fun _ _ => ⟨trivial, trivial⟩
    refine ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hg'.apart⟩⟩⟩
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · simp only; omega
      · simp only; omega
      · exact hg'.lt u hu
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · simp only [ChordApart]; omega
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
        have := hP w hw
        simp only [ChordApart, reChord, dblShift]
        split_ifs <;> omega
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      have := hP w hw
      simp only [ChordApart, reChord, dblShift]
      split_ifs <;> omega
  refine
    { length := rfl
      out_length := rfl
      key_block := List.pairwise_singleton _ _
      key_rest := fun u hu v hv => ?_
      good := hgood
      config := fun u _ v _ _ =>
        sameConfig_reChord (P := fun _ => True) (fun x y _ _ => dblShift_lt p q x y)
          ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      sink := fun c hc k x hk => ?_ }
  · obtain rfl := List.mem_singleton.1 hu
    have := hP v hv
    simp only [doubleRule]
    rw [posKey_cons_of_has (show Has ((p, q) : Chord) p from Or.inl rfl),
      posKey_cons_of_not (show ¬ Has v p by unfold Has; omega)]
    omega
  have hp : IsPair c (p, q) :=
    hg.isPair (List.mem_cons_of_mem _ hc) (by simp) ((List.pairwise_cons.1 hg.apart).1 c hc).symm.ne
  have hc' : reChord (dblShift p q) c ∈ rest.map (reChord (dblShift p q)) :=
    List.mem_map.2 ⟨c, hc, rfl⟩
  have hw : ∀ w : Chord, w = (p, q + 2) ∨ w = (p + 1, q + 1) →
      d.exch (reChord (dblShift p q) c) w = d.exch c (p, q) := fun w hw => by
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hP c hc
    have hlt : c.1 < c.2 := hp.left
    refine d.exch_congr ?_ hp ?_
    · rcases hw with rfl | rfl <;> refine ⟨dblShift_lt p q _ _ hlt, by simp; omega, ?_⟩ <;>
        simp only [ChordApart, reChord, dblShift] <;> split_ifs <;> omega
    · rcases hw with rfl | rfl <;> simp only [SameConfig, reChord, dblShift] <;>
        split_ifs <;> omega
  simp only [doubleRule, SwapData.sink, ExchangeData.swapData, ExchangeData.swapElem,
    List.headI_cons]
  rw [hw _ (Or.inl rfl), hw _ (Or.inr rfl)]
  have hlen : k + 3 ≤ (place (k + 1) (splitMap d.comul) x).1 := by
    have := place_fst (A := A) (k := k + 1) (splitMap d.comul) (x := x) (by omega)
    omega
  rw [ExchangeData.place_back (d.exch c (p, q)) (by rw [ExchangeData.place_fst_endo]; exact hlen),
    ExchangeData.place_front _ hlen, place_place _ _ hlen, threeMap_comp,
    show k + 1 = 1 + k from Nat.add_comm k 1,
    ← place_behind (splitMap d.comul) (x := x) (show 1 + k + 1 ≤ x.1 by omega),
    ← place_widen (splitMap d.comul) 1 (x := place k (twoMap (d.exch c (p, q))) x)
      (by rw [ExchangeData.place_fst_endo]; omega),
    place_place _ _ (show k + 2 ≤ x.1 by omega),
    place_place _ _ (show k + 2 ≤ x.1 by omega), atHead_splitMap, behind_splitMap]
  congr 1
  simp only [twoMap, threeMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (d.comul_exch hp)]

/-- The far ends of two chords at neighbouring positions avoid these positions. -/
theorem farEnd_spec {i : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1)) :
    Has a (farEnd a i) ∧ Has b (farEnd b (i + 1)) ∧ farEnd a i ≠ farEnd b (i + 1) ∧
      (farEnd a i ≠ i ∧ farEnd a i ≠ i + 1) ∧
      (farEnd b (i + 1) ≠ i ∧ farEnd b (i + 1) ≠ i + 1) := by
  obtain ⟨ha', hb', h⟩ := hab
  unfold Has ChordApart farEnd at *
  split_ifs <;> omega

/-- Two chords joined at neighbouring positions are passed by every other chord. -/
theorem fits_merge {i : ℕ} {a b : Chord} {rest : List Chord} (hg : Good (a :: b :: rest))
    (ha : Has a i) (hb : Has b (i + 1)) :
    d.toExchangeData.Fits (mergeRule i (d.merge i)) A [a, b] rest := by
  have hab : IsPair a b := SwapData.good_head hg
  obtain ⟨hfa, hfb, hne, hai, hbi⟩ := farEnd_spec hab ha hb
  have hra : ∀ c ∈ rest, ChordApart a c := fun c hc =>
    (List.pairwise_cons.1 hg.apart).1 c (List.mem_cons_of_mem _ hc)
  have hrb : ∀ c ∈ rest, ChordApart b c :=
    (List.pairwise_cons.1 (SwapData.good_tail hg).apart).1
  have hP : ∀ u ∈ rest, (u.1 ≠ i ∧ u.1 ≠ i + 1) ∧ (u.2 ≠ i ∧ u.2 ≠ i + 1) := fun u hu => by
    have h₁ := (hra u hu).not_has ha
    have h₂ := (hrb u hu).not_has hb
    unfold Has at h₁ h₂
    omega
  have hJ : ((joinChord i a b).1 ≠ i ∧ (joinChord i a b).1 ≠ i + 1) ∧
      ((joinChord i a b).2 ≠ i ∧ (joinChord i a b).2 ≠ i + 1) := by
    simp only [joinChord]
    omega
  have hg₀ : Good (joinChord i a b :: rest) := by
    refine ⟨?_, List.pairwise_cons.2
      ⟨fun u hu => ?_, (SwapData.good_tail (SwapData.good_tail hg)).apart⟩⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · simp only [joinChord]; omega
      · exact (SwapData.good_tail (SwapData.good_tail hg)).lt u hu
    · have h₁ := (hra u hu).not_has hfa
      have h₂ := (hrb u hu).not_has hfb
      unfold Has at h₁ h₂
      simp only [ChordApart, joinChord]
      omega
  have hgood : Good (reChord (genShift .cap i) (joinChord i a b) ::
      rest.map (reChord (genShift .cap i))) :=
    good_reChord (genShift_cap_lt i) hg₀ fun u hu => by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hJ
      · exact hP u hu
  refine
    { length := rfl
      out_length := rfl
      key_block := ?_
      key_rest := fun u hu v hv => ?_
      good := hgood
      config := fun u hu v hv _ => sameConfig_reChord (genShift_cap_lt i) (hP u hu) (hP v hv)
      sink := fun c hc k x hk => ?_ }
  · simp only [mergeRule, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    rw [posKey_cons_of_has ha, posKey_cons_of_not fun h => hab.apart.not_has ha h]
    omega
  · have := hP v hv
    simp only [mergeRule]
    rw [posKey_cons_of_not (show ¬ Has v i by unfold Has; omega),
      posKey_cons_of_not (show ¬ Has v (i + 1) by unfold Has; omega)]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [posKey_cons_of_has ha]
      omega
    · obtain rfl := List.mem_singleton.1 hu
      rw [posKey_cons_of_not fun h => hab.apart.not_has ha h, posKey_cons_of_has hb]
      omega
  have hca : IsPair c a :=
    (hg.isPair (by simp) (by simp [hc]) (hra c hc).ne).symm
  have hcb : IsPair c b :=
    (hg.isPair (by simp) (by simp [hc]) (hrb c hc).ne).symm
  have hcJ : IsPair c (joinChord i a b) :=
    (hg₀.isPair (by simp) (by simp [hc]) ((List.pairwise_cons.1 hg₀.apart).1 c hc).ne).symm
  have hcJ' : IsPair (reChord (genShift .cap i) c)
      (reChord (genShift .cap i) (joinChord i a b)) := by
    have hc' : reChord (genShift .cap i) c ∈ rest.map (reChord (genShift .cap i)) :=
      List.mem_map.2 ⟨c, hc, rfl⟩
    exact (hgood.isPair (by simp) (List.mem_cons_of_mem _ hc')
      ((List.pairwise_cons.1 hgood.apart).1 _ hc').ne).symm
  simp only [mergeRule, SwapData.sink, ExchangeData.swapData, ExchangeData.swapElem,
    List.headI_cons, List.tail_cons]
  rw [← d.exch_congr hcJ hcJ' (sameConfig_reChord (genShift_cap_lt i) (hP c hc) hJ),
    ExchangeData.place_back _ (by rw [ExchangeData.place_fst_endo]; omega),
    ExchangeData.place_front _ (show k + 3 ≤ x.1 by omega),
    place_place _ _ (show k + 3 ≤ x.1 by omega), threeMap_comp,
    ← place_widen (joinMap (d.merge i a b)) 1
      (x := place k (threeMap (frontTwo (d.exch c a) ≫ X ◁ d.exch c b)) x)
      (by rw [ExchangeData.place_fst_endo]; omega),
    place_place _ _ (show k + 3 ≤ x.1 by omega),
    show k + 1 = 1 + k from Nat.add_comm k 1,
    ← place_behind (joinMap (d.merge i a b)) (x := x) (show 1 + k + 2 ≤ x.1 by omega),
    place_place _ _ (show k + 3 ≤ x.1 by omega), atHead_joinMap, behind_joinMap]
  congr 1
  simp only [twoMap, threeMap, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (d.merge_exch hab hca hcb ha hb)]

/-- A chord standing below others may be read first. -/
theorem good_cons_middle {pre post : List Chord} {a : Chord} (h : Good (pre ++ a :: post)) :
    Good (a :: (pre ++ post)) :=
  h.of_perm List.perm_middle

/-- A chord inserted below any chords. -/
theorem insert_cls {e : 𝟙_ C ⟶ X}
    (he : ∀ {i c}, IsPair c (i, i + 1) →
      (ρ_ X).inv ≫ X ◁ e ≫ d.exch c (i, i + 1) = (λ_ X).inv ≫ e ▷ X)
    (i : ℕ) {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ post, x)) :
    d.blockOp (insertRule i e) A ((d.swapData A).cls (pre ++ post, x)) =
      (d.swapData A).cls (pre.map (reChord (genShift .cup i)) ++
        (i, i + 1) :: post.map (reChord (genShift .cup i)),
        place pre.length (insertMap e) x) := by
  have := ExchangeData.blockOp_cls (R := insertRule i e) pre.length (pre := pre) (post := post)
    rfl (d.fits_insert (A := A) he i hx.good) (x := x) (by simpa using hx)
  simpa [insertRule] using this

/-- A chord with neighbouring ends removed from any place. -/
theorem remove_cls (i : ℕ) {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ (i, i + 1) :: post, x)) :
    d.blockOp (removeRule i d.close) A ((d.swapData A).cls (pre ++ (i, i + 1) :: post, x)) =
      (d.swapData A).cls (pre.map (reChord (genShift .cap i)) ++
        post.map (reChord (genShift .cap i)), place pre.length (removeMap d.close) x) := by
  have := ExchangeData.blockOp_cls (R := removeRule i d.close) pre.length (pre := pre)
    (post := post) rfl (d.fits_remove (A := A) i (good_cons_middle hx.good)) (x := x)
    (by simpa using hx)
  simpa [removeRule] using this

/-- Two chords joined in any place, the one at the left position higher. -/
theorem merge_cls {i : ℕ} {a b : Chord} (ha : Has a i) (hb : Has b (i + 1))
    {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ a :: b :: post, x)) :
    d.blockOp (mergeRule i (d.merge i)) A ((d.swapData A).cls (pre ++ a :: b :: post, x)) =
      (d.swapData A).cls (pre.map (reChord (genShift .cap i)) ++
        reChord (genShift .cap i) (joinChord i a b) :: post.map (reChord (genShift .cap i)),
        place pre.length (joinMap (d.merge i a b)) x) := by
  have hg : Good (a :: b :: (pre ++ post)) :=
    hx.good.of_perm (by
      simpa using (List.perm_append_comm (l₁ := pre) (l₂ := [a, b])).append_right post)
  have := ExchangeData.blockOp_cls (R := mergeRule i (d.merge i)) pre.length (B := [a, b])
    (pre := pre) (post := post) rfl (d.fits_merge (A := A) hg ha hb) (x := x) (by simpa using hx)
  simpa [mergeRule] using this

/-- A chord doubled in any place. -/
theorem double_cls {p q : ℕ} {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ (p, q) :: post, x)) :
    d.blockOp (doubleRule p d.comul) A ((d.swapData A).cls (pre ++ (p, q) :: post, x)) =
      (d.swapData A).cls (pre.map (reChord (dblShift p q)) ++
        (p, q + 2) :: (p + 1, q + 1) :: post.map (reChord (dblShift p q)),
        place pre.length (splitMap d.comul) x) := by
  have := ExchangeData.blockOp_cls (R := doubleRule p d.comul) pre.length (pre := pre)
    (post := post) rfl (d.fits_double (A := A) (good_cons_middle hx.good)) (x := x)
    (by simpa using hx)
  simpa [doubleRule] using this

/-- A chord erased in any place. -/
theorem erase_cls {p q : ℕ} {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ (p, q) :: post, x)) :
    d.blockOp (eraseRule p d.counit) A ((d.swapData A).cls (pre ++ (p, q) :: post, x)) =
      (d.swapData A).cls (pre.map (reChord (eraseShift p q)) ++
        post.map (reChord (eraseShift p q)), place pre.length (removeMap d.counit) x) := by
  have := ExchangeData.blockOp_cls (R := eraseRule p d.counit) pre.length (pre := pre)
    (post := post) rfl (d.fits_erase (A := A) (good_cons_middle hx.good)) (x := x)
    (by simpa using hx)
  simpa [eraseRule] using this

end OpsData

end HandleCalculus.FreeBP
