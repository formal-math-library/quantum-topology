/-
Exchanges of chords given by morphisms of two factors, acting on elements of powers.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Chord
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Power

/-!
# From morphisms of two factors to exchanges of heights

* `HandleCalculus.FreeBP.ExchangeData X`: the exchange of two chords and the flip of one, as
  morphisms of two and of one factor, with their identities.
* `HandleCalculus.FreeBP.ExchangeData.swapData`: the exchanges and flips on elements of powers.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X A : C}

/-- A morphism of one factor, among powers. -/
def oneMap (f : X ⟶ X) : pow X 1 ⟶ pow X 1 :=
  (powOne X).hom ≫ f ≫ (powOne X).inv

/-- A morphism of two factors, among powers. -/
def twoMap (f : X ⊗ X ⟶ X ⊗ X) : pow X 2 ⟶ pow X 2 :=
  (powTwo X).hom ≫ f ≫ (powTwo X).inv

/-- A morphism of two factors on the first two of three. -/
def frontTwo (f : X ⊗ X ⟶ X ⊗ X) : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) :=
  (α_ X X X).inv ≫ f ▷ X ≫ (α_ X X X).hom

/-- A morphism of three factors, among powers. -/
def threeMap (f : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) : pow X 3 ⟶ pow X 3 :=
  (powThree X).hom ≫ f ≫ (powThree X).inv

/-- Two morphisms of two factors compose among powers. -/
theorem twoMap_comp (f g : X ⊗ X ⟶ X ⊗ X) : twoMap f ≫ twoMap g = twoMap (f ≫ g) := by
  simp [twoMap]

/-- Two morphisms of three factors compose among powers. -/
theorem threeMap_comp (f g : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) :
    threeMap f ≫ threeMap g = threeMap (f ≫ g) := by
  simp [threeMap]

/-- The identity of two factors, among powers. -/
theorem twoMap_id : twoMap (𝟙 (X ⊗ X)) = 𝟙 (pow X 2) := by
  simp [twoMap]

/-- Two factors in front of a third one. -/
theorem atHead_twoMap (f : X ⊗ X ⟶ X ⊗ X) : atHead (twoMap f) 1 = threeMap (frontTwo f) := by
  simp only [atHead, twoMap, threeMap, frontTwo, powThree, powTwo, powJoin, pow,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv]
  monoidal

/-- Two factors behind a first one. -/
theorem behind_twoMap (f : X ⊗ X ⟶ X ⊗ X) : behind 1 (twoMap f) = threeMap (X ◁ f) := by
  simp only [behind, twoMap, threeMap, powThree, powTwo, pow, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

/-- One factor in front of a second one. -/
theorem atHead_oneMap (f : X ⟶ X) : atHead (oneMap f) 1 = twoMap (f ▷ X) := by
  simp only [atHead, oneMap, twoMap, powTwo, powOne, powJoin, pow, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- One factor behind a first one. -/
theorem behind_oneMap (f : X ⟶ X) : behind 1 (oneMap f) = twoMap (X ◁ f) := by
  simp only [behind, oneMap, twoMap, powTwo, powOne, pow, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- The exchange of two chords, the first one descending, and the flip of one chord, on the
factors of the chords, the higher chord having the first factor. -/
structure ExchangeData (X : C) where
  /-- The exchange: the chord `a` descends below `b`. -/
  exch : Chord → Chord → (X ⊗ X ⟶ X ⊗ X)
  /-- The crossing, or the inverse crossing, of the ends of one chord. -/
  flipMap : Bool → (X ⟶ X)
  exch_congr : ∀ {a b a' b'}, IsPair a b → IsPair a' b' → SameConfig a b a' b' →
    exch a b = exch a' b'
  exch_exch : ∀ {a b}, IsPair a b → exch a b ≫ exch b a = 𝟙 (X ⊗ X)
  exch_braid : ∀ {a b c}, IsPair a b → IsPair a c → IsPair b c →
    frontTwo (exch a b) ≫ X ◁ exch a c ≫ frontTwo (exch b c) =
      X ◁ exch b c ≫ frontTwo (exch a c) ≫ X ◁ exch a b
  flipMap_not : ∀ o, flipMap o ≫ flipMap (!o) = 𝟙 X
  flipMap_exch : ∀ {o a b}, IsPair a b → a.2 = a.1 + 1 →
    exch a b ≫ X ◁ flipMap o = flipMap o ▷ X ≫ exch a b
  flipMap_braid : ∀ {i b}, IsPair (i, i + 2) b → Has b (i + 1) →
    exch (relabel i (i, i + 2)) (relabel i b) ≫ X ◁ flipMap true =
      exch (i, i + 2) b ≫ exch (relabel (i + 1) b) (relabel (i + 1) (i, i + 2)) ≫
        flipMap true ▷ X ≫ exch (i, i + 2) b
  exch_square : ∀ {a b i j}, IsPair a b → i + 2 ≤ j ∨ j + 2 ≤ i → Has a i →
    Has b (i + 1) → Has b j → Has a (j + 1) →
    exch (relabel i a) (relabel i b) = exch a b ≫ exch (relabel j b) (relabel j a) ≫
      exch (relabel i (relabel j a)) (relabel i (relabel j b))

namespace ExchangeData

variable (d : ExchangeData X)

/-- The exchange on elements. -/
def swapElem (a b : Chord) (k : ℕ) (x : Elem A X) : Elem A X :=
  place k (twoMap (d.exch a b)) x

/-- The flip on elements. -/
def flipElem (o : Bool) (k : ℕ) (x : Elem A X) : Elem A X :=
  place k (oneMap (d.flipMap o)) x

/-- An endomorphism keeps the number of factors. -/
theorem place_fst_endo {k a : ℕ} (f : pow X a ⟶ pow X a) (x : Elem A X) :
    (place k f x).1 = x.1 := by
  by_cases h : k + a ≤ x.1
  · have := place_fst f h
    omega
  · exact placeMap_fst_out f (by omega)

/-- An exchange in the second and third of three places. -/
theorem place_back {k : ℕ} (f : X ⊗ X ⟶ X ⊗ X) {x : Elem A X} (h : k + 3 ≤ x.1) :
    place (k + 1) (twoMap f) x = place k (threeMap (X ◁ f)) x := by
  rw [← behind_twoMap, place_behind _ (show 1 + k + 2 ≤ x.1 by omega), Nat.add_comm 1 k]

/-- An exchange in the first and second of three places. -/
theorem place_front {k : ℕ} (f : X ⊗ X ⟶ X ⊗ X) {x : Elem A X} (h : k + 3 ≤ x.1) :
    place k (twoMap f) x = place k (threeMap (frontTwo f)) x := by
  rw [← atHead_twoMap, place_widen _ 1 (show k + (1 + 2) ≤ x.1 by omega)]

/-- A flip in the first of two places. -/
theorem place_flip_front {k : ℕ} (f : X ⟶ X) {x : Elem A X} (h : k + 2 ≤ x.1) :
    place k (oneMap f) x = place k (twoMap (f ▷ X)) x := by
  rw [← atHead_oneMap, place_widen _ 1 (show k + (1 + 1) ≤ x.1 by omega)]

/-- A flip in the second of two places. -/
theorem place_flip_back {k : ℕ} (f : X ⟶ X) {x : Elem A X} (h : k + 2 ≤ x.1) :
    place (k + 1) (oneMap f) x = place k (twoMap (X ◁ f)) x := by
  rw [← behind_oneMap, place_behind _ (show 1 + k + 1 ≤ x.1 by omega), Nat.add_comm 1 k]

/-- Disjointly placed endomorphisms commute. -/
theorem place_comm_endo {j k a c : ℕ} (f : pow X a ⟶ pow X a) (g : pow X c ⟶ pow X c)
    {x : Elem A X} (h : j + a ≤ k) (h' : k + c ≤ x.1) :
    place j f (place k g x) = place k g (place j f x) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + a + j := ⟨k - a - j, by omega⟩
  exact place_comm f g h'

/-- The exchanges and flips on the elements of powers of `X` over the source `A`. -/
def swapData (A : C) : SwapData (Elem A X) where
  len x := x.1
  swap := d.swapElem
  flip := d.flipElem
  len_swap _ _ _ x := place_fst_endo _ x
  len_flip _ _ x := place_fst_endo _ x
  swap_congr h h' e := funext fun k => funext fun x => by
    simp only [swapElem, d.exch_congr h h' e]
  swap_swap h hk := by
    simp only [swapElem]
    rw [place_place _ _ hk, twoMap_comp, d.exch_exch h, twoMap_id, place_id]
  swap_far _ _ hjk hk := place_comm_endo _ _ hjk hk
  swap_braid {a b c k x} hab hac hbc hk := by
    simp only [swapElem]
    have l : ∀ (g : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)), k + 3 ≤ (place k (threeMap g) x).1 :=
      fun g => by rw [place_fst_endo]; omega
    rw [place_front _ hk, place_back _ (l _), place_place _ _ hk, threeMap_comp,
      place_front _ (l _), place_place _ _ hk, threeMap_comp,
      place_back (d.exch b c) hk, place_front _ (l _), place_place _ _ hk, threeMap_comp,
      place_back _ (l _), place_place _ _ hk, threeMap_comp, Category.assoc, Category.assoc,
      d.exch_braid hab hac hbc]
  flip_flip {o k x} hk := by
    simp only [flipElem]
    rw [place_place _ _ hk, show oneMap (d.flipMap o) ≫ oneMap (d.flipMap (!o)) = 𝟙 _ by
      simp [oneMap, reassoc_of% (d.flipMap_not o)], place_id]
  flip_comm {o o' j k x} hne hj hk := by
    rcases Nat.lt_or_ge j k with h | h
    · exact place_comm_endo _ _ (by omega) hk
    · exact (place_comm_endo _ _ (by omega) hj).symm
  flip_swap_far {o a b j k x} _ h₁ h₂ hj hk := by
    rcases Nat.lt_or_ge j k with h | h
    · exact place_comm_endo _ _ (by omega) hk
    · exact (place_comm_endo _ _ (by omega) hj).symm
  flip_swap {o a b k x} h ha hk := by
    simp only [flipElem, swapElem]
    rw [place_flip_back _ (by rw [place_fst_endo]; omega), place_place _ _ hk, twoMap_comp,
      d.flipMap_exch h ha, place_flip_front _ hk, place_place _ _ hk, twoMap_comp]
  flip_braid {i b k x} h hb hk := by
    simp only [flipElem, swapElem]
    rw [place_flip_back _ (by rw [place_fst_endo]; omega), place_place _ _ hk, twoMap_comp,
      d.flipMap_braid h hb, place_place _ _ hk, twoMap_comp,
      place_flip_front _ (by rw [place_fst_endo]; omega), place_place _ _ hk, twoMap_comp,
      place_place _ _ hk, twoMap_comp, Category.assoc, Category.assoc]
  swap_square {a b i j k x} h hij ha hb hbj haj hk := by
    simp only [swapElem]
    rw [place_place _ _ hk, twoMap_comp, place_place _ _ hk, twoMap_comp, Category.assoc,
      ← d.exch_square h hij ha hb hbj haj]

end ExchangeData

end HandleCalculus.FreeBP
