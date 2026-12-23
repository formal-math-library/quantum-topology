/-
Tensor products of the letters of a word in a knowledgeable Frobenius object.
-/
import Canon.Lemmas.CategoryTheory.SymmetricWordSubst
import Canon.Lemmas.Frobenius.OpenClosed.StateSumContraction
import Canon.Lemmas.OpenClosedTFT.Data.Word
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Words in a knowledgeable Frobenius object

A word in circles and intervals stands for the tensor product of copies of `C` and `A`.  It is
its own dual: the pairing of two products of elements is the product of the pairings of the
elements, and plugging the copairings into matching letters gives the copairing of the word.

## Main definitions

* `OpenClosedTFT.StateSum.wordObj`, `OpenClosedTFT.StateSum.wordArgs`.
* `OpenClosedTFT.StateSum.wordPairing`, `OpenClosedTFT.StateSum.wordCopairing`.
* `OpenClosedTFT.StateSum.wordPairs`: the pairs of matching letters of two copies of a word.
-/

open CategoryTheory MonoidalCategory MonObj SymmetricWord Function

universe w w' v u

noncomputable section

namespace OpenClosedTFT

/-- An enumeration of the circles of a word. -/
instance Circles.fintypeOfFinite (l : List (Fin 2)) : Fintype (Circles l) := Fintype.ofFinite _

/-- An enumeration of the intervals of a word. -/
instance Intervals.fintypeOfFinite (l : List (Fin 2)) : Fintype (Intervals l) := Fintype.ofFinite _

/-- The letters of a word, last one first. -/
def wordPieces : ∀ l : List (Fin 2), List (Circles l ⊕ Intervals l)
  | [] => []
  | 0 :: l => (wordPieces l).map (Sum.map Sum.inr Sum.inr) ++ [Sum.inl (Sum.inl ⟨rfl⟩)]
  | 1 :: l => (wordPieces l).map (Sum.map Sum.inr Sum.inr) ++ [Sum.inr (Sum.inl ⟨rfl⟩)]

/-- The letters are listed once each. -/
theorem nodup_wordPieces : ∀ l, (wordPieces l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    have h := (nodup_wordPieces l).map (Sum.map_injective.2
      ⟨(Sum.inr_injective : Injective (Sum.inr : Circles l → Circles (a :: l))),
        (Sum.inr_injective : Injective (Sum.inr : Intervals l → Intervals (a :: l)))⟩)
    match a with
    | 0 | 1 =>
      refine List.nodup_append.2 ⟨h, List.nodup_singleton _, fun x hx y hy e => ?_⟩
      obtain ⟨z | z, -, rfl⟩ := List.mem_map.1 hx <;>
        obtain rfl := List.mem_singleton.1 hy <;>
        simp [Circles, Intervals] at e

/-- Every letter is listed. -/
theorem mem_wordPieces : ∀ (l : List (Fin 2)) (x : Circles l ⊕ Intervals l), x ∈ wordPieces l
  | [], Sum.inl x => nomatch x
  | [], Sum.inr x => nomatch x
  | 0 :: l, Sum.inl (Sum.inl _) => List.mem_append_right _ (List.mem_singleton.2 rfl)
  | 1 :: l, Sum.inr (Sum.inl _) => List.mem_append_right _ (List.mem_singleton.2 rfl)
  | 0 :: _, Sum.inr (Sum.inl ⟨h⟩) => absurd h (by decide)
  | 1 :: _, Sum.inl (Sum.inl ⟨h⟩) => absurd h (by decide)
  | 0 :: l, Sum.inl (Sum.inr x) =>
    List.mem_append_left _ (List.mem_map.2 ⟨_, mem_wordPieces l (Sum.inl x), rfl⟩)
  | 1 :: l, Sum.inl (Sum.inr x) =>
    List.mem_append_left _ (List.mem_map.2 ⟨_, mem_wordPieces l (Sum.inl x), rfl⟩)
  | 0 :: l, Sum.inr (Sum.inr x) =>
    List.mem_append_left _ (List.mem_map.2 ⟨_, mem_wordPieces l (Sum.inr x), rfl⟩)
  | 1 :: l, Sum.inr (Sum.inr x) =>
    List.mem_append_left _ (List.mem_map.2 ⟨_, mem_wordPieces l (Sum.inr x), rfl⟩)

/-- The pairs formed by two copies of the letters of a word. -/
def wordPairs {γ₀ : Type w} {α₀ : Type w'} (l : List (Fin 2)) (f g : Circles l → γ₀)
    (f' g' : Intervals l → α₀) : List ((γ₀ × γ₀) ⊕ (α₀ × α₀)) :=
  (wordPieces l).map (Sum.map (fun c => (f c, g c)) fun a => (f' a, g' a))

namespace StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

/-- The object of a letter: `C` for a circle, `A` for an interval. -/
@[implicit_reducible]
def letterObj : Fin 2 → V
  | 0 => K.C
  | 1 => K.A

/-- The object of a word. -/
abbrev wordObj (l : List (Fin 2)) : V := SymmetricWord.obj (letterObj K) l

section Duality

/-- A Frobenius object is dual to itself by copairing and pairing. -/
@[instance_reducible]
def selfDual (X : V) [FrobeniusObj X] : ExactPairing X X where
  coevaluation' := copairing X
  evaluation' := pairing X
  coevaluation_evaluation' := by simpa [monoidalComp] using zigzag_right X
  evaluation_coevaluation' := by simpa [monoidalComp] using zigzag_left X

/-- A letter is dual to itself. -/
@[instance_reducible]
def letterDual : ∀ a, ExactPairing (letterObj K a) (letterObj K a)
  | 0 => selfDual K.C
  | 1 => selfDual K.A

/-- A word is dual to itself. -/
@[instance_reducible]
def wordDual : ∀ l, ExactPairing (wordObj K l) (wordObj K l)
  | [] => exactPairingUnit
  | a :: l =>
    letI := letterDual K a
    letI := wordDual l
    exactPairingCongrRight (X := letterObj K a ⊗ wordObj K l) (β_ (letterObj K a) (wordObj K l))

/-- The pairing of a word with itself. -/
def wordPairing (l : List (Fin 2)) : wordObj K l ⊗ wordObj K l ⟶ 𝟙_ V :=
  letI := wordDual K l
  ExactPairing.evaluation (wordObj K l) (wordObj K l)

/-- The copairing of a word with itself. -/
def wordCopairing (l : List (Fin 2)) : 𝟙_ V ⟶ wordObj K l ⊗ wordObj K l :=
  letI := wordDual K l
  ExactPairing.coevaluation (wordObj K l) (wordObj K l)

/-- The pairing of a letter with itself. -/
def letterPairing (a : Fin 2) : letterObj K a ⊗ letterObj K a ⟶ 𝟙_ V :=
  letI := letterDual K a
  ExactPairing.evaluation (letterObj K a) (letterObj K a)

/-- The copairing of a letter with itself. -/
def letterCopairing (a : Fin 2) : 𝟙_ V ⟶ letterObj K a ⊗ letterObj K a :=
  letI := letterDual K a
  ExactPairing.coevaluation (letterObj K a) (letterObj K a)

/-- The copairing and the pairing of a word cancel, the copairing on the right. -/
theorem word_zigzag_right (l : List (Fin 2)) :
    (wordObj K l ◁ wordCopairing K l ⊗≫ wordPairing K l ▷ wordObj K l :
      wordObj K l ⊗ 𝟙_ V ⟶ 𝟙_ V ⊗ wordObj K l) = (ρ_ _).hom ≫ (λ_ _).inv := by
  let := wordDual K l
  simp [monoidalComp, wordPairing, wordCopairing]

/-- The copairing and the pairing of a word cancel, the copairing on the left. -/
theorem word_zigzag_left (l : List (Fin 2)) :
    (wordCopairing K l ▷ wordObj K l ⊗≫ wordObj K l ◁ wordPairing K l :
      𝟙_ V ⊗ wordObj K l ⟶ wordObj K l ⊗ 𝟙_ V) = (λ_ _).hom ≫ (ρ_ _).inv := by
  let := wordDual K l
  simp [monoidalComp, wordPairing, wordCopairing]

/-- The pairing of a word, letter by letter. -/
theorem wordPairing_cons (a : Fin 2) (l : List (Fin 2)) :
    wordPairing K (a :: l) = (β_ (letterObj K a) (wordObj K l)).hom ▷ (letterObj K a ⊗ wordObj K l) ≫
      (𝟙 _ ⊗≫ wordObj K l ◁ (letterPairing K a ▷ wordObj K l) ⊗≫ wordPairing K l) := rfl

/-- The copairing of a word, letter by letter. -/
theorem wordCopairing_cons (a : Fin 2) (l : List (Fin 2)) :
    wordCopairing K (a :: l) =
      (letterCopairing K a ⊗≫ (letterObj K a ◁ wordCopairing K l) ▷ letterObj K a ⊗≫ 𝟙 _) ≫
        (letterObj K a ⊗ wordObj K l) ◁ (β_ (letterObj K a) (wordObj K l)).inv := rfl

end Duality

section Args

variable {ν : Type w} [DecidableEq ν] {X : ν → V} {ν' : Type w'} [DecidableEq ν'] {X' : ν' → V}

/-- The element given for a letter. -/
def letterArg : ∀ a : Fin 2, (PLift (a = 0) → Multi X K.C) → (PLift (a = 1) → Multi X K.A) →
    Multi X (letterObj K a)
  | 0, P, _ => P ⟨rfl⟩
  | 1, _, Q => Q ⟨rfl⟩

/-- The product of the elements given for the letters of a word. -/
def wordArgs : ∀ l : List (Fin 2), (Circles l → Multi X K.C) → (Intervals l → Multi X K.A) →
    Multi X (wordObj K l)
  | [], _, _ => Multi.point (𝟙 (𝟙_ V))
  | a :: l, P, Q => Multi.tensor (letterArg K a (fun c => P (Sum.inl c)) fun i => Q (Sum.inl i))
      (wordArgs l (fun c => P (Sum.inr c)) fun i => Q (Sum.inr i))

/-- Substitution in the product of a word. -/
theorem subst_wordArgs {u : ∀ a, Multi X' (X a)} (hu : ∀ a, Multi.tensor (u a) (u a) = 0) :
    ∀ (l : List (Fin 2)) (P : Circles l → Multi X K.C) (Q : Intervals l → Multi X K.A),
      Multi.subst u (wordArgs K l P Q) =
        wordArgs K l (fun c => Multi.subst u (P c)) fun i => Multi.subst u (Q i)
  | [], P, Q => Multi.subst_point hu _
  | a :: l, P, Q => by
    rw [wordArgs, Multi.subst_tensor hu, subst_wordArgs hu l]
    match a with
    | 0 | 1 => rfl

/-- The product of a concatenation. -/
theorem map_append_wordArgs : ∀ (l m : List (Fin 2)) (P : Circles (l ++ m) → Multi X K.C)
    (Q : Intervals (l ++ m) → Multi X K.A),
    Multi.map (SymmetricWord.append (letterObj K) l m).hom (wordArgs K (l ++ m) P Q) =
      Multi.tensor
        (wordArgs K l (fun c => P ((Circles.append l m).symm (Sum.inl c)))
          fun i => Q ((Intervals.append l m).symm (Sum.inl i)))
        (wordArgs K m (fun c => P ((Circles.append l m).symm (Sum.inr c)))
          fun i => Q ((Intervals.append l m).symm (Sum.inr i)))
  | [], m, P, Q => by
    rw [append_nil_left]
    show _ = Multi.tensor (Multi.point (𝟙 (𝟙_ V))) _
    rw [Multi.point_tensor]
    simp [obj]
    rfl
  | a :: l, m, P, Q => by
    change Multi.map _ (Multi.tensor _ (wordArgs K (l ++ m) _ _)) = _
    rw [append_cons, ← Multi.map_map, ← Multi.tensor_map, map_append_wordArgs l m,
      ← Multi.tensor_assoc, Multi.map_map, Iso.hom_inv_id, Multi.map_id]
    rfl

/-- The product of a word of equal letters. -/
theorem map_cast_wordArgs {l m : List (Fin 2)} (h : l = m) (P : Circles l → Multi X K.C)
    (Q : Intervals l → Multi X K.A) :
    Multi.map (SymmetricWord.cast (letterObj K) h).hom (wordArgs K l P Q) =
      wordArgs K m (fun c => P ((Circles.cast h).symm c)) fun i => Q ((Intervals.cast h).symm i) := by
  subst h
  simp [Circles.cast, Intervals.cast]

/-- A product of elements side by side, the first factors exchanged. -/
theorem map_pairing_tensor {R S A B : V} (p : A ⊗ B ⟶ 𝟙_ V) (p' : R ⊗ S ⟶ 𝟙_ V)
    (r : Multi X R) (f : Multi X A) (g : Multi X B) (s : Multi X S) :
    Multi.map (𝟙 _ ⊗≫ R ◁ (p ▷ S) ⊗≫ p')
        (Multi.tensor (Multi.tensor r f) (Multi.tensor g s)) =
      Multi.map p (Multi.tensor f g) * Multi.map p' (Multi.tensor r s) := by
  have h₁ : Multi.tensor (Multi.tensor r f) (Multi.tensor g s) =
      Multi.map (R ◁ (α_ A B S).hom ≫ (α_ R A (B ⊗ S)).inv)
        (Multi.tensor r (Multi.tensor (Multi.tensor f g) s)) := by
    rw [← Multi.map_map, ← Multi.tensor_map, Multi.tensor_assoc f, ← Multi.tensor_assoc r f,
      Multi.map_map]
    simp
  rw [h₁, Multi.map_map, Multi.mul_def, Multi.map_tensor_map, Multi.map_map,
    ← Multi.map_leftComm_tensor r (Multi.tensor f g) s, Multi.map_map]
  congr 1
  have hn : (β_ R (A ⊗ B)).hom ≫ p ▷ R = R ◁ p ≫ (β_ R (𝟙_ V)).hom :=
    (BraidedCategory.braiding_naturality_right R p).symm
  have hμ : μ[𝟙_ V] = (λ_ (𝟙_ V)).hom := rfl
  calc _ = 𝟙 _ ⊗≫ (R ◁ p ≫ (β_ R (𝟙_ V)).hom) ▷ S ⊗≫ p' := by
        rw [braiding_tensorUnit_right]; monoidal
    _ = _ := by
        rw [← hn, hμ, leftComm, tensorHom_def]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        monoidal

/-- The pairing of two letters. -/
theorem map_letterPairing : ∀ (a : Fin 2) (P P' : PLift (a = 0) → Multi X K.C)
    (Q Q' : PLift (a = 1) → Multi X K.A),
    Multi.map (letterPairing K a) (Multi.tensor (letterArg K a P Q) (letterArg K a P' Q')) =
      (∏ c, counitC K (P c * P' c)) * ∏ i, counitA K (Q i * Q' i)
  | 0, P, P', Q, Q' => by
    have : IsEmpty (PLift ((0 : Fin 2) = 1)) := ⟨fun h => absurd h.down (by decide)⟩
    rw [Fintype.prod_subsingleton _ (⟨rfl⟩ : PLift ((0 : Fin 2) = 0)), Fintype.prod_empty, _root_.mul_one,
      counitC, Multi.mul_def, Multi.map_map]
    rfl
  | 1, P, P', Q, Q' => by
    have : IsEmpty (PLift ((1 : Fin 2) = 0)) := ⟨fun h => absurd h.down (by decide)⟩
    rw [Fintype.prod_subsingleton _ (⟨rfl⟩ : PLift ((1 : Fin 2) = 1)), Fintype.prod_empty, _root_.one_mul,
      counitA, Multi.mul_def, Multi.map_map]
    rfl

/-- The pairing of two products is the product of the pairings. -/
theorem map_wordPairing : ∀ (l : List (Fin 2)) (P P' : Circles l → Multi X K.C)
    (Q Q' : Intervals l → Multi X K.A),
    Multi.map (wordPairing K l) (Multi.tensor (wordArgs K l P Q) (wordArgs K l P' Q')) =
      (∏ c, counitC K (P c * P' c)) * ∏ i, counitA K (Q i * Q' i)
  | [], P, P', Q, Q' => by
    have : IsEmpty (Circles []) := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (Intervals []) := inferInstanceAs (IsEmpty Empty)
    rw [Fintype.prod_empty, Fintype.prod_empty, _root_.one_mul, wordArgs, Multi.point_tensor,
      Multi.map_map, Multi.one_def]
    change Multi.map (((λ_ (𝟙_ V)).inv ≫ 𝟙 (𝟙_ V) ▷ 𝟙_ V) ≫ (ρ_ (𝟙_ V)).hom) _ = _
    rw [wordArgs, Multi.point, Multi.map_ofList]
    simp [obj, Multi.point]
    congr 1
    rw [← unitors_equal, Iso.inv_hom_id]
  | a :: l, P, P', Q, Q' => by
    rw [wordPairing_cons, ← Multi.map_map, wordArgs, wordArgs]
    erw [← Multi.map_tensor, Multi.tensor_comm]
    refine (map_pairing_tensor (letterPairing K a) (wordPairing K l) _ _ _ _).trans ?_
    rw [map_letterPairing, map_wordPairing l, _root_.mul_mul_mul_comm]
    congr 1
    · refine Eq.trans ?_ (Fintype.prod_sum_type (fun c : PLift (a = 0) ⊕ Circles l =>
        counitC K (P c * P' c))).symm |>.trans ?_
      · rfl
      · exact Finset.prod_congr
          (Finset.ext fun x => iff_of_true (@Finset.mem_univ _ (_) x) (@Finset.mem_univ _ (_) x)) fun _ _ => rfl
    · refine Eq.trans ?_ (Fintype.prod_sum_type (fun c : PLift (a = 1) ⊕ Intervals l =>
        counitA K (Q c * Q' c))).symm |>.trans ?_
      · rfl
      · exact Finset.prod_congr
          (Finset.ext fun x => iff_of_true (@Finset.mem_univ _ (_) x) (@Finset.mem_univ _ (_) x)) fun _ _ => rfl

end Args

section Pairs

variable {γ₀ : Type w} {α₀ : Type w'} [DecidableEq γ₀] [DecidableEq α₀] {M N : V}

/-- The list of pairs split in two. -/
theorem glueList_append (L L' : List ((γ₀ × γ₀) ⊕ (α₀ × α₀)))
    (f : Multi (pieceObj K (γ := γ₀) (α := α₀)) M) :
    glueList K (L ++ L') f = glueList K L' (glueList K L f) :=
  List.foldl_append ..

/-- Plugging in commutes with postcomposition. -/
theorem glueList_map (φ : M ⟶ N) : ∀ (L : List ((γ₀ × γ₀) ⊕ (α₀ × α₀)))
    (f : Multi (pieceObj K (γ := γ₀) (α := α₀)) M),
    glueList K L (Multi.map φ f) = Multi.map φ (glueList K L f)
  | [], _ => rfl
  | Sum.inl _ :: L, f => by
    change glueList K L (Multi.contract _ _ _ (Multi.map φ f)) = _
    rw [Multi.contract_map, glueList_map φ L]; rfl
  | Sum.inr _ :: L, f => by
    change glueList K L (Multi.contract _ _ _ (Multi.map φ f)) = _
    rw [Multi.contract_map, glueList_map φ L]; rfl

/-- Plugging into the second factor, when the first avoids all pairs. -/
theorem glueList_tensor_right {f : Multi (pieceObj K (γ := γ₀) (α := α₀)) M} :
    ∀ (L : List ((γ₀ × γ₀) ⊕ (α₀ × α₀))) (g : Multi (pieceObj K (γ := γ₀) (α := α₀)) N),
      (∀ z ∈ L.flatMap pairPieces, f.Avoids z) →
        glueList K L (Multi.tensor f g) = Multi.tensor f (glueList K L g)
  | [], _, _ => rfl
  | Sum.inl p :: L, g, h => by
    change glueList K L (Multi.contract _ _ _ (Multi.tensor f g)) = _
    rw [Multi.contract_tensor_right _ _ _ g (h _ (by simp [pairPieces]))
      (h _ (by simp [pairPieces])), glueList_tensor_right L _ fun z hz => h z (by simp [hz])]
    rfl
  | Sum.inr p :: L, g, h => by
    change glueList K L (Multi.contract _ _ _ (Multi.tensor f g)) = _
    rw [Multi.contract_tensor_right _ _ _ g (h _ (by simp [pairPieces]))
      (h _ (by simp [pairPieces])), glueList_tensor_right L _ fun z hz => h z (by simp [hz])]
    rfl

/-- Plugging into the first factor, when the second avoids all pairs. -/
theorem glueList_tensor_left {g : Multi (pieceObj K (γ := γ₀) (α := α₀)) N}
    (L : List ((γ₀ × γ₀) ⊕ (α₀ × α₀))) (f : Multi (pieceObj K (γ := γ₀) (α := α₀)) M)
    (h : ∀ z ∈ L.flatMap pairPieces, g.Avoids z) :
    glueList K L (Multi.tensor f g) = Multi.tensor (glueList K L f) g := by
  rw [← Multi.tensor_comm g f, glueList_map, glueList_tensor_right K L f h, Multi.tensor_comm]

/-- The product of arguments of a word avoids the other names. -/
theorem avoids_wordArgs (z : γ₀ ⊕ α₀) : ∀ (l : List (Fin 2)) (f : Circles l → γ₀)
    (f' : Intervals l → α₀), (∀ c, z ≠ Sum.inl (f c)) → (∀ i, z ≠ Sum.inr (f' i)) →
    (wordArgs K l (fun c => circleArg K (f c)) (fun i => intervalArg K (f' i))).Avoids z
  | [], _, _, _, _ => Multi.avoids_point _ _
  | 0 :: l, _, _, h, h' => (Multi.avoids_atom (h (Sum.inl ⟨rfl⟩))).tensor
      (avoids_wordArgs z l _ _ (fun c => h (Sum.inr c)) fun i => h' (Sum.inr i))
  | 1 :: l, _, _, h, h' => (Multi.avoids_atom (h' (Sum.inl ⟨rfl⟩))).tensor
      (avoids_wordArgs z l _ _ (fun c => h (Sum.inr c)) fun i => h' (Sum.inr i))

/-- The step of the copairing of a word: the outer pair around the inner pairs. -/
theorem glueList_cons {A R : V} {u u' : Multi (pieceObj K (γ := γ₀) (α := α₀)) A}
    {r r' : Multi (pieceObj K (γ := γ₀) (α := α₀)) R} (c : 𝟙_ V ⟶ A ⊗ A)
    (cR : 𝟙_ V ⟶ R ⊗ R) {L : List ((γ₀ × γ₀) ⊕ (α₀ × α₀))} {p : (γ₀ × γ₀) ⊕ (α₀ × α₀)}
    (hu : ∀ z ∈ L.flatMap pairPieces, u.Avoids z) (hu' : ∀ z ∈ L.flatMap pairPieces, u'.Avoids z)
    (hL : glueList K L (Multi.tensor r r') = Multi.point cR)
    (hp : gluePair K p (Multi.tensor u u') = Multi.point c) :
    glueList K (L ++ [p]) (Multi.tensor (Multi.tensor u r) (Multi.tensor u' r')) =
      Multi.point ((c ⊗≫ (A ◁ cR) ▷ A ⊗≫ 𝟙 _) ≫ (A ⊗ R) ◁ (β_ A R).inv) := by
  have h₁ : Multi.tensor (Multi.tensor u r) (Multi.tensor u' r') =
      Multi.map (A ◁ ((α_ R R A).hom ≫ R ◁ (β_ R A).hom) ≫ (α_ A R (A ⊗ R)).inv)
        (Multi.tensor u (Multi.tensor (Multi.tensor r r') u')) := by
    rw [← Multi.map_map, ← Multi.tensor_map, ← Multi.map_map, Multi.tensor_assoc r,
      ← Multi.tensor_map, Multi.tensor_comm, ← Multi.tensor_assoc u r, Multi.map_map]
    simp
  rw [glueList_append, h₁, glueList_map, glueList_tensor_right K L _ hu,
    glueList_tensor_left K L _ hu', hL, Multi.point_tensor, Multi.tensor_map, Multi.map_map,
    glueList_map]
  change Multi.map _ (gluePair K p (Multi.tensor u u')) = _
  rw [hp, Multi.point, Multi.map_ofList, Multi.point]
  congr 1
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
  simp only [obj]
  monoidal

/-- Plugging the copairings into matching letters gives the copairing of the word. -/
theorem glueList_wordPairs : ∀ (l : List (Fin 2)) (f g : Circles l → γ₀)
    (f' g' : Intervals l → α₀), Injective (Sum.elim f g) → Injective (Sum.elim f' g') →
    glueList K (wordPairs l f g f' g') (Multi.tensor
        (wordArgs K l (fun c => circleArg K (f c)) (fun i => intervalArg K (f' i)))
        (wordArgs K l (fun c => circleArg K (g c)) (fun i => intervalArg K (g' i)))) =
      Multi.point (wordCopairing K l)
  | [], f, g, f', g', _, _ => by
    change Multi.tensor (Multi.point (𝟙 (𝟙_ V))) (Multi.point (𝟙 (𝟙_ V))) = _
    rw [Multi.point_tensor, Multi.point, Multi.map_ofList]
    show Multi.ofList [] _ = Multi.ofList [] (ρ_ (𝟙_ V)).inv
    simp [obj, unitors_inv_equal]
  | a :: l, f, g, f', g', hc, hi => by
    have hL : wordPairs (a :: l) f g f' g' = wordPairs l (fun c => f (Sum.inr c))
        (fun c => g (Sum.inr c)) (fun i => f' (Sum.inr i)) (fun i => g' (Sum.inr i)) ++
        (match a, f, g, f', g' with
          | 0, f, g, _, _ => [Sum.inl (f (Sum.inl ⟨rfl⟩), g (Sum.inl ⟨rfl⟩))]
          | 1, _, _, f', g' => [Sum.inr (f' (Sum.inl ⟨rfl⟩), g' (Sum.inl ⟨rfl⟩))]) := by
      match a, f, g, f', g' with
      | 0, f, g, f', g' | 1, f, g, f', g' =>
        change List.map _ (List.map _ (wordPieces l) ++ _) = _
        erw [List.map_append, List.map_map, Sum.map_comp_map]
        rfl
    have hr := glueList_wordPairs l (fun c => f (Sum.inr c)) (fun c => g (Sum.inr c))
      (fun i => f' (Sum.inr i)) (fun i => g' (Sum.inr i))
      (fun x y e => by
        have h := @hc (Sum.map Sum.inr Sum.inr x : Circles (a :: l) ⊕ Circles (a :: l))
          (Sum.map Sum.inr Sum.inr y) (by rcases x with x | x <;> rcases y with y | y <;> exact e)
        exact Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩ h)
      (fun x y e => by
        have h := @hi (Sum.map Sum.inr Sum.inr x : Intervals (a :: l) ⊕ Intervals (a :: l))
          (Sum.map Sum.inr Sum.inr y) (by rcases x with x | x <;> rcases y with y | y <;> exact e)
        exact Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩ h)
    have hmem : ∀ z ∈ (wordPairs l (fun c => f (Sum.inr c)) (fun c => g (Sum.inr c))
        (fun i => f' (Sum.inr i)) (fun i => g' (Sum.inr i))).flatMap pairPieces,
        (∃ c, z = Sum.inl (f (Sum.inr c)) ∨ z = Sum.inl (g (Sum.inr c))) ∨
          ∃ i, z = Sum.inr (f' (Sum.inr i)) ∨ z = Sum.inr (g' (Sum.inr i)) := by
      intro z hz
      obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨q | q, -, rfl⟩ := List.mem_map.1 hp
      · exact Or.inl ⟨q, by simpa [pairPieces] using hz⟩
      · exact Or.inr ⟨q, by simpa [pairPieces] using hz⟩
    rw [hL, wordCopairing_cons]
    match a, f, g, f', g', hc, hi with
    | 0, f, g, f', g', hc, hi =>
      have hne : ∀ c, f (Sum.inr c) ≠ f (Sum.inl ⟨rfl⟩) ∧ g (Sum.inr c) ≠ f (Sum.inl ⟨rfl⟩) ∧
          f (Sum.inr c) ≠ g (Sum.inl ⟨rfl⟩) ∧ g (Sum.inr c) ≠ g (Sum.inl ⟨rfl⟩) := fun c =>
        ⟨fun e => Sum.inr_ne_inl (Sum.inl.inj (@hc (.inl _) (.inl _) e)),
          fun e => Sum.inr_ne_inl (@hc (.inr _) (.inl _) e),
          fun e => Sum.inl_ne_inr (@hc (.inl _) (.inr _) e),
          fun e => Sum.inr_ne_inl (Sum.inr.inj (@hc (.inr _) (.inr _) e))⟩
      refine glueList_cons K _ _ (fun z hz => Multi.avoids_atom fun e => ?_)
        (fun z hz => Multi.avoids_atom fun e => ?_) hr ?_
      · rcases hmem z hz with ⟨c, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
        · exact (hne c).1 (Sum.inl.inj e)
        · exact (hne c).2.1 (Sum.inl.inj e)
        · exact Sum.inr_ne_inl e
        · exact Sum.inr_ne_inl e
      · rcases hmem z hz with ⟨c, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
        · exact (hne c).2.2.1 (Sum.inl.inj e)
        · exact (hne c).2.2.2 (Sum.inl.inj e)
        · exact Sum.inr_ne_inl e
        · exact Sum.inr_ne_inl e
      · exact Multi.contract_atom_atom _ _ _ fun e =>
          Sum.inl_ne_inr (@hc (.inl _) (.inr _) (Sum.inl.inj e))
    | 1, f, g, f', g', hc, hi =>
      have hne : ∀ c, f' (Sum.inr c) ≠ f' (Sum.inl ⟨rfl⟩) ∧
          g' (Sum.inr c) ≠ f' (Sum.inl ⟨rfl⟩) ∧ f' (Sum.inr c) ≠ g' (Sum.inl ⟨rfl⟩) ∧
          g' (Sum.inr c) ≠ g' (Sum.inl ⟨rfl⟩) := fun c =>
        ⟨fun e => Sum.inr_ne_inl (Sum.inl.inj (@hi (.inl _) (.inl _) e)),
          fun e => Sum.inr_ne_inl (@hi (.inr _) (.inl _) e),
          fun e => Sum.inl_ne_inr (@hi (.inl _) (.inr _) e),
          fun e => Sum.inr_ne_inl (Sum.inr.inj (@hi (.inr _) (.inr _) e))⟩
      refine glueList_cons K _ _ (fun z hz => Multi.avoids_atom fun e => ?_)
        (fun z hz => Multi.avoids_atom fun e => ?_) hr ?_
      · rcases hmem z hz with ⟨c, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
        · exact Sum.inl_ne_inr e
        · exact Sum.inl_ne_inr e
        · exact (hne i).1 (Sum.inr.inj e)
        · exact (hne i).2.1 (Sum.inr.inj e)
      · rcases hmem z hz with ⟨c, rfl | rfl⟩ | ⟨i, rfl | rfl⟩
        · exact Sum.inl_ne_inr e
        · exact Sum.inl_ne_inr e
        · exact (hne i).2.2.1 (Sum.inr.inj e)
        · exact (hne i).2.2.2 (Sum.inr.inj e)
      · exact Multi.contract_atom_atom _ _ _ fun e =>
          Sum.inl_ne_inr (@hi (.inl _) (.inr _) (Sum.inr.inj e))

/-- The product of distinct arguments is an isomorphism from them. -/
theorem isArgs_wordArgs : ∀ (l : List (Fin 2)) (f : Circles l → γ₀) (f' : Intervals l → α₀),
    Injective f → Injective f' →
    Multi.IsArgs (Finset.univ.image (fun c => Sum.inl (f c)) ∪
        Finset.univ.image (fun i => Sum.inr (f' i)))
      (wordArgs K l (fun c => circleArg K (f c)) (fun i => intervalArg K (f' i)))
  | [], f, f', _, _ => by
    have : IsEmpty (Circles []) := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (Intervals []) := inferInstanceAs (IsEmpty Empty)
    simpa [wordArgs] using Multi.isArgs_point (X := pieceObj K (γ := γ₀) (α := α₀)) (𝟙 (𝟙_ V))
  | a :: l, f, f', hf, hf' => by
    have ih := isArgs_wordArgs l (fun c => f (Sum.inr c)) (fun i => f' (Sum.inr i))
      (hf.comp Sum.inr_injective) (hf'.comp Sum.inr_injective)
    have hsplit : ∀ (z : γ₀ ⊕ α₀),
        z ∈ (Finset.univ.image fun c => (Sum.inl (f c) : γ₀ ⊕ α₀)) ∪
          Finset.univ.image (fun i => Sum.inr (f' i)) ↔
        ((∃ h, z = Sum.inl (f (Sum.inl h))) ∨ ∃ h, z = Sum.inr (f' (Sum.inl h))) ∨
          z ∈ (Finset.univ.image fun c => (Sum.inl (f (Sum.inr c)) : γ₀ ⊕ α₀)) ∪
            Finset.univ.image (fun i => Sum.inr (f' (Sum.inr i))) := by
      intro z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨c | c, rfl⟩ | ⟨i | i, rfl⟩)
        · exact Or.inl (Or.inl ⟨c, rfl⟩)
        · exact Or.inr (Or.inl ⟨c, rfl⟩)
        · exact Or.inl (Or.inr ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · rintro ((⟨h, rfl⟩ | ⟨h, rfl⟩) | (⟨c, rfl⟩ | ⟨i, rfl⟩))
        exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]
    match a, f, f', hf, hf' with
    | 0, f, f', hf, hf' =>
      rw [show (Finset.univ.image fun c => (Sum.inl (f c) : γ₀ ⊕ α₀)) ∪
          Finset.univ.image (fun i => Sum.inr (f' i)) = {Sum.inl (f (Sum.inl ⟨rfl⟩))} ∪
            ((Finset.univ.image fun c => (Sum.inl (f (Sum.inr c)) : γ₀ ⊕ α₀)) ∪
              Finset.univ.image (fun i => Sum.inr (f' (Sum.inr i)))) from ?_]
      · refine (Multi.isArgs_atom (X := pieceObj K) (Sum.inl (f (Sum.inl ⟨rfl⟩)) : γ₀ ⊕ α₀)).tensor ?_ ih
        simp only [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_image]
        rintro (⟨c, -, e⟩ | ⟨i, -, e⟩) <;>
          first
          | exact Sum.inr_ne_inl (hf (Sum.inl.inj e))
          | exact Sum.inr_ne_inl (hf' (Sum.inr.inj e))
          | exact Sum.inr_ne_inl e
      · ext z
        rw [hsplit]
        simp only [Finset.mem_union, Finset.mem_singleton]
        exact or_congr_left ⟨fun h => h.elim (fun ⟨_, h⟩ => h)
          fun ⟨h, _⟩ => absurd h.down (by decide), fun h => Or.inl ⟨⟨rfl⟩, h⟩⟩
    | 1, f, f', hf, hf' =>
      rw [show (Finset.univ.image fun c => (Sum.inl (f c) : γ₀ ⊕ α₀)) ∪
          Finset.univ.image (fun i => Sum.inr (f' i)) = {Sum.inr (f' (Sum.inl ⟨rfl⟩))} ∪
            ((Finset.univ.image fun c => (Sum.inl (f (Sum.inr c)) : γ₀ ⊕ α₀)) ∪
              Finset.univ.image (fun i => Sum.inr (f' (Sum.inr i)))) from ?_]
      · refine (Multi.isArgs_atom (X := pieceObj K) (Sum.inr (f' (Sum.inl ⟨rfl⟩)) : γ₀ ⊕ α₀)).tensor ?_ ih
        simp only [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_image]
        rintro (⟨c, -, e⟩ | ⟨i, -, e⟩) <;>
          first
          | exact Sum.inr_ne_inl (hf (Sum.inl.inj e))
          | exact Sum.inr_ne_inl (hf' (Sum.inr.inj e))
          | exact Sum.inr_ne_inl e
          | exact Sum.inl_ne_inr e
      · ext z
        rw [hsplit]
        simp only [Finset.mem_union, Finset.mem_singleton]
        exact or_congr_left ⟨fun h => h.elim (fun ⟨h, _⟩ => absurd h.down (by decide))
          fun ⟨_, h⟩ => h, fun h => Or.inr ⟨⟨rfl⟩, h⟩⟩

end Pairs

end StateSum

end OpenClosedTFT
