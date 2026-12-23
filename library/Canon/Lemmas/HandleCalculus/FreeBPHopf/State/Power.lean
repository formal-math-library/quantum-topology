/-
Powers of an object and morphisms placed at given factors.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Placing morphisms among the factors of a power

The power `pow X n` has its factors numbered from the head.  A morphism between small powers is
placed at any factor; placed morphisms act on elements `A ⟶ pow X n`, and do nothing out of range.

* `HandleCalculus.FreeBP.pow`, `powJoin`: powers, and the splitting off of the first factors.
* `HandleCalculus.FreeBP.place`: the action of a placed morphism on elements.
* `HandleCalculus.FreeBP.place_comm`: disjointly placed morphisms commute.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The power with `n` factors, bracketed from the head. -/
def pow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ pow X n

/-- The first `a` of `r + a` factors split off. -/
def powJoin (X : C) : ∀ a r : ℕ, pow X (r + a) ≅ pow X a ⊗ pow X r
  | 0, r => (λ_ (pow X r)).symm
  | a + 1, r => whiskerLeftIso X (powJoin X a r) ≪≫ (α_ X (pow X a) (pow X r)).symm

/-- A power with one factor is the object. -/
def powOne (X : C) : pow X 1 ≅ X :=
  ρ_ X

/-- A power with two factors is the square. -/
def powTwo (X : C) : pow X 2 ≅ X ⊗ X :=
  whiskerLeftIso X (ρ_ X)

/-- A power with three factors is the cube. -/
def powThree (X : C) : pow X 3 ≅ X ⊗ (X ⊗ X) :=
  whiskerLeftIso X (powTwo X)

/-- A morphism of small powers at the head of a larger power. -/
def atHead {a b : ℕ} (f : pow X a ⟶ pow X b) (r : ℕ) : pow X (r + a) ⟶ pow X (r + b) :=
  (powJoin X a r).hom ≫ f ▷ pow X r ≫ (powJoin X b r).inv

/-- A morphism out of a power into some power. -/
abbrev PowMap (X : C) (n : ℕ) : Type v := Σ m, pow X n ⟶ pow X m

namespace PowMap

/-- Composition. -/
def comp {n : ℕ} (f : PowMap X n) (g : ∀ m, PowMap X m) : PowMap X n :=
  ⟨(g f.1).1, f.2 ≫ (g f.1).2⟩

/-- A new first factor. -/
def cons {n : ℕ} (f : PowMap X n) : PowMap X (n + 1) :=
  ⟨f.1 + 1, X ◁ f.2⟩

/-- Composition below a new first factor. -/
theorem cons_comp {n : ℕ} (f : PowMap X n) (g : ∀ m, PowMap X (m + 1))
    (h : ∀ m, PowMap X m) (e : ∀ m, g m = cons (h m)) :
    (⟨(g f.1).1, X ◁ f.2 ≫ (g f.1).2⟩ : PowMap X (n + 1)) = cons (f.comp h) := by
  rw [e]
  exact Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_comp X _ _).symm)

end PowMap

/-- A morphism of small powers at the head, the identity if there are too few factors. -/
def headMap {a b : ℕ} (f : pow X a ⟶ pow X b) (n : ℕ) : PowMap X n :=
  if h : a ≤ n then
    ⟨n - a + b, eqToHom (congrArg (pow X) (Nat.sub_add_cancel h).symm) ≫ atHead f (n - a)⟩
  else ⟨n, 𝟙 _⟩

/-- A morphism at the head of a power with enough factors. -/
theorem headMap_add {a b : ℕ} (f : pow X a ⟶ pow X b) (r : ℕ) :
    headMap f (r + a) = ⟨r + b, atHead f r⟩ := by
  have key : ∀ (s : ℕ) (h : r + a = s + a),
      (⟨s + b, eqToHom (congrArg (pow X) h) ≫ atHead f s⟩ : PowMap X (r + a)) =
        ⟨r + b, atHead f r⟩ := by
    intro s h
    obtain rfl : s = r := by omega
    simp
  rw [headMap, dif_pos (Nat.le_add_left a r)]
  exact key _ (Nat.sub_add_cancel (Nat.le_add_left a r)).symm

/-- A morphism of small powers below `k` factors. -/
def placeMap : ∀ (_ : ℕ) {a b : ℕ}, (pow X a ⟶ pow X b) → ∀ n, PowMap X n
  | 0, _, _, f, n => headMap f n
  | _ + 1, _, _, _, 0 => ⟨0, 𝟙 _⟩
  | k + 1, _, _, f, n + 1 => (placeMap k f n).cons

/-- Placing below no factor. -/
theorem placeMap_zero {a b : ℕ} (f : pow X a ⟶ pow X b) (n : ℕ) :
    placeMap 0 f n = headMap f n := by
  cases n <;> rfl

/-- Placing below one more factor. -/
theorem placeMap_succ (k : ℕ) {a b : ℕ} (f : pow X a ⟶ pow X b) (n : ℕ) :
    placeMap (k + 1) f (n + 1) = (placeMap k f n).cons :=
  rfl

variable {A : C}

/-- The element followed by a morphism out of its power. -/
def Elem.push {A : C} {n : ℕ} (x : A ⟶ pow X n) (f : PowMap X n) : Σ m, A ⟶ pow X m :=
  ⟨f.1, x ≫ f.2⟩

/-- An element of some power, with its number of factors. -/
abbrev Elem (A X : C) : Type v := Σ n, A ⟶ pow X n

/-- The action on elements of a morphism placed below `k` factors. -/
def place (k : ℕ) {a b : ℕ} (f : pow X a ⟶ pow X b) (x : Elem A X) : Elem A X :=
  ⟨(placeMap k f x.1).1, x.2 ≫ (placeMap k f x.1).2⟩

/-- The target of a placed morphism. -/
theorem placeMap_fst : ∀ {k a b : ℕ} (f : pow X a ⟶ pow X b) {n : ℕ}, k + a ≤ n →
    (placeMap k f n).1 + a = n + b
  | 0, a, b, f, n => fun _ => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + a := ⟨n - a, by omega⟩
    rw [placeMap_zero, headMap_add]
    exact (Nat.add_right_comm r b a)
  | k + 1, a, b, f, n + 1 => fun h => by
    have := placeMap_fst (k := k) f (n := n) (by omega)
    simp only [placeMap_succ, PowMap.cons]
    omega
  | k + 1, a, b, f, 0 => fun h => absurd h (by omega)

/-- The number of factors after a placed morphism. -/
theorem place_fst {k a b : ℕ} (f : pow X a ⟶ pow X b) {x : Elem A X} (h : k + a ≤ x.1) :
    (place k f x).1 + a = x.1 + b :=
  placeMap_fst f h

/-- Out of range a placed morphism keeps the number of factors. -/
theorem placeMap_fst_out : ∀ {k a b : ℕ} (f : pow X a ⟶ pow X b) {n : ℕ}, n < k + a →
    (placeMap k f n).1 = n
  | 0, a, b, f, n => fun h => by
    rw [placeMap_zero, headMap, dif_neg (by omega)]
  | k + 1, a, b, f, n + 1 => fun h =>
    congrArg (· + 1) (placeMap_fst_out (k := k) f (n := n) (by omega))
  | k + 1, a, b, f, 0 => fun _ => rfl

/-- A placed identity is the identity. -/
theorem placeMap_id : ∀ (k a n : ℕ), placeMap k (𝟙 (pow X a)) n = ⟨n, 𝟙 _⟩
  | 0, a, n => by
    rw [placeMap_zero]
    by_cases h : a ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + a := ⟨n - a, by omega⟩
      rw [headMap_add]
      simp [atHead]
    · rw [headMap, dif_neg h]
  | k + 1, a, 0 => rfl
  | k + 1, a, n + 1 => by
    rw [placeMap_succ, placeMap_id k a n]
    simp [PowMap.cons]
    rfl

/-- A placed identity does nothing. -/
theorem place_id (k a : ℕ) (x : Elem A X) : place k (𝟙 (pow X a)) x = x := by
  refine (congrArg (Elem.push x.2) (placeMap_id k a x.1)).trans ?_
  simp [Elem.push]

/-- Morphisms placed at one factor compose. -/
theorem placeMap_comp : ∀ {k a b c : ℕ} (f : pow X a ⟶ pow X b) (g : pow X b ⟶ pow X c)
    {n : ℕ},
    k + a ≤ n → (placeMap k f n).comp (placeMap k g) = placeMap k (f ≫ g) n
  | 0, a, b, c, f, g, n => fun h => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + a := ⟨n - a, by omega⟩
    rw [placeMap_zero, placeMap_zero, headMap_add]
    change (⟨(placeMap 0 g (r + b)).1, atHead f r ≫ (placeMap 0 g (r + b)).2⟩ :
      PowMap X (r + a)) = _
    rw [placeMap_zero, headMap_add, headMap_add]
    simp [atHead]
  | k + 1, a, b, c, f, g, n + 1 => fun h => by
    rw [placeMap_succ, placeMap_succ, ← placeMap_comp (k := k) f g (n := n) (by omega)]
    exact PowMap.cons_comp (placeMap k f n) (fun m => placeMap (k + 1) g (m + 1)) (placeMap k g)
      fun m => rfl
  | k + 1, a, b, c, f, g, 0 => fun h => absurd h (by omega)

/-- Morphisms placed at one factor compose. -/
theorem place_place {k a b c : ℕ} (f : pow X a ⟶ pow X b) (g : pow X b ⟶ pow X c)
    {x : Elem A X} (h : k + a ≤ x.1) : place k g (place k f x) = place k (f ≫ g) x := by
  refine Eq.trans ?_ (congrArg (Elem.push x.2) (placeMap_comp f g h))
  simp [Elem.push, place, PowMap.comp]

/-- Below the first `a` factors a placed morphism is whiskered by their power. -/
theorem placeMap_below : ∀ (a i : ℕ) {c d : ℕ} (g : pow X c ⟶ pow X d) (r : ℕ),
    placeMap (i + a) g (r + a) =
      ⟨(placeMap i g r).1 + a,
        (powJoin X a r).hom ≫ pow X a ◁ (placeMap i g r).2 ≫
          (powJoin X a (placeMap i g r).1).inv⟩
  | 0, i, c, d, g, r => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (placeMap i g r).2 =
      (λ_ _).inv ≫ 𝟙_ C ◁ (placeMap i g r).2 ≫ (λ_ _).hom
    simp
  | a + 1, i, c, d, g, r => by
    show (placeMap (i + a) g (r + a)).cons = _
    rw [placeMap_below a i g r]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change X ◁ ((powJoin X a r).hom ≫ pow X a ◁ _ ≫ (powJoin X a _).inv) =
      (X ◁ (powJoin X a r).hom ≫ (α_ _ _ _).inv) ≫ (X ⊗ pow X a) ◁ _ ≫
        (α_ _ _ _).hom ≫ X ◁ (powJoin X a _).inv
    monoidal

/-- Disjointly placed morphisms commute. -/
theorem placeMap_comm : ∀ {j a b c d : ℕ} (f : pow X a ⟶ pow X b) (g : pow X c ⟶ pow X d)
    {i n : ℕ}, i + a + j + c ≤ n →
    (placeMap (i + a + j) g n).comp (placeMap j f) = (placeMap j f n).comp (placeMap (i + b + j) g)
  | 0, a, b, c, d, f, g, i, n => fun h => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + a := ⟨n - a, by omega⟩
    rw [Nat.add_zero, placeMap_below, placeMap_zero, headMap_add]
    change (⟨(placeMap 0 f ((placeMap i g r).1 + a)).1,
      _ ≫ (placeMap 0 f ((placeMap i g r).1 + a)).2⟩ : PowMap X (r + a)) =
        ⟨(placeMap (i + b) g (r + b)).1, atHead f r ≫ (placeMap (i + b) g (r + b)).2⟩
    rw [placeMap_below, placeMap_zero, headMap_add]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [atHead, Category.assoc, Iso.inv_hom_id_assoc]
    rw [whisker_exchange_assoc]
  | j + 1, a, b, c, d, f, g, i, n + 1 => fun h => by
    refine (PowMap.cons_comp (placeMap (i + a + j) g n) (fun m => placeMap (j + 1) f (m + 1))
      (placeMap j f) fun m => rfl).trans ?_
    rw [placeMap_comm (j := j) f g (i := i) (n := n) (by omega)]
    exact (PowMap.cons_comp (placeMap j f n) (fun m => placeMap (i + b + (j + 1)) g (m + 1))
      (placeMap (i + b + j) g) fun m => rfl).symm
  | j + 1, a, b, c, d, f, g, i, 0 => fun h => absurd h (by omega)

/-- Morphisms placed at disjoint factors commute. -/
theorem place_comm {i j a b c d : ℕ} (f : pow X a ⟶ pow X b) (g : pow X c ⟶ pow X d)
    {x : Elem A X} (h : i + a + j + c ≤ x.1) :
    place j f (place (i + a + j) g x) = place (i + b + j) g (place j f x) := by
  have e := congrArg (Elem.push x.2) (placeMap_comm f g h)
  simpa [Elem.push, PowMap.comp, place] using e

/-- The morphism with `j` untouched factors in front. -/
def behind : ∀ (j : ℕ) {a b : ℕ}, (pow X a ⟶ pow X b) → (pow X (a + j) ⟶ pow X (b + j))
  | 0, _, _, f => f
  | j + 1, _, _, f => X ◁ behind j f

/-- Untouched factors in front of a morphism at the head. -/
theorem placeMap_behind_zero : ∀ {j a b : ℕ} (f : pow X a ⟶ pow X b) {n : ℕ},
    j + a ≤ n →
    placeMap 0 (behind j f) n = placeMap j f n
  | 0, a, b, f, n => fun _ => rfl
  | j + 1, a, b, f, n + 1 => fun h => by
    rw [placeMap_succ, ← placeMap_behind_zero (j := j) f (n := n) (by omega)]
    obtain ⟨r, rfl⟩ : ∃ r, n = r + (a + j) := ⟨n - (a + j), by omega⟩
    rw [placeMap_zero, placeMap_zero, headMap_add,
      show headMap (behind (j + 1) f) (r + (a + j) + 1) = ⟨r + (b + j) + 1, _⟩ from
        headMap_add (a := a + j + 1) (b := b + j + 1) (X ◁ behind j f) r]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (X ◁ (powJoin X (a + j) r).hom ≫ (α_ _ _ _).inv) ≫ (X ◁ behind j f) ▷ _ ≫
        (α_ _ _ _).hom ≫ X ◁ (powJoin X (b + j) r).inv =
      X ◁ ((powJoin X (a + j) r).hom ≫ behind j f ▷ _ ≫ (powJoin X (b + j) r).inv)
    monoidal
  | j + 1, a, b, f, 0 => fun h => absurd h (by omega)

/-- Untouched factors in front, at any place. -/
theorem placeMap_behind : ∀ {k j a b : ℕ} (f : pow X a ⟶ pow X b) {n : ℕ},
    j + k + a ≤ n →
    placeMap k (behind j f) n = placeMap (j + k) f n
  | 0, j, a, b, f, n => fun h => placeMap_behind_zero f h
  | k + 1, j, a, b, f, n + 1 => fun h =>
    congrArg PowMap.cons (placeMap_behind (k := k) f (n := n) (by omega))
  | k + 1, j, a, b, f, 0 => fun h => absurd h (by omega)

/-- Untouched factors in front move the place down. -/
theorem place_behind {k j a b : ℕ} (f : pow X a ⟶ pow X b) {x : Elem A X}
    (h : j + k + a ≤ x.1) : place k (behind j f) x = place (j + k) f x := by
  exact congrArg (Elem.push x.2) (placeMap_behind f h)

/-- Splitting off `c + a` factors and then the first `a` is splitting off the first `a`. -/
theorem powJoin_add : ∀ (a c r : ℕ),
    (powJoin X (c + a) r).hom ≫ (powJoin X a c).hom ▷ pow X r ≫
        (α_ (pow X a) (pow X c) (pow X r)).hom =
      eqToHom (congrArg (pow X) (Nat.add_assoc r c a).symm) ≫ (powJoin X a (r + c)).hom ≫
        pow X a ◁ (powJoin X c r).hom
  | 0, c, r => by
    change (powJoin X c r).hom ≫ (λ_ (pow X c)).inv ▷ pow X r ≫ (α_ _ _ _).hom =
      𝟙 _ ≫ (λ_ (pow X (r + c))).inv ≫ 𝟙_ C ◁ (powJoin X c r).hom
    simp
  | a + 1, c, r => by
    have e : eqToHom (congrArg (pow X) (Nat.add_assoc r c (a + 1)).symm) =
        X ◁ eqToHom (congrArg (pow X) (Nat.add_assoc r c a).symm) :=
      (whiskerLeft_eqToHom X _).symm
    rw [e]
    change (X ◁ (powJoin X (c + a) r).hom ≫ (α_ _ _ _).inv) ≫
        (X ◁ (powJoin X a c).hom ≫ (α_ _ _ _).inv) ▷ pow X r ≫ (α_ _ _ _).hom =
      X ◁ eqToHom _ ≫ (X ◁ (powJoin X a (r + c)).hom ≫ (α_ _ _ _).inv) ≫
        (X ⊗ pow X a) ◁ (powJoin X c r).hom
    calc _ = X ◁ ((powJoin X (c + a) r).hom ≫ (powJoin X a c).hom ▷ pow X r ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by monoidal
      _ = _ := by
        rw [powJoin_add a c r]
        monoidal

/-- A morphism at the head of a block at the head is at the head. -/
theorem atHead_atHead {a b : ℕ} (f : pow X a ⟶ pow X b) (c r : ℕ) :
    atHead (atHead f c) r =
      eqToHom (congrArg (pow X) (Nat.add_assoc r c a).symm) ≫ atHead f (r + c) ≫
        eqToHom (congrArg (pow X) (Nat.add_assoc r c b)) := by
  have h := powJoin_add (X := X) b c r
  rw [← cancel_mono ((powJoin X (c + b) r).hom ≫ (powJoin X b c).hom ▷ pow X r ≫
    (α_ (pow X b) (pow X c) (pow X r)).hom)]
  conv_rhs => rw [h]
  simp only [atHead, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id_assoc, comp_whiskerRight, inv_hom_whiskerRight_assoc]
  rw [associator_naturality_left, reassoc_of% (powJoin_add (X := X) a c r),
    whisker_exchange]

/-- Untouched factors behind, for the placed map. -/
theorem placeMap_widen : ∀ {k : ℕ} {a b : ℕ} (f : pow X a ⟶ pow X b) (c : ℕ) {n : ℕ},
    k + (c + a) ≤ n → placeMap k (atHead f c) n = placeMap k f n
  | 0, a, b, f, c, n => fun h => by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + (c + a) := ⟨n - (c + a), by omega⟩
    rw [placeMap_zero, placeMap_zero, headMap_add, atHead_atHead]
    have key : ∀ (n m : ℕ) (e : n = r + c + a) (e' : r + c + b = m),
        (⟨m, eqToHom (congrArg (pow X) e) ≫ atHead f (r + c) ≫
          eqToHom (congrArg (pow X) e')⟩ : PowMap X n) = headMap f n := by
      intro n m e e'
      subst e e'
      simp [headMap_add]
    exact key _ _ (Nat.add_assoc r c a).symm (Nat.add_assoc r c b)
  | k + 1, a, b, f, c, n + 1 => fun h =>
    congrArg PowMap.cons (placeMap_widen (k := k) f c (n := n) (by omega))
  | k + 1, a, b, f, c, 0 => fun h => absurd h (by omega)

/-- Untouched factors behind a placed morphism do not matter. -/
theorem place_widen {k a b : ℕ} (f : pow X a ⟶ pow X b) (c : ℕ) {x : Elem A X}
    (h : k + (c + a) ≤ x.1) : place k (atHead f c) x = place k f x :=
  congrArg (Elem.push x.2) (placeMap_widen f c h)

end HandleCalculus.FreeBP
