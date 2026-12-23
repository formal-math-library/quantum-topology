import Mathlib.CategoryTheory.EqToHom
import Mathlib.Tactic.Common

/-!
# Monotone partial bijections of finite ordinals

The category whose objects are the natural numbers and whose arrows from `m` to `n` are the
monotone bijections between a subset of the first `m` and a subset of the first `n` natural
numbers, with the juxtaposition `⊕` of such bijections.  Its only isomorphisms are identities,
`0` is a zero object and so every object retracts onto `0`, without being isomorphic to it.

## Main definitions

* `FurtherTheory.Condensation.PartialBij`: the category.
* `FurtherTheory.Condensation.PartialBij.add`: juxtaposition.

## Main results

* `FurtherTheory.Condensation.PartialBij.eq_eqToHom_of_isIso`
-/

universe u

open CategoryTheory

namespace FurtherTheory.Condensation

/-- A natural number, as an object of the category of monotone partial bijections. -/
@[ext]
structure PartialBij : Type u where
  /-- The number of points. -/
  size : ℕ

namespace PartialBij

/-- A monotone bijection between a subset of the points of `m` and a subset of those of `n`, given
by its graph. -/
@[ext]
protected structure Hom (m n : PartialBij.{u}) : Type u where
  /-- The graph. -/
  rel : ℕ → ℕ → Prop
  lt_left : ∀ ⦃i j⦄, rel i j → i < m.size
  lt_right : ∀ ⦃i j⦄, rel i j → j < n.size
  lt_iff_lt : ∀ ⦃i j i' j'⦄, rel i j → rel i' j' → (i < i' ↔ j < j')

namespace Hom

variable {m n : PartialBij.{u}} (f : PartialBij.Hom m n) {i i' j j' : ℕ}

/-- A point is matched with one point at most. -/
theorem eq_right (h : f.rel i j) (h' : f.rel i j') : j = j' := by
  have := f.lt_iff_lt h h'
  have := f.lt_iff_lt h' h
  omega

/-- At most one point is matched with a point. -/
theorem eq_left (h : f.rel i j) (h' : f.rel i' j) : i = i' := by
  have := f.lt_iff_lt h h'
  have := f.lt_iff_lt h' h
  omega

end Hom

/-- The category of monotone partial bijections: composition is that of relations. -/
instance category : Category.{u} PartialBij.{u} where
  Hom := PartialBij.Hom
  id m :=
    { rel := fun i j => i = j ∧ i < m.size
      lt_left := fun _ _ h => h.2
      lt_right := fun _ _ h => h.1 ▸ h.2
      lt_iff_lt := fun _ _ _ _ h h' => by omega }
  comp f g :=
    { rel := fun i k => ∃ j, f.rel i j ∧ g.rel j k
      lt_left := fun _ _ ⟨_, h, _⟩ => f.lt_left h
      lt_right := fun _ _ ⟨_, _, h⟩ => g.lt_right h
      lt_iff_lt := fun _ _ _ _ ⟨_, h₁, h₂⟩ ⟨_, h₁', h₂'⟩ =>
        (f.lt_iff_lt h₁ h₁').trans (g.lt_iff_lt h₂ h₂') }
  id_comp f := by
    ext i j
    exact ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨i, ⟨rfl, f.lt_left h⟩, h⟩⟩
  comp_id f := by
    ext i j
    refine ⟨fun h => ?_, fun h => ⟨j, h, rfl, f.lt_right h⟩⟩
    obtain ⟨_, h, rfl, _⟩ := h
    exact h
  assoc f g h := by
    ext i l
    exact ⟨fun ⟨k, ⟨j, hj, hk⟩, hl⟩ => ⟨j, hj, k, hk, hl⟩,
      fun ⟨j, hj, k, hk, hl⟩ => ⟨k, ⟨j, hj, hk⟩, hl⟩⟩

variable {m n l m' n' l' : PartialBij.{u}}

/-- Two arrows with one graph are equal. -/
theorem hom_ext {f g : m ⟶ n} (h : ∀ i j, f.rel i j ↔ g.rel i j) : f = g :=
  PartialBij.Hom.ext (funext fun i => funext fun j => propext (h i j))

/-- Two arrows between equal objects with one graph are equal. -/
theorem hom_heq {f : m ⟶ n} {g : m' ⟶ n'} (hm : m = m') (hn : n = n')
    (h : ∀ i j, f.rel i j ↔ g.rel i j) : HEq f g := by
  subst hm hn
  exact heq_of_eq (hom_ext h)

theorem id_rel {i j : ℕ} : (𝟙 m : m ⟶ m).rel i j ↔ i = j ∧ i < m.size :=
  Iff.rfl

theorem comp_rel {f : m ⟶ n} {g : n ⟶ l} {i k : ℕ} :
    (f ≫ g).rel i k ↔ ∃ j, f.rel i j ∧ g.rel j k :=
  Iff.rfl

/-- An arrow with an inverse on either side matches each point with itself. -/
theorem rel_self_of_inverse {f : m ⟶ n} {g : n ⟶ m} (h : f ≫ g = 𝟙 m) (h' : g ≫ f = 𝟙 n) :
    ∀ i, i < m.size → f.rel i i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hii : (f ≫ g).rel i i := h.symm ▸ id_rel.2 ⟨rfl, hi⟩
    obtain ⟨j, hij, -⟩ := comp_rel.1 hii
    rcases lt_trichotomy j i with hj | rfl | hj
    · exact absurd (f.eq_left (ih j hj (hj.trans hi)) hij) hj.ne
    · exact hij
    · have hin : i < n.size := hj.trans (f.lt_right hij)
      have hnn : (g ≫ f).rel i i := h'.symm ▸ id_rel.2 ⟨rfl, hin⟩
      obtain ⟨a, -, hai⟩ := comp_rel.1 hnn
      have ha : a < i := (f.lt_iff_lt hai hij).2 hj
      exact absurd (f.eq_right (ih a ha (f.lt_left hai)) hai) ha.ne

/-- Every isomorphism is an identity. -/
theorem eq_eqToHom_of_isIso (f : m ⟶ n) [IsIso f] : ∃ h : m = n, f = eqToHom h := by
  have h₁ := rel_self_of_inverse (IsIso.hom_inv_id f) (IsIso.inv_hom_id f)
  have h₂ := rel_self_of_inverse (IsIso.inv_hom_id f) (IsIso.hom_inv_id f)
  obtain ⟨m⟩ := m
  obtain ⟨n⟩ := n
  obtain rfl : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact absurd ((inv f).lt_right (h₂ m h)) (lt_irrefl _)
    · exact h
    · exact absurd (f.lt_right (h₁ n h)) (lt_irrefl _)
  refine ⟨rfl, hom_ext fun i j => ?_⟩
  exact ⟨fun h => ⟨f.eq_right (h₁ i (f.lt_left h)) h, f.lt_left h⟩,
    fun ⟨h, hi⟩ => h ▸ h₁ i hi⟩

/-- The arrow that matches no point. -/
def empty (m n : PartialBij.{u}) : m ⟶ n where
  rel _ _ := False
  lt_left := fun _ _ h => h.elim
  lt_right := fun _ _ h => h.elim
  lt_iff_lt := fun _ _ _ _ h => h.elim

/-- The number `0` is a retract of every number. -/
theorem empty_comp_empty (m : PartialBij.{u}) :
    empty (⟨0⟩ : PartialBij.{u}) m ≫ empty m (⟨0⟩ : PartialBij.{u}) =
      𝟙 (⟨0⟩ : PartialBij.{u}) :=
  hom_ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h.elim, fun h => absurd h.2 (Nat.not_lt_zero _)⟩

/-- The sum of two numbers. -/
protected def add (m n : PartialBij.{u}) : PartialBij.{u} :=
  ⟨m.size + n.size⟩

/-- The juxtaposition of two monotone partial bijections. -/
def addHom (f : m ⟶ n) (g : m' ⟶ n') : m.add m' ⟶ n.add n' where
  rel i j := f.rel i j ∨ m.size ≤ i ∧ n.size ≤ j ∧ g.rel (i - m.size) (j - n.size)
  lt_left := fun i j h => by
    change i < m.size + m'.size
    rcases h with h | ⟨_, _, h⟩
    · exact (f.lt_left h).trans_le (Nat.le_add_right _ _)
    · have := g.lt_left h
      omega
  lt_right := fun i j h => by
    change j < n.size + n'.size
    rcases h with h | ⟨_, _, h⟩
    · exact (f.lt_right h).trans_le (Nat.le_add_right _ _)
    · have := g.lt_right h
      omega
  lt_iff_lt := fun i j i' j' h h' => by
    rcases h with h | ⟨hi, hj, h⟩ <;> rcases h' with h' | ⟨hi', hj', h'⟩
    · exact f.lt_iff_lt h h'
    · have := f.lt_left h
      have := f.lt_right h
      omega
    · have := f.lt_left h'
      have := f.lt_right h'
      omega
    · have := g.lt_iff_lt h h'
      omega

theorem addHom_rel {f : m ⟶ n} {g : m' ⟶ n'} {i j : ℕ} :
    (addHom f g).rel i j ↔
      f.rel i j ∨ m.size ≤ i ∧ n.size ≤ j ∧ g.rel (i - m.size) (j - n.size) :=
  Iff.rfl

/-- Juxtaposition of identities is the identity. -/
theorem addHom_id (m m' : PartialBij.{u}) : addHom (𝟙 m) (𝟙 m') = 𝟙 (m.add m') :=
  hom_ext fun i j => by
    simp only [addHom_rel, id_rel, PartialBij.add]
    omega

/-- Juxtaposition respects composition. -/
theorem addHom_comp (f : m ⟶ n) (f' : n ⟶ l) (g : m' ⟶ n') (g' : n' ⟶ l') :
    addHom (f ≫ f') (g ≫ g') = addHom f g ≫ addHom f' g' := by
  refine hom_ext fun i k => ⟨?_, ?_⟩
  · rintro (⟨j, h, h'⟩ | ⟨hi, hk, j, h, h'⟩)
    · exact ⟨j, .inl h, .inl h'⟩
    · exact ⟨n.size + j, .inr ⟨hi, by omega, by rwa [Nat.add_sub_cancel_left]⟩,
        .inr ⟨by omega, hk, by rwa [Nat.add_sub_cancel_left]⟩⟩
  · rintro ⟨j, h | ⟨hi, hj, h⟩, h' | ⟨hj', hk, h'⟩⟩
    · exact .inl ⟨j, h, h'⟩
    · have := f.lt_right h
      omega
    · have := f'.lt_left h'
      omega
    · exact .inr ⟨hi, hk, _, h, h'⟩

/-- Juxtaposition is associative. -/
theorem addHom_assoc {p q : PartialBij.{u}} (f : m ⟶ n) (g : m' ⟶ n') (h : p ⟶ q) :
    HEq (addHom (addHom f g) h) (addHom f (addHom g h)) := by
  refine hom_heq (PartialBij.ext (Nat.add_assoc _ _ _)) (PartialBij.ext (Nat.add_assoc _ _ _))
    fun i j => ?_
  simp only [addHom_rel]
  dsimp only [PartialBij.add]
  simp only [Nat.sub_add_eq]
  constructor
  · rintro ((h | ⟨a, b, h⟩) | ⟨a, b, h⟩)
    · exact .inl h
    · exact .inr ⟨a, b, .inl h⟩
    · exact .inr ⟨by omega, by omega, .inr ⟨by omega, by omega, h⟩⟩
  · rintro (h | ⟨a, b, h | ⟨c, d, h⟩⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨a, b, h⟩)
    · exact .inr ⟨by omega, by omega, h⟩

/-- The identity of `0` is a left unit of juxtaposition. -/
theorem addHom_id_zero_left (f : m ⟶ n) : HEq (addHom (𝟙 (⟨0⟩ : PartialBij.{u})) f) f :=
  hom_heq (PartialBij.ext (Nat.zero_add _)) (PartialBij.ext (Nat.zero_add _)) fun i j => by
    simp [addHom_rel, id_rel]

/-- The identity of `0` is a right unit of juxtaposition. -/
theorem addHom_id_zero_right (f : m ⟶ n) : HEq (addHom f (𝟙 (⟨0⟩ : PartialBij.{u}))) f :=
  hom_heq rfl rfl fun i j => by
    simp [addHom_rel, id_rel]

end PartialBij

end FurtherTheory.Condensation
