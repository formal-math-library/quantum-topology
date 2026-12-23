import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.SemiInertPush

/-!
# Labelled semi-inert maps over a chain of pointed finite sets

For a chain `σ` of pointed finite sets with a chain of commutative algebras over its positions, a
semi-inert map `α : σ i ⟶ T` stands for a tuple with a module at the points in the image and the
algebra at the position `i` at the others.  To compute the transport of modules one also needs
tuples in which some of these algebras sit at later positions.  A labelling of `T` gives each
point a position, not before `i`, and equal to `i` on the image; arrows do not lower labels.
The semi-inert maps are the labelled ones with constant label (compare Lurie, *Higher algebra*,
proof of Theorem 3.4.4.3, where they are tuples of objects of the envelope).

## Main definitions

* `InfinityCat.LabelledSemiInert σ`: the category of labelled semi-inert maps over `σ`.
* `InfinityCat.LabelledSemiInert.ofSemiInert`: the constant labels.
* `InfinityCat.LabelledSemiInert.IsInertHom`: the inert arrows that keep the labels.
* `InfinityCat.LabelledSemiInert.reindex`: functoriality in the positions.
-/

universe w

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A semi-inert map over a chain with a position at each point of its target, not before that
of the map and equal to it on the image. -/
structure LabelledSemiInert {n : ℕ} (σ : ComposableArrows FinPtd.{w} n) : Type w where
  /-- The semi-inert map. -/
  base : SemiInertOver σ
  /-- The position at each point. -/
  label : Fin base.obj.right.card → Fin (n + 1)
  /-- No label comes before the position of the map. -/
  lev_le_label : ∀ z, SemiInertOver.lev base ≤ label z
  /-- The image has the position of the map. -/
  label_eq_of_mem_image : ∀ i z, base.obj.hom i = some z → label z = SemiInertOver.lev base

namespace LabelledSemiInert

variable {n m : ℕ} {σ : ComposableArrows FinPtd.{w} n}

/-- A morphism: one of semi-inert maps that lowers no label. -/
@[ext]
structure Hom (a b : LabelledSemiInert σ) where
  /-- The morphism of semi-inert maps. -/
  toHom : a.base ⟶ b.base
  /-- It lowers no label. -/
  label_le : ∀ z z', toHom.hom.right z = some z' → a.label z ≤ b.label z'

instance : Category (LabelledSemiInert σ) where
  Hom := Hom
  id a := ⟨𝟙 a.base, fun z z' h ↦ (congrArg a.label (Option.some.inj h)).le⟩
  comp {a b c} f g := ⟨f.toHom ≫ g.toHom, fun z z'' h ↦ by
    change (f.toHom.hom.right z).bind g.toHom.hom.right = some z'' at h
    obtain ⟨z', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    exact (f.label_le z z' h₁).trans (g.label_le z' z'' h₂)⟩

/-- Morphisms are equal if they are so as morphisms of semi-inert maps. -/
@[ext]
theorem hom_ext {a b : LabelledSemiInert σ} {f g : a ⟶ b} (h : f.toHom = g.toHom) : f = g :=
  Hom.ext h

variable (σ) in
/-- Forgetting the labels. -/
@[simps]
def forget : LabelledSemiInert σ ⥤ SemiInertOver σ where
  obj a := a.base
  map f := f.toHom

instance : (forget σ).Faithful where
  map_injective h := hom_ext h

variable (σ) in
/-- A semi-inert map with the constant label. -/
@[simps]
def ofSemiInert : SemiInertOver σ ⥤ LabelledSemiInert σ where
  obj a :=
    { base := a
      label := fun _ ↦ SemiInertOver.lev a
      lev_le_label := fun _ ↦ le_rfl
      label_eq_of_mem_image := fun _ _ _ ↦ rfl }
  map g := ⟨g, fun _ _ _ ↦ leOfHom g.hom.left⟩

/-- Morphisms between constant labels are those of semi-inert maps. -/
def ofSemiInertFullyFaithful : (ofSemiInert σ).FullyFaithful where
  preimage f := f.toHom

instance : (ofSemiInert σ).Full := ofSemiInertFullyFaithful.full

instance : (ofSemiInert σ).Faithful := ofSemiInertFullyFaithful.faithful

/-- All labels are the position of the map. -/
def IsPure (a : LabelledSemiInert σ) : Prop :=
  ∀ z, a.label z = SemiInertOver.lev a.base

/-- A labelled map with constant label is the one given by its map. -/
theorem IsPure.eq {a : LabelledSemiInert σ} (h : IsPure a) : (ofSemiInert σ).obj a.base = a := by
  obtain ⟨b, l, _, _⟩ := a
  obtain rfl : l = fun _ ↦ SemiInertOver.lev b := funext h
  rfl

/-- The maps at the position `0` and the null ones: the part from which transport extends. -/
def IsInitialPart (a : LabelledSemiInert σ) : Prop :=
  SemiInertOver.lev a.base = 0 ∨ SemiInertOver.IsNull a.base

/-- An arrow inert on the targets which keeps the labels of the points it does not forget and
sends no free point into an image: it stays at the position or ends at a null map. -/
structure IsInertHom {a b : LabelledSemiInert σ} (f : a ⟶ b) : Prop where
  /-- The map of the targets is inert. -/
  isInert : FinPtd.IsInert f.toHom.hom.right
  /-- The labels are kept. -/
  label_eq : ∀ z z', f.toHom.hom.right z = some z' → a.label z = b.label z'
  /-- The position is kept or the target is null. -/
  lev_eq_or_isNull : SemiInertOver.lev a.base = SemiInertOver.lev b.base ∨
    SemiInertOver.IsNull b.base

/-- Inert arrows that keep the labels compose. -/
theorem IsInertHom.comp {a b c : LabelledSemiInert σ} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsInertHom f) (hg : IsInertHom g) : IsInertHom (f ≫ g) := by
  refine ⟨fun z'' ↦ ?_, fun z z'' h ↦ ?_, ?_⟩
  · obtain ⟨z', hz', huniq'⟩ := hg.isInert z''
    obtain ⟨z, hz, huniq⟩ := hf.isInert z'
    refine ⟨z, ?_, fun y hy ↦ ?_⟩
    · change (f.toHom.hom.right z).bind g.toHom.hom.right = _
      rw [hz]; exact hz'
    · change (f.toHom.hom.right y).bind g.toHom.hom.right = _ at hy
      obtain ⟨y', hy₁, hy₂⟩ := Option.bind_eq_some_iff.1 hy
      exact huniq y (huniq' y' hy₂ ▸ hy₁)
  · change (f.toHom.hom.right z).bind g.toHom.hom.right = some z'' at h
    obtain ⟨z', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    exact (hf.label_eq z z' h₁).trans (hg.label_eq z' z'' h₂)
  · rcases hg.lev_eq_or_isNull with e | hn
    · rcases hf.lev_eq_or_isNull with e' | hn
      · exact Or.inl (e'.trans e)
      · refine Or.inr fun t ↦ ?_
        have key : ∀ {i j : Fin (n + 1)} (φ : i ⟶ j), i = j →
            ∀ y : Fin (σ.obj j).card, ∃ x, σ.map φ x = some y := by
          rintro i _ φ rfl y
          refine ⟨y, ?_⟩
          rw [Subsingleton.elim φ (𝟙 i), σ.map_id]
          rfl
        obtain ⟨i, hi⟩ := key g.toHom.hom.left e t
        have hw : (σ.map g.toHom.hom.left i).bind c.base.obj.hom =
            (b.base.obj.hom i).bind g.toHom.hom.right := congrFun g.toHom.hom.w i
        rw [hi, hn i] at hw
        exact hw
    · exact Or.inr hn

section Reindex

variable (σ) (τ : Fin (m + 1) →o Fin (n + 1))

/-- The labelled maps over the chain reindexed along `τ`, as labelled maps over the chain. -/
@[simps]
def reindex : LabelledSemiInert (τ.monotone.functor ⋙ σ) ⥤ LabelledSemiInert σ where
  obj a :=
    { base := ⟨{ left := τ a.base.obj.left, right := a.base.obj.right, hom := a.base.obj.hom },
        a.base.property⟩
      label := fun z ↦ τ (a.label z)
      lev_le_label := fun z ↦ τ.monotone (a.lev_le_label z)
      label_eq_of_mem_image := fun i z h ↦ congrArg τ (a.label_eq_of_mem_image i z h) }
  map {a b} f :=
    ⟨ObjectProperty.homMk
      { left := homOfLE (τ.monotone (leOfHom f.toHom.hom.left))
        right := f.toHom.hom.right
        w := f.toHom.hom.w },
      fun z z' h ↦ τ.monotone (f.label_le z z' h)⟩

end Reindex

end LabelledSemiInert

end InfinityCat
