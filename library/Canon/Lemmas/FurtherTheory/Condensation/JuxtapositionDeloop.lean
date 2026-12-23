import Canon.Lemmas.FurtherTheory.Condensation.CatDoubleNerve
import Canon.Lemmas.FurtherTheory.Condensation.PartialBij

/-!
# The delooping of monotone partial bijections under juxtaposition

Juxtaposition makes the category of monotone partial bijections strictly monoidal, so it has a
delooping: a strict 2-category with one object, whose arrows are the natural numbers, composed by
addition, and whose 2-arrows are the monotone partial bijections.  Its only invertible arrow is
`0` and its only invertible 2-arrows are identities, so its double nerve is a complete 2-fold
Segal space.  In it `0` is a retract of `1`, which is not isomorphic to it, so it has condensations
with neither identity arrows nor invertible 2-arrows.

## Main definitions

* `FurtherTheory.Condensation.juxtapositionCat`: the simplicial category.
* `FurtherTheory.Condensation.juxtapositionDeloop`: the double nerve.
* `FurtherTheory.Condensation.oneArrow`: its arrow `1`.

## Main results

* `FurtherTheory.Condensation.isCompleteNFoldSegal_juxtapositionDeloop`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.Condensation

open PartialBij

/-- The category with one object whose arrows are the strings of partial bijections of shape `b`,
composed by juxtaposition. -/
structure JuxtapositionRow (b : SimplexCategory) : Type u

namespace JuxtapositionRow

variable {b : SimplexCategory}

/-- The juxtaposition of two strings. -/
def addString {c : ℕ} (s t : ComposableArrows PartialBij.{u} c) :
    ComposableArrows PartialBij.{u} c where
  obj i := (s.obj i).add (t.obj i)
  map g := addHom (s.map g) (t.map g)
  map_id i := by rw [s.map_id, t.map_id, addHom_id]
  map_comp g g' := by rw [s.map_comp, t.map_comp, addHom_comp]

/-- The string of identities of `0`. -/
def zeroString (c : ℕ) : ComposableArrows PartialBij.{u} c :=
  (Functor.const _).obj ⟨0⟩

instance category : Category.{u} (JuxtapositionRow.{u} b) where
  Hom _ _ := ComposableArrows PartialBij.{u} b.len
  id _ := zeroString b.len
  comp s t := addString s t
  id_comp s := CategoryTheory.Functor.hext (fun _ => PartialBij.ext (Nat.zero_add _))
    fun _ _ g => addHom_id_zero_left (s.map g)
  comp_id s := CategoryTheory.Functor.hext (fun _ => rfl)
    fun _ _ g => addHom_id_zero_right (s.map g)
  assoc r s t := CategoryTheory.Functor.hext (fun _ => PartialBij.ext (Nat.add_assoc _ _ _))
    fun _ _ g => addHom_assoc (r.map g) (s.map g) (t.map g)

theorem eq_mk (x : JuxtapositionRow.{u} b) : x = ⟨⟩ := rfl

/-- The string of an arrow. -/
abbrev string {x y : JuxtapositionRow.{u} b} (f : x ⟶ y) : ComposableArrows PartialBij.{u} b.len :=
  f

/-- The only isomorphism is the string of identities of `0`. -/
theorem eq_eqToHom_of_isIso {x y : JuxtapositionRow.{u} b} (f : x ⟶ y) [IsIso f] :
    ∃ h : x = y, f = eqToHom h := by
  refine ⟨rfl, ?_⟩
  change f = zeroString b.len
  have hz : ∀ i, (string f).obj i = ⟨0⟩ := fun i => by
    have h := congrArg (fun r : ComposableArrows PartialBij.{u} b.len => (r.obj i).size)
      (IsIso.hom_inv_id f)
    change ((string f).obj i).size + ((string (inv f)).obj i).size = 0 at h
    refine PartialBij.ext ?_
    change ((string f).obj i).size = 0
    omega
  refine CategoryTheory.Functor.hext hz fun i j g => hom_heq (hz i) (hz j) fun p q => ?_
  have hp : ((string f).obj i).size = 0 := by rw [hz i]
  refine ⟨fun h => absurd (((string f).map g).lt_left h) (hp ▸ Nat.not_lt_zero p), fun h => ?_⟩
  exact absurd h.2 (Nat.not_lt_zero _)

end JuxtapositionRow

/-- Restriction along a map of simplices. -/
def juxtapositionRestrict {b b' : SimplexCategoryᵒᵖ} (θ : b ⟶ b') :
    JuxtapositionRow.{u} b.unop ⥤ JuxtapositionRow.{u} b'.unop where
  obj _ := ⟨⟩
  map f := (JuxtapositionRow.string f).whiskerLeft (SimplexCategory.toCat.map θ.unop).toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The delooping of monotone partial bijections as a simplicial category. -/
def juxtapositionCat : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj b := Cat.of (JuxtapositionRow.{u} b.unop)
  map θ := (juxtapositionRestrict θ).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The delooping of monotone partial bijections under juxtaposition, as a 2-uple simplicial
space with discrete levels. -/
def juxtapositionDeloop : NUpleSimplicialSpace.{u} 2 :=
  catDoubleNerve juxtapositionCat.{u} ⋙ discrete

/-- A string of arrows of strings, read in the second direction as a string of families. -/
def stringsToFamilies (a : ℕ) (b : SimplexCategoryᵒᵖ)
    (s : ComposableArrows (juxtapositionCat.{u}.obj b) a) :
    ComposableArrows (Fin a → PartialBij.{u}) b.unop.len :=
  Functor.pi' fun i => JuxtapositionRow.string (s.map' i (i + 1))

/-- A string of families, read as a string of arrows of strings. -/
noncomputable def familiesToStrings (a : ℕ) (b : SimplexCategoryᵒᵖ)
    (c : ComposableArrows (Fin a → PartialBij.{u}) b.unop.len) :
    ComposableArrows (juxtapositionCat.{u}.obj b) a :=
  ComposableArrows.mkOfObjOfMapSucc (C := JuxtapositionRow.{u} b.unop) (fun _ => ⟨⟩)
    fun i => c ⋙ Pi.eval (fun _ => PartialBij.{u}) i

/-- The columns of the delooping are the nerves of the categories of families of partial
bijections. -/
noncomputable def juxtapositionColumnIso (a : ℕ) :
    catColumn juxtapositionCat.{u} a ≅ nerve (Fin a → PartialBij.{u}) :=
  NatIso.ofComponents (fun b => Equiv.toIso
    { toFun := stringsToFamilies a b
      invFun := familiesToStrings a b
      left_inv := fun s => by
        refine ComposableArrows.ext (fun i => rfl) fun i hi => ?_
        refine (ComposableArrows.mkOfObjOfMapSucc_map_succ (C := JuxtapositionRow.{u} b.unop)
          (fun _ => ⟨⟩) _ i hi).trans ?_
        have key : ∀ g : (⟨⟩ : JuxtapositionRow.{u} b.unop) ⟶ ⟨⟩, g = 𝟙 _ ≫ g ≫ 𝟙 _ :=
          fun g => by rw [Category.id_comp, Category.comp_id]
        exact key _
      right_inv := fun c => by
        have h : ∀ i : Fin a, (familiesToStrings a b c).map' i (i + 1) =
            c ⋙ Pi.eval (fun _ => PartialBij.{u}) i := fun i =>
          ComposableArrows.mkOfObjOfMapSucc_map_succ (C := JuxtapositionRow.{u} b.unop)
            (fun _ => ⟨⟩) _ i.1 i.2
        refine CategoryTheory.Functor.hext (fun t => funext fun i => ?_) fun t t' g => ?_
        · exact congrArg (fun r : ComposableArrows PartialBij.{u} b.unop.len => r.obj t) (h i)
        · refine Function.hfunext rfl fun i i' hi => ?_
          obtain rfl := eq_of_heq hi
          exact CategoryTheory.Functor.hcongr_hom (h i) g })
    fun _ => rfl

/-- The delooping of monotone partial bijections is an `(∞, 2)`-category. -/
theorem isCompleteNFoldSegal_juxtapositionDeloop :
    IsCompleteNFoldSegal juxtapositionDeloop.{u} := by
  refine isCompleteNFoldSegal_catDoubleNerve (fun b x y f hf => ?_) (fun b => ?_)
    (fun a => Fin a → PartialBij.{u}) (fun a x y f hf => ?_) juxtapositionColumnIso
  · exact @JuxtapositionRow.eq_eqToHom_of_isIso b.unop _ _ f hf
  · exact ⟨fun _ _ _ => rfl, fun x => ⟨⟨⟩, rfl⟩⟩
  · have h : ∀ i, ∃ h : x i = y i, f i = eqToHom h := fun i =>
      @PartialBij.eq_eqToHom_of_isIso _ _ (f i)
        (inferInstanceAs (IsIso ((Pi.eval (fun _ : Fin a => PartialBij.{u}) i).map f)))
    obtain rfl : x = y := funext fun i => (h i).1
    exact ⟨rfl, funext fun i => (h i).2⟩

/-- The arrow `1` of the delooping, as a string of shape `0`. -/
noncomputable def oneString : ComposableArrows PartialBij.{u} 0 :=
  ComposableArrows.mk₀ ⟨1⟩

/-- The arrow `1` of the delooping. -/
noncomputable def oneArrow : (⟨⟩ : JuxtapositionRow.{u} ⦋0⦌) ⟶ ⟨⟩ := oneString.{u}

/-- The arrow `1` of the delooping, as an edge. -/
noncomputable def oneEdge : (juxtapositionDeloop.{u}.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex
    1)))) _⦋0⦌ :=
  ComposableArrows.mk₁ oneArrow

/-- The arrow `1` is no identity and no idempotent. -/
theorem oneArrow_ne : oneArrow.{u} ≠ 𝟙 _ ∧ oneArrow.{u} ≫ oneArrow ≠ oneArrow :=
  ⟨fun h => absurd (congrArg (fun s : ComposableArrows PartialBij.{u} 0 => (s.obj 0).size) h)
    (show (1 : ℕ) ≠ 0 by decide),
   fun h => absurd (congrArg (fun s : ComposableArrows PartialBij.{u} 0 => (s.obj 0).size) h)
    (show (2 : ℕ) ≠ 1 by decide)⟩

end FurtherTheory.Condensation
