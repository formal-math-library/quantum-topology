import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.OrderSpaceComplete

/-!
# The double nerve of a simplicial category

A simplicial category `T` has a double nerve, the 2-uple simplicial set whose elements at `(a, b)`
are the strings of `a` arrows of the category at `b`.  With discrete levels it is a complete
2-fold Segal space as soon as the categories at every `b` have no isomorphisms but identities,
their objects do not depend on `b`, and the strings of each length form, in the second
direction, the nerve of a category without isomorphisms but identities.  The 2-categories with
these properties are so seen as `(∞, 2)`-categories.

## Main definitions

* `FurtherTheory.Condensation.catDoubleNerve T`: the double nerve.

## Main results

* `FurtherTheory.Condensation.isCompleteNFoldSegal_catDoubleNerve`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.Condensation

variable (T : SimplexCategoryᵒᵖ ⥤ Cat.{u, u})

/-- The double nerve of a simplicial category. -/
def catDoubleNerve : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj k := ComposableArrows (T.obj (op (k.unop 1))) (k.unop 0).len
  map {_ _} f := ↾fun s =>
    (SimplexCategory.toCat.map (f.unop 0)).toFunctor ⋙ s ⋙ (T.map (f.unop 1).op).toFunctor
  map_id k := by
    ext s
    change _ ⋙ s ⋙ (T.map (𝟙 _)).toFunctor = s
    rw [T.map_id]
    rfl
  map_comp {k l m} f g := by
    ext s
    change _ ⋙ s ⋙ (T.map ((f.unop 1).op ≫ (g.unop 1).op)).toFunctor = _
    rw [T.map_comp]
    rfl

/-- The strings of length `a` as a simplicial set in the second direction. -/
def catColumn (a : ℕ) : SSet.{u} where
  obj b := ComposableArrows (T.obj b) a
  map θ := ↾fun s => s ⋙ (T.map θ).toFunctor
  map_id b := by
    ext s
    change s ⋙ (T.map (𝟙 b)).toFunctor = s
    rw [T.map_id]
    rfl
  map_comp θ θ' := by
    ext s
    change s ⋙ (T.map (θ ≫ θ')).toFunctor = _
    rw [T.map_comp]
    rfl

/-- A slice of the double nerve in the first direction is the nerve of the category at the second
index. -/
def catRowIso (k : Fin 2 → SimplexCategory) :
    (sliceFunctor 0 k).op ⋙ catDoubleNerve T ≅ nerve (T.obj (op (k 1))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} θ => by
    ext s
    change _ ⋙ s ⋙ (T.map (𝟙 (op (k 1)))).toFunctor = _
    rw [T.map_id]
    rfl

/-- A slice of the double nerve in the second direction is a column. -/
def catColumnIso (k : Fin 2 → SimplexCategory) :
    (sliceFunctor 1 k).op ⋙ catDoubleNerve T ≅ catColumn T (k 0).len :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} θ => by
    ext s
    rfl

variable {T}

/-- The double nerve is a complete 2-fold Segal space when the categories at each level have no
isomorphisms but identities, their objects do not depend on the level, and the columns are
nerves of categories without isomorphisms but identities. -/
theorem isCompleteNFoldSegal_catDoubleNerve
    (hT : ∀ (b : SimplexCategoryᵒᵖ) (x y : T.obj b) (f : x ⟶ y),
      IsIso f → ∃ h : x = y, f = eqToHom h)
    (hobj : ∀ b : SimplexCategory,
      Function.Bijective (T.map ((SimplexCategory.const b ⦋0⦌ 0).op)).toFunctor.obj)
    (D : ℕ → Type u) [∀ a, Category.{u} (D a)]
    (hD : ∀ a (x y : D a) (f : x ⟶ y), IsIso f → ∃ h : x = y, f = eqToHom h)
    (e : ∀ a, catColumn T a ≅ nerve (D a)) :
    IsCompleteNFoldSegal (catDoubleNerve T ⋙ discrete) := by
  have hcol : ∀ k : Fin 2 → SimplexCategory,
      SSet.IsStrictSegal ((sliceFunctor 1 k).op ⋙ catDoubleNerve T) ∧
        IsCompleteSegalSpace (((sliceFunctor 1 k).op ⋙ catDoubleNerve T) ⋙ discrete) := fun k => by
    have h := IsCompleteSegalSpace.of_iso
      (Functor.isoWhiskerRight (catColumnIso T k ≪≫ e _).symm discrete)
      ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2 (hD _))
    exact ⟨(isSegalSpace_comp_discrete_iff_isStrictSegal _).1 h.1, h⟩
  have hrow : ∀ k : Fin 2 → SimplexCategory,
      SSet.IsStrictSegal ((sliceFunctor 0 k).op ⋙ catDoubleNerve T) ∧
        IsCompleteSegalSpace (((sliceFunctor 0 k).op ⋙ catDoubleNerve T) ⋙ discrete) := fun k => by
    have h := IsCompleteSegalSpace.of_iso
      (Functor.isoWhiskerRight (catRowIso T k).symm discrete)
      ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2 (hT _))
    exact ⟨(isSegalSpace_comp_discrete_iff_isStrictSegal _).1 h.1, h⟩
  refine ⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩,
    fun _ => discrete_kanComplex _, fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun k => ?_⟩
  · fin_cases i
    · exact (hrow k).1
    · exact (hcol k).1
  · fin_cases i
    · -- strings of length zero are objects
      have hb := hobj (l 1)
      constructor
      · intro s t h
        refine ComposableArrows.ext₀ (hb.1 ?_)
        exact congrArg (fun u : ComposableArrows _ 0 => u.obj 0) h
      · intro t
        obtain ⟨x, hx⟩ := hb.2 (ComposableArrows.left t)
        exact ⟨ComposableArrows.mk₀ x, ComposableArrows.ext₀ hx⟩
    · refine Function.bijective_iff_has_inverse.2 ⟨id, fun s => ?_, fun s => ?_⟩ <;>
      · change _ ⋙ s ⋙ (T.map (𝟙 _)).toFunctor = s
        rw [T.map_id]
        rfl
  · fin_cases i
    · exact (hrow _).2
    · exact (hcol _).2

end FurtherTheory.Condensation
