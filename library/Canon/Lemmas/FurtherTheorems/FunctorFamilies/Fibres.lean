import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Restriction
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FibreSections

/-!
# The fibres of a family of functors

Let `t : T ⟶ S` be a map of simplicial sets.  The functors from its fibres to `E` form a family over
`S`, whose fibre over a vertex `s` is the simplicial set of functors from the fibre of `t` over `s`.
Restriction along a map over `S` is precomposition there.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13.

## Main definitions and results

* `FurtherTheorems.FunctorFamilies.functorsIso`: the fibres of the family.
* `FurtherTheorems.FunctorFamilies.fibreMap_restrict_toFunctors`: restriction on the fibres.
* `FurtherTheorems.FunctorFamilies.members`: the members whose functors lie in given classes.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.FunctorFamilies

open SatakeTheory SatakeTheory.SectionFamily FurtherNotions.SectionsAlong FurtherNotions.InvertingSections


variable {S T T' E K : SSet.{u}} {t : T ⟶ S} {t' : T' ⟶ S} {u : T' ⟶ T}

/-- The functors from a fibre that the members of the family over a vertex are. -/
def toFunctors (t : T ⟶ S) (E : SSet.{u}) (s : S _⦋0⦌) :
    (fibre (proj t (snd E T)) s : SSet.{u}) ⟶ (ihom (fibre t s : SSet.{u})).obj E :=
  curry ((β_ _ _).hom ≫ fibreEval t (snd E T) s ≫ fst E T)

/-- The values of the functors from a fibre, on the fibre product. -/
def functorPairs (t : T ⟶ S) (E : SSet.{u}) (s : S _⦋0⦌) :
    (matchedPairs (SSet.const s : (ihom (fibre t s : SSet.{u})).obj E ⟶ S) t : SSet.{u}) ⟶ E ⊗ T :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (Subcomplex.lift ((matchedPairs _ _).ι ≫ snd _ _)
      (range_le_fibre _ _ _
        (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.symm)))
      ((matchedPairs _ _).ι ≫ fst _ _) ≫ uncurry (𝟙 _))
    ((matchedPairs _ _).ι ≫ snd _ _)

/-- The functors from a fibre as members of the family over a vertex. -/
def ofFunctors (t : T ⟶ S) (E : SSet.{u}) (s : S _⦋0⦌) :
    (ihom (fibre t s : SSet.{u})).obj E ⟶ (fibre (proj t (snd E T)) s : SSet.{u}) :=
  Subcomplex.lift (SectionFamily.lift (functorPairs t E s) (lift_snd _ _))
    (range_le_fibre _ _ _ rfl)

/-- Their values. -/
theorem ofFunctors_fibreEval (s : S _⦋0⦌) :
    ofFunctors t E s ▷ _ ≫ fibreEval t (snd E T) s =
      CartesianMonoidalCategory.lift ((β_ _ _).hom ≫ uncurry (𝟙 _)) (snd _ _ ≫ (fibre t s).ι) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨z, k⟩ => ?_
  have hk : t.app n k.1 = (SSet.const s : (fibre t s : SSet.{u}) ⟶ S).app n k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp t s) n) k
  exact eval_lift (functorPairs t E s) (lift_snd _ _) z k.1 hk hk.symm

/-- **The family over a vertex consists of the functors from the fibre.** -/
def functorsIso (t : T ⟶ S) (E : SSet.{u}) (s : S _⦋0⦌) :
    (fibre (proj t (snd E T)) s : SSet.{u}) ≅ (ihom (fibre t s : SSet.{u})).obj E where
  hom := toFunctors t E s
  inv := ofFunctors t E s
  hom_inv_id := by
    refine hom_ext_fibreEval ?_
    rw [comp_whiskerRight, Category.assoc, ofFunctors_fibreEval, id_whiskerRight, Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← Category.assoc, BraidedCategory.braiding_naturality_left,
        Category.assoc, ← MonoidalClosed.uncurry_natural_left, Category.comp_id, toFunctors,
        MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
        Category.id_comp]
    · rw [Category.assoc, lift_snd, whiskerRight_snd_assoc, fibreEval_comp]
  inv_hom_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [toFunctors, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry,
      ← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
      ← Category.assoc (ofFunctors t E s ▷ _), ofFunctors_fibreEval, lift_fst, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp]

/-- Restriction along a map over the base is, over a vertex, precomposition with the map of the
fibres. -/
theorem fibreMap_restrict_toFunctors (hu : u ≫ t = t') (s : S _⦋0⦌) :
    fibreMap (restrict hu E) (restrict_proj hu) s ≫ toFunctors t' E s =
      toFunctors t E s ≫ (pre (fibreMap u hu s)).app E := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app, toFunctors, toFunctors,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨y, x⟩ => ?_
  have h : t.app n (u.app n y.1) = (proj t (snd E T)).app n x.1 := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp t s) n)
      ((fibreMap u hu s).app n y)
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibre_ι_comp (proj t (snd E T)) s) n) x
    exact h₁.trans h₂.symm
  exact congrArg Prod.fst (eval_restrict hu x.1 y.1
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hu n) y.1).symm.trans h) h)

/-- The members of the family whose functors lie in a class of functors on the fibres. -/
def members (t : T ⟶ S) (E : SSet.{u})
    (P : ∀ s : S _⦋0⦌, Set (((ihom (fibre t s : SSet.{u})).obj E) _⦋0⦌)) :
    Set ((sectionFamily t (snd E T)) _⦋0⦌) :=
  {x | ∀ s (h : x ∈ (fibre (proj t (snd E T)) s).obj (op ⦋0⦌)),
    (toFunctors t E s).app _ ⟨x, h⟩ ∈ P s}

variable {P : ∀ s : S _⦋0⦌, Set (((ihom (fibre t s : SSet.{u})).obj E) _⦋0⦌)}

theorem mem_members_iff {s : S _⦋0⦌} (x : (fibre (proj t (snd E T)) s : SSet.{u}) _⦋0⦌) :
    x.1 ∈ members t E P ↔ (toFunctors t E s).app _ x ∈ P s := by
  refine ⟨fun h => h s x.2, fun h s' h' => ?_⟩
  obtain rfl : s = s' := ((vertex_mem_fibre_iff _ _ _).1 x.2).symm.trans
    ((vertex_mem_fibre_iff _ _ _).1 h')
  exact h

end FurtherTheorems.FunctorFamilies
