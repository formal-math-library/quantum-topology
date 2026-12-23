/-
The category of relative 2-handlebodies up to 2-equivalence is that of admissible Kirby tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Erased
import Canon.Lemmas.FurtherNotions.KirbyAssembly.SlidOff
import Canon.Lemmas.FurtherNotions.KirbyAssembly.StackValue
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Turned
import Canon.Lemmas.FurtherNotions.KirbyPair.PairValue
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideInvariance
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.HandleMoves

/-!
# Relative 2-handlebodies and admissible Kirby tangles

Every relative 2-handlebody has a Kirby tangle.  Two relative 2-handlebodies have the same one
exactly when they are 2-equivalent, and the Kirby tangle of a stack is the composite.  So relative
2-handlebodies up to 2-equivalence, composed by stacking, form a category, and this category is
equivalent to `Kirby.HandlebodyCat`.

## Main definitions

* `FurtherNotions.RelativeHandlebody.kirbyTangle`: the Kirby tangle of a relative 2-handlebody.
* `FurtherNotions.RelativeHandlebody.handlebodyEquivalence`: the equivalence of categories.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.TwoEquivalent.hasVal`: 2-equivalent relative
  2-handlebodies have the same value.
* `FurtherNotions.RelativeHandlebody.isKirbyValue_kirbyTangle`: the Kirby tangles present the relative
  2-handlebodies up to 2-equivalence.
* `FurtherNotions.RelativeHandlebody.kirbyTangle_eq_of_realises`: the Kirby tangle of a picture.
* `FurtherNotions.RelativeHandlebody.Genus.homMk_eq_homMk_iff_eqvGen`: relative 2-handlebodies give one
  morphism exactly when isotopies, cancelling pairs and handle slides join them.
-/

open CategoryTheory Kirby Kirby.KirbyTangleCat MonoidalCategory
open FurtherNotions.KirbyHandles FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t : ℕ}

/-- **2-equivalent relative 2-handlebodies have the same value.** -/
theorem Handlebody.TwoEquivalent.hasVal {W W' : Handlebody s t} (h : W.TwoEquivalent W')
    (a : Combination s t) : W.HasVal a ↔ W'.HasVal a :=
  h.hasVal_iff (fun W => W.existsUnique_hasVal) (fun h ha => h.hasVal ha) (fun h ha => h.hasVal ha)
    a

/-- The values of relative 2-handlebodies present them by Kirby tangles. -/
theorem exists_value : ∃ value : ∀ {s t : ℕ}, Handlebody s t →
    (KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩), IsKirbyValue value ∧
      ∀ {s t : ℕ} (W : Handlebody s t), W.HasVal ((linear kirbyRings _).of (value W)) :=
  exists_isKirbyValue (fun W => W.existsUnique_hasVal) (fun h => h.hasVal)
    (fun hf hg => Handlebody.hasVal_stack (fun h => h.hasVal) hf hg)
    (NormalForm.alike_of_step NormalForm.alike_push NormalForm.alike_turn NormalForm.alike_passLeft
      NormalForm.alike_passRight NormalForm.alike_erase NormalForm.alike_slideOff
      NormalForm.alike_exchange)
    NormalForm.exists_realises_hasVal Handlebody.exists_realises_twoEquivalent

/-- The Kirby tangle of a relative 2-handlebody. -/
def kirbyTangle (W : Handlebody s t) : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩ :=
  exists_value.choose W

/-- The Kirby tangle of a relative 2-handlebody is its value. -/
theorem hasVal_iff_kirbyTangle (W : Handlebody s t) (a : Combination s t) :
    W.HasVal a ↔ a = (linear kirbyRings _).of (kirbyTangle W) := by
  have h := exists_value.choose_spec.2 W
  exact ⟨fun ha => W.existsUnique_hasVal.unique ha h, fun ha => ha ▸ h⟩

/-- **The Kirby tangles present the relative 2-handlebodies up to 2-equivalence.** -/
theorem isKirbyValue_kirbyTangle : IsKirbyValue kirbyTangle :=
  exists_value.choose_spec.1

/-- A Kirby tangle in normal form presents the relative 2-handlebodies that it realises. -/
theorem kirbyTangle_eq_of_realises {x : NormalForm (2 * s) (2 * t)} {W : Handlebody s t}
    (h : x.Realises W) : kirbyTangle W = idClass s ≫ x.toHom ≫ idClass t := by
  obtain ⟨V, hV, hv⟩ := x.exists_realises_hasVal
  rw [(isKirbyValue_kirbyTangle.eq_iff W V).2 (h.twoEquivalent hV)]
  exact linear_of_injective ((hasVal_iff_kirbyTangle V _).1 hv).symm

/-- **The category of relative 2-handlebodies up to 2-equivalence**, composed by stacking. -/
instance : Category Genus :=
  isKirbyValue_kirbyTangle.category

namespace Genus

variable {s t u : Genus}

/-- The morphism given by a relative 2-handlebody. -/
def homMk (W : Handlebody s.handles t.handles) : s ⟶ t :=
  HandlebodyClass.mk W

/-- Two relative 2-handlebodies give one morphism exactly when they are 2-equivalent. -/
theorem homMk_eq_homMk_iff {W W' : Handlebody s.handles t.handles} :
    homMk W = homMk W' ↔ W.TwoEquivalent W' :=
  HandlebodyClass.mk_eq_mk_iff

/-- Two relative 2-handlebodies give one morphism exactly when isotopies, cancelling pairs, and
slides of 1-handles and 2-handles lead from one to the other. -/
theorem homMk_eq_homMk_iff_eqvGen {W W' : Handlebody s.handles t.handles} :
    homMk W = homMk W' ↔ Relation.EqvGen (fun W W' => W.IsIsotopic W' ∨ W.IsCancellingPair W' ∨
      W.IsOneHandleSlide W' ∨ W.IsSlide W') W W' :=
  homMk_eq_homMk_iff.trans Handlebody.eqvGen_handleMoves_iff.symm

/-- Every morphism is given by a relative 2-handlebody. -/
theorem surjective_homMk : Function.Surjective (homMk : Handlebody s.handles t.handles → (s ⟶ t)) :=
  Quot.mk_surjective

/-- Morphisms are composed by stacking. -/
theorem homMk_comp_homMk (W : Handlebody s.handles t.handles)
    (W' : Handlebody t.handles u.handles) : homMk W ≫ homMk W' = homMk (W.stack W') :=
  rfl

/-- The identities are given by the cylinders. -/
theorem homMk_cylinder : homMk (.cylinder s.handles) = 𝟙 s :=
  rfl

end Genus

/-- **The category of relative 2-handlebodies up to 2-equivalence is equivalent to that of
admissible Kirby tangles.** -/
def handlebodyEquivalence : Genus ≌ HandlebodyCat :=
  have := isKirbyValue_kirbyTangle.isEquivalence_functor
  isKirbyValue_kirbyTangle.functor.asEquivalence

/-- The equivalence takes a relative 2-handlebody to its Kirby tangle. -/
theorem tangle_handlebodyEquivalence_map {s t : Genus} (W : Handlebody s.handles t.handles) :
    HandlebodyCat.tangle (handlebodyEquivalence.functor.map (Genus.homMk W)) = kirbyTangle W :=
  rfl

end FurtherNotions.RelativeHandlebody

end
