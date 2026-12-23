import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Canon.Lemmas.InfinityCat.Operators.Operations

/-!
# Arrows out of a tuple, from the arrows out of its tensor product

Let `R` be a map of categories of operators, `x` a tuple and `b` an object over `{*, 1}`.  If the
map is bijective on arrows into `b` out of the ends of the universal arrows from `x` over a pointed
map `ψ` into one point, then it is bijective on the arrows over `ψ` from `x` to `b`: each of them
factors uniquely through a universal one, and `R` preserves those.

See more: Lurie, *Higher algebra*, Section 2.1.3.

## Main results

* `InfinityCat.Operators.existsUnique_lift_of_colourFunctor`
-/

universe w u u' v v'

open CategoryTheory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {Q : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P : E' ⥤ FinPtd.{w}}

/-- **Bijectivity on arrows over a map into one point, from bijectivity on objects over
`{*, 1}`.** -/
theorem existsUnique_lift_of_colourFunctor (hQ : IsOperatorCategory Q) (hP : IsOperatorCategory P)
    (R : OperatorMap Q P) {x b : E} {c : FinPtd.{w}} {ψ : c ⟶ FinPtd.of.{w} 1}
    (hbij : ∀ (hb : Q.obj b = FinPtd.of.{w} 1) (t : Colour Q) (u : x ⟶ t.1),
      IsUniversalArrow Q u → Q.IsHomLift ψ u →
        Function.Bijective ((colourFunctor hQ hP R).map (X := t) (Y := (⟨b, hb⟩ : Colour Q))))
    (g : R.functor.obj x ⟶ R.functor.obj b) (hg : P.IsHomLift ψ g) :
    ∃! r : x ⟶ b, Q.IsHomLift ψ r ∧ R.functor.map r = g := by
  have hx : Q.obj x = c := (R.obj_eq x).symm.trans (IsHomLift.domain_eq P ψ g)
  have hb : Q.obj b = FinPtd.of.{w} 1 := (R.obj_eq b).symm.trans (IsHomLift.codomain_eq P ψ g)
  subst hx
  let W : Colours hQ := (⟨b, hb⟩ : Colour Q)
  obtain ⟨t', u, hu⟩ := hQ.exists_lift x ψ
  have hu' : Q.IsHomLift ψ u := hu.toIsHomLift
  let t : Colour Q := ⟨t', IsHomLift.codomain_eq Q ψ u⟩
  have huv : IsUniversalArrow Q u := isUniversalArrow_of_isStronglyCocartesian hu
  have hRu := R.preservesUniversal u huv
  have hsel : selection (x := R.colour t) (R.op (x := t) u) =
      selection (x := R.colour W) (g : R.functor.obj x ⟶ (R.colour W).1) := by
    rw [selection_op, selection_of_isHomLift (x := t) u hu',
      selection_of_isHomLift (x := R.colour W) g hg]
    simp
  obtain ⟨f, hf⟩ := (hbij hb t u huv hu').2 (desc (y := R.colour W) hRu g hsel)
  have hfg : R.functor.map (u ≫ f.1) = g := by
    rw [R.functor.map_comp]
    exact (congrArg (R.functor.map u ≫ ·) (congrArg Subtype.val hf)).trans
      (fac_desc (y := R.colour W) (hf := hRu) (h := hsel))
  have hlift : Q.IsHomLift ψ (u ≫ f.1) := isHomLift_of_selection (x := W) (u ≫ f.1) rfl (by
    rw [selection_comp_colourHom (x := t) (y := W) u f, selection_of_isHomLift (x := t) u hu'])
  refine ⟨u ≫ f.1, ⟨hlift, hfg⟩, fun r ⟨hr, hrg⟩ => ?_⟩
  have hsel' : selection (x := t) u = selection (x := W) r := by
    rw [selection_of_isHomLift (x := t) u hu', selection_of_isHomLift (x := W) r hr]
  let f' : (t : Colour Q) ⟶ W := desc (y := W) huv r hsel'
  have hf' : u ≫ f'.1 = r := fac_desc (y := W) (hf := huv) (h := hsel')
  have hR : (colourFunctor hQ hP R).map (X := t) (Y := W) f' =
      (colourFunctor hQ hP R).map (X := t) (Y := W) f := by
    refine colourHom_ext (x := R.colour t) (y := R.colour W) hRu ?_
    refine (R.functor.map_comp u f'.1).symm.trans ?_
    rw [hf', hrg, ← hfg, R.functor.map_comp]
    rfl
  rw [← hf', (hbij hb t u huv hu').1 hR]

end Operators

end InfinityCat
