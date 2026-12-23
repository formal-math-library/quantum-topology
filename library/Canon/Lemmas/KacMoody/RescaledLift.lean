/-
Rescaled diagrams of the category `B` on upward strands.
-/
import Canon.Lemmas.KacMoody.HalfLift
import Canon.Lemmas.KacMoody.HalfRescale
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Rescaled diagrams of quiver Hecke algebras as diagrams of upward strands

A diagram of Rouquier's category `B` can be drawn on upward strands in the 2-categories with
weights, and its dots and crossings can be multiplied by units that respect the relations. Together
this gives a linear functor on full subcategories of `B`, such as the quiver Hecke algebras `R(ν)`.

## Main definitions

* `KacMoody.B.rescaledUp`: the functor.

## Main results

* `KacMoody.B.rescaledUpHom₂_dot`, `KacMoody.B.rescaledUpHom₂_cross`: its values at the dots and
  the crossings.
-/

universe u v w w'

open CategoryTheory PresentedBicategory

namespace KacMoody.B

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {a : I → kˣ} {b : I → I → kˣ} {P Q : I → I → MvPolynomial (Fin 2) k}
  (hPQ : Rescaling (HalfGen.unit a b) (fun (_ : Unit) x y => halfRel k P x y)
    fun _ x y => halfRel k Q x y)
  (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) {lam mu : X}
  {S : ObjectProperty (obj k P ⟶ obj k P)} (hS : ∀ f, S f → wordAct (act α) (upWord f.1) lam = mu)

/-- The map that draws the arrows of `B` between two words on upward strands, over the base weight
`lam`, and multiplies them by the units of their dots and crossings. -/
def rescaledUpHom₂ (lam : X) (x y : List I) :
    Hom₂ k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
        (fun _ x y => halfRel k P x y) () x y →ₗ[k]
      Hom₂ k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam (upWord x) (upWord y) :=
  upHom₂ hQ0 hQs hR lam x y ∘ₗ hPQ.homMap () x y

/-- The functor that draws the diagrams of `B` on upward strands, over the base weight `lam`, and
multiplies them by the units of their dots and crossings. -/
def rescaledUp : S.FullSubcategory ⥤
    ((mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
      mk mu) where
  obj f := homMk (upWord f.obj.1) (hS f.obj f.property)
  map {f g} d := rescaledUpHom₂ hPQ hQ0 hQs hR lam f.obj.1 g.obj.1 d.hom
  map_id f := Hom₂.mk_congr (map_one ((halfUp k α lam).comp (rescale (HalfGen.unit a b))))
  map_comp {f g h} d e := by
    obtain ⟨m, hm, hd⟩ := exists_cell d.hom
    obtain ⟨n, hn, he⟩ := exists_cell e.hom
    rw [ObjectProperty.FullSubcategory.comp_hom, hd, he]
    exact Hom₂.mk_congr (map_mul ((halfUp k α lam).comp (rescale (HalfGen.unit a b))) m n)

instance : (rescaledUp (regEx := regEx) (domEx := domEx) (codEx := codEx) hPQ hQ0 hQs hR
    hS).Additive where
  map_add {f g d e} := map_add (rescaledUpHom₂ hPQ hQ0 hQs hR lam f.obj.1 g.obj.1) d.hom e.hom

instance : (rescaledUp (regEx := regEx) (domEx := domEx) (codEx := codEx) hPQ hQ0 hQs hR
    hS).Linear k where
  map_smul {f g} d r := map_smul (rescaledUpHom₂ hPQ hQ0 hQs hR lam f.obj.1 g.obj.1) r d.hom

/-- The value at the class of a combination of diagrams. -/
theorem rescaledUpHom₂_mk {x y : List I} {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y) :
    rescaledUpHom₂ (regEx := regEx) (domEx := domEx) (codEx := codEx) hPQ hQ0 hQs hR lam x y
        (Hom₂.mk _ m hm) =
      Hom₂.mk R (halfUp k α lam (rescale (HalfGen.unit a b) m))
        (halfUp_mem_cells lam (rescale_mem_cells _ hm)) :=
  rfl

open Bicategory

/-- The value at a dot. -/
theorem rescaledUpHom₂_dot (u : List I) (s : I) (v : List I) :
    rescaledUpHom₂ (regEx := regEx) (domEx := domEx) (codEx := codEx) hPQ hQ0 hQs hR lam
        (u ++ [s] ++ v) (u ++ [s] ++ v) (word k P v ◁ dot k P s ▷ word k P u :) =
      Hom₂.mk R ((a s : k) • gen k α lam (upWord u) (Gen.dot s) (upWord v))
        (Submodule.smul_mem _ _ (by
          simpa using gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
            (codEx := codEx) lam (upWord u) s (upWord v))) :=
  Hom₂.mk_congr (show halfUp k α lam (rescale (HalfGen.unit a b)
      (whisk k [] v (whisk k u [] (halfDot k [] s [])))) = _ by
    simp [rescale_whisk, halfUp_whisk, rescale_halfDot, gen])

/-- The value at a crossing. -/
theorem rescaledUpHom₂_cross (u : List I) (s t : I) (v : List I) :
    rescaledUpHom₂ (regEx := regEx) (domEx := domEx) (codEx := codEx) hPQ hQ0 hQs hR lam
        (u ++ [s, t] ++ v) (u ++ [t, s] ++ v) (word k P v ◁ cross k P s t ▷ word k P u :) =
      Hom₂.mk R ((b s t : k) • gen k α lam (upWord u) (Gen.cross s t) (upWord v))
        (Submodule.smul_mem _ _ (by
          simpa using gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
            (codEx := codEx) lam (upWord u) s t (upWord v))) :=
  Hom₂.mk_congr (show halfUp k α lam (rescale (HalfGen.unit a b)
      (whisk k [] v (whisk k u [] (halfCross k [] s t [])))) = _ by
    simp [rescale_whisk, halfUp_whisk, rescale_halfCross, gen])

end KacMoody.B
