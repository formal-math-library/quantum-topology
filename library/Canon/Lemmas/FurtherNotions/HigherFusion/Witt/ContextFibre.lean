import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ForgetIdentification

/-!
# The simplicial category `Witt(sVect)` is the fibre of the Müger centre

The 4-groupoid `Witt(E)` of a symmetric multifusion category `E` is the fibre at `E` of the Müger
centre on the 4-groupoid of objects of the Morita 4-category of braided multifusion categories.  The
space that the simplicial category `WittContext k` presents, the realisation of the classifying
spaces of its categories of simplices, is this fibre at super vector spaces.

## Main definitions

* `FurtherNotions.MugerFibre.RealisationMap X C`: the maps up to homotopy from the realisation of a
  simplicial category `X` to the classifying space of a category `C`.
* `FurtherNotions.MugerFibre.IsHomotopyFibre f c W`: the simplicial category `W` presents the homotopy
  fibre of `f` at `c`.
* `FurtherNotions.MugerFibre.moritaObjects.mugerCentre k`: the Müger centre.

## Main results

* `HigherFusion.WittContext.isHomotopyPullback_moritaObjects`, and in short
  `HigherFusion.WittContext.isMugerFibre`: `WittContext` presents the homotopy fibre of the Müger
  centre at super vector spaces.
* `FurtherNotions.MugerFibre.IsHomotopyFibre.exists_isWeakEquivalence`: what presents a homotopy fibre is
  unique up to weak equivalence.
-/

open CategoryTheory Opposite HigherCat HigherFusion
open CobordismProgram.Bisimplicial (diag)

namespace FurtherNotions.MugerFibre

/-- The maps, up to homotopy, from the realisation of a simplicial category `X` to the classifying
space of a category `C`: such a map is defined on a space weakly equivalent to the realisation. -/
structure RealisationMap (X : SimplicialCat.{1, 2}) (C : Type 2) [Category.{1} C] where
  /-- The space. -/
  source : SSet.{2}
  /-- The map to the realisation. -/
  toRealisation : source ⟶ diag.obj (X ⋙ nerveFunctor)
  /-- It is a weak equivalence. -/
  isWeakEquivalence : IsWeakEquivalence toRealisation
  /-- The map to the classifying space. -/
  toNerve : source ⟶ nerve C

variable {X W W' : SimplicialCat.{1, 2}} {C : Type 2} [Category.{1} C]

/-- The simplicial category `W` presents the homotopy fibre of `f` at the object `c`. -/
def IsHomotopyFibre (f : RealisationMap X C) (c : C) (W : SimplicialCat.{1, 2}) : Prop :=
  ∃ p : diag.obj (W ⋙ nerveFunctor) ⟶ f.source,
    IsHomotopyPullback (SSet.stdSimplex.isTerminalObj₀.from _) p (objectPoint c) f.toNerve

/-- Simplicial categories that present the same homotopy fibre have weakly equivalent
realisations. -/
theorem IsHomotopyFibre.exists_isWeakEquivalence {f : RealisationMap X C} {c : C}
    (h : IsHomotopyFibre f c W) (h' : IsHomotopyFibre f c W') :
    ∃ (Z : SSet.{2}) (p : diag.obj (W ⋙ nerveFunctor) ⟶ Z)
      (q : diag.obj (W' ⋙ nerveFunctor) ⟶ Z), IsWeakEquivalence p ∧ IsWeakEquivalence q := by
  obtain ⟨p, w, X, Y, Z, α, β, γ, f, g, w₁, hX, hY, hZ, hα, hβ, hγ, hf, hg, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  have w₂ : (SSet.stdSimplex.isTerminalObj₀.from _ ≫ α) ≫ f = (q ≫ β) ≫ g := by
    rw [Category.assoc, Category.assoc, ← hf, ← hg, ← Category.assoc, hq.w, Category.assoc]
  exact ⟨_, _, _, hp, (isHomotopyPullback_iff_of_replacement hq.w hα hβ hγ hf hg w₂).1 hq⟩

/-- **The Müger centre** on the 4-groupoid of objects of the Morita 4-category `Mor_2^ss`.  It is
defined on the space of objects with an identification of their Müger centre. -/
def moritaObjects.mugerCentre (k : Type 1) [Field k] :
    RealisationMap (moritaObjects.{1, 1} k) (SymmetricMultifusion k)ᵒᵖ where
  source := moritaSpace k
  toRealisation := toSimplexSpace k
  isWeakEquivalence := isWeakEquivalence_toSimplexSpace k
  toNerve := MugerFibre.mugerCentre k

end FurtherNotions.MugerFibre

namespace HigherFusion.WittContext

open FurtherNotions.MugerFibre

variable (k : Type 1) [Field k]

/-- **The 4-groupoid `Witt(sVect)` is the homotopy fibre at `sVect` of the Müger centre** on the
4-groupoid of braided multifusion categories and Witt equivalences. -/
theorem isHomotopyPullback_mugerCentre : IsHomotopyPullback
    (SSet.stdSimplex.isTerminalObj₀.from (diag.obj (WittContext.{1, 1} k ⋙ nerveFunctor)))
    (wittToMorita k) (objectPoint (op (superVec k))) (mugerCentre k) :=
  isHomotopyPullback_witt k

/-- **The 4-groupoid `Witt(sVect)` is the homotopy fibre at `sVect` of the Müger centre on the
4-groupoid of objects of the Morita 4-category `Mor_2^ss`**.  The Müger centre is defined on
`moritaSpace k`, the objects with an identification of their Müger centre, which is weakly
equivalent to the 4-groupoid of objects. -/
theorem isHomotopyPullback_moritaObjects :
    IsWeakEquivalence (toSimplexSpace k :
      moritaSpace k ⟶ diag.obj (moritaObjects.{1, 1} k ⋙ nerveFunctor)) ∧
    IsHomotopyPullback
      (SSet.stdSimplex.isTerminalObj₀.from (diag.obj (WittContext.{1, 1} k ⋙ nerveFunctor)))
      (wittToMorita k) (objectPoint (op (superVec k))) (mugerCentre k) :=
  ⟨isWeakEquivalence_toSimplexSpace k, isHomotopyPullback_mugerCentre k⟩

/-- `WittContext` presents the homotopy fibre at `sVect` of the Müger centre on the 4-groupoid of
objects of the Morita 4-category, so it has the realisation of any other simplicial category that
does. -/
theorem isMugerFibre :
    IsHomotopyFibre (moritaObjects.mugerCentre k) (op (superVec k)) (WittContext k) :=
  ⟨wittToMorita k, isHomotopyPullback_mugerCentre k⟩

end HigherFusion.WittContext
