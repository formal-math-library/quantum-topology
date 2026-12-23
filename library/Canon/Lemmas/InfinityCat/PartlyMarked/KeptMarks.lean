/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.PartlyMarked.ModuleFamily
import Canon.Lemmas.InfinityCat.PartlyMarked.PairFamily
import Canon.Lemmas.InfinityCat.SectionKan.FreeFamily

/-!
# The marks that are left

The maps from the finite sets with a base point, with one marked point and with marked points
indexed by `ι` to the sets with some marks, as maps of nerves.  Where the mark `a` is left, it is
the one marked point of a set; so the marks can be renamed in chains of sets with all marks or with
the mark `a` only, and along the homotopy that loses the other marks.

## Main definitions and results

* `InfinityCat.PartlyMarked.fromFin`, `InfinityCat.PartlyMarked.fromMark`,
  `InfinityCat.PartlyMarked.fromMarked`, `InfinityCat.PartlyMarked.keepOnlyHomotopy`
* `InfinityCat.PartlyMarked.onlyMark a`: the renaming of the mark `a`.
* `InfinityCat.PartlyMarked.keptMarks_of_mark`, `InfinityCat.PartlyMarked.keptMarks_of_marked`,
  `InfinityCat.PartlyMarked.keptMarks_of_keepOnly`,
  `InfinityCat.PartlyMarked.keptMarks_of_keepOnly_of_ne`: the renamed marks.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.PartlyMarked

variable {ι : Type}

/-- The sets without marks. -/
def fromFin (ι : Type) : NFin.{u} ⟶ nerve (PartlyMarked.{u} ι) :=
  nerveMap ofPointed

/-- The sets with one mark. -/
def fromMark (a : ι) : NMarked.{u} Unit ⟶ nerve (PartlyMarked.{u} ι) :=
  nerveMap (ofMark a)

/-- The sets with all marks. -/
def fromMarked (ι : Type) : NMarked.{u} ι ⟶ nerve (PartlyMarked.{u} ι) :=
  nerveMap ofMarked

/-- Making marked points the base point, for sets without marks. -/
theorem fromFin_toFin (ι : Type) : fromFin.{u} ι ≫ toFin ι = 𝟙 _ := by
  have e : ofPointed.{u} (ι := ι) ⋙ collapse = 𝟭 _ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => by
      change MarkedPos.elem? (Option.map Sum.inr (f i)) = f i
      cases f i <;> rfl)
  exact congrArg nerveMap e

/-- Making marked points the base point, for sets with one mark. -/
theorem fromMark_toFin (a : ι) : fromMark.{u} a ≫ toFin ι = NMarked.collapse := by
  have e : ofMark.{u} a ⋙ collapse = MarkedFin.collapse :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => by
      change ((f i).relabel _).elem? = (f i).elem?
      rcases f i with _ | _ | _ <;> rfl)
  exact congrArg nerveMap e

/-- Making marked points the base point, for sets with all marks. -/
theorem fromMarked_toFin (ι : Type) : fromMarked.{u} ι ≫ toFin ι = NMarked.collapse :=
  rfl

/-- The mark `a` is the marked point, the others are forgotten. -/
abbrev onlyMark [DecidableEq ι] (a : ι) (b : ι) : Option Unit :=
  if b = a then some () else none

section Kept

variable (φ : ι → Option Unit)

/-- The sets with all marks, as sets in which some marks are left. -/
abbrev withMarks : MarkedFin.{u} ι ⥤ (Keeps.{u} φ).FullSubcategory :=
  (Keeps φ).lift ofMarked fun _ _ _ => Set.mem_univ _

variable {φ} {k : SimplexCategoryᵒᵖ} {y : (nerve (Keeps.{u} φ).FullSubcategory).obj k}

/-- Chains in the sets in which the marks are left are determined by their image. -/
theorem keeps_injective {y' : (nerve (Keeps.{u} φ).FullSubcategory).obj k}
    (h : (nerveMap (Keeps φ).ι).app k y = (nerveMap (Keeps φ).ι).app k y') : y = y' :=
  (isSieve_keeps φ).injective h

/-- If no mark is lost, they are renamed. -/
theorem keptMarks_of_marked {x : (NMarked.{u} ι).obj k}
    (h : (nerveMap (Keeps φ).ι).app k y = (fromMarked ι).app k x) :
    (keptMarks φ).app k y = (NMarked.relabel φ).app k x := by
  obtain rfl : y = (nerveMap (withMarks φ)).app k x := keeps_injective h
  rfl

variable [DecidableEq ι] (a : ι)

/-- The sets with the mark `a`. -/
abbrev keptMark : MarkedFin.{u} Unit ⥤ (Keeps.{u} (onlyMark a)).FullSubcategory :=
  (Keeps (onlyMark a)).lift (ofMark a) fun _ b hb => by
    by_contra h
    exact hb (if_neg h)

/-- The mark `a` is the marked point. -/
theorem keptMark_comp : keptMark.{u} a ⋙ relabel (onlyMark a) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => by
    change ((f i).relabel fun _ => some a).relabel (onlyMark a) = f i
    rcases f i with _ | _ | _
    · rfl
    · change MarkedPos.relabel (onlyMark a) (MarkedPos.marked a) = MarkedPos.marked ()
      exact congrArg (Option.map Sum.inl) (if_pos rfl)
    · rfl)

variable {a} {y : (nerve (Keeps.{u} (onlyMark a)).FullSubcategory).obj k}

/-- The mark that is left is the marked point. -/
theorem keptMarks_of_mark {x : (NMarked.{u} Unit).obj k}
    (h : (nerveMap (Keeps (onlyMark a)).ι).app k y = (fromMark a).app k x) :
    (keptMarks (onlyMark a)).app k y = x := by
  obtain rfl : y = (nerveMap (keptMark a)).app k x := keeps_injective h
  exact congrArg (fun F => (nerveMap F).app k x) (keptMark_comp a)

variable (a) in
/-- All marks but `a` are lost, as a map of sets with the mark `a`. -/
def keptOnly : withMarks.{u} (onlyMark a) ⟶ MarkedFin.relabel (onlyMark a) ⋙ keptMark a where
  app x := ObjectProperty.homMk ((keepOnly a).app x)
  naturality _ _ f := ObjectProperty.hom_ext _ ((keepOnly a).naturality f)

/-- Losing the other marks, as a homotopy. -/
def keepOnlyHomotopy (a : ι) : NMarked.{u} ι ⊗ Δ[1] ⟶ nerve (PartlyMarked.{u} ι) :=
  nerveHomotopy (keepOnly a)

/-- Losing the other marks does not change the marked point. -/
theorem keptMarks_of_keepOnly {x : (NMarked.{u} ι ⊗ Δ[1]).obj k}
    (h : (nerveMap (Keeps (onlyMark a)).ι).app k y = (keepOnlyHomotopy a).app k x) :
    (keptMarks (onlyMark a)).app k y = (NMarked.relabel (onlyMark a)).app k x.1 := by
  have e : nerveHomotopy (keptOnly.{u} a) ≫ nerveMap (Keeps (onlyMark a)).ι =
      keepOnlyHomotopy a := nerveHomotopy_whiskerRight _ _
  obtain rfl : y = (nerveHomotopy (keptOnly a)).app k x :=
    keeps_injective (h.trans (congrArg (fun φ : NMarked.{u} ι ⊗ Δ[1] ⟶ _ => φ.app k x) e.symm))
  have e' : nerveHomotopy (keptOnly.{u} a) ≫ nerveMap (relabel (onlyMark a)) =
      fst _ _ ≫ nerveMap (MarkedFin.relabel (onlyMark a)) :=
    (nerveHomotopy_whiskerRight _ _).trans (SectionKan.nerveHomotopy_of_app_eq
      (congrArg (MarkedFin.relabel.{u} (onlyMark a) ⋙ ·) (keptMark_comp a)).symm _ fun _ => rfl)
  exact congrArg (fun φ : NMarked.{u} ι ⊗ Δ[1] ⟶ _ => φ.app k x) e'

/-- As long as another mark is left, nothing is lost. -/
theorem eq_of_keepOnly {b : ι} (hb : b ≠ a)
    {y : (nerve (Keeps.{u} (onlyMark b)).FullSubcategory).obj k} {x : (NMarked.{u} ι ⊗ Δ[1]).obj k}
    (h : (nerveMap (Keeps (onlyMark b)).ι).app k y = (keepOnlyHomotopy a).app k x) :
    x = ι₀.app k x.1 := by
  refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)
  change stdSimplex.asOrderHom x.2 i = 0
  have hy := (y.obj i).property b (by simp [onlyMark])
  have e : (y.obj i).obj = (transformationFunctor (keepOnly.{u} a)).obj
      (stdSimplex.asOrderHom x.2 i, x.1.obj i) :=
    congrArg (fun F : ComposableArrows (PartlyMarked.{u} ι) k.unop.len => F.obj i) h
  rw [e] at hy
  generalize stdSimplex.asOrderHom x.2 i = t at hy
  fin_cases t
  · rfl
  · exact absurd hy hb

/-- As long as another mark is left, it is the marked point. -/
theorem keptMarks_of_keepOnly_of_ne {b : ι} (hb : b ≠ a)
    {y : (nerve (Keeps.{u} (onlyMark b)).FullSubcategory).obj k} {x : (NMarked.{u} ι ⊗ Δ[1]).obj k}
    (h : (nerveMap (Keeps (onlyMark b)).ι).app k y = (keepOnlyHomotopy a).app k x) :
    (keptMarks (onlyMark b)).app k y = (NMarked.relabel (onlyMark b)).app k x.1 := by
  have hx := eq_of_keepOnly hb h
  refine keptMarks_of_marked ?_
  rw [h, hx]
  exact congrArg (fun φ : NMarked.{u} ι ⟶ _ => φ.app k x.1) (ι₀_nerveHomotopy (keepOnly a))

end Kept

/-- Losing marks does not change the ordinary points. -/
theorem keepOnlyHomotopy_toFin [DecidableEq ι] (a : ι) : keepOnlyHomotopy.{u} a ≫ toFin ι =
    fst _ _ ≫ NMarked.collapse := by
  have e : ofMarked.{u} ⋙ collapse = (MarkedFin.relabel (onlyMark a) ⋙ ofMark a) ⋙ collapse :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => by
      change (f i).elem? = (((f i).relabel (onlyMark a)).relabel fun _ => some a).elem?
      rcases f i with _ | b | _
      · rfl
      · change none = MarkedPos.elem? (MarkedPos.relabel (fun _ => some a)
          (Option.map Sum.inl (if b = a then some () else none)))
        split_ifs <;> rfl
      · rfl)
  exact (nerveHomotopy_whiskerRight (keepOnly a) collapse).trans
    (SectionKan.nerveHomotopy_of_app_eq e _ fun _ => rfl)

end InfinityCat.PartlyMarked
