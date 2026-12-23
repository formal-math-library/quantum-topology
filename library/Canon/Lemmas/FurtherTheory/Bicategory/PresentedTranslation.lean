/-
Strict 2-functors that rename the objects and letters of a presented 2-category.
-/
import Canon.Bicategory.Presented.Graded
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Renaming the objects and letters of a presented 2-category

Maps of objects and letters that respect the action and a map of diagrams that respects words and
relations give a strict 2-functor between two presented 2-categories.

* `FurtherTheory.Renaming`: the data.
* `FurtherTheory.Renaming.toStrict`: the strict 2-functor.
-/

universe u₁ u₂ u₃ v₁ v₂ v₃ w

open CategoryTheory Bicategory PresentedBicategory

namespace FurtherTheory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {X' : Type v₁} {L' : Type v₂} {G' : Type v₃}
  {k : Type w} [CommRing k]

/-- Maps of objects, letters and diagrams between two presentations that respect the action, the
words and the relations. -/
structure Renaming (act : L → X → X) (reg : G → X) (dom cod : G → List L)
    (R : X → List L → List L → Set (PreCell k L G)) (act' : L' → X' → X') (reg' : G' → X')
    (dom' cod' : G' → List L') (R' : X' → List L' → List L' → Set (PreCell k L' G')) where
  /-- The map of objects. -/
  obj : X → X'
  /-- The map of letters. -/
  letter : L → L'
  /-- Letters act as their images do. -/
  wordAct_map : ∀ w a, wordAct act' (w.map letter) (obj a) = obj (wordAct act w a)
  /-- The map of diagrams. -/
  diag : PreCell k L G →ₐ[k] PreCell k L' G'
  /-- Words beside a diagram go to their images beside its image. -/
  diag_whisk : ∀ u v c, diag (whisk k u v c) = whisk k (u.map letter) (v.map letter) (diag c)
  /-- Diagrams go to diagrams between the images of their words. -/
  diag_mem : ∀ {a x y c}, c ∈ cells k act reg dom cod a x y →
    diag c ∈ cells k act' reg' dom' cod' (obj a) (x.map letter) (y.map letter)
  /-- Relations go to relations. -/
  diag_ideal : ∀ {a x y c}, c ∈ ideal k act reg dom cod R a x y →
    diag c ∈ ideal k act' reg' dom' cod' R' (obj a) (x.map letter) (y.map letter)

namespace Renaming

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {act' : L' → X' → X'} {reg' : G' → X'}
  {dom' cod' : G' → List L'} {R' : X' → List L' → List L' → Set (PreCell k L' G')}
  (T : Renaming act reg dom cod R act' reg' dom' cod' R')
  {a b c : PresentedBicategory k act reg dom cod R}

/-- The image of a 1-morphism. -/
def map (f : a ⟶ b) :
    (PresentedBicategory.mk (T.obj a.as) : PresentedBicategory k act' reg' dom' cod' R') ⟶
      PresentedBicategory.mk (T.obj b.as) :=
  homMk (f.1.map T.letter) ((T.wordAct_map f.1 a.as).trans (congrArg T.obj f.2))

/-- The linear map on 2-morphisms. -/
def map₂ {f g : a ⟶ b} : (f ⟶ g) →ₗ[k] (T.map f ⟶ T.map g) :=
  Submodule.mapQ _ _ (T.diag.toLinearMap.restrict fun _ h => T.diag_mem h) fun _ h => T.diag_ideal h

/-- The image of the class of a diagram. -/
theorem map₂_cell {f g : a ⟶ b} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    T.map₂ (cell f g m hm) = cell (T.map f) (T.map g) (T.diag m) (T.diag_mem hm) :=
  rfl

/-- Degrees are kept if those of diagrams are. -/
theorem map₂_mem_deg {gdeg : G → ℤ} {gdeg' : G' → ℤ}
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    (hR' : ∀ a x y ρ, ρ ∈ R' a x y → ρ ∈ cells k act' reg' dom' cod' a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg' n)
    (hdeg : ∀ {c n}, c ∈ PreCell.homogeneousPart k gdeg n →
      T.diag c ∈ PreCell.homogeneousPart k gdeg' n)
    {f g : a ⟶ b} {η : f ⟶ g} {n : ℤ} (hη : η ∈ (grading gdeg hR).deg f g n) :
    T.map₂ η ∈ (grading gdeg' hR').deg (T.map f) (T.map g) n := by
  obtain ⟨m, hm, hmn, rfl⟩ := (mem_grading_deg_iff gdeg hR).1 hη
  exact (mem_grading_deg_iff gdeg' hR').2 ⟨T.diag m, T.diag_mem hm, hdeg hmn, rfl⟩

/-- The strict 2-functor. -/
def toStrict : StrictPseudofunctor (PresentedBicategory k act reg dom cod R)
    (PresentedBicategory k act' reg' dom' cod' R') :=
  StrictPseudofunctor.mk''
    { obj := fun a => PresentedBicategory.mk (T.obj a.as)
      map := fun f => T.map f
      map₂ := fun η => T.map₂ η
      map₂_id := fun f => cell_congr (map_one T.diag)
      map₂_comp := fun {a b f g h} η θ => by
        obtain ⟨m, hm, rfl⟩ := exists_cell η
        obtain ⟨n, hn, rfl⟩ := exists_cell θ
        exact cell_congr (map_mul T.diag m n)
      map_id := fun _ => rfl
      map_comp := fun f g => Subtype.ext (List.map_append ..)
      map₂_whisker_left := fun {a b c} f g g' η => by
        obtain ⟨m, hm, rfl⟩ := exists_cell η
        rw [eqToHom_eq_cell, eqToHom_eq_cell]
        exact cell_congr ((T.diag_whisk [] f.1 m).trans
          ((mul_one _).symm.trans (one_mul _).symm))
      map₂_whisker_right := fun {a b c f f'} η g => by
        obtain ⟨m, hm, rfl⟩ := exists_cell η
        rw [eqToHom_eq_cell, eqToHom_eq_cell]
        exact cell_congr ((T.diag_whisk g.1 [] m).trans
          ((mul_one _).symm.trans (one_mul _).symm)) }

end Renaming

end FurtherTheory
