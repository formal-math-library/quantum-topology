import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Arrows with a fixed start

The arrows from the objects of a category `O` to the values of a functor `G : P ⥤ O` form a comma
category over `O`.  Its fibre over an object `o` is the category of arrows from `o` to the values
of `G`.

## Main definitions and results

* `InfinityCat.KanRestriction.arrowOfFiber`: the comparison functor, an equivalence.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory Functor

namespace InfinityCat.KanRestriction

variable {O : Type u₁} [Category.{v₁} O] {P : Type u₂} [Category.{v₂} P] (G : P ⥤ O) (o : O)

/-- The arrow from `o` of an object of the comma category over `o`. -/
def arrowOfFiber : (Comma.fst (𝟭 O) G).Fiber o ⥤ StructuredArrow o G where
  obj d := .mk (eqToHom d.2.symm ≫ d.1.hom)
  map {d d'} φ := StructuredArrow.homMk φ.1.right (by
    have := φ.2
    have h : φ.1.left = eqToHom (d.2.trans d'.2.symm) := by
      simpa using IsHomLift.fac' (Comma.fst (𝟭 O) G) (𝟙 o) φ.1
    have w := φ.1.w
    rw [h] at w
    simpa using congrArg (eqToHom d.2.symm ≫ ·) w.symm)

instance : (arrowOfFiber G o).Faithful where
  map_injective {d d'} φ ψ h := by
    have := φ.2
    have := ψ.2
    exact Subtype.ext (CommaMorphism.ext
      ((IsHomLift.fac' (Comma.fst (𝟭 O) G) (𝟙 o) φ.1).trans
        (IsHomLift.fac' (Comma.fst (𝟭 O) G) (𝟙 o) ψ.1).symm)
      ((StructuredArrow.hom_eq_iff _ _).1 h))

instance : (arrowOfFiber G o).Full where
  map_surjective {d d'} f := by
    obtain ⟨d, rfl⟩ := d
    obtain ⟨d', h'⟩ := d'
    have w : (𝟙 d.left ≫ d.hom) ≫ G.map f.right = eqToHom h'.symm ≫ d'.hom :=
      StructuredArrow.w f
    let φ : d ⟶ d' :=
      { left := eqToHom h'.symm
        right := f.right
        w := w.symm.trans (congrArg (· ≫ G.map f.right) (Category.id_comp d.hom)) }
    exact ⟨⟨φ, IsHomLift.of_fac' _ _ _ rfl h' (by simp [φ])⟩, rfl⟩

instance : (arrowOfFiber G o).EssSurj where
  mem_essImage a := ⟨⟨⟨o, a.right, a.hom⟩, rfl⟩,
    ⟨StructuredArrow.isoMk (Iso.refl a.right) (by
      change (𝟙 o ≫ a.hom) ≫ G.map (𝟙 a.right) = a.hom
      simp)⟩⟩

instance : (arrowOfFiber G o).IsEquivalence where

end InfinityCat.KanRestriction
