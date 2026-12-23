import Canon.Lemmas.InfinityCat.InnerAnodyneHomotopy
import Canon.Lemmas.SSet.ContractibleCompact

/-!
# Comma objects of quasicategories

In a quasicategory a map on `A ⊗ Δ[1]` and two maps on `B` that agree with its ends extend to
`B ⊗ Δ[1]` when `A ⊆ B` is inner anodyne. So the projection of a comma object to the product is an
inner fibration.

## Main results

* `SSet.innerFibration_comma_toProd`: the projection is an inner fibration.
* `SSet.quasicategory_comma_const`: the comma object over a vertex is a quasicategory.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits InfinityCat

namespace SSet

variable {Y : SSet.{u}}

/-- The projection of a comma object in a quasicategory to the product is an inner fibration. -/
theorem innerFibration_comma_toProd [Quasicategory Y] {E F : SSet.{u}} (p : E ⟶ Y) (q : F ⟶ Y) :
    InnerFibration (comma.toProd p q) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨e₀, e₁⟩ := comma_ends p q a
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_extension_ends_left_of_innerAnodyne _
    (innerAnodyneExtensions.horn_ι h0 hn) (uncurry (a ≫ comma.toArrow p q))
    (b ≫ fst E F ≫ p) (b ≫ snd E F ≫ q)
    (by rw [e₀, ← Category.assoc a, sq.w, Category.assoc])
    (by rw [e₁, ← Category.assoc a, sq.w, Category.assoc])
  obtain ⟨l, hl, hlb⟩ := exists_commaLift p q b H hH₀ hH₁
  exact ⟨⟨⟨l, pullback.hom_ext (uncurry_injective (by
    change uncurry (_ ≫ l ≫ comma.toArrow p q) = uncurry (a ≫ comma.toArrow p q)
    rw [uncurry_natural_left, hl, hH]))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hlb).trans sq.w.symm)), hlb⟩⟩⟩

/-- The comma object of a map of quasicategories over a vertex is a quasicategory. -/
theorem quasicategory_comma_const [Quasicategory Y] {D : SSet.{u}} [Quasicategory D] (G : D ⟶ Y)
    (x : Y _⦋0⦌) : (comma G (const (X := (Δ[0] : SSet.{u})) x)).Quasicategory := by
  have := innerFibration_comma_toProd G (const (X := (Δ[0] : SSet.{u})) x)
  have hfst : IsIso (fst D (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D),
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _),
      lift_fst _ _⟩
  have : InnerFibration (comma.toProd G (const (X := (Δ[0] : SSet.{u})) x) ≫ fst D Δ[0]) :=
    ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations _)
      (MorphismProperty.of_isIso _ _)⟩
  exact quasicategory_of_innerFibration (comma.toProd G (const (X := (Δ[0] : SSet.{u})) x) ≫ fst D Δ[0])

end SSet
