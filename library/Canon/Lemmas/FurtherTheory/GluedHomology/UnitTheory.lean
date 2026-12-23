import Canon.Lemmas.FurtherTheory.InfinityCat.RationalAlgebra
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Monoidal
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveConstCocone
import Canon.Lemmas.InfinityCat.OperadicNerveOver
import Mathlib.RingTheory.PiTensorProduct

/-!
# The unit theory with values in rational vector spaces

In the vector spaces over `ℚ` with the tensor product over `ℚ`, the functor that sends everything to
the line `ℚ` is symmetric monoidal, and it preserves the colimits of connected diagrams.

## Main definitions and results

* `FurtherTheory.GluedHomology.unitTheory p`: this functor, on a symmetric monoidal ∞-category.
* `FurtherTheory.GluedHomology.isSymMonFunctor_unitTheory`: it is symmetric monoidal.
* `FurtherTheory.GluedHomology.underlying_ι_comp_unitTheory`: its values.
* `FurtherTheory.GluedHomology.exists_isColimitCocone_comp_unitTheory`: it sends a cocone on a
  diagram with an object that maps to all others to a colimit cocone.
* `FurtherTheory.GluedHomology.isLeftKanExtendedAt_unitTheory`: it is a left Kan extension of its
  restriction to a simplicial subset of an operadic nerve that contains an initial object.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open FoundationalLemmas.TensorPresentable
open InfinityCat.FurtherTheory.RationalAlgebra (powers)

noncomputable section

namespace FurtherTheory.GluedHomology

section General

variable {P : SSet.{1}} (p : P ⟶ NFin.{1})

/-- The *unit theory* with values in the vector spaces over `ℚ` with the tensor product: it sends a
family of `k` objects to the family of `k` lines `ℚ`, and a morphism of families to the products of
rational numbers over the fibres of its map of index sets. -/
def unitTheory : P ⟶ nerve RatVect.Fam :=
  p ≫ nerveMap (powers ℚ)

/-- The unit theory is a symmetric monoidal functor. -/
theorem isSymMonFunctor_unitTheory : IsSymMonFunctor p RatVect.proj (unitTheory p) := by
  refine ⟨rfl, fun e _ => ?_⟩
  obtain ⟨a, b, α, h⟩ := ComposableArrows.mk₁_surjective (p.app (op ⦋1⦌) e)
  exact (congrArg (IsCoCartesianEdge RatVect.proj) ((congrArg ((nerveMap (powers ℚ)).app _) h).trans
    (nerveMap_app_mk₁ _ α))).mpr (RatVect.isCoCartesianEdge_of_universal _ fun j =>
      (PiTensorProduct.constantBaseRingEquiv (RatVect.Over α j) ℚ).bijective)

/-- The unit theory sends every object to the line `ℚ` and every morphism to its identity. -/
theorem underlying_ι_comp_unitTheory : (underlying p).ι ≫ unitTheory p =
    SSet.const (nerveEquiv.symm (RatVect.single.obj (ModuleCat.of ℚ ℚ))) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (powers ℚ)) (fibre_ι_comp p _)).trans
    ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))

/-- The unit theory sends a cocone of objects to a colimit cocone if some object of the diagram has
a morphism to every object of the diagram. -/
theorem exists_isColimitCocone_comp_unitTheory {K : SSet.{1}}
    (g : K ⊗ Δ[1] ⟶ (underlying p : SSet.{1})) (k₀ : K _⦋0⦌) (hk : ∀ k, Nonempty (Edge k₀ k)) :
    ∃ (h : K ⊗ Δ[1] ⟶ (underlying RatVect.proj : SSet.{1}))
      (x : (underlying RatVect.proj : SSet.{1}) _⦋0⦌),
      h ≫ (underlying RatVect.proj).ι = g ≫ (underlying p).ι ≫ unitTheory p ∧
        (∀ m : (underlying p : SSet.{1}) _⦋0⦌, x.1 = (unitTheory p).app _ m.1) ∧
          IsColimitCocone h x := by
  let x : (underlying RatVect.proj : SSet.{1}) _⦋0⦌ :=
    RatVect.underlyingIso.hom.app _ (nerveEquiv.symm (ModuleCat.of ℚ ℚ))
  have hx : x.1 = nerveEquiv.symm (RatVect.single.obj (ModuleCat.of ℚ ℚ)) :=
    ComposableArrows.ext₀ rfl
  refine ⟨SSet.const x, x, ?_, fun m => hx.trans ?_, ?_⟩
  · exact (const_comp _ _).trans ((congrArg SSet.const hx).trans
      ((congrArg (g ≫ ·) (underlying_ι_comp_unitTheory p)).trans (comp_const _ _)).symm)
  · exact ((congrArg (fun φ => φ.app (op ⦋0⦌) m) (underlying_ι_comp_unitTheory p)).trans
      (const_app_vertex _ _)).symm
  · exact (congrArg (IsColimitCocone · x) (const_comp _ RatVect.underlyingIso.hom)).mp
      ((isColimitCocone_comp_iso_iff RatVect.underlyingIso.hom _ _).2
        (isColimitCocone_const_nerve.{0, 1} (nerveEquiv.symm (ModuleCat.of ℚ ℚ)) k₀ hk))

end General

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The unit theory is at every object a left Kan extension of its restriction to a simplicial
subset of the operadic nerve that contains an initial object. -/
theorem isLeftKanExtendedAt_unitTheory
    (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
    {D : (OperadicNerve U hC).Subcomplex}
    (hfull : ∀ x : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 x ∈ D.obj (op ⦋0⦌) →
      (OperadicNerve U hC).δ 0 x ∈ D.obj (op ⦋0⦌) → x ∈ D.obj (op ⦋1⦌))
    {E : C} (hE : Limits.IsInitial E) (hED : pt U hC E ∈ D.obj (op ⦋0⦌)) {M : C}
    (m : (underlying (proj U hC) : SSet.{1}) _⦋0⦌) (hm : m.1 = pt U hC M) :
    IsLeftKanExtendedAt RatVect.proj (proj U hC) D (unitTheory (proj U hC)) m := by
  obtain ⟨h, x, he, hx, hcol⟩ := exists_isColimitCocone_comp_unitTheory (proj U hC)
    (subcomplexOverCocone (proj U hC) D m) (overVertex hinj D m hm (hE.to M) hED) fun k => by
      obtain ⟨N, g, hN, rfl⟩ := exists_eq_overVertex hinj D m hm k
      exact hE.hom_ext (hE.to N ≫ g) (hE.to M) ▸
        ⟨(exists_edge_overVertex hinj D m hm hfull (hE.to N) g hED hN).choose⟩
  exact ⟨h, x, he, hx m, hcol⟩

end FurtherTheory.GluedHomology

end
