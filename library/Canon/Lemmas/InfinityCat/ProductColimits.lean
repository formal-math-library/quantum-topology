import Canon.Lemmas.InfinityCat.ColimitIso
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Colimit cocones in products of simplicial sets

A cocone in a product of simplicial sets is a colimit cocone as soon as its components are, so a
map into a product preserves colimits when all its components do.

## Main results

* `InfinityCat.isColimitCocone_pi`: the criterion on components.
* `InfinityCat.preservesColimitsOfShape_pi_lift`: preservation by a map into a product.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {I : Type w} {K : SSet.{u}} {C : I → SSet.{u}} [HasProduct C]

/-- A cocone in a product is a colimit cocone when all its components are. -/
theorem isColimitCocone_pi {h : K ⊗ Δ[1] ⟶ ∏ᶜ C} {x : (∏ᶜ C) _⦋0⦌}
    (hi : ∀ i, IsColimitCocone (h ≫ Pi.π C i) ((Pi.π C i).app _ x)) : IsColimitCocone h x := by
  have hx : ι₁ ≫ h = const x := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, (hi i).1, const_comp]
  refine ⟨hx, fun n σ hσ => ?_⟩
  let P := fun i => altSlice.postcomp (Pi.π C i) (Category.assoc ι₀ h (Pi.π C i))
  have hτ : ∀ i, ∃ τ : Δ[n + 1] ⟶ altSlice (ι₀ ≫ h ≫ Pi.π C i),
      ∂Δ[n + 1].ι ≫ τ = σ ≫ P i := fun i =>
    (hi i).2 n (σ ≫ P i)
      ((congrArg ((P i).app _) hσ).trans (altSlice.postcomp_app_coconeVertex _ h x hx _))
  choose τ hτ using hτ
  let s := fun i => SSet.yonedaEquiv (τ i)
  let t : (altSlice (ι₀ ≫ h)) _⦋n + 1⦌ :=
    ⟨(Pi.lift fun i => (s i).1.1, Pi.lift fun i => (s i).1.2),
      Pi.hom_ext _ _ fun i => by
        simp only [Category.assoc, Pi.lift_π]
        exact (s i).2.1,
      Pi.hom_ext _ _ fun i => by
        simp only [Category.assoc, Pi.lift_π]
        exact (s i).2.2⟩
  have ht : ∀ i, SSet.yonedaEquiv.symm t ≫ P i = τ i := fun i => SSet.yonedaEquiv.injective <| by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext (Pi.lift_π _ i) (Pi.lift_π _ i))
  refine ⟨SSet.yonedaEquiv.symm t, ?_⟩
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  have key : ∀ i, (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm t) ≫ P i = σ ≫ P i := fun i => by
    rw [Category.assoc, ht, hτ]
  exact Prod.ext
    (Pi.hom_ext _ _ fun i => congrArg
      (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice (ι₀ ≫ h ≫ Pi.π C i) => (φ.app m z).1.1) (key i))
    (Pi.hom_ext _ _ fun i => congrArg
      (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice (ι₀ ≫ h ≫ Pi.π C i) => (φ.app m z).1.2) (key i))

/-- A map into a product preserves colimits when all its components do. -/
theorem preservesColimitsOfShape_pi_lift {D : SSet.{u}} (F : ∀ i, D ⟶ C i)
    (hF : ∀ i, PreservesColimitsOfShape K (F i)) :
    PreservesColimitsOfShape K (Pi.lift F) := fun h x hh => isColimitCocone_pi fun i => by
  have hx : (Pi.π C i).app _ ((Pi.lift F).app _ x) = (F i).app _ x :=
    congrArg (fun φ : D ⟶ C i => φ.app _ x) (Pi.lift_π F i)
  rw [Category.assoc, Pi.lift_π, hx]
  exact hF i h x hh

end InfinityCat
