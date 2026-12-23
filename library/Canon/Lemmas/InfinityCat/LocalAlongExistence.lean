import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Existence of universal maps to left fibrations local along given maps

A left fibration is local along a monomorphism over the base exactly when restriction along it is
a trivial fibration on spaces of maps. Hence, for a small family of monomorphisms over the base,
every simplicial set over the base has a universal map to a left fibration local along all of
them.

## Main results

* `SSet.isLocalAlong_iff_restricts`: locality along a monomorphism.
* `SSet.exists_isUniversalMapTo_of_mono`: existence of universal maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable {X Y : SSet.{u}}

/-- The ends of a map out of a cylinder have the same homotopy class. -/
theorem homotopyClass_mk_eq_of_cylinder {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) : HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk g :=
  HigherCat.HomotopyClass.mk_eq_of_homotopy
    { h := h, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }

end SSet

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- An equivalence of infinity-categories is a weak homotopy equivalence. -/
theorem IsEquivalence.isWeakEquivalence {F : X ⟶ Y} (h : IsEquivalence F) :
    HigherCat.IsWeakEquivalence F := by
  obtain ⟨-, -, G, ⟨a, a₀, a₁, -⟩, ⟨b, b₀, b₁, -⟩⟩ := h
  exact HigherCat.isWeakEquivalence_of_homotopyInverse F G
    (SSet.homotopyClass_mk_eq_of_cylinder a a₀ a₁).symm
    (SSet.homotopyClass_mk_eq_of_cylinder b b₀ b₁)

end InfinityCat

namespace SSet

/-- A faithful functor injective on objects is injective on simplices of nerves. -/
theorem mono_nerveMap_of_injective {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    [F.Faithful] (hF : Function.Injective F.obj) : Mono (nerveMap F) := by
  have : ∀ n, Mono ((nerveMap F).app n) := fun n => (mono_iff_injective _).2 fun x y h => by
    refine CategoryTheory.Functor.ext (fun i => hF (CategoryTheory.Functor.congr_obj h i))
      fun i j f => F.map_injective ?_
    rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom h f
  exact NatTrans.mono_of_mono_app _

variable {B : SSet.{u}}

/-- A left fibration is local along a monomorphism exactly when restriction along it is a trivial
fibration. -/
theorem isLocalAlong_iff_restricts {T T' : Over B} (g : T ⟶ T') [Mono g.left] {W : Over B}
    (hW : leftFibrations W.hom) :
    IsLocalAlong g W ↔ InfinityCat.LeftLocalization.Restricts g W := by
  refine ⟨fun h => ?_, isLocalAlong_of_restricts hW⟩
  rw [isLocalAlong_iff_isEquivalence_precomp] at h
  have := hW.fibration_precomp g.left (Over.w g)
  exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence h.isWeakEquivalence

/-- **Existence of universal maps.** If a property of left fibrations is locality along a small
family of monomorphisms, every simplicial set over the base has a universal map to a left fibration
with the property. -/
theorem exists_isUniversalMapTo_of_mono {ι : Type u} {A A' : ι → Over B} (e : ∀ i, A i ⟶ A' i)
    [∀ i, Mono (e i).left] (P : ObjectProperty (Over B))
    (hP : ∀ W : Over B, leftFibrations W.hom → (P W ↔ ∀ i, IsLocalAlong (e i) W)) (T : Over B) :
    ∃ (W : Over B) (η : T ⟶ W), IsUniversalMapTo P η := by
  obtain ⟨W, j, hW, hj⟩ := InfinityCat.LeftLocalization.exists_localization e T
  refine ⟨W, j, hW.leftFibration,
    (hP W hW.leftFibration).2 fun i => isLocalAlong_of_restricts hW.leftFibration (hW.restricts i),
    fun V hV hPV => isLocalAlong_of_restricts hV (hj V ⟨hV, fun i => ?_⟩)⟩
  exact (isLocalAlong_iff_restricts (e i) hV).1 ((hP V hV).1 hPV i)

end SSet
