import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothBaseChangeDeRham

/-!
# Tensor products of two sheaves

Tensor products of quasi-coherent sheaves on a prestack under isomorphisms and pullbacks, with the
structure sheaf, and with an invertible sheaf.

## Main results

* `LanglandsStatement.isTensorOf_congr`, `LanglandsStatement.isTensorOf_pullback`,
  `LanglandsStatement.isTensorOf_comm`, `LanglandsStatement.isTensorOf_structureSheaf_iff`.
* `LanglandsStatement.exists_isTensorOf`: division by an invertible sheaf.
* `LanglandsStatement.hasUnitValues_of_isTensorOf`: values of products.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet Simplicial InfinityCat InfinityCat.Operators
open DerivedGeometry
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf qcohProj qcohMonoidal)

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z Z' : Prestack k} {x y z x' y' z' : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- Products of isomorphic sheaves. -/
theorem isTensorOf_congr (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1)
    (hx : Nonempty (hoObj x ≅ hoObj x')) (hy : Nonempty (hoObj y ≅ hoObj y'))
    (hz : Nonempty (hoObj z ≅ hoObj z')) : IsTensorOf (qcohProj Z) ![x'.1, y'.1] z'.1 := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := C)).1 h
  obtain ⟨a⟩ := hx
  obtain ⟨b⟩ := hy
  obtain ⟨c⟩ := hz
  let U := underlyingToColours C
  exact (isTensorOf_pair_iff (C := C)).2 ⟨(U.mapIso c).symm ≪≫ i ≪≫ (U.mapIso a ⊗ᵢ U.mapIso b)⟩

/-- Pullbacks of products. -/
theorem isTensorOf_pullback (f : Z' ⟶ Z) (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1) :
    IsTensorOf (qcohProj Z') ![((underlyingPullback f).app _ x).1, ((underlyingPullback f).app _ y).1]
      ((underlyingPullback f).app _ z).1 := by
  have := quasicategory_dgAlgebra k
  have h' := h.map (Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)
  have e : (fun i => (Prestack.pullback f).app _ (![x.1, y.1] i)) =
      ![((underlyingPullback f).app _ x).1, ((underlyingPullback f).app _ y).1] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h'
  exact h'

/-- The product with the structure sheaf. -/
theorem isTensorOf_structureSheaf_iff :
    IsTensorOf (qcohProj Z) ![(structureSheaf Z).1, y.1] z.1 ↔ Nonempty (hoObj y ≅ hoObj z) := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  let U := underlyingToColours C
  have : U.IsEquivalence := isEquivalence_underlyingToColours C
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject C.isSymmetricMonoidal)
  exact (isTensorOf_pair_iff (C := C)).trans
    ⟨fun ⟨i⟩ => ⟨U.preimageIso (i ≪≫ whiskerRightIso i₀ _ ≪≫ λ_ _).symm⟩,
      fun ⟨i⟩ => ⟨(U.mapIso i).symm ≪≫ (whiskerRightIso i₀ _ ≪≫ λ_ _).symm⟩⟩

/-- The product of two sheaves is symmetric. -/
theorem isTensorOf_comm (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1) :
    IsTensorOf (qcohProj Z) ![y.1, x.1] z.1 := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := C)).1 h
  exact (isTensorOf_pair_iff (C := C)).2 ⟨i ≪≫ β_ _ _⟩

/-- Two sheaves have a product, and dividing by the second gives the first. -/
theorem exists_isTensorOf (h : IsTensorOf (qcohProj Z) ![y.1, y'.1] (structureSheaf Z).1)
    (x : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ z : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsTensorOf (qcohProj Z) ![x.1, y.1] z.1 ∧
      IsTensorOf (qcohProj Z) ![z.1, y'.1] x.1 := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  let U := underlyingToColours C
  have : U.IsEquivalence := isEquivalence_underlyingToColours C
  obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
    (U.objPreimage (objColour (C := C) x ⊗ objColour y))
  let i : objColour (C := C) z ≅ objColour x ⊗ objColour y :=
    eqToIso (congrArg U.obj hz) ≪≫ U.objObjPreimageIso _
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject C.isSymmetricMonoidal)
  obtain ⟨j⟩ := (isTensorOf_pair_iff (C := C)).1 h
  exact ⟨z, (isTensorOf_pair_iff (C := C)).2 ⟨i⟩, (isTensorOf_pair_iff (C := C)).2
    ⟨((whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (j.symm ≪≫ i₀)) ≪≫ ρ_ _).symm⟩⟩

/-- Products of sheaves with the unit as values have the unit as values. -/
theorem hasUnitValues_of_isTensorOf (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1)
    (hx : HasUnitValues x) (hy : HasUnitValues y) : HasUnitValues z := fun d => by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let C := qcohMonoidal hq Z
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj ((Prestack.dgPoints.algebra Z).app _ d), by
      obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra Z).app _ d)
      exact hR ▸ isSymmetricMonoidal_modProj R⟩
  have hF := Prestack.isSymMonFunctor_evaluation hq Z d
  let G := homotopyColours (C := C) (D := D) hF
  let U := underlyingToColours D
  have : U.IsEquivalence := isEquivalence_underlyingToColours D
  let η := underlyingColoursIso (C := C) (D := D) hF
  let a {w : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hw : HasUnitValues w) :
      G.obj (objColour w) ≅ G.obj (objColour (structureSheaf Z)) :=
    (η.app (hoObj w)).symm ≪≫ U.mapIso (hw d).some ≪≫ η.app (hoObj (structureSheaf Z))
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := C)).1 h
  obtain ⟨i₀⟩ := (isTensorOf_pair_iff (C := C)).1
    (isTensorOf_structureSheaf_iff (y := structureSheaf Z).2 ⟨.refl _⟩)
  exact ⟨U.preimageIso (η.app (hoObj z) ≪≫ G.mapIso i ≪≫
    (Functor.Monoidal.μIso G (objColour x) (objColour y)).symm ≪≫ (a hx ⊗ᵢ a hy) ≪≫
      Functor.Monoidal.μIso G _ _ ≪≫ G.mapIso i₀.symm ≪≫ (η.app (hoObj (structureSheaf Z))).symm)⟩

/-- The product of zero with an invertible sheaf has no nonzero maps. -/
theorem subsingleton_hom_of_isTensorOf (h : IsTensorOf (qcohProj Z) ![x.1, y.1] z.1)
    (hy : IsTensorOf (qcohProj Z) ![y.1, y'.1] (structureSheaf Z).1) (hx : IsZero (hoObj x))
    (w : (QCoh Z : SSet.{u + 1}) _⦋0⦌) : Subsingleton (hoObj z ⟶ hoObj w) := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Z
  let U := underlyingToColours C
  have : U.IsEquivalence := isEquivalence_underlyingToColours C
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject C.isSymmetricMonoidal)
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := C)).1 h
  obtain ⟨j⟩ := (isTensorOf_pair_iff (C := C)).1 hy
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso (i₀.symm ≪≫ j)
    ((β_ _ _) ≪≫ j.symm ≪≫ i₀)
  have hU : IsZero (U.obj (hoObj x)) := .of_full_of_faithful_of_isZero U.inv _
    (hx.of_iso (U.asEquivalence.unitIso.app _).symm)
  refine ⟨fun a b => U.map_injective ((cancel_epi i.inv).1
    ((tensorRightHomEquiv _ _ (objColour y') _).injective (hU.eq_of_src _ _)))⟩

end LanglandsStatement

end
