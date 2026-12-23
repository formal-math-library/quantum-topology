import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.Operators.IndExtension

/-!
# Dualisable objects are compact when the unit is

In a presentably symmetric monoidal infinity-category whose unit is compact every dualisable
object is compact: tensoring with it is left adjoint to tensoring with a dual, which preserves
small colimits, and it carries a unit object to the dualisable object itself.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.Operators.nonempty_iso_tensor_unit`: tensoring with a unit object changes nothing.
* `InfinityCat.Operators.isCardinalCompact_of_isDualisable`: dualisable objects are compact.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}

/-- The value at a vertex of the object of a map is the object of the value. -/
theorem pointwiseEval_colour_diagramColour (p : K ⟶ (underlying C.proj : SSet.{u}))
    (z : K _⦋0⦌) :
    (pointwiseEval C K z).colour (diagramColour p) = objColour (p.app _ z) := by
  have e : lift (SSet.const z) (𝟙 Δ[0]) ≫ (fst K Δ[0] ≫ p) ≫ (underlying C.proj).ι =
      SSet.const (p.app _ z).1 := by
    rw [Category.assoc, lift_fst_assoc, ← Category.assoc, const_comp, const_comp]
    rfl
  have h : (pointwiseEvalMap C K z).app _ (diagram p) = (p.app _ z).1 :=
    (SSet.yonedaEquiv_comp (diagramMap (fst K Δ[0] ≫ p)) (pointwiseEvalMap C K z)).symm.trans
      ((congrArg SSet.yonedaEquiv ((diagramMap_evalMap (fst K Δ[0] ≫ p) z).trans e)).trans
        (const_app_vertex (X := Δ[0]) _ (stdSimplex.objEquiv.symm (𝟙 _))))
  exact Subtype.ext
    (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total)) h)

/-- The tensor product of values is the value of the tensor product. -/
theorem nonempty_tensor_objColour_iso
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (p q : K ⟶ (underlying C.proj : SSet.{u})) (z : K _⦋0⦌) :
    Nonempty (objColour (p.app _ z) ⊗ objColour (q.app _ z) ≅
      objColour ((lift p q ≫ T).app _ z)) := by
  let Ψ := colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
    (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z)
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso hT p q
  exact ⟨(eqToIso (pointwiseEval_colour_diagramColour p z).symm ⊗ᵢ
      eqToIso (pointwiseEval_colour_diagramColour q z).symm) ≪≫
    Functor.Monoidal.μIso Ψ (diagramColour p) (diagramColour q) ≪≫ Ψ.mapIso i ≪≫
      eqToIso (pointwiseEval_colour_diagramColour (lift p q ≫ T) z)⟩

/-- A unit object is isomorphic to the unit of the monoidal homotopy category. -/
theorem nonempty_objColour_iso_unit {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) :
    Nonempty (objColour x ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := by
  obtain ⟨z, hz, e, he⟩ := exists_edge_of_isUnitObject hx
  let hP := isOperatorCategory_homotopyIndex C
  let X : Colour (homotopyIndex C.proj) := objColour x
  let f : Truncated.HomotopyCategory.mk z ⟶ X.1 := edgeClass C e
  have hs : selection f = noPoint _ := by
    funext (k : Fin ((homotopyIndex C.proj).obj _).card)
    exact (Fin.cast (congrArg FinPtd.card ((mem_fibre_iff C z).1 hz)) k).elim0
  exact ⟨descIso (f := f) (g := unitOp hP _) (x := X) (y := unitColour hP)
    (isUniversalArrow_edgeClass C he) (isUniversalArrow_unitOp hP _)
    (hs.trans (selection_unitOp hP _).symm)⟩

/-- Tensoring with a unit object gives an isomorphic object. -/
theorem nonempty_iso_tensor_unit
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (a : (underlying C.proj : SSet.{u}) _⦋0⦌) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) :
    Nonempty (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (underlying C.proj : SSet.{u}))
        ((lift (SSet.const a) (𝟙 _) ≫ T).app _ x) ≅ Truncated.HomotopyCategory.mk a) := by
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso hT (SSet.const a) (𝟙 _) x
  obtain ⟨j⟩ := nonempty_objColour_iso_unit hx
  exact ⟨(underlyingToColours C).preimageIso (i.symm ≪≫ (Iso.refl _ ⊗ᵢ j) ≪≫ ρ_ _ ≪≫
    eqToIso (congrArg objColour (const_app_vertex a x)))⟩

/-- A symmetric monoidal infinity-category has a tensor product. -/
theorem exists_tensorProduct (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ T, C.IsTensorProduct T := by
  obtain ⟨G, hG, -, -, s, hs, -⟩ := C.isSymmetricMonoidal.segal 2
  obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 2)
  let U : SSet.{u} := (underlying C.proj : SSet.{u})
  have hπ : lift (G 0) (G 1) ≫ Limits.Pi.lift ![fst U U, snd U U] = Limits.Pi.lift G := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Limits.Pi.lift_π, Limits.Pi.lift_π]
    fin_cases i
    exacts [lift_fst _ _, lift_snd _ _]
  refine ⟨Limits.Pi.lift ![fst U U, snd U U] ≫ s ≫ F, F, G, hF, hG, ?_⟩
  have h := hs.comp_right F
  rw [Category.id_comp, ← hπ, Category.assoc, Category.assoc] at h
  exact h

/-- A symmetric monoidal infinity-category has a unit object. -/
theorem exists_unitObject (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ x, C.IsUnitObject x := by
  let hP := isOperatorCategory_homotopyIndex C
  obtain ⟨z, -⟩ := exists_fibreObj_eq C (emptyObj hP) (obj_emptyObj hP)
  obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 0)
  exact ⟨F.app _ z, F, z, hF, rfl⟩

/-- If the tensor product preserves small colimits in each variable and the unit is compact, every
dualisable object is compact. -/
theorem isCardinalCompact_of_isDualisable_of_preservesColimits
    (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hu : ∀ z, C.IsUnitObject z → SSet.IsCardinalCompact.{w} ℵ₀ z)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : IsDualisable C.proj x) :
    SSet.IsCardinalCompact.{w} ℵ₀ x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨hp⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (objColour x) (objColour y) hy
  let _ : ExactPairing (objColour y) (objColour x) := BraidedCategory.exactPairing_swap _ _
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  obtain ⟨adj⟩ := exists_adjunction_of_exactPairing hT x y
  obtain ⟨z, hz⟩ := exists_unitObject C
  have hz' := adj.isCardinalCompact_app
    (fun K hK p c _ hc => (hC T hT).2 y K hK p c hc) (hu z hz)
  obtain ⟨i⟩ := nonempty_iso_tensor_unit hT x hz
  exact isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ hz'

/-- In a presentably symmetric monoidal infinity-category with compact unit every dualisable
object is compact. -/
theorem isCardinalCompact_of_isDualisable (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hu : ∀ z, C.IsUnitObject z → SSet.IsCardinalCompact.{w} ℵ₀ z)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : IsDualisable C.proj x) :
    SSet.IsCardinalCompact.{w} ℵ₀ x :=
  isCardinalCompact_of_isDualisable_of_preservesColimits hC.2 hu hx

end Operators

end InfinityCat
