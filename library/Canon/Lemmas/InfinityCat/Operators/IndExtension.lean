import Canon.InfinityCat.IndSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.Operators.Retract

/-!
# Compact objects of a symmetric monoidal Ind-completion

Let `j : C₀ ⟶ A` exhibit `A` as `Ind(C₀)` with the extended tensor product.  The unit object of
`A` is the image of the one of `C₀`, so it is compact.  If every object of `C₀` is dualisable and
idempotents split in the homotopy category of `A`, every compact object of `A` is dualisable,
being a retract of the image of a dualisable object.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.Operators.isCardinalCompact_of_isUnitObject`: the unit of `Ind(C₀)` is compact.
* `InfinityCat.Operators.isDualisable_of_isCardinalCompact`: its compact objects are dualisable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- Two targets over `{*, 1}` of coCartesian edges out of objects over `{*}` are isomorphic. -/
theorem nonempty_iso_of_isCoCartesianEdge_pt_zero {z z' : C.total _⦋0⦌}
    (hz : z ∈ (fibre C.proj (NFin.pt 0)).obj (op ⦋0⦌))
    (hz' : z' ∈ (fibre C.proj (NFin.pt 0)).obj (op ⦋0⦌))
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (e : Edge z x.1) (e' : Edge z' y.1)
    (he : IsCoCartesianEdge C.proj e.edge) (he' : IsCoCartesianEdge C.proj e'.edge) :
    Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying C.proj : SSet.{u}))
      x ≅ Truncated.HomotopyCategory.mk y) := by
  let hP := isOperatorCategory_homotopyIndex C
  let X : Colour (homotopyIndex C.proj) := ((underlyingToColours C).obj (Truncated.HomotopyCategory.mk x))
  let Y : Colour (homotopyIndex C.proj) := ((underlyingToColours C).obj (Truncated.HomotopyCategory.mk y))
  have hsel : ∀ (v : C.total _⦋0⦌), v ∈ (fibre C.proj (NFin.pt 0)).obj (op ⦋0⦌) →
      ∀ (V : Colour (homotopyIndex C.proj)) (f : Truncated.HomotopyCategory.mk v ⟶ V.1),
        selection f = noPoint _ := fun v hv V f => by
    funext (k : Fin ((homotopyIndex C.proj).obj _).card)
    exact (Fin.cast (congrArg FinPtd.card ((mem_fibre_iff C v).1 hv)) k).elim0
  let f : Truncated.HomotopyCategory.mk z ⟶ X.1 := edgeClass C e
  let g : Truncated.HomotopyCategory.mk z' ⟶ Y.1 := edgeClass C e'
  let iX : X ≅ unitColour hP := descIso (f := f) (g := unitOp hP _)
    (isUniversalArrow_edgeClass C he) (isUniversalArrow_unitOp hP _)
    (by rw [hsel z hz, selection_unitOp])
  let iY : Y ≅ unitColour hP := descIso (f := g) (g := unitOp hP _)
    (isUniversalArrow_edgeClass C he') (isUniversalArrow_unitOp hP _)
    (by rw [hsel z' hz', selection_unitOp])
  exact ⟨(underlyingToColours C).preimageIso (iX ≪≫ iY.symm)⟩

/-- A unit object is the target of a coCartesian edge out of an object over `{*}`. -/
theorem exists_edge_of_isUnitObject {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) :
    ∃ (z : C.total _⦋0⦌) (_ : z ∈ (fibre C.proj (NFin.pt 0)).obj (op ⦋0⦌)) (e : Edge z x.1),
      IsCoCartesianEdge C.proj e.edge := by
  obtain ⟨F, z, ⟨h, hh, h₀, h₁⟩, rfl⟩ := hx
  let i : (⟨fibre C.proj (NFin.pt 0), inferInstance⟩ : QCat.{u}) ⟶ ⟨C.total, inferInstance⟩ :=
    ObjectProperty.homMk (fibre C.proj (NFin.pt 0)).ι
  let G : (⟨fibre C.proj (NFin.pt 0), inferInstance⟩ : QCat.{u}) ⟶ ⟨C.total, inferInstance⟩ :=
    ObjectProperty.homMk (F ≫ (fibre C.proj (NFin.pt 1)).ι)
  exact ⟨z.1, z.2, TwoCells.componentEdge (f := i) (g := G) h h₀ h₁ z, hh.2 z⟩

/-- A unit object of the target of a symmetric monoidal functor is isomorphic to the image of an
object. -/
theorem exists_iso_map_of_isUnitObject {F : C.total ⟶ D.total}
    (hF : IsSymMonFunctor C.proj D.proj F) {x : (underlying D.proj : SSet.{u}) _⦋0⦌}
    (hx : D.IsUnitObject x) :
    ∃ a : (underlying C.proj : SSet.{u}) _⦋0⦌, Nonempty
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying D.proj : SSet.{u}))
        ((underlyingMap F hF.1).app _ a) ≅ Truncated.HomotopyCategory.mk x) := by
  obtain ⟨z, hz, e, he⟩ := exists_edge_of_isUnitObject hx
  let hP := isOperatorCategory_homotopyIndex C
  obtain ⟨z₀, hz₀⟩ := exists_fibreObj_eq C (emptyObj hP) (obj_emptyObj hP)
  have hobj : nerveEquiv ((projNerve C).app _ z₀.1) = FinPtd.of.{u} 0 :=
    (mem_fibre_iff C z₀.1).1 z₀.2
  obtain ⟨v, e₀, hv, he₀⟩ := IsCoCartesianFibration.exists_edge (p := projNerve C)
    C.isSymmetricMonoidal.isCoCartesianFibration z₀.1 (S := FinPtd.of.{u} 1) (noPoint _)
  have htgt : (projNerve C).app _ v = nerveEquiv.symm (FinPtd.of.{u} 1) :=
    (e₀.map (projNerve C)).tgt_eq.symm.trans
      ((congrArg ((nerve FinPtd.{u}).δ 0) hv).trans (nerve.edgeMk (noPoint _)).tgt_eq)
  let a : (underlying C.proj : SSet.{u}) _⦋0⦌ :=
    ⟨v, (mem_fibre_iff C v).2 ((congrArg nerveEquiv htgt).trans (Equiv.apply_symm_apply _ _))⟩
  exact ⟨a, nonempty_iso_of_isCoCartesianEdge_pt_zero
    ((fibreMap F hF.1 (NFin.pt 0)).app _ z₀).2 hz (x := (underlyingMap F hF.1).app _ a) (y := x)
    (e₀.map F) e (hF.2 _ he₀) he⟩

variable {A : SymmetricMonoidalInfinityCategory.{u}} {j : C.total ⟶ A.total}

/-- The unit object of `Ind(C₀)` is compact. -/
theorem isCardinalCompact_of_isUnitObject (hj : C.IsIndExtension.{w} A j)
    {x : (underlying A.proj : SSet.{u}) _⦋0⦌} (hx : A.IsUnitObject x) :
    SSet.IsCardinalCompact.{w} ℵ₀ x := by
  obtain ⟨h, ⟨_, _, -, -, hcpt, -⟩, -⟩ := hj
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_map_of_isUnitObject h hx
  exact isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ (hcpt a)

/-- If the objects of `C₀` are dualisable and idempotents split in the homotopy category of
`Ind(C₀)`, compact objects of `Ind(C₀)` are dualisable. -/
theorem isDualisable_of_isCardinalCompact (hj : C.IsIndExtension.{w} A j)
    (hdual : ∀ a : (underlying C.proj : SSet.{u}) _⦋0⦌, IsDualisable C.proj a)
    [IsIdempotentComplete ((truncation 2).obj (underlying A.proj : SSet.{u})).HomotopyCategory]
    {x : (underlying A.proj : SSet.{u}) _⦋0⦌} (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) :
    IsDualisable A.proj x := by
  obtain ⟨h, hind, -⟩ := hj
  obtain ⟨a, ⟨r⟩⟩ := hind.exists_retract hx
  exact isDualisable_of_retract r (isDualisable_map h (hdual a))

end Operators

end InfinityCat
