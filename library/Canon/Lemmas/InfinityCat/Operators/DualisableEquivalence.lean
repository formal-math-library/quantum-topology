import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.OverEquivalentVertices
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Equivalences reflect dualisable objects

A symmetric monoidal equivalence has a symmetric monoidal inverse, so an object whose image is
dualisable is dualisable.

## Main results

* `InfinityCat.Operators.isDualisable_of_iso`: dualisability is invariant under isomorphism.
* `InfinityCat.IsEquivalence.isDualisable_of_app`: equivalences reflect dualisable objects.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators

noncomputable section

namespace InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- An object isomorphic to a dualisable one in the homotopy category is dualisable. -/
theorem isDualisable_of_iso {x b : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying C.proj : SSet.{u})) x ≅
      Truncated.HomotopyCategory.mk b)
    (hb : IsDualisable C.proj b) : IsDualisable C.proj x := by
  let F := underlyingToColours C
  obtain ⟨y, hy⟩ := hb
  obtain ⟨h⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (F.obj (Truncated.HomotopyCategory.mk b)) (F.obj (Truncated.HomotopyCategory.mk y)) hy
  let := exactPairingCongrLeft (Y := F.obj (Truncated.HomotopyCategory.mk y)) (F.mapIso e)
  exact ⟨y, isDualPair_of_exactPairing (isOperatorCategory_homotopyIndex C)
    (F.obj (Truncated.HomotopyCategory.mk x)) (F.obj (Truncated.HomotopyCategory.mk y))⟩

end InfinityCat.Operators

namespace InfinityCat

/-- An object that a symmetric monoidal equivalence sends to a dualisable one is dualisable. -/
theorem IsEquivalence.isDualisable_of_app {C D : SymmetricMonoidalInfinityCategory.{u}}
    {F : C.total ⟶ D.total} (hF : IsSymMonFunctor C.proj D.proj F) (hFe : IsEquivalence F)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : IsDualisable D.proj ((InfinityCat.underlyingMap F hF.1).app _ x)) :
    IsDualisable C.proj x := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨-, -, g, hg, hgc, h₁, -⟩ :=
    CatTransfer.exists_inverse_preserving hC hD (hFe.isEquivalenceOver hC hD hF.1)
  obtain ⟨x', hx', ⟨i⟩⟩ := h₁.exists_iso_hoObj x.1 x rfl
  obtain rfl : (InfinityCat.underlyingMap g hg).app (Opposite.op ⦋0⦌)
      ((InfinityCat.underlyingMap F hF.1).app _ x) = x' := Subtype.ext hx'.symm
  exact isDualisable_of_iso (C := C) i (isDualisable_map (C := D) (D := C) ⟨hg, hgc⟩ hx)

end InfinityCat

end
