/-
Attaching a disc along a collar acts as the official module category of a marked interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.CollarElements
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.AttachedAction

/-!
# The action given by a collar

A collar of an interval in the boundary of a surface attaches discs to the surface.  The proofs
read off an action on the value of a disc functor on the surface.  When the values are those of an
official factorization homology with the module category of the interval, this is the official
action.

## Main results

* `Published2.Links.FactorizationHomology.exists_collarAction_iso`: the official action.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology
  FactorizationHomology.Bridge FactorizationHomology.Mfld2Op PrTensor PrTensor.PrOp.Fam

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} [MonoidalCategory.MonoidalRightAction A.carrier M.carrier]

/-- **The action given by a collar is the official one**: when `M` is the module category of an
interval in the boundary of `S` with collar `c`, for the factorization homology `𝔽`, the action
`FactorizationHomology.Bridge.collarAction` on `M` is the right action of `A`, in any coordinates
that are the objects of `A` at one plane.  The equivalence of the value beside a disc with the pairs
of objects, which the proofs assume, holds. -/
theorem exists_collarAction_iso (hM : IsIntervalModuleOf 𝔽 c A θ M) (hc : Surface.IsProperAtEnd c)
    {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η : K.one ≅ planeIn hM.2.1) :
    ∃ _ : (pairingFunctor K (X₀ := ⟨single S, trivial⟩) (Xd := ⟨withDisk S, trivial⟩)
        (Fam.memberHom (withDisk S) 0) (Fam.memberHom (withDisk S) 1)).IsEquivalence,
      Nonempty (collarAction K (hd := trivial) (surfaceEquiv hM.2.1) c hc ≅
        MonoidalCategory.MonoidalRightAction.curriedAction A.carrier M.carrier) :=
  exists_attachedAction_iso hM η

end Published2.Links.FactorizationHomology
