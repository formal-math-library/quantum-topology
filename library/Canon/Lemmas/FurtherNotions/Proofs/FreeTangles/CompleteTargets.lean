import Canon.Lemmas.FurtherNotions.FreeTangles.CellUlift
import Canon.Lemmas.FurtherNotions.Proofs.FreeTangles.PointedRestriction
import Canon.TangleGeneral.Assembly.Proofs.AllDimensions
import Canon.TangleGeneral.Free.Proofs.Freeness.Adjoints
import Canon.TangleGeneral.Free.Proofs.Freeness.Descent

/-!
# The pointed tangle hypothesis in every universe

The framed tangles are small, so a lifting problem for evaluation at the framed point, with values
in a complete target of a large universe, lies in a small subdiagram.  That lies in a small one onto
which countable diagrams retract; the latter is again complete with adjoints and is the lift of a
target in the universe of the tangles, where the pointed tangle hypothesis applies.

## Main definitions

* `FurtherNotions.FreeTangles.pointBoundary k n`: the empty tangles on the boundary of the framed point.

## Main results

* `FurtherNotions.FreeTangles.isWeakEquivalence_map_point`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherTangle TangleGeneral TangleGeneral.Freeness

noncomputable section

namespace FurtherNotions.FreeTangles

/-- The boundary of the framed point consists of empty tangles, on these intervals. -/
def pointBoundary (k n : ℕ) : representableBoundary.{u} (cellIndex (k + n) k) ⟶
    HigherBord.IntN (k + n) ⋙ SSet.uliftFunctor.{u, 0} :=
  (boundaryUlift.{u} _).hom ≫ Functor.whiskerRight (representableBoundaryι _ ≫
    representable.desc (Tang.pointIntervals k n)) SSet.uliftFunctor.{u, 0}

/-- The boundary of the framed point consists of empty tangles. -/
theorem boundaryι_desc_point (k n : ℕ) : representableBoundaryι.{u} (cellIndex (k + n) k) ≫
      representable.desc (C := Tang 0 k n ⋙ SSet.uliftFunctor.{u, 0})
        (ULift.up (Tang.point 0 k n)) =
    pointBoundary.{u} k n ≫ Functor.whiskerRight (Tang.empty 0 k n) SSet.uliftFunctor.{u, 0} := by
  rw [← cellUlift_desc, boundaryι_cellUlift_assoc, ← Functor.whiskerRight_comp,
    Tang.cellBoundary_point, Functor.whiskerRight_comp, ← Category.assoc]
  rfl

/-- The pointed tangle hypothesis for the lift of a target in the universe of the tangles. -/
theorem isWeakEquivalence_map_point_uliftFunctor {n k : ℕ} {Z : NUpleSimplicialSpace.{0} (k + n)}
    (hZ : IsTangleTarget k Z) (z : Z.Obj) :
    IsWeakEquivalence (pointedMapSpace.map (pointBoundary.{u} k n) _ (boundaryι_desc_point.{u} k n)
      (Z ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up z)) :=
  isWeakEquivalence_map_isIso_comp ((isWeakEquivalence_map_uliftFunctor_iff.{u} _ _
    (Tang.cellBoundary_point 0 k n) Z z).2 (Higher.evOriginEquivalence k n Z hZ z))
    (boundaryι_cellUlift _) rfl (cellUlift_desc _) _

/-- **The framed tangles are free on the framed point among complete targets.**  For every complete
target with adjoints, in any universe, and every object of it, evaluation at the framed point is a
weak equivalence from the pointed maps out of the lifted tangles to the `k`-endomorphisms. -/
theorem isWeakEquivalence_map_point (n k : ℕ) (X : NUpleSimplicialSpace.{u} (k + n))
    (hX : IsCompleteNFoldSegal X) (hA : HasAdjoints X) (x : X.Obj) :
    IsWeakEquivalence (Y := kEnd k X x)
      (pointedMapSpace.map (pointBoundary.{u} k n) _ (boundaryι_desc_point.{u} k n) X x) := by
  have hK : ∀ K, SSet.KanComplex (X.obj K) := fun K ↦ hX.2.1 K.unop
  have hsmall : ∀ B : NUpleSimplicialSpace.{0} (k + n),
      IsSmallDiagram (B ⋙ SSet.uliftFunctor.{u, 0}) := fun B K m ↦
    small_map (Equiv.ulift.{u, 0} : ULift.{u} ((B.obj K).obj m) ≃ _)
  have hcell : IsSmallDiagram (representable.{u} (cellIndex (k + n) k)) := fun K m ↦
    small_map (Equiv.ulift.{u, 0} : ULift.{u} (K.unop ⟶ cellIndex (k + n) k) ≃ _)
  have hboundary : IsSmallDiagram (representableBoundary.{u} (cellIndex (k + n) k)) := fun K m ↦
    have := hcell K m
    small_of_injective (β := ((representable.{u} (cellIndex (k + n) k)).obj K).obj m)
      (f := fun f ↦ f.1) fun _ _ h ↦ Subtype.ext h
  refine isWeakEquivalence_map_of_subDiagrams _ _ _ (hsmall _) (hsmall _) hboundary hcell
    (d := op (cellIndex (k + n) k)) (ULift.up (𝟙 _)) hK x fun T hT ↦ ?_
  obtain ⟨Y, hTY, hYs, hY⟩ := exists_small_retractsCountable T hT
  obtain ⟨Z, ⟨e⟩, hZ, -⟩ := exists_isTangleTarget_iso_ulift (k := 0) hYs.isSmallDiagram
    (hY.isNFoldSegal hK hX.1) (fun S ↦ hY.kanComplex hK (op S))
    (fun i _ ↦ hY.satisfiesCSS hK hX.1 (hX.2.2 i))
    (fun j _ hjN ↦ hY.admitsAdjoints ((Nat.eq_zero_or_pos j).elim
      (fun h ↦ AdmitsAdjoints.of_eq_zero_or_lt X (Or.inl h)) fun h ↦ hA j h hjN))
    fun S _ hi ↦ absurd hi.choose_spec.1 (Nat.not_lt_zero _)
  have hZ' : IsTangleTarget k Z := ⟨hZ.1, hZ.2, fun i _ ↦ hZ.3 i (Nat.zero_le _),
    fun j _ ↦ hZ.4 j (Nat.zero_le j)⟩
  refine ⟨Y, hTY, hY.kanComplex hK, fun y ↦ ?_⟩
  have he : NUpleSimplicialSpace.objMap e.hom (NUpleSimplicialSpace.objMap e.inv y) = y :=
    ConcreteCategory.congr_hom (congr_app (congr_app e.inv_hom_id _) _) y
  rw [← he]
  exact isWeakEquivalence_map_of_iso _ _ _ e _
    (isWeakEquivalence_map_point_uliftFunctor hZ' (NUpleSimplicialSpace.objMap e.inv y).down)

end FurtherNotions.FreeTangles
