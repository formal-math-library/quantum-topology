import Canon.Lemmas.LanglandsTheory.Hecke.KeepsUniversal
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.DGPointTensor
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.DGTransports

/-!
# Squares of transports with base change

A square of transports of parts over animated algebras whose cylinder gives a pointwise
equivalence to the fibre product by paths keeps universal arrows under tensoring on dg points
when the transport below it is universally left adjointable: the square on dg points is that of
dg points of the maps of prestacks, up to isomorphisms of spaces.

## Main results

* `LanglandsTheory.Hecke.keepsTensor_dgPartSquare`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {n m : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ}
  {f : x ⟶ y}

omit [CharZero k] in
/-- Equal homotopies give equal homotopies of dg points. -/
theorem dgPointsHomotopy_congr {X Y : Prestack k}
    {h h' : X.points ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Y.points} (e : h = h')
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) (hh' : h' ≫ Y.proj = fst _ _ ≫ X.proj) :
    Prestack.dgPointsHomotopy h hh = Prestack.dgPointsHomotopy h' hh' := by
  subst e
  rfl

variable [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hW : SSet.leftFibrations (lift ω a))

/-- **A square of transports with a pointwise equivalence to the fibre product by paths keeps
universal arrows under tensoring** on dg points, when the transport below is universally left
adjointable. -/
theorem keepsTensor_dgPartSquare (T : PartTransport ω a f) (S : Fin m → PartSquare T) (i : Fin m)
    (φ : operationPrestack ω a hW ((SubOperation.toOperation σ).obj x) ⟶
      Prestack.fibreProduct (targetMap hW (S i).pushTransport)
        (targetMap hW (S i).rightTransport))
    (hφ₁ : φ ≫ Prestack.fibreProduct.fst _ _ = targetMap hW (S i).leftTransport)
    (hφ₂ : φ ≫ Prestack.fibreProduct.snd _ _ = targetMap hW T)
    (hφ₃ : Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
      (targetMap hW (S i).pushTransport).hom (targetMap hW (S i).rightTransport).hom =
        (S i).cylinder)
    (hφ : Prestack.IsPointwiseEquivalence φ)
    (hU : Prestack.IsUniversallyLeftAdjointable (targetMap hW (S i).pushTransport)) :
    (partsChange (dgTransport T) fun j => dgPartSquare (S j)).KeepsTensor
      (isCoCartesianFamily_moduleFamilyProj (k := k)) i := by
  let hq := isCoCartesianFamily_moduleFamilyProj (k := k)
  let I := fun z : SubOperation π σ =>
    operationDGPointsIso hW ((SubOperation.toOperation σ).obj z)
  let hI := fun z : SubOperation π σ =>
    operationDGPointsIso_hom_base hW ((SubOperation.toOperation σ).obj z)
  have hbase : (I x).hom ≫ (dgTransport T).target =
      (dgPointsChange φ).base ≫ (I y).hom :=
    (operationDGPointsIso_hom_dgTarget hW T).trans
      (congrArg (fun h => Prestack.dgPointsMap h ≫ (I y).hom) hφ₂.symm)
  have hleft : (I x).hom ≫ (dgTransport (S i).leftTransport).target =
      (dgPointsChange φ).left 0 ≫ (I (S i).left).hom :=
    (operationDGPointsIso_hom_dgTarget hW (S i).leftTransport).trans
      (congrArg (fun h => Prestack.dgPointsMap h ≫ (I (S i).left).hom) hφ₁.symm)
  have hpath : (I x).hom ▷ Δ[1] ≫ dgCylinder (S i).cylinder (S i).isCylinder.2.2.1 =
      (dgPointsChange φ).path 0 ≫ (I (S i).right).hom :=
    (operationDGPointsIso_hom_dgCylinder hW (S i).cylinder (S i).isCylinder.2.2.1).trans
      (congrArg (· ≫ (I (S i).right).hom)
        (dgPointsHomotopy_congr hφ₃.symm _ (points_homotopy_proj φ)))
  refine ChangeFamily.keepsTensor_of_keepsUniversal
    (ChangeFamily.keepsUniversal_of_iso (i' := 0) (F' := dgPointsChange φ) (I x) (hI x) (I y)
      (hI y) (I (S i).left) (hI _) (I (S i).right) (hI _) hbase hleft
      (operationDGPointsIso_hom_dgTarget hW (S i).pushTransport)
      (operationDGPointsIso_hom_dgTarget hW (S i).rightTransport) hpath
      fun A Z η hη η' hη' => isUniversalArrowTo_dgPointsChange φ hq hφ hU A Z η hη η' hη')
    (keepsProjection_of_iso (t' := (dgPointsChange φ).base)
      (ht' := (dgPointsChange φ).base_over) (I x) (hI x) (I y) (hI y) hbase
      fun u hu B => isUniversalArrowTo_whiskerRight_dgPointsMap hq
        (isUniversallyLeftAdjointable_comp_snd φ hq hφ hU) hu B)

end LanglandsTheory.Hecke

end
