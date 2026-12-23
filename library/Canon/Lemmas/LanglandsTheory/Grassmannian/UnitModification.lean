import Canon.Lemmas.LanglandsTheory.Grassmannian.OrbitPoints
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitPoint
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange

/-!
# Position zero is trivial modification

At a rational point of the curve the rational points of position zero are exactly those whose
trivialisation extends over the point: the unit of the affine Grassmannian with its roots.

## Main results

* `LanglandsTheory.Grassmannian.mem_orbitPoints_zero_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **A rational point at `x` has position zero exactly when its modification is trivial.** -/
theorem mem_orbitPoints_zero_iff (hH : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H Λ) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {b : (grassmannianGerbeAt (H := H) x).obj}
    (hb : Nonempty (b.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k)) :
    b ∈ pointsOver x (orbitPoints P x 0) ↔ UnitLocus.IsTrivialModification b.obj.obj := by
  rw [mem_pointsOver_orbitPoints]
  refine ⟨fun h => UnitLocus.isTrivialModification_of_hasPosition_zero (P := P) _ h.2, fun h => ?_⟩
  obtain ⟨a, ha⟩ := exists_mem_orbitPoints hH P x (l := 0) fun _ _ => le_rfl
  rw [mem_pointsOver_orbitPoints] at ha
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj
  obtain ⟨ea, -⟩ := ha.2
  obtain ⟨eb⟩ := hb
  let g : A.point.chain.algebra ⟶ B.point.chain.algebra := (ea ≪≫ eb.symm).hom
  let rb : k ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eb.symm).toRingEquiv
  have : IsLocalRing A.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso ea.symm).toRingEquiv.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  have hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩
  have hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i) := fun i => by
    refine (b.property i).trans ?_
    rw [a.property, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  obtain ⟨φ, -⟩ := exists_hom_of_isTrivialModification hH
    (UnitLocus.isTrivialModification_of_hasPosition_zero (P := P) A ha.2) h hsq g hp
  exact ⟨ha.1, hasPosition_of_hom P 0 φ ⟨eb⟩ ha.2⟩

end LanglandsTheory.Grassmannian

end
