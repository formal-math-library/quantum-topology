import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.LanglandsTheory.UnitLocus.Connected
import Canon.Lemmas.LanglandsTheory.UnitLocus.Position
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre

/-!
# The unit of the affine Grassmannian

Two points with trivial modification over one tuple have one chain with trivialisation, so over a
local algebra with square roots of units they are one point with roots: the unit of the affine
Grassmannian at a rational point is unique, and it does not depend on the Borel torus.

## Main results

* `LanglandsTheory.Grassmannian.exists_hom_of_isTrivialModification`: the morphism of points.
* `LanglandsTheory.Grassmannian.hasPosition_zero_iff`: position zero is independent of the torus.
* `LanglandsTheory.Grassmannian.nonempty_iso_of_mem_orbitPoints_zero`: the unit is unique.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open scoped MonObj

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {n : ℕ}

section Roots

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Points with trivial modification over one tuple are related by a morphism** keeping the
trivialisations, over local algebras with square roots of units. -/
theorem exists_hom_of_isTrivialModification (hH : HopfAlgebra.IsReductive k H)
    {A B : RootedGrassmannianPoint k H X n} (hA : UnitLocus.IsTrivialModification A)
    (hB : UnitLocus.IsTrivialModification B) [IsLocalRing A.point.chain.algebra]
    [IsLocalRing B.point.chain.algebra]
    (hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i)) :
    ∃ φ : A ⟶ B, φ.hom.chain.map = g := by
  obtain ⟨f, ho, hg, hf⟩ := UnitLocus.exists_chainHom_of_isTrivialModification g hp hA hB
  obtain ⟨φ, rfl⟩ := exists_rootedHom_of_chainHom f hsq fun h => exists_runPushMap hH f h
  exact ⟨⟨φ, ho, hf⟩, hg⟩

variable {Λ Λ' : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Λ']
  [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Position zero is independent of the Borel torus.** -/
theorem hasPosition_zero_iff (P : HopfAlgebra.BorelTorus k H Λ)
    (P' : HopfAlgebra.BorelTorus k H Λ') (A : RootedGrassmannianPoint k H X 0) :
    A.HasPosition P 0 ↔ A.HasPosition P' 0 := by
  simp only [RootedGrassmannianPoint.HasPosition, GrassmannianPoint.HasPosition,
    UnitLocus.cocharacterPoint_zero]

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The units at a rational point do not depend on the Borel torus.** -/
theorem orbitPoints_zero_eq (P : HopfAlgebra.BorelTorus k H Λ)
    (P' : HopfAlgebra.BorelTorus k H Λ') (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    pointsOver x (orbitPoints P x 0) = pointsOver x (orbitPoints P' x 0) := by
  ext A
  rw [mem_pointsOver_orbitPoints, mem_pointsOver_orbitPoints]
  exact and_congr (iff_of_true (fun _ _ => le_rfl) fun _ _ => le_rfl) (hasPosition_zero_iff P P' _)

/-- **The unit is unique**: two points of position zero at a rational point are isomorphic. -/
theorem nonempty_iso_of_mem_orbitPoints_zero (hH : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H Λ) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {a b : (grassmannianGerbeAt (H := H) x).obj} (ha : a ∈ pointsOver x (orbitPoints P x 0))
    (hb : b ∈ pointsOver x (orbitPoints P x 0)) : Nonempty (a ≅ b) := by
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj
  rw [mem_pointsOver_orbitPoints] at ha hb
  obtain ⟨ea, -⟩ := ha.2
  obtain ⟨eb, -⟩ := hb.2
  let g : A.point.chain.algebra ⟶ B.point.chain.algebra := (ea ≪≫ eb.symm).hom
  let ra : k ≃+* A.point.chain.algebra := (CommAlgCat.algEquivOfIso ea.symm).toRingEquiv
  let rb : k ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eb.symm).toRingEquiv
  have : IsLocalRing A.point.chain.algebra := ra.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  have hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩
  have hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i) := fun i => by
    refine (b.property i).trans ?_
    rw [a.property, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  obtain ⟨φ, hφ⟩ := exists_hom_of_isTrivialModification hH
    (UnitLocus.isTrivialModification_of_hasPosition_zero (P := P) A ha.2)
    (UnitLocus.isTrivialModification_of_hasPosition_zero (P := P) B hb.2) hsq g hp
  let ψ : a ⟶ b := ObjectProperty.homMk (ObjectProperty.homMk φ)
  have hψ : (grassmannianGerbeAt (H := H) x).p.map ψ = (ea ≪≫ eb.symm).hom := hφ
  have := (grassmannianGerbeAt (H := H) x).isStronglyCocartesian ψ
  have : IsIso ((grassmannianGerbeAt (H := H) x).p.map ψ) := hψ ▸ Iso.isIso_hom _
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (grassmannianGerbeAt (H := H) x).p
    ((grassmannianGerbeAt (H := H) x).p.map ψ) ψ
  exact ⟨asIso ψ⟩

end Roots

end LanglandsTheory.Grassmannian
