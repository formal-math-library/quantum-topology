import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps

/-!
# Square roots over local algebras exist and are unique

Over the identity operation there are no split runs, so a root is one line for each run, and over
a local algebra the relative determinant of a run of a connected reductive group is free: the unit
line squares to it.  When every unit is a square any two roots over one point of the Grassmannian
are related by a morphism over the identity of the chain, so over an algebraically closed field
the gerbe of roots has the same isomorphism classes of rational points as the Grassmannian.

## Main results

* `LanglandsTheory.Grassmannian.exists_rootedChainPoint`: a root exists.
* `LanglandsTheory.Grassmannian.exists_hom_of_chainHom`: it is unique up to isomorphism.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation
open scoped TensorProduct

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- **A chain over the identity operation and a local algebra has a square root** of its relative
determinant, for a connected reductive group. -/
theorem exists_rootedChainPoint (hH : HopfAlgebra.IsReductive k H)
    (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (hC : C.operation = identity (FactorisationColour.whole n true)) [IsLocalRing C.algebra] :
    ∃ A : RootedChainPoint.{u, u + 1} k H X, A.chain = C := by
  have hno : ∀ {D₁ D₂ D₃ : RootSet C.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃ :=
    not_isSplit_identity hC
  let e := fun D : RootSet C.operation =>
    have := LanglandsSpectral.invertible_runDet_chainPoint hH C D
    (Module.Invertible.free_iff_linearEquiv.1
      (Module.free_of_flat_of_isLocalRing : Module.Free C.algebra (C.RunDet D))).some
  exact ⟨{
    chain := C
    root := fun _ => ModuleCat.of C.algebra C.algebra
    invertible := fun _ => inferInstanceAs (Module.Invertible C.algebra C.algebra)
    square := fun D =>
      (e D).symm.toLinearMap ∘ₗ (TensorProduct.lid C.algebra C.algebra).toLinearMap
    square_bijective := fun D =>
      ((TensorProduct.lid C.algebra C.algebra).trans (e D).symm).bijective
    mul := fun h => (hno h).elim
    mul_bijective := fun h => (hno h).elim
    square_mul := fun h => (hno h).elim
    mul_mul := fun h => (hno h).elim
    mul_swap := fun h => (hno h).elim }, rfl⟩

/-- **A map of chains that keeps the trivialisations lifts to the roots** over local algebras
in which every unit is a square, so roots over one point are isomorphic. -/
theorem exists_hom_of_chainHom (hH : HopfAlgebra.IsReductive k H)
    {A B : RootedGrassmannianPoint k H X n} [IsLocalRing A.point.chain.algebra]
    [IsLocalRing B.point.chain.algebra]
    (hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c)
    (f : ChainPoint.Hom A.point.chain B.point.chain)
    (ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm))
    (hf : B.frame ≫ (ChainPoint.pushTorsor f (L := Set.univ) (L' := Set.univ)
        (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
        (start_le_lift A.isHecke B.isHecke A.not_precedes f.operation)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom f (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)) ≫ A.frame) :
    ∃ φ : A ⟶ B, φ.hom.chain = f := by
  obtain ⟨φ, rfl⟩ := exists_rootedHom_of_chainHom f hsq fun h => exists_runPushMap hH f h
  exact ⟨⟨φ, ho, hf⟩, rfl⟩

end LanglandsTheory.Grassmannian

end
