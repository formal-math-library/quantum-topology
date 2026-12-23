import Canon.Lemmas.LanglandsSatake.Fibre.NaturalInvariance
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle

/-!
# The invariance isomorphism as an isomorphism of functors on Satake modules

The normalised identifications of the inverse images of Satake modules along the action and the
projection of the jets form one isomorphism of functors, for the underived and for the derived
inverse image.

## Main results

* `LanglandsSatake.nonempty_satakeModule_pullback_iso`: for the inverse image of modules.
* `LanglandsSatake.nonempty_satakeModule_derivedInverseImage_iso`: for the derived inverse image.
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

/-- **On Satake modules the inverse images along the action and the projection of the jets are
isomorphic functors.** -/
theorem nonempty_satakeModule_pullback_iso :
    Nonempty ((ρ.IsSatakeModule P N).ι ⋙
        (transferBimodule (ρ.ambientAction N)).sheafTensorOnSheaves ≅
      (ρ.IsSatakeModule P N).ι ⋙
        (transferBimodule (Y := (Over.map (Spec.map (CommRingCat.ofHom
          (algebraMap k (JetAlgebra k H (2 * N)))))).obj
            (ρ.latticeAmbient N (JetAlgebra k H (2 * N))))
          (ρ.ambientProjection N (JetAlgebra k H (2 * N)))).sheafTensorOnSheaves) := by
  obtain ⟨θ, hθ⟩ := exists_natural_invariance_ambient ρ N
  refine ⟨NatIso.ofComponents (fun A => θ A.obj A.property.1.1.1 A.property.2.2) fun {A B} f => ?_⟩
  exact hθ A.obj B.obj _ B.property.1.1.1 _ B.property.2.2 f.hom

/-- **On Satake modules the derived inverse images along the action and the projection of the jets
are isomorphic functors.** -/
theorem nonempty_satakeModule_derivedInverseImage_iso
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))).obj
        (ρ.latticeAmbient N (JetAlgebra k H (2 * N))))))] (n : ℤ) :
    Nonempty ((ρ.IsSatakeModule P N).ι ⋙ DerivedCategory.singleFunctor _ n ⋙
        derivedInverseImage (ρ.ambientAction N) ≅
      (ρ.IsSatakeModule P N).ι ⋙ DerivedCategory.singleFunctor _ n ⋙
        derivedInverseImage (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) := by
  have := ρ.smooth_latticeAmbient N k
  have := ρ.smooth_latticeAmbient_jets N
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection N
  have a := derivedInverseImageSingleIso (ρ.ambientAction N) n
  have b := derivedInverseImageSingleIso (ρ.ambientProjection N (JetAlgebra k H (2 * N))) n
  exact (nonempty_satakeModule_pullback_iso ρ P N).map fun e =>
    Functor.isoWhiskerLeft _ a ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b.symm

end LanglandsSatake

end
