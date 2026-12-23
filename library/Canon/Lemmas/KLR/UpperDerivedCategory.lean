import Canon.KLR.UpperDerivedCategory
import Canon.Lemmas.Homology.ZeroDifferential
import Canon.Lemmas.KLR.TensorProductModuleExamples

/-!
# The cohomology of the complexes of `C↑` over a tensor product algebra

The cohomology modules of the complex of modules underlying a complex of `C↑` are functors
that send the quasi-isomorphisms to isomorphisms, so they factor through the derived category:
complexes that are isomorphic in the derived category have isomorphic cohomology modules, and
a morphism of complexes that becomes an isomorphism in the derived category is a
quasi-isomorphism.

## Main definitions

* `KLR.TensorProductAlgebra.upperCohomology c d Q lam ν n`: the cohomology module of degree
  `n` of the underlying complex of modules, as a functor on the complexes of `C↑`.
-/

universe u v

open CategoryTheory Limits GradedModuleCatB

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)
  [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)]

/-- The cohomology module of degree `n` of the complex of modules underlying a complex of
`C↑`, as a functor. -/
noncomputable def upperCohomology (n : ℤ) :
    (upperComplexes c d Q lam ν).FullSubcategory ⥤
      ModuleCat.{max u v} (TensorProductAlgebra Q lam ν) :=
  (upperComplexes c d Q lam ν).ι ⋙
    (FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor _ _ n

/-- The cohomology functors send the quasi-isomorphisms to isomorphisms. -/
theorem isInvertedBy_upperCohomology (n : ℤ) :
    (upperQuasiIso c d Q lam ν).IsInvertedBy (upperCohomology c d Q lam ν n) := by
  intro C D f hf
  have : QuasiIso (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).map
    f.hom) := hf
  change IsIso (HomologicalComplex.homologyMap
    (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) n)
  infer_instance

/-- Two complexes of `C↑` that are isomorphic in the derived category have isomorphic
cohomology modules. -/
theorem nonempty_homology_iso_of_iso {C D : (upperComplexes c d Q lam ν).FullSubcategory}
    (e : (upperQuasiIso c d Q lam ν).Q.obj C ≅ (upperQuasiIso c d Q lam ν).Q.obj D) (n : ℤ) :
    Nonempty
      ((((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          C.obj).homology n ≅
        (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          D.obj).homology n) :=
  ⟨(Localization.Construction.lift (upperCohomology c d Q lam ν n)
    (isInvertedBy_upperCohomology c d Q lam ν n)).mapIso e⟩

/-- A morphism of complexes of `C↑` that becomes an isomorphism in the derived category is a
quasi-isomorphism. -/
theorem quasiIso_of_isIso_Q_map {C D : (upperComplexes c d Q lam ν).FullSubcategory} (f : C ⟶ D)
    (hf : IsIso ((upperQuasiIso c d Q lam ν).Q.map f)) :
    QuasiIso (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).map
      f.hom) := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 ?_⟩
  have h1 : IsIso ((Localization.Construction.lift (upperCohomology c d Q lam ν n)
      (isInvertedBy_upperCohomology c d Q lam ν n)).map ((upperQuasiIso c d Q lam ν).Q.map f)) :=
    inferInstance
  exact h1

/-- The module underlying the zero object of `V^λ_α` is zero. -/
theorem isZero_forget_fdZero :
    IsZero ((FMod.forget c d Q lam ν).obj (fdZero k (grading c d Q lam ν))) :=
  have : Subsingleton ((FMod.forget c d Q lam ν).obj (fdZero k (grading c d Q lam ν))) :=
    (inferInstance : Subsingleton PUnit.{max u v + 1})
  ModuleCat.isZero_of_subsingleton _

end TensorProductAlgebra

end KLR
