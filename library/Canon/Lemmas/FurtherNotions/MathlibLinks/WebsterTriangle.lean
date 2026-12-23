/-
Exact triangles of Webster's categories and Mathlib's derived category.
-/
import Canon.FoamCategories.Webster.DerivedCategory
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Exact triangles of `𝒱^λ` and distinguished triangles

A block of Webster's category `𝒱^λ` is a localization of complexes of finite-dimensional graded
modules over the algebra `T^λ_ν`. Forgetting the gradings sends it to Mathlib's derived category of
the category of modules over this algebra, `FurtherNotions.blockToDerived`, and this functor commutes
with the shift of complexes, `FurtherNotions.blockToDerivedShift`. It sends the triangles of
`FoamCat.Webster.IsExactTriangle` to distinguished triangles of Mathlib:
`FurtherNotions.distinguished_of_isExactTriangle`.
-/

universe u v w

open CategoryTheory Limits Pretriangulated

namespace FurtherNotions

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

variable [HasDerivedCategory.{w} (ModuleCat.{max u v} (TensorProductAlgebra Q ls ν))]

/-- A complex of graded modules in the derived category of modules over `T^λ_ν`. -/
noncomputable abbrev complexToDerived :
    CochainComplex (Mod C Q D ls ν) ℤ ⥤
      DerivedCategory (ModuleCat.{max u v} (TensorProductAlgebra Q ls ν)) :=
  (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).mapHomologicalComplex
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- Quasi-isomorphisms of complexes of `C↑` become isomorphisms. -/
theorem isInvertedBy_complexToDerived : (scaledQuasiIso C Q D ls ν).IsInvertedBy
    ((scaledComplexes C Q D ls ν).ι ⋙ complexToDerived C Q D ls ν) := fun _ _ _ hf =>
  Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ hf

/-- A block of `𝒱^λ` maps to the derived category of modules over the algebra `T^λ_ν`: the gradings
are forgotten. -/
noncomputable def blockToDerived : ScaledDerivedCategory C Q D ls ν ⥤
    DerivedCategory (ModuleCat.{max u v} (TensorProductAlgebra Q ls ν)) :=
  Localization.Construction.lift _ (isInvertedBy_complexToDerived C Q D ls ν)

/-- On complexes of `C↑` this is the functor `FurtherNotions.complexToDerived`. -/
theorem blockToDerived_map {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (blockToDerived C Q D ls ν).map ((scaledQuasiIso C Q D ls ν).Q.map f) =
      (complexToDerived C Q D ls ν).map f.hom :=
  (Functor.congr_hom (Localization.Construction.fac _
    (isInvertedBy_complexToDerived C Q D ls ν)) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))

omit [HasDerivedCategory (ModuleCat (TensorProductAlgebra Q ls ν))] in
/-- The shift of `𝒱^λ` on a morphism of complexes of `C↑`. -/
theorem shift_map (a t : ℤ) {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (shift C Q D ls ν a t).map ((scaledQuasiIso C Q D ls ν).Q.map f) =
      (scaledQuasiIso C Q D ls ν).Q.map ((shiftComplex C Q D ls ν a t).map f) :=
  (Functor.congr_hom (Localization.Construction.fac
    (shiftComplex C Q D ls ν a t ⋙ (scaledQuasiIso C Q D ls ν).Q) fun _ _ f hf =>
      Localization.inverts (scaledQuasiIso C Q D ls ν).Q _ _
        (shiftComplex_map_mem_scaledQuasiIso C Q D ls ν a t f hf)) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The functor on complexes of `C↑` commutes with their shift. -/
noncomputable def shiftComplexToDerived :
    (scaledQuasiIso C Q D ls ν).Q ⋙ shift C Q D ls ν 0 1 ⋙ blockToDerived C Q D ls ν ≅
      (scaledQuasiIso C Q D ls ν).Q ⋙ blockToDerived C Q D ls ν ⋙ shiftFunctor _ (1 : ℤ) :=
  NatIso.ofComponents
    (fun K => ((complexToDerived C Q D ls ν).commShiftIso (1 : ℤ)).app K.obj)
    fun {K L} f => by
      refine Eq.trans (congrArg (· ≫ _) ?_) <|
        (((complexToDerived C Q D ls ν).commShiftIso (1 : ℤ)).hom.naturality f.hom).trans <|
          congrArg (_ ≫ ·) ?_
      · exact (congrArg (blockToDerived C Q D ls ν).map (shift_map C Q D ls ν 0 1 f)).trans
          (blockToDerived_map C Q D ls ν _)
      · exact congrArg (shiftFunctor _ (1 : ℤ)).map (blockToDerived_map C Q D ls ν f).symm

/-- The functor `FurtherNotions.blockToDerived` commutes with the shift of complexes. -/
noncomputable def blockToDerivedShift :
    shift C Q D ls ν 0 1 ⋙ blockToDerived C Q D ls ν ≅
      blockToDerived C Q D ls ν ⋙ shiftFunctor _ (1 : ℤ) :=
  letI : Localization.Lifting (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν)
    ((scaledQuasiIso C Q D ls ν).Q ⋙ shift C Q D ls ν 0 1 ⋙ blockToDerived C Q D ls ν)
    (shift C Q D ls ν 0 1 ⋙ blockToDerived C Q D ls ν) := ⟨Iso.refl _⟩
  letI : Localization.Lifting (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν)
    ((scaledQuasiIso C Q D ls ν).Q ⋙ blockToDerived C Q D ls ν ⋙ shiftFunctor _ (1 : ℤ))
    (blockToDerived C Q D ls ν ⋙ shiftFunctor _ (1 : ℤ)) := ⟨Iso.refl _⟩
  Localization.liftNatIso (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) _ _ _ _
    (shiftComplexToDerived C Q D ls ν)

/-- The isomorphism at a complex of `C↑`. -/
theorem blockToDerivedShift_hom_app (K : Cplx C Q D ls ν) :
    (blockToDerivedShift C Q D ls ν).hom.app ((scaledQuasiIso C Q D ls ν).Q.obj K) =
      ((complexToDerived C Q D ls ν).commShiftIso (1 : ℤ)).hom.app K.obj := by
  dsimp only [blockToDerivedShift, Localization.liftNatIso]
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The triangle of a mapping cone becomes distinguished. -/
theorem complexToDerived_mapTriangle_mem {K L : CochainComplex (Mod C Q D ls ν) ℤ} (f : K ⟶ L) :
    (complexToDerived C Q D ls ν).mapTriangle.obj (CochainComplex.mappingCone.triangle f) ∈
      distTriang _ :=
  isomorphic_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _) _ <|
    (Functor.mapTriangleCompIso _ _).app _ ≪≫
      DerivedCategory.Q.mapTriangle.mapIso (CochainComplex.mappingCone.mapTriangleIso f
        (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν))

/-- The projection of the cone onto the shifted source is Mathlib's. -/
theorem complexToDerived_map_coneToShift {K L : Cplx C Q D ls ν} (f : K ⟶ L) :
    (complexToDerived C Q D ls ν).map (coneToShift C Q D f).hom =
      (complexToDerived C Q D ls ν).map (CochainComplex.mappingCone.triangle f.hom).mor₃ :=
  congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)

variable {C Q D ls} in
/-- Agreement with Mathlib. In each block, an exact triangle of `𝒱^λ` is sent to a distinguished
triangle of the derived category of modules over `T^λ_ν`. -/
theorem distinguished_of_isExactTriangle {X Y Z : Cat C Q D ls} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ (shiftAll C Q D ls 0 1).obj X} (H : IsExactTriangle C Q D f g h) :
    Triangle.mk ((blockToDerived C Q D ls ν).map (f ν)) ((blockToDerived C Q D ls ν).map (g ν))
      ((blockToDerived C Q D ls ν).map (h ν) ≫ (blockToDerivedShift C Q D ls ν).hom.app (X ν)) ∈
        distTriang (DerivedCategory (ModuleCat.{max u v} (TensorProductAlgebra Q ls ν))) := by
  obtain ⟨K, L, φ, eX, eY, eZ, hφ⟩ := H
  obtain ⟨h₁, h₂, h₃⟩ := hφ ν
  refine isomorphic_distinguished _ (complexToDerived_mapTriangle_mem C Q D ls ν (φ ν).hom) _ <|
    Triangle.isoMk _ _ ((blockToDerived C Q D ls ν).mapIso (Pi.isoApp eX ν))
      ((blockToDerived C Q D ls ν).mapIso (Pi.isoApp eY ν))
      ((blockToDerived C Q D ls ν).mapIso (Pi.isoApp eZ ν)) ?_ ?_ ?_
  · exact (Functor.map_comp _ _ _).symm.trans <| (congrArg _ h₁).trans <|
      (Functor.map_comp _ _ _).trans <| congrArg (_ ≫ ·) (blockToDerived_map C Q D ls ν _)
  · exact (Functor.map_comp _ _ _).symm.trans <| (congrArg _ h₂).trans <|
      (Functor.map_comp _ _ _).trans <| congrArg (_ ≫ ·) (blockToDerived_map C Q D ls ν _)
  · have h₄ : (blockToDerived C Q D ls ν).map (h ν) ≫
        (blockToDerived C Q D ls ν).map ((shift C Q D ls ν 0 1).map (eX.hom ν)) =
        (blockToDerived C Q D ls ν).map (eZ.hom ν) ≫ (complexToDerived C Q D ls ν).map
          (CochainComplex.mappingCone.triangle (φ ν).hom).mor₃ :=
      (Functor.map_comp _ _ _).symm.trans <| (congrArg _ h₃).trans <|
        (Functor.map_comp _ _ _).trans <| congrArg (_ ≫ ·) <|
          (blockToDerived_map C Q D ls ν _).trans (complexToDerived_map_coneToShift C Q D ls ν _)
    have h₅ := (blockToDerivedShift C Q D ls ν).hom.naturality (eX.hom ν)
    rw [blockToDerivedShift_hom_app] at h₅
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₅.symm).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₄).trans (Category.assoc _ _ _)

end FurtherNotions
