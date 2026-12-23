import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Exact

/-!
# The derived tensor product and triangles

For a distinguished triangle `A → B → C → A[1]` with `N ⊗^L B = 0` the derived tensor products
`N ⊗^L C` and `(N ⊗^L A)[1]` are isomorphic.
-/

noncomputable section

universe w w' v v' v'' u u' u''

open CategoryTheory Limits Pretriangulated HomologicalComplex Opposite TopologicalSpace

namespace DerivedCategory

open ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {E : Type u'} [Category.{v'} E] [Abelian E] [HasDerivedCategory.{w'} E]
  {T : Type u''} [Category.{v''} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {G : CochainComplex C ℤ ⥤ CochainComplex E ℤ} [G.PreservesZeroMorphisms]
  (hqis : ∀ ⦃K L : CochainComplex C ℤ⦄ (φ : K ⟶ L), QuasiIso φ → QuasiIso (G.map φ))
  (hsplit : ∀ S : ShortComplex (CochainComplex C ℤ),
    (∀ n, (S.map (eval C (ComplexShape.up ℤ) n)).Splitting) → (S.map G).ShortExact)
  (H : DerivedCategory E ⥤ T) [H.CommShift ℤ] [H.IsTriangulated]
  {F : DerivedCategory C ⥤ T} (e : Q ⋙ F ≅ (G ⋙ Q) ⋙ H)

include hqis hsplit e

/-- A functor induced on derived categories commutes with the shift. -/
theorem nonempty_obj_shift_iso (X : DerivedCategory C) :
    Nonempty (F.obj (X⟦(1 : ℤ)⟧) ≅ (F.obj X)⟦(1 : ℤ)⟧) := by
  let K := Q.objPreimage X
  have hzero : IsZero (H.obj (Q.obj (G.obj (CochainComplex.mappingCone (𝟙 K))))) := by
    have hK : QuasiIso (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0) :=
      (isIso_Q_map_iff_quasiIso (C := C) _).1 (IsZero.isIso
        (Triangle.isZero₃_of_isIso₁ _ (mappingCone_triangle_distinguished (𝟙 K))
          (inferInstanceAs (IsIso (Q.map (𝟙 K))))) (Q.map_isZero (isZero_zero _)) _)
    have := hqis _ hK
    exact (H.map_isZero (Q.map_isZero (G.map_isZero (isZero_zero _)))).of_iso
      (H.mapIso (asIso (Q.map (G.map (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0)))))
  obtain ⟨f, g, δ, hδ⟩ := exists_distinguished_mappingCone hsplit H (𝟙 K)
  have : IsIso (Triangle.mk f g δ).mor₃ := (Triangle.isZero₂_iff_isIso₃ _ hδ).1 hzero
  let i : F.obj X ≅ H.obj (Q.obj (G.obj K)) :=
    F.mapIso (Q.objObjPreimageIso X).symm ≪≫ e.app K
  exact ⟨F.mapIso ((shiftFunctor _ (1 : ℤ)).mapIso (Q.objObjPreimageIso X).symm ≪≫
    ((Q.commShiftIso (1 : ℤ)).app K).symm) ≪≫ e.app (K⟦(1 : ℤ)⟧) ≪≫
      @asIso _ _ _ _ δ this ≪≫ (shiftFunctor T (1 : ℤ)).mapIso i.symm⟩

/-- If the middle object of a distinguished triangle goes to zero, the third goes to the shift of the
first. -/
theorem nonempty_obj₃_iso_shift {S : Triangle (DerivedCategory C)}
    (hS : S ∈ distTriang (DerivedCategory C)) (h : IsZero (F.obj S.obj₂)) :
    Nonempty (F.obj S.obj₃ ≅ (F.obj S.obj₁)⟦(1 : ℤ)⟧) := by
  obtain ⟨K, L, φ, ⟨ε⟩⟩ := (mem_distTriang_iff S).1 hS
  obtain ⟨f, g, δ, hδ⟩ := exists_distinguished_mappingCone hsplit H φ
  have hL : IsZero (H.obj (Q.obj (G.obj L))) :=
    h.of_iso ((e.app L).symm ≪≫ F.mapIso (Triangle.π₂.mapIso ε).symm)
  have : IsIso (Triangle.mk f g δ).mor₂ := (Triangle.isZero₁_iff_isIso₂ _ hδ).1 hL
  obtain ⟨i⟩ := nonempty_obj_shift_iso hqis hsplit H e S.obj₁
  exact ⟨F.mapIso (Triangle.π₃.mapIso ε) ≪≫ e.app _ ≪≫ @asIso _ _ _ _ g this ≪≫
    (e.app (K⟦(1 : ℤ)⟧)).symm ≪≫ F.mapIso ((Q.commShiftIso (1 : ℤ)).app K ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₁.mapIso ε).symm) ≪≫ i⟩

end DerivedCategory

namespace SatakeTheory.SixOperations

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {E : Type u'} [Category.{v'} E] [Abelian E] [HasDerivedCategory.{w'} E]
  {T : Type u''} [Category.{v''} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {A : Type*} [Category A] [Abelian A]
  {G : CochainComplex C ℤ × CochainComplex C ℤ ⥤ CochainComplex E ℤ}
  (hG : ((quasiIso C (ComplexShape.up ℤ)).prod (quasiIso C (ComplexShape.up ℤ))).IsInvertedBy
    (G ⋙ DerivedCategory.Q))
  {K : CochainComplex C ℤ × CochainComplex C ℤ ⥤ CochainComplex A ℤ} {F : A ⥤ E} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hK : G = K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
  (H : DerivedCategory E ⥤ T) [H.CommShift ℤ] [H.IsTriangulated]
  (N : DerivedCategory C)

include hK in
/-- The same for a derived bifunctor in its second variable. -/
theorem nonempty_sectR_obj₃_iso_shift
    [∀ L : CochainComplex C ℤ, (Prod.sectR L _ ⋙ K).PreservesZeroMorphisms]
    (hsplit : ∀ (L : CochainComplex C ℤ) (S : ShortComplex (CochainComplex C ℤ)),
      (∀ n, (S.map (eval C (ComplexShape.up ℤ) n)).Splitting) → ∀ n,
        ((S.map (Prod.sectR L _ ⋙ K)).map (eval A (ComplexShape.up ℤ) n)).ShortExact)
    {D : DerivedCategory C × DerivedCategory C ⥤ T}
    (hD : D = Localization.lift (G ⋙ DerivedCategory.Q) hG
      (DerivedCategory.Q.prod DerivedCategory.Q) ⋙ H) {S : Triangle (DerivedCategory C)}
    (hS : S ∈ distTriang (DerivedCategory C)) (h : IsZero (D.obj (N, S.obj₂))) :
    Nonempty (D.obj (N, S.obj₃) ≅ (D.obj (N, S.obj₁))⟦(1 : ℤ)⟧) := by
  subst hK hD
  let L := DerivedCategory.Q.objPreimage N
  exact DerivedCategory.nonempty_obj₃_iso_shift
    (G := (Prod.sectR L _ ⋙ K) ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
    (fun _ _ _ hφ => quasiIso_map_of_isInvertedBy hG _ (inferInstanceAs (QuasiIso (𝟙 _))) hφ)
    (fun S σ => shortExact_of_degreewise_shortExact _ fun n => (hsplit L S σ n).map_of_exact F) H
    (sectRFactors ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Localization.fac (_ ⋙ DerivedCategory.Q) hG (DerivedCategory.Q.prod DerivedCategory.Q)) H)
      (DerivedCategory.Q.objObjPreimageIso N)) hS h

end SatakeTheory.SixOperations

namespace ClassicalLanglands

open AlgebraicGeometry DerivedGeometry SatakeTheory.SixOperations

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))

/-- If the derived tensor product of `N` with the middle object of a distinguished triangle vanishes,
the one with the third is the shift of the one with the first. -/
theorem nonempty_derivedTensorProduct_iso_shift
    {S : Triangle (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))}
    (hS : S ∈ distTriang _) (h : IsZero ((derivedTensorProduct X).obj (N, S.obj₂))) :
    Nonempty ((derivedTensorProduct X).obj (N, S.obj₃) ≅
      ((derivedTensorProduct X).obj (N, S.obj₁))⟦(1 : ℤ)⟧) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  exact nonempty_sectR_obj₃_iso_shift (externalTensor_isInvertedBy X) (K := externalFunctor X)
    (F := biModuleSheafify X) rfl
    (RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)) N
    (fun L S σ n => shortExact_of_forall _ fun U =>
      injective_surjective_exact_tensorHom_right
        (S.map ((linearSections X U.unop).mapHomologicalComplex (ComplexShape.up ℤ)))
        (fun p => (σ p).map (linearSections X U.unop))
        (CategoryTheory.Functor.map_id ((linearSections X U.unop).mapHomologicalComplex _) L) n)
    rfl hS h

end ClassicalLanglands
