/-
Maps of kernels represented by maps of complexes.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalCommShift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FourierMukaiComplexShift
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Maps of kernels as maps of complexes

A map of kernels in the derived category, like that between the two resolutions of a crossing, is
a map of complexes after the kernels are replaced by isomorphic ones.  Its transform is then
induced by the transform on complexes, compatibly with shifts, and the cone of the latter at a
complex is the transform of the cone of the kernels.

## Main definitions and results

* `FloerLinks.LayerCube.exists_complexes_map`: maps of kernels come from complexes.
* `FloerLinks.LayerCube.representedTransformIso`: the transform of a represented kernel.
* `FloerLinks.LayerCube.representedTransformIso_naturality`: its naturality in the kernel.
* `FloerLinks.LayerCube.nonempty_iso_transform_cone`: cones of transforms.
-/

open CategoryTheory Category Limits Pretriangulated

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

namespace FloerLinks.LayerCube

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

attribute [local instance] fourierMukaiComplexCommShift

variable {X Y}

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- A map of kernels is that of a map of complexes of isomorphic kernels. -/
theorem exists_complexes_map {R₀ R₁ : DerivedCategory (X.prod Y).Modules} (δ : R₀ ⟶ R₁) :
    ∃ (P₀ P₁ : CochainComplex (X.prod Y).Modules ℤ) (e₀ : DerivedCategory.Q.obj P₀ ≅ R₀)
      (e₁ : DerivedCategory.Q.obj P₁ ≅ R₁) (f : P₀ ⟶ P₁),
      DerivedCategory.Q.map f = e₀.hom ≫ δ ≫ e₁.inv := by
  let a₀ := DerivedCategory.Q.objObjPreimageIso R₀
  let a₁ := DerivedCategory.Q.objObjPreimageIso R₁
  obtain ⟨P₀, s, hs, g, hg⟩ := DerivedCategory.right_fac (a₀.hom ≫ δ ≫ a₁.inv)
  refine ⟨P₀, _, asIso (DerivedCategory.Q.map s) ≪≫ a₀, a₁, g, ?_⟩
  simp [hg]

variable (X Y) in
/-- The transform of a kernel isomorphic to a complex is induced by that on complexes. -/
def representedTransformIso {P : CochainComplex (X.prod Y).Modules ℤ}
    {R : DerivedCategory (X.prod Y).Modules} (e : DerivedCategory.Q.obj P ≅ R) :
    DerivedCategory.Q ⋙ (fourierMukai X Y).obj R ≅
      (fourierMukaiComplex X Y).obj P ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft DerivedCategory.Q ((fourierMukai X Y).mapIso e).symm ≪≫
    fourierMukaiComplexNatIso X Y P

variable (X Y) in
/-- It commutes with shifts. -/
theorem commShift_representedTransformIso {P : CochainComplex (X.prod Y).Modules ℤ}
    {R : DerivedCategory (X.prod Y).Modules} (e : DerivedCategory.Q.obj P ≅ R) :
    NatTrans.CommShift (representedTransformIso X Y e).hom ℤ := by
  have := commShift_fourierMukai_map X Y e.inv
  have := commShift_fourierMukaiComplexNatIso X Y P
  exact inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q
    ((fourierMukai X Y).map e.inv) ≫ (fourierMukaiComplexNatIso X Y P).hom) ℤ)

/-- **The transform of a map of kernels is that of the map of complexes.** -/
theorem representedTransformIso_naturality {P₀ P₁ : CochainComplex (X.prod Y).Modules ℤ}
    {R₀ R₁ : DerivedCategory (X.prod Y).Modules} {e₀ : DerivedCategory.Q.obj P₀ ≅ R₀}
    {e₁ : DerivedCategory.Q.obj P₁ ≅ R₁} {δ : R₀ ⟶ R₁} {f : P₀ ⟶ P₁}
    (hf : DerivedCategory.Q.map f = e₀.hom ≫ δ ≫ e₁.inv) (K : CochainComplex X.Modules ℤ) :
    ((fourierMukai X Y).map δ).app (DerivedCategory.Q.obj K) ≫
        (representedTransformIso X Y e₁).hom.app K =
      (representedTransformIso X Y e₀).hom.app K ≫
        DerivedCategory.Q.map (((fourierMukaiComplex X Y).map f).app K) := by
  have h : δ ≫ e₁.inv = e₀.inv ≫ DerivedCategory.Q.map f := by rw [hf, Iso.inv_hom_id_assoc]
  have h' := congrArg (fun u => ((fourierMukai X Y).map u).app (DerivedCategory.Q.obj K)) h
  simp only [Functor.map_comp, NatTrans.comp_app] at h'
  simp only [representedTransformIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.mapIso_inv, fourierMukaiComplexNatIso_hom_app,
    Category.assoc]
  rw [reassoc_of% h', fourierMukaiComplexIso_naturality_left]

/-- **The cone of the transform of a map is the transform of its cone.** -/
theorem nonempty_iso_transform_cone {P₀ P₁ : CochainComplex (X.prod Y).Modules ℤ}
    {R₀ R₁ U : DerivedCategory (X.prod Y).Modules} {e₀ : DerivedCategory.Q.obj P₀ ≅ R₀}
    {e₁ : DerivedCategory.Q.obj P₁ ≅ R₁} {δ : R₀ ⟶ R₁} {f : P₀ ⟶ P₁}
    (hf : DerivedCategory.Q.map f = e₀.hom ≫ δ ≫ e₁.inv)
    (hδ : ∃ (j : R₁ ⟶ U⟦(1 : ℤ)⟧) (p : U⟦(1 : ℤ)⟧ ⟶ R₀⟦(1 : ℤ)⟧),
      Triangle.mk δ j p ∈ distTriang _)
    (K : CochainComplex X.Modules ℤ) {Z : DerivedCategory Y.Modules}
    (hZ : ∃ (j : DerivedCategory.Q.obj (((fourierMukaiComplex X Y).obj P₁).obj K) ⟶ Z⟦(1 : ℤ)⟧)
      (p : Z⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj (((fourierMukaiComplex X Y).obj P₀).obj K))⟦(1 : ℤ)⟧),
      Triangle.mk (DerivedCategory.Q.map (((fourierMukaiComplex X Y).map f).app K)) j p ∈
        distTriang _) :
    Nonempty (Z ≅ ((fourierMukai X Y).obj U).obj (DerivedCategory.Q.obj K)) := by
  obtain ⟨j, p, hT⟩ := hδ
  obtain ⟨j', p', hT'⟩ := hZ
  let F := ((derivedTensor (X.prod Y)).obj
      ((derivedPullback (Map.fst X Y)).obj (DerivedCategory.Q.obj K))) ⋙ derivedPushforwardSnd X Y
  let e : F.mapTriangle.obj (Triangle.mk δ j p) ≅
      Triangle.mk (DerivedCategory.Q.map (((fourierMukaiComplex X Y).map f).app K)) j' p' :=
    isoTriangleOfIso₁₂ _ _ (F.map_distinguished _ hT) hT'
      ((representedTransformIso X Y e₀).app K) ((representedTransformIso X Y e₁).app K)
      (representedTransformIso_naturality hf K)
  exact ⟨((shiftFunctor _ (1 : ℤ)).preimageIso
    ((Triangle.π₃.mapIso e).symm ≪≫ (F.commShiftIso (1 : ℤ)).app U))⟩

end FloerLinks.LayerCube

end
