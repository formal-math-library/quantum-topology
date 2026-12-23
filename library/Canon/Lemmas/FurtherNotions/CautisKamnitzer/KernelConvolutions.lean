/-
Convolutions with the zero kernel and with the diagonal.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ZeroKernel
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.DiagonalKernel
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformComposition
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Convolutions with the zero kernel and with the diagonal

On bounded derived categories of coherent sheaves the convolution with a zero kernel vanishes, and
that with the diagonal is the identity.  Isomorphic kernels have isomorphic convolutions.  The
counits of two adjunctions with isomorphic left adjoints are isomorphic, and so are the units if the
right adjoints are.

## Main definitions and results

* `FurtherNotions.CautisKamnitzer.convolveDiagonalIso`, `transformDiagonalIso`, `convolveCongr`
* `FurtherNotions.CautisKamnitzer.isZero_convolve`
* `FurtherNotions.CautisKamnitzer.exists_iso_counit`, `exists_iso_unit`
-/

open CategoryTheory Limits AlgebraicGeometry Pretriangulated GradedRingDiagram

open CautisKamnitzer FurtherTheory.EquivariantSheaf ZeroObject

noncomputable section

namespace FurtherNotions.CautisKamnitzer

section Adjunctions

variable {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D} {G G' : D ⥤ C}

/-- The counits of adjunctions with isomorphic left adjoints are isomorphic. -/
theorem exists_iso_counit (γ : F ⊣ G) (γ' : F' ⊣ G') (e : F ≅ F') (A : D) :
    ∃ i : F.obj (G.obj A) ≅ F'.obj (G'.obj A), i.hom ≫ γ'.counit.app A = γ.counit.app A :=
  ⟨e.app _ ≪≫ F'.mapIso (((γ.ofNatIsoLeft e).rightAdjointUniq γ').app A), by simp⟩

/-- The units of adjunctions with isomorphic right adjoints are isomorphic. -/
theorem exists_iso_unit (τ : F ⊣ G) (τ' : F' ⊣ G') (e : G ≅ G') (A : C) :
    ∃ i : G.obj (F.obj A) ≅ G'.obj (F'.obj A), τ.unit.app A ≫ i.hom = τ'.unit.app A :=
  ⟨e.app _ ≪≫ G'.mapIso (((τ.ofNatIsoRight e).leftAdjointUniq τ').app A), by
    simpa using Adjunction.unit_leftAdjointUniq_hom_app (τ.ofNatIsoRight e) τ' A⟩

/-- A functor isomorphic to the identity is adjoint to itself. -/
def identityAdjunction {F : C ⥤ C} (e : F ≅ 𝟭 C) : F ⊣ F :=
  (Adjunction.id.ofNatIsoLeft e.symm).ofNatIsoRight e.symm

/-- The counit of an adjunction is invertible if the left adjoint is the identity. -/
theorem isIso_counit_app {F G : C ⥤ C} (γ : F ⊣ G) (e : F ≅ 𝟭 C) (A : C) :
    IsIso (γ.counit.app A) := by
  obtain ⟨i, hi⟩ := exists_iso_counit γ Adjunction.id e A
  have : IsIso (Adjunction.id.counit.app A) := inferInstanceAs (IsIso (𝟙 A))
  rw [← hi]
  infer_instance

/-- The unit of an adjunction is invertible if the right adjoint is the identity. -/
theorem isIso_unit_app {F G : C ⥤ C} (τ : F ⊣ G) (e : G ≅ 𝟭 C) (A : C) :
    IsIso (τ.unit.app A) := by
  obtain ⟨i, hi⟩ := exists_iso_unit Adjunction.id τ e.symm A
  have : IsIso (Adjunction.id.unit.app A) := inferInstanceAs (IsIso (𝟙 A))
  rw [← hi]
  infer_instance

/-- Zero functors are adjoint. -/
def zeroAdjunction [HasZeroMorphisms C] [HasZeroMorphisms D] (hF : IsZero F) (hG : IsZero G) :
    F ⊣ G :=
  Adjunction.mkOfUnitCounit
    { unit := 0
      counit := 0
      left_triangle := hF.eq_of_src _ _
      right_triangle := hG.eq_of_src _ _ }

end Adjunctions

/-- A distinguished triangle may be moved along isomorphisms of its vertices. -/
theorem exists_distTriang_of_iso {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}
    (hT : T ∈ distTriang C) {X Y Z : C} (i : T.obj₁ ≅ X) (j : T.obj₂ ≅ Y) (k : T.obj₃ ≅ Z) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C :=
  ⟨i.inv ≫ T.mor₁ ≫ j.hom, j.inv ≫ T.mor₂ ≫ k.hom,
    k.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map i.hom,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ i.symm j.symm k.symm
      (show (i.inv ≫ T.mor₁ ≫ j.hom) ≫ j.inv = i.inv ≫ T.mor₁ by simp)
      (show (j.inv ≫ T.mor₂ ≫ k.hom) ≫ k.inv = j.inv ≫ T.mor₂ by simp)
      (show (k.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map i.hom) ≫
        (shiftFunctor C (1 : ℤ)).map i.inv = k.inv ≫ T.mor₃ by simp [← Functor.map_comp]))⟩

section General

variable {ι P Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder P] [Preorder Q]

section Transform

variable {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  [IsSmoothProjective X] [IsSmoothVariety Y]

/-- The transform of a zero kernel vanishes. -/
theorem isZero_transform {K : BoundedDerived (X.prod Y)} (hK : IsZero K) : IsZero (transform K) :=
  Functor.isZero _ fun F => IsZero.of_full_of_faithful_of_isZero (toModules Y) _
    (((isZero_fourierMukai_obj X Y ((toModules _).map_isZero hK)).obj _).of_iso
      ((transformToModules K).app F))

/-- The transform of a fixed complex is exact in the kernel. -/
theorem exists_distTriang_transform_obj {T : Triangle (BoundedDerived (X.prod Y))}
    (hT : T ∈ distTriang _) (F : BoundedDerived X) :
    ∃ f g h, Triangle.mk (f : (transform T.obj₁).obj F ⟶ (transform T.obj₂).obj F)
      (g : _ ⟶ (transform T.obj₃).obj F) h ∈ distTriang _ := by
  let Φ : DerivedCategory (X.prod Y).Modules ⥤ DerivedCategory Y.Modules :=
    (derivedTensor (X.prod Y)).obj ((derivedPullback (Map.fst X Y)).obj ((toModules X).obj F)) ⋙
      derivedPushforwardSnd X Y
  have hΦ := Φ.map_distinguished _ ((toModules _).map_distinguished _ hT)
  let e (K : BoundedDerived (X.prod Y)) :
      Φ.obj ((toModules _).obj K) ≅ (toModules Y).obj ((transform K).obj F) :=
    ((transformToModules K).app F).symm
  let f := (toModules Y).preimage
    ((e T.obj₁).inv ≫ Φ.map ((toModules _).map T.mor₁) ≫ (e T.obj₂).hom)
  obtain ⟨Z, g, h, hZ⟩ := distinguished_cocone_triangle f
  have i := isoTriangleOfIso₁₂ _ _ hΦ ((toModules Y).map_distinguished _ hZ) (e T.obj₁) (e T.obj₂)
    (show Φ.map ((toModules _).map T.mor₁) ≫ (e T.obj₂).hom =
      (e T.obj₁).hom ≫ (toModules Y).map f by simp [f])
  exact exists_distTriang_of_iso hZ (Iso.refl _) (Iso.refl _)
    ((toModules Y).preimageIso ((Triangle.π₃.mapIso i).symm ≪≫ e T.obj₃))

end Transform

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram Q} [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothVariety Z]

/-- Isomorphic kernels have isomorphic convolutions. -/
def convolveCongr {K L : BoundedDerived (Y.prod Z)} (e : K ≅ L) :
    convolve (X := X) K ≅ convolve L :=
  Functor.fullyFaithfulCancelRight (toModules _) <|
    convolveToModules K ≪≫
      Functor.isoWhiskerLeft _ ((convolution X Y Z).mapIso ((toModules _).mapIso e)) ≪≫
      (convolveToModules L).symm

/-- Convolution with a zero kernel vanishes. -/
theorem isZero_convolve {K : BoundedDerived (Y.prod Z)} (hK : IsZero K) :
    IsZero (convolve (X := X) K) :=
  Functor.isZero _ fun L => IsZero.of_full_of_faithful_of_isZero (toModules _) _
    (((isZero_convolution_obj X Y Z ((toModules _).map_isZero hK)).obj _).of_iso
      ((convolveToModules K).app L))

end General

variable {N b c : ℕ} (hb : b ≤ N) (hc : c ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- Convolution with the diagonal is the identity. -/
def convolveDiagonalIso : convolve (X := chartDiagram hc d w) (diagonal hb d w) ≅ 𝟭 _ :=
  diagonalConvolutionIso hb hc d w

/-- The transform of the diagonal is the identity. -/
def transformDiagonalIso : transform (diagonal hb d w) ≅ 𝟭 _ :=
  diagonalTransformIso hb d w

end FurtherNotions.CautisKamnitzer

end
