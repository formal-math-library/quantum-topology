import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Vanishing
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageClosed
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic

/-!
# Extraordinary inverse images of sections with support

Let `N` be a holonomic complex on a smooth variety, `D` an open and `a : A ⟶ N` the sections with
support on the complement of `D`, so that `A ⟶ N ⟶ Rj_* j^* N` is distinguished. Along a closed
immersion missing `D`, in particular at a rational point outside `D`, the extraordinary inverse
image inverts `a`.

## Main results

* `LanglandsSatake.isIso_shriekPullback_map_of_distTriang_unit`
-/

noncomputable section

universe w w'' u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison DerivedCategory

namespace DerivedCategory

/-- The derived functor of `G` computed by K-injective complexes inverts `a`. A definition, as
`kInjectiveDerived` is reducible and its unfolding hides the arguments from the kernel. -/
private def KInjectiveInverts {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    [Category B] [Abelian B] [HasDerivedCategory B] [(Qh (C := A)).IsLeftAdjoint] (G : A ⥤ B)
    [G.Additive]
    {X Y : DerivedCategory A} (a : X ⟶ Y) : Prop :=
  IsIso ((kInjectiveDerived G).map a)

/-- A morphism so inverted is inverted by every functor that agrees with the derived functor on a
full subcategory containing its ends. -/
private theorem KInjectiveInverts.isIso_map {A B : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] [Category B] [Abelian B] [HasDerivedCategory B]
    [(Qh (C := A)).IsLeftAdjoint] {G : A ⥤ B}
    [G.Additive] {X Y : DerivedCategory A} {a : X ⟶ Y} (h : KInjectiveInverts G a)
    {P : ObjectProperty (DerivedCategory A)} {F : DerivedCategory A ⥤ DerivedCategory B}
    (c : P.ι ⋙ kInjectiveDerived G ≅ P.ι ⋙ F) (hX : P X) (hY : P Y) : IsIso (F.map a) := by
  let a' : (⟨X, hX⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk a
  have : IsIso ((P.ι ⋙ kInjectiveDerived G).map a') := h
  exact (NatIso.isIso_map_iff c a').1 this

end DerivedCategory

/-- A triangulated functor that kills the third vertex of a distinguished triangle inverts its
first morphism. -/
private theorem isIso_map_mor₁ {C E : Type*} [Category C] [Category E] [Preadditive C]
    [Preadditive E] [HasShift C ℤ] [HasShift E ℤ] [HasZeroObject C] [HasZeroObject E]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated C] [Pretriangulated E] (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated]
    {A N M : C} {a : A ⟶ N} {b : N ⟶ M} {δ : M ⟶ A⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk a b δ ∈ distTriang C) (h : IsZero (F.obj M)) : IsIso (F.map a) :=
  (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hΔ)).1 h

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj) {D : Opens Y}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R')] [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w''} (SheafOfModules.{u} (restrictSheafRing D R))]
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

/-- The derived functor of `M ↦ Hom(T, f⁻¹M)` inverts sections with support outside an open
missing the image. -/
private theorem kInjectiveInverts_embeddingRestriction (hf : Topology.IsClosedEmbedding f)
    (hT : ∀ N : SheafOfModules.{u} R', IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (hD : (Opens.map f).obj D = ⊥)
    {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
      DerivedCategory (SheafOfModules.{u} R)}
    (adjJ : (restrictModules D R).mapDerivedCategory ⊣ J)
    {A N : DerivedCategory (SheafOfModules.{u} R)} (a : A ⟶ N)
    (δ : J.obj ((restrictModules D R).mapDerivedCategory.obj N) ⟶ A⟦(1 : ℤ)⟧)
    (hΔ : Triangle.mk a (adjJ.unit.app N) δ ∈ distTriang _) :
    KInjectiveInverts T.embeddingRestriction a := by
  let adj := T.derivedEmbeddingAdjunction hf hT
  let RH := kInjectiveDerived T.embeddingRestriction
  let : RH.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : RH.IsTriangulated := adj.isTriangulated_rightAdjoint
  exact isIso_map_mor₁ RH hΔ (T.isZero_kInjectiveDerived_embeddingRestriction_obj hf hT hD adjJ
    ((restrictModules D R).mapDerivedCategory.obj N))

end ClassicalLanglands.RelativeBimodule

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Y : SmoothVariety k} (D : Y.obj.left.Opens)
  [HasDerivedCategory.{w''} (SheafOfModules.{u}
    (restrictSheafRing D (differentialOperatorSheaf Y.obj)))]
  {J : DerivedCategory (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Y.obj))) ⥤
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
  (adjJ : (restrictModules D (differentialOperatorSheaf Y.obj)).mapDerivedCategory ⊣ J)
  {A N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))} (a : A ⟶ N)
  (δ : J.obj ((restrictModules D (differentialOperatorSheaf Y.obj)).mapDerivedCategory.obj N) ⟶
    A⟦(1 : ℤ)⟧)
  (hΔ : Triangle.mk a (adjJ.unit.app N) δ ∈ distTriang _)
  (hN : holonomicComplexes Y.obj N)

include hΔ hN in
omit [IsAlgClosed k] in
/-- Sections with support of a holonomic complex are holonomic. -/
theorem holonomicComplexes_of_distTriang_unit : holonomicComplexes Y.obj A := by
  have : CompactSpace Y.obj.left := compactSpace_of_quasiCompact (X := Y.obj)
  have : IsLocallyNoetherian Y.obj.left := LocallyOfFiniteType.isLocallyNoetherian Y.obj.hom
  have : IsNoetherian Y.obj.left := ⟨⟩
  have : Y.obj.left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from Y.obj.left) (Y.obj.hom ≫ terminal.from _)]
    infer_instance⟩
  exact boundedHomologyIn_of_distTriang_unit D adjJ (NoetherianSpace.isCompact _) hΔ hN

include hΔ hN in
/-- **`g^!` of sections with support is `g^!`** along a closed immersion into the support. -/
theorem isIso_shriekPullback_map_of_distTriang_unit {Z : SmoothVariety k} (g : Z ⟶ Y)
    [IsClosedImmersion g.hom.left] (hg : ∀ z, g.hom.left.base z ∉ D) :
    IsIso ((shriekPullback g.hom).map a) := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y.obj)
  have : IsClosedImmersion (toSchemeHom g) := ‹_›
  have hf : Topology.IsClosedEmbedding g.hom.left.base := g.hom.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  have hT := isAnnihilated_sheafTensor_transferBimoduleLeft g.hom
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  have hD : (Opens.map g.hom.left.base).obj D = ⊥ :=
    eq_bot_iff.2 fun x hx => (hg x hx).elim
  have hinv := (transferBimoduleLeft g.hom).kInjectiveInverts_embeddingRestriction hf hT hD
    adjJ a δ hΔ
  obtain ⟨c⟩ := nonempty_rightComparison g ‹_›
  exact KInjectiveInverts.isIso_map hinv c
    (holonomicComplexes_of_distTriang_unit D adjJ a δ hΔ hN) hN

end LanglandsSatake

end
