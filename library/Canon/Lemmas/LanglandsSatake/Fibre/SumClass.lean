import Canon.Lemmas.LanglandsSatake.Fibre.SplitDeterminant
import Canon.Lemmas.LanglandsSatake.Fibre.SumAmbient
import Canon.Lemmas.LanglandsSatake.Pinning.ChernNaturality
import Canon.Lemmas.LanglandsStatement.Satake.SubspaceLine

/-!
# The determinant class on a sum of lattices

The direct sum of lattices is split in each factor, so the determinant class pulls back
along it to the sum of the classes pulled back along the two projections.  The pulled lines map to
the direct images of further pull-backs, frames to frames, so their classes are natural for the
inverse image.

## Main definitions

* `LanglandsSatake.determinantLineMap`, `LanglandsSatake.pulledDeterminantLineMap`: the maps of
  lines.

## Main results

* `LanglandsSatake.isSplitMap_lift_sumAmbient`.
* `LanglandsSatake.chernClass_pulledDeterminantLine_lift_sumAmbient`: the classes add.
* `LanglandsSatake.map_determinantClass_comp`, `LanglandsSatake.map_determinantClass_sumAmbient`,
  `LanglandsSatake.mapExactFunctor_determinantClass_comp`,
  `LanglandsSatake.map_chernClass_pulledDeterminantLine_comp`: naturality.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
  TopologicalSpace ClassicalLanglands DerivedGeometry LanglandsStatement DerivedCategory
open scoped Matrix

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {a b c N : ℕ} {X X' : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- **The direct sum of lattices is split in each factor.** -/
theorem isSplitMap_lift_sumAmbient (s : X ⟶ ρ.latticeAmbient a k) (r : X ⟶ ρ.latticeAmbient c k)
    (P : ∀ i, Matrix (ρ.Slots i a ⊕ ρ.Slots i c) (ρ.Slots i b) k)
    (hP : ∀ i, ∃ D : Matrix (ρ.Slots i b) (ρ.Slots i a ⊕ ρ.Slots i c) k,
      P i * D = 1 ∧ D * P i = 1) :
    IsSplitMap j s r (prod.lift s r ≫ sumAmbient ρ P hP) (P j) := by
  refine isSplitMap_of_isPointOf (P j) fun A _ _ x V W _ hV hW => ?_
  let t : X ⟶ latticeFactor k (ρ.Slots j a) ⨯ latticeFactor k (ρ.Slots j c) :=
    prod.lift (s ≫ latticeProj ρ a j) (r ≫ latticeProj ρ c j)
  have h₁ : IsPointOf ((x ≫ t.left) ≫ (prod.fst : _ ⟶ latticeFactor k (ρ.Slots j a)).left) V := by
    rwa [Category.assoc, ← Over.comp_left, prod.lift_fst]
  have h₂ : IsPointOf ((x ≫ t.left) ≫ (prod.snd : _ ⟶ latticeFactor k (ρ.Slots j c)).left) W := by
    rwa [Category.assoc, ← Over.comp_left, prod.lift_snd]
  refine ⟨_, ?_, fun v => mem_splitEquations⟩
  have e : (prod.lift s r ≫ sumAmbient ρ P hP) ≫ latticeProj ρ b j = t ≫ splitHom (P j) (hP j) := by
    rw [Category.assoc, sumAmbient_proj, prod.lift_map_assoc]
  have h := isPointOf_splitHom (P j) (hP j) h₁ h₂
  rw [Category.assoc, ← Over.comp_left, ← e] at h
  exact h

/-- The line of the subspaces maps to the direct image of the line pulled back. -/
def determinantLineMap (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k) :
    ρ.subspaceLine j N ⟶ (Scheme.Modules.pushforward f.left).obj (pulledDeterminantLine j f) :=
  cocyclePullbackMap f.left (ρ.determinantCocycle j N)

/-- The map of the line of the subspaces takes frames to frames. -/
theorem isFrame_determinantLineMap (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k)
    (V : (ρ.latticeAmbient N k).left.Opens) (e : Γ(ρ.subspaceLine j N, V))
    (he : IsFrame (ρ.subspaceLine j N) e) :
    IsFrame (pulledDeterminantLine j f) (V := f.left ⁻¹ᵁ V) ((determinantLineMap j f).app V e) :=
  isFrame_cocyclePullbackMap f (ρ.iSup_ambientChart j N) (ρ.determinantCocycle_self j N)
    (ρ.determinantCocycle_mul j N) he

/-- A pulled line maps to the direct image of a further pull-back. -/
def pulledDeterminantLineMap (j : Fin ρ.count) (g : X' ⟶ X) (f : X ⟶ ρ.latticeAmbient N k) :
    pulledDeterminantLine j f ⟶
      (Scheme.Modules.pushforward g.left).obj (pulledDeterminantLine j (g ≫ f)) :=
  cocyclePullbackMap g.left (preimageCocycle f.left (ρ.determinantCocycle j N))

/-- The map of a pulled line takes frames to frames. -/
theorem isFrame_pulledDeterminantLineMap (j : Fin ρ.count) (g : X' ⟶ X)
    (f : X ⟶ ρ.latticeAmbient N k) (V : X.left.Opens) (e : Γ(pulledDeterminantLine j f, V))
    (he : IsFrame (pulledDeterminantLine j f) e) :
    IsFrame (pulledDeterminantLine j (g ≫ f)) (V := g.left ⁻¹ᵁ V)
      ((pulledDeterminantLineMap j g f).app V e) :=
  isFrame_cocyclePullbackMap g (iSup_preimage f.left (ρ.iSup_ambientChart j N))
    (preimageCocycle_self f.left (ρ.determinantCocycle_self j N))
    (preimageCocycle_mul f.left (ρ.determinantCocycle_mul j N)) he

variable [CharZero k]

/-- **The classes add on a direct sum of lattices.** -/
theorem chernClass_pulledDeterminantLine_lift_sumAmbient (j : Fin ρ.count)
    (s : X ⟶ ρ.latticeAmbient a k) (r : X ⟶ ρ.latticeAmbient c k)
    (P : ∀ i, Matrix (ρ.Slots i a ⊕ ρ.Slots i c) (ρ.Slots i b) k)
    (hP : ∀ i, ∃ D : Matrix (ρ.Slots i b) (ρ.Slots i a ⊕ ρ.Slots i c) k,
      P i * D = 1 ∧ D * P i = 1) :
    chernClass X (pulledDeterminantLine j (prod.lift s r ≫ sumAmbient ρ P hP))
        (hasFrames_pulledDeterminantLine j _) =
      chernClass X (pulledDeterminantLine j s) (hasFrames_pulledDeterminantLine j s) +
        chernClass X (pulledDeterminantLine j r) (hasFrames_pulledDeterminantLine j r) :=
  chernClass_pulledDeterminantLine_split j (P j) ((hP j).imp fun _ h => h.1)
    (isSplitMap_lift_sumAmbient s r P hP)

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient

set_option synthInstance.maxHeartbeats 400000

/-- **The determinant class under an exact inverse image.** -/
theorem mapExactFunctor_determinantClass_comp (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k)
    [Smooth X.hom] [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
    [PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves] :
    ((ρ.determinantClass j N).mapExactFunctor (transferBimodule f).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso f).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso f).hom).comp
        (chernClass X (pulledDeterminantLine j f) (hasFrames_pulledDeterminantLine j f))
        (zero_add 2) := by
  rw [ρ.determinantClass_eq]
  exact mapExactFunctor_chernClass_comp f _ _ (determinantLineMap j f)
    (isFrame_determinantLineMap j f)

/-- **The class of a pulled line under an exact inverse image.** -/
theorem mapExactFunctor_chernClass_pulledDeterminantLine_comp (j : Fin ρ.count) (g : X' ⟶ X)
    (f : X ⟶ ρ.latticeAmbient N k) [Smooth X.hom] [Smooth X'.hom]
    [PreservesFiniteLimits (transferBimodule g).sheafTensorOnSheaves]
    [PreservesFiniteColimits (transferBimodule g).sheafTensorOnSheaves] :
    ((chernClass X (pulledDeterminantLine j f)
        (hasFrames_pulledDeterminantLine j f)).mapExactFunctor
          (transferBimodule g).sheafTensorOnSheaves).comp
        (Ext.mk₀ (transferPullbackEvalIso g).hom) (add_zero 2) =
      (Ext.mk₀ (transferPullbackEvalIso g).hom).comp
        (chernClass X' (pulledDeterminantLine j (g ≫ f)) (hasFrames_pulledDeterminantLine j _))
        (zero_add 2) :=
  mapExactFunctor_chernClass_comp g _ _ (pulledDeterminantLineMap j g f)
    (isFrame_pulledDeterminantLineMap j g f)

/-- **The determinant class under a derived inverse image.** -/
theorem map_determinantClass_comp (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k)
    [Smooth X.hom]
    [HasDerivedCategory.{w}
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    ShiftedHom.map (ρ.determinantClass j N).hom (derivedInverseImage f) ≫
        (derivedInverseImageStructureModuleIso f).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso f).hom ≫
        (chernClass X (pulledDeterminantLine j f) (hasFrames_pulledDeterminantLine j f)).hom := by
  rw [ρ.determinantClass_eq]
  exact map_chernClass_comp f _ _ (determinantLineMap j f) (isFrame_determinantLineMap j f)

/-- **The class of a pulled line under a derived inverse image.** -/
theorem map_chernClass_pulledDeterminantLine_comp (j : Fin ρ.count) (g : X' ⟶ X)
    (f : X ⟶ ρ.latticeAmbient N k) [Smooth X.hom] [Smooth X'.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X'))] :
    ShiftedHom.map (chernClass X (pulledDeterminantLine j f)
        (hasFrames_pulledDeterminantLine j f)).hom (derivedInverseImage g) ≫
        (derivedInverseImageStructureModuleIso g).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso g).hom ≫
        (chernClass X' (pulledDeterminantLine j (g ≫ f))
          (hasFrames_pulledDeterminantLine j _)).hom :=
  map_chernClass_comp g _ _ (pulledDeterminantLineMap j g f)
    (isFrame_pulledDeterminantLineMap j g f)

/-- **The determinant class pulls back along a direct sum to the sum of the two classes.** -/
theorem map_determinantClass_sumAmbient (j : Fin ρ.count) (s : X ⟶ ρ.latticeAmbient a k)
    (r : X ⟶ ρ.latticeAmbient c k) [Smooth X.hom]
    (P : ∀ i, Matrix (ρ.Slots i a ⊕ ρ.Slots i c) (ρ.Slots i b) k)
    (hP : ∀ i, ∃ D : Matrix (ρ.Slots i b) (ρ.Slots i a ⊕ ρ.Slots i c) k,
      P i * D = 1 ∧ D * P i = 1)
    [HasDerivedCategory.{w}
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    ShiftedHom.map (ρ.determinantClass j b).hom
        (derivedInverseImage (prod.lift s r ≫ sumAmbient ρ P hP)) ≫
        (derivedInverseImageStructureModuleIso
          (prod.lift s r ≫ sumAmbient ρ P hP)).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso (prod.lift s r ≫ sumAmbient ρ P hP)).hom ≫
        (chernClass X (pulledDeterminantLine j s) (hasFrames_pulledDeterminantLine j s) +
          chernClass X (pulledDeterminantLine j r) (hasFrames_pulledDeterminantLine j r)).hom := by
  rw [← chernClass_pulledDeterminantLine_lift_sumAmbient j s r P hP]
  exact map_determinantClass_comp j _

end LanglandsSatake

end
