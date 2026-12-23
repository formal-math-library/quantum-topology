/-
Stalks of complexes of sheaves.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.MappingCone
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm

/-!
# Stalks of complexes of sheaves

The stalks of the inverse image of a complex, and those of a cone.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [CommRing k] {U P : TopCat.{0}}

/-- The complex of stalks of a complex of sheaves. -/
abbrev stalkFunctor (x : U) : SheafComplex k U ⥤ CochainComplex (ModuleCat.{0} k) ℤ :=
  (moduleStalk k x).mapHomologicalComplex (.up ℤ)

variable (i : P ⟶ U) (p : P)

/-- The stalks of an inverse image. -/
def stalkPullbackIso : TopCat.Sheaf.pullback (ModuleCat.{0} k) i ⋙ moduleStalk k p ≅
    moduleStalk k (i p) :=
  (NatIso.ofComponents (fun F => @asIso _ _ _ _ (pullbackStalkHom i F p)
    (isIso_pullbackStalkHom i F p)) fun f => (pullbackStalkHom_naturality i f p).symm).symm

/-- The stalks of the inverse image of a complex. -/
def stalkImageIso : inverseImageFunctor k i ⋙ stalkFunctor k p ≅ stalkFunctor k (i p) :=
  NatIso.mapHomologicalComplex (stalkPullbackIso k i p) (.up ℤ)

/-- The stalks of a cone of inverse images. -/
def stalkConeIso {A B : SheafComplex k U} (φ : A ⟶ B) :
    (stalkFunctor k p).obj (CochainComplex.mappingCone ((inverseImageFunctor k i).map φ)) ≅
      CochainComplex.mappingCone ((stalkFunctor k (i p)).map φ) :=
  CochainComplex.mappingCone.mapHomologicalComplexIso _ _ ≪≫
    FarTopology.SkeinFloer.mappingConeCongr _ _ ((stalkImageIso k i p).app A)
      ((stalkImageIso k i p).app B) ((stalkImageIso k i p).hom.naturality φ)

end FurtherTheory.LagrangianFloer

end
