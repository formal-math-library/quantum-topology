/-
Pull back of vanishing cycles made of singular cochains.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainModel

/-!
# Pull back of vanishing cycles made of singular cochains

A map of spaces over a map of bases pulls back odd cochains, and so the vanishing cycles made of
them.

## Main definitions

* `FurtherTheory.LagrangianFloer.oddVanishingCyclesPullback`: the pull back.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (oddPartBaseChange oddPartBaseChange_naturality restrictedCochains
  restrictedCochainsPullback)

variable (k : Type) [Field k] {U P U' P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) {f : U → ℂ} {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u))
  {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'} (m : (Over.map G).obj q' ⟶ q)
  (hm : (Over.map G).map τ' ≫ m = m ≫ τ)

/-- A map of spaces over a map of bases, on the pulled back covers. -/
def logCoverMap : (Over.map G).obj ((logCover f').obj q') ⟶ (logCover f).obj q :=
  Over.homMk (TopCat.ofHom ⟨fun p => ⟨(m.left p.1.1, p.1.2), by
    rw [p.2, hf]; exact congrArg f (ConcreteCategory.congr_hom (Over.w m) p.1.1).symm⟩, by
      exact ((m.left.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩)
    (by ext p; exact ConcreteCategory.congr_hom (Over.w m) p.1.1)

include hm in
theorem logCoverMap_comm :
    (Over.map G).map ((logCover f').map τ') ≫ logCoverMap hf m =
      logCoverMap hf m ≫ (logCover f).map τ := by
  ext p
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (congrArg CommaMorphism.left hm) p.1.1)
    rfl)

/-- Pullback of the cones along a map of the data. -/
def oddVanishingCyclesPullback :
    inverseImage k j (oddVanishingCycles k f i q τ) ⟶ oddVanishingCycles k f' i' q' τ' :=
  (CochainComplex.mappingCone.mapHomologicalComplexIso (nearbyComparison k f i q τ)
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).hom ≫
    CochainComplex.mappingCone.map _ (nearbyComparison k f' i' q' τ')
      (oddPartBaseChange (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
        (restrictedCochainsPullback k h) m hm)
      (oddPartBaseChange (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
        (restrictedCochainsPullback k h) (logCoverMap hf m) (logCoverMap_comm hf m hm))
      (oddPartBaseChange_naturality (restrictedCochains k i) (restrictedCochains k i')
        (Over.map G)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
        (restrictedCochainsPullback k h) m hm (logCoverMap hf m) (logCoverMap_comm hf m hm)
        ((logProjection f).app q) ((logProjection f).naturality τ)
        ((logProjection f').app q') ((logProjection f').naturality τ')
        (Over.OverMorphism.ext rfl)).symm

end FurtherTheory.LagrangianFloer

end
