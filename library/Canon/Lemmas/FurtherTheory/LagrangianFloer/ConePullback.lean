/-
Pull back of cones of odd cochains.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ConeGerm

/-!
# Pull back of cones of odd cochains

A map `m` of covers over a map of bases, together with a map `l` of the pulled back covers over it,
pulls back cones of odd cochains.  On germs of sheaves of cones this is the pull back over open sets
(`coneGerm_coneBaseChange`).
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (oddPart oddPartMap oddPartBaseChange oddPartBaseChange_naturality
  oddConeNat_baseChange stalkComplexMap spaceOver spaceOverMap cochainFunctor restrictedCochains)

variable (k : Type) [Field k] {U U' P P' : TopCat.{0}} {G : U' ⟶ U} {W : Opens U} {W' : Opens U'}
  (hW : Set.MapsTo G W' W) {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ)

/-- Pull back of cochains over a map of bases. -/
def cochainsOverPullback : (Over.map G).op ⋙ cochainsOver k W ⟶ cochainsOver k W' :=
  FarTopology.SkeinFloer.cochainsOverPullback k G hW

/-- Pull back of odd cochains over open sets. -/
abbrev oddPullback : oddPart (cochainsOver k W) q τ ⟶ oddPart (cochainsOver k W') q' τ' :=
  oddPartBaseChange (cochainsOver k W) (cochainsOver k W') (Over.map G) (𝟭 _)
    (cochainsOverPullback k hW) m hm

/-- Pull back of odd cochains is pull back along the map of spaces. -/
theorem oddPullback_ι : oddPullback k hW m hm ≫ kernel.ι _ =
    kernel.ι (𝟙 ((cochainsOver k W).obj (op q)) + (cochainsOver k W).map τ.op) ≫
      (cochainFunctor k).map (spaceOverMap G hW m).op :=
  (kernel.lift_ι _ _ _).trans (congrArg (kernel.ι _ ≫ ·) ((cochainFunctor k).map_comp _ _).symm)

section Cone

variable {f : U → ℂ} {f' : U' → ℂ}
  (l : (Over.map G).obj ((logCover f').obj q') ⟶ (logCover f).obj q)
  (hl : (Over.map G).map ((logCover f').map τ') ≫ l = l ≫ (logCover f).map τ)
  (hlm : (Over.map G).map ((logProjection f').app q') ≫ m = l ≫ (logProjection f).app q)

/-- Pull back of cones of odd cochains. -/
def conePullback : coneOver k f τ W ⟶ coneOver k f' τ' W' :=
  mappingCone.map _ _ (oddPullback k hW m hm) (oddPullback k hW l hl)
    (oddPartBaseChange_naturality (cochainsOver k W) (cochainsOver k W') (Over.map G) (𝟭 _)
      (cochainsOverPullback k hW) m hm l hl ((logProjection f).app q)
      ((logProjection f).naturality τ) ((logProjection f').app q')
      ((logProjection f').naturality τ') hlm).symm

variable {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} (h : j ≫ i = i' ≫ G)

/-- The comparison of the restricted cochain complexes along a commutative square of bases. -/
def restrictedCochainsBaseChange : (Over.map G).op ⋙ restrictedCochains k i ⋙
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _ ⟶ restrictedCochains k i' :=
  FarTopology.SkeinFloer.restrictedCochainsPullback k h

theorem cochainsGerm_pullback {x : P'} (hx : i (j x) ∈ W) (hx' : i' x ∈ W') (q : (Over U')ᵒᵖ) :
    (cochainsGerm k i W hx).app ((Over.map G).op.obj q) ≫
        (NatTrans.mapHomologicalComplex (FarTopology.SkeinFloer.pullbackStalkTrans k j x) _).app
          ((restrictedCochains k i).obj ((Over.map G).op.obj q)) ≫
        ((moduleStalk k x).mapHomologicalComplex _).map
          ((restrictedCochainsBaseChange k h).app q) =
      (cochainsOverPullback k hW).app q ≫ (cochainsGerm k i' W' hx').app q :=
  FarTopology.SkeinFloer.cochainsGerm_pullback k h hW hx hx' q

/-- Pull back of sheaves of cones of odd cochains. -/
abbrev coneBaseChange :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).obj
        (mappingCone (oddPartMap (restrictedCochains k i) ((logProjection f).app q)
          ((logProjection f).naturality τ))) ⟶
      mappingCone (oddPartMap (restrictedCochains k i') ((logProjection f').app q')
        ((logProjection f').naturality τ')) :=
  (mappingCone.mapHomologicalComplexIso (oddPartMap (restrictedCochains k i)
      ((logProjection f).app q) ((logProjection f).naturality τ))
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).hom ≫
    mappingCone.map _ (oddPartMap (restrictedCochains k i') ((logProjection f').app q')
        ((logProjection f').naturality τ'))
      (oddPartBaseChange (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
        (restrictedCochainsBaseChange k h) m hm)
      (oddPartBaseChange (restrictedCochains k i) (restrictedCochains k i') (Over.map G)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
        (restrictedCochainsBaseChange k h) l hl)
      (oddPartBaseChange_naturality (restrictedCochains k i) (restrictedCochains k i')
        (Over.map G)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex (ComplexShape.up ℤ))
        (restrictedCochainsBaseChange k h) m hm l hl ((logProjection f).app q)
        ((logProjection f).naturality τ) ((logProjection f').app q')
        ((logProjection f').naturality τ') hlm).symm

/-- **Pull back of germs of cones is pull back of cones over open sets.** -/
theorem coneGerm_coneBaseChange {x : P'} (hx : i (j x) ∈ W) (hx' : i' x ∈ W') :
    coneGerm k f i τ W hx ≫ stalkComplexMap k j (coneBaseChange k m hm l hl hlm h) x =
      conePullback k hW m hm l hl hlm ≫ coneGerm k f' i' τ' W' hx' :=
  oddConeNat_baseChange (FarTopology.SkeinFloer.pullbackStalkTrans k j x) (cochainsGerm k i W hx)
    (cochainsGerm k i' W' hx') (restrictedCochainsBaseChange k h) (cochainsOverPullback k hW)
    (cochainsGerm_pullback k hW h hx hx') ((logProjection f).naturality τ)
    ((logProjection f').naturality τ') m hm l hl _ _

end Cone

end FurtherTheory.LagrangianFloer

end
