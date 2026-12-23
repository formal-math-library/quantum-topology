/-
Direct images of sheaves of odd cochains.
-/
import Canon.TopologicalTheories.SkeinFloer.VanishingCycles
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddSections

/-!
# Direct images of sheaves of odd cochains

For a map `G : Y → X` the odd cochains of a space over `Y` are those of the same space over `X`.
So the sheaves of odd cochains over `X` map to the direct image of those over `Y`; over an open set
of `X` this map is given by the sections of odd cochains.

## Main definitions

* `FurtherTheory.LagrangianFloer.oddCochainSheaf`: the complex of sheaves of odd cochains.
* `FurtherTheory.LagrangianFloer.oddCochainsMap`: pull back, as a map to the direct image.

## Main results

* `FurtherTheory.LagrangianFloer.homEquiv_oddCochainsMap`: this map over an open set.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (oddPart oddPartBaseChange cochainSheaf cochainSheafPullback
  cochainPresheaf sheafify sheafifyAdjunction oddPartObjIso oddPartObjIso_hom_ι
  pushforwardSheafifyCounit)

/-- Direct image of sheaves of modules is additive. -/
instance directImage_additive {k : Type} [Ring k] {X Y : TopCat.{0}} (G : Y ⟶ X) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).Additive where
  map_add := by intros; rfl

variable (k : Type) [Field k] {X Y : TopCat.{0}}

/-- The complex of sheaves of odd cochains of a space `r` with an involution `σ` over `Y`. -/
abbrev oddCochainSheaf (r : Over Y) (σ : r ⟶ r) : CochainComplex (Y.Sheaf (ModuleCat.{0} k)) ℤ :=
  oddPart (cochainSheaf k Y) r σ

/-- Pull back of odd cochains along a map of spaces over a map `G` of bases, as a map to the direct
image. -/
def oddCochainsMap (G : Y ⟶ X) {q : Over X} {τ : q ⟶ q} {r : Over Y} {σ : r ⟶ r}
    (m : (Over.map G).obj r ⟶ q) (w : (Over.map G).map σ ≫ m = m ≫ τ) :
    oddCochainSheaf k q τ ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (oddCochainSheaf k r σ) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).mapComplexes.homEquiv _ _
    (oddPartBaseChange (cochainSheaf k X) (cochainSheaf k Y) (Over.map G)
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) G).mapHomologicalComplex (ComplexShape.up ℤ))
      (cochainSheafPullback k G) m w)

section Inclusion

variable (r : Over Y) (σ : r ⟶ r)

/-- The inclusion of the sheaves of odd cochains in the sheaves of cochains. -/
abbrev oddCochainSheafι : oddCochainSheaf k r σ ⟶ (cochainSheaf k Y).obj (op r) :=
  kernel.ι (𝟙 ((cochainSheaf k Y).obj (op r)) + (cochainSheaf k Y).map σ.op)

/-- The sheaves of odd cochains are the sheafifications of the presheaves. -/
def sheafifyOddCochainIso :
    ((sheafify k Y).mapHomologicalComplex _).obj (oddCochainPresheaf k r σ) ≅
      oddCochainSheaf k r σ :=
  oddPartObjIso (cochainPresheaf k Y) ((sheafify k Y).mapHomologicalComplex _) r σ

/-- The comparison with the sheafifications commutes with the inclusions. -/
theorem sheafifyOddCochainIso_hom_ι : (sheafifyOddCochainIso k r σ).hom ≫ oddCochainSheafι k r σ =
    ((sheafify k Y).mapHomologicalComplex _).map (oddCochainPresheafι k r σ) :=
  oddPartObjIso_hom_ι (cochainPresheaf k Y) ((sheafify k Y).mapHomologicalComplex _) r σ

end Inclusion

section LeftExact

/-- Direct images of presheaves are left exact. -/
instance presheafPushforward_preservesFiniteLimits (G : Y ⟶ X) :
    PreservesFiniteLimits (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G) :=
  inferInstanceAs (PreservesFiniteLimits ((Functor.whiskeringLeft _ _ (ModuleCat.{0} k)).obj
    (Opens.map G).op))

/-- Direct images of sheaves are left exact. -/
instance pushforward_preservesFiniteLimits (G : Y ⟶ X) :
    PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G) :=
  have : PreservesLimitsOfSize.{0, 0} (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- Forgetting that presheaves are sheaves is left exact. -/
instance forget_preservesFiniteLimits :
    PreservesFiniteLimits (TopCat.Sheaf.forget (ModuleCat.{0} k) X) :=
  have : PreservesLimitsOfSize.{0, 0} (TopCat.Sheaf.forget (ModuleCat.{0} k) X) :=
    (sheafifyAdjunction k X).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

end LeftExact

section Counit

variable (G : Y ⟶ X)

/-- The comparison of sheafified direct images is adjoint to the direct image of the unit. -/
theorem homEquiv_pushforwardSheafifyCounit (F : Y.Presheaf (ModuleCat.{0} k)) :
    (sheafifyAdjunction k X).homEquiv _ _
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).homEquiv _ _
          ((pushforwardSheafifyCounit k G).app F)) =
      (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).map
        ((sheafifyAdjunction k Y).unit.app F) := by
  let u : (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).obj F ⟶
      (TopCat.Sheaf.forget (ModuleCat.{0} k) X).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).obj ((sheafify k Y).obj F)) :=
    (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).map ((sheafifyAdjunction k Y).unit.app F)
  refine ((sheafifyAdjunction k X).homEquiv _ _).eq_symm_apply.1 (Eq.trans ?_
    ((sheafifyAdjunction k X).homEquiv_counit _ _ u).symm)
  refine ((TopCat.Sheaf.pullbackPushforwardAdjunction
    (ModuleCat.{0} k) G).homEquiv _ _).eq_symm_apply.1 (Eq.trans ?_
      (Adjunction.homEquiv_counit _ _ _ _).symm)
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Pull back of cochains is adjoint to the direct image of the unit. -/
theorem homEquiv_cochainSheafPullback (r : Over Y) :
    (sheafifyAdjunction k X).mapComplexes.homEquiv _ _
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).mapComplexes.homEquiv _ _
          ((cochainSheafPullback k G).app (op r))) =
      ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex _).map
        ((sheafifyAdjunction k Y).mapComplexes.unit.app ((cochainPresheaf k Y).obj (op r))) :=
  HomologicalComplex.hom_ext _ _ fun i =>
    homEquiv_pushforwardSheafifyCounit k G (((cochainPresheaf k Y).obj (op r)).X i)

/-- Pull back of odd cochains restricts pull back of cochains. -/
theorem oddCochainsMap_ι {q : Over X} {τ : q ⟶ q} {r : Over Y} {σ : r ⟶ r}
    (m : (Over.map G).obj r ⟶ q) (w : (Over.map G).map σ ≫ m = m ≫ τ) :
    oddCochainsMap k G m w ≫ ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (oddCochainSheafι k r σ) =
      (oddCochainSheafι k q τ ≫ (cochainSheaf k X).map m.op) ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).mapComplexes.homEquiv _ _
          ((cochainSheafPullback k G).app (op r)) := by
  refine (Adjunction.homEquiv_naturality_right _ _ _).symm.trans
    (Eq.trans (congrArg _ ?_) (Adjunction.homEquiv_naturality_left _ _ _))
  rw [oddPartBaseChange, kernel.lift_ι, Functor.map_comp, Category.assoc]

end Counit

section DirectImage

variable (G : Y ⟶ X) (r : Over Y) (σ : r ⟶ r)

/-- The odd cochains of a space over `Y` are those of the same space over `X`. -/
def oddCochainPushforwardIso :
    ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (oddCochainPresheaf k r σ) ≅
      oddCochainPresheaf k ((Over.map G).obj r) ((Over.map G).map σ) :=
  oddPartObjIso (cochainPresheaf k Y)
    ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex _) r σ

/-- This identification commutes with the inclusions in the cochains. -/
theorem oddCochainPushforwardIso_hom_ι : (oddCochainPushforwardIso k G r σ).hom ≫
      oddCochainPresheafι k ((Over.map G).obj r) ((Over.map G).map σ) =
    ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex _).map
      (oddCochainPresheafι k r σ) :=
  oddPartObjIso_hom_ι (cochainPresheaf k Y)
    ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex _) r σ

variable {r σ}

/-- **Pull back of odd cochains over an open set of `X`** is the section of odd cochains. -/
theorem homEquiv_oddCochainsMap
    (w : (Over.map G).map σ ≫ 𝟙 ((Over.map G).obj r) =
      𝟙 ((Over.map G).obj r) ≫ (Over.map G).map σ) :
    (sheafifyAdjunction k X).mapComplexes.homEquiv _ _
        ((sheafifyOddCochainIso k _ _).hom ≫ oddCochainsMap k G (𝟙 ((Over.map G).obj r)) w) =
      (oddCochainPushforwardIso k G r σ).inv ≫
        ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex _).map
          (oddUnit k r σ ≫ ((TopCat.Sheaf.forget (ModuleCat.{0} k) Y).mapHomologicalComplex _).map
            (sheafifyOddCochainIso k r σ).hom) := by
  let F := (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let S := (TopCat.Sheaf.forget (ModuleCat.{0} k) Y).mapHomologicalComplex (ComplexShape.up ℤ)
  let m := ((TopCat.Sheaf.forget (ModuleCat.{0} k) X).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (((TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (oddCochainSheafι k r σ))
  have hm : Mono m := inferInstance
  refine (cancel_mono m).1 ((Adjunction.homEquiv_naturality_right _ _ _).symm.trans ?_)
  have e₁ : ((sheafifyOddCochainIso k _ _).hom ≫ oddCochainsMap k G (𝟙 ((Over.map G).obj r)) w) ≫
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (oddCochainSheafι k r σ) =
          ((sheafify k X).mapHomologicalComplex _).map (oddCochainPresheafι k _ _) ≫
          (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).mapComplexes.homEquiv _ _
            ((cochainSheafPullback k G).app (op r)) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (oddCochainsMap_ι k G _ w)).trans ?_)
    refine (congrArg (fun t => _ ≫ t ≫ _) ((congrArg (_ ≫ ·)
      ((cochainSheaf k X).map_id _)).trans (Category.comp_id _))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (sheafifyOddCochainIso_hom_ι k _ _))
  refine (congrArg _ e₁).trans ((Adjunction.homEquiv_naturality_left _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (homEquiv_cochainSheafPullback k G r)).trans ?_
  have e₂ : (oddUnit k r σ ≫ S.map (sheafifyOddCochainIso k r σ).hom) ≫
      S.map (oddCochainSheafι k r σ) = oddCochainPresheafι k r σ ≫
        (sheafifyAdjunction k Y).mapComplexes.unit.app ((cochainPresheaf k Y).obj (op r)) := by
    rw [Category.assoc, ← S.map_comp, sheafifyOddCochainIso_hom_ι]
    exact ((sheafifyAdjunction k Y).mapComplexes.unit.naturality (oddCochainPresheafι k r σ)).symm
  have e₃ : (oddCochainPushforwardIso k G r σ).inv ≫ F.map (oddCochainPresheafι k r σ) =
      oddCochainPresheafι k ((Over.map G).obj r) ((Over.map G).map σ) :=
    (Iso.inv_comp_eq _).2 (oddCochainPushforwardIso_hom_ι k G r σ).symm
  have e₄ := (F.map_comp _ _).symm.trans ((congrArg F.map e₂).trans (F.map_comp _ _))
  exact (congrArg (· ≫ _) e₃).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e₄).symm.trans (Category.assoc _ _ _).symm))

end DirectImage

end FurtherTheory.LagrangianFloer

end
