/-
Germs of vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainModel
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.LocalConePullback

/-!
# Germs of vanishing cycles

The germs of the vanishing cycles with coefficients in a double cover are represented by cones of
odd cochains over open sets.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (oddCone oddConeNat oddConeObjIso oddConeMapIso valueAt
  restrictedSheafify sheafifiedGerm app_map_oddConeObjIso exists_germ_sheafifiedSection_eq
  cochainPresheaf restrictedCochains)

variable (k : Type) [Field k] {U P : TopCat.{0}} (f : U → ℂ) (i : P ⟶ U) {q : Over U} (τ : q ⟶ q)

/-- The cochains of the part over `W` of a space over `U`. -/
abbrev cochainsOver (W : Opens U) : (Over U)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} k) ℤ :=
  cochainPresheaf k U ⋙ (valueAt k W).mapHomologicalComplex _

/-- The restricted cochains are the restricted sheafifications of the cochain presheaves. -/
def restrictedCochainsIso :
    cochainPresheaf k U ⋙ (restrictedSheafify k i).mapHomologicalComplex _ ≅
      restrictedCochains k i :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The germs at `x` of cochains over a neighbourhood of `i x`. -/
def cochainsGerm (W : Opens U) {x : P} (hx : i x ∈ W) :
    cochainsOver k W ⟶ restrictedCochains k i ⋙ (moduleStalk k x).mapHomologicalComplex _ where
  app q := (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).app
    ((cochainPresheaf k U).obj q)
  naturality _ _ g := (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).naturality
    ((cochainPresheaf k U).map g)

/-- The cone of the odd cochains over an open set. -/
abbrev coneOver (W : Opens U) : CochainComplex (ModuleCat.{0} k) ℤ :=
  oddCone (cochainsOver k W) ((logProjection f).app q) ((logProjection f).naturality τ)

/-- The germs of cones of odd cochains. -/
def coneGerm (W : Opens U) {x : P} (hx : i x ∈ W) :
    coneOver k f τ W ⟶
      ((moduleStalk k x).mapHomologicalComplex _).obj (oddVanishingCycles k f i q τ) :=
  oddConeNat _ ((logProjection f).naturality τ) (cochainsGerm k i W hx) ≫
    (oddConeObjIso (restrictedCochains k i) _ ((logProjection f).naturality τ)
      (moduleStalk k x)).inv

/-- The cone of the odd cochains, as a complex of presheaves. -/
abbrev conePresheaf : CochainComplex (U.Presheaf (ModuleCat.{0} k)) ℤ :=
  oddCone (cochainPresheaf k U) ((logProjection f).app q) ((logProjection f).naturality τ)

/-- The vanishing cycles are the restricted sheafification of the cone of presheaves. -/
def restrictedConeIso :
    ((restrictedSheafify k i).mapHomologicalComplex _).obj (conePresheaf k f τ) ≅
      oddVanishingCycles k f i q τ :=
  oddConeObjIso _ _ _ (restrictedSheafify k i) ≪≫
    oddConeMapIso _ ((logProjection f).naturality τ) (restrictedCochainsIso k i)

/-- The germ of a cone is the germ of the value of the cone of presheaves. -/
theorem oddConeObjIso_coneGerm (W : Opens U) {x : P} (hx : i x ∈ W) :
    (oddConeObjIso (cochainPresheaf k U) _ ((logProjection f).naturality τ) (valueAt k W)).hom ≫
        coneGerm k f i τ W hx =
      (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).app (conePresheaf k f τ) ≫
        ((moduleStalk k x).mapHomologicalComplex _).map (restrictedConeIso k f i τ).hom :=
  app_map_oddConeObjIso _ ((logProjection f).naturality τ) (sheafifiedGerm i W hx)
    (restrictedCochainsIso k i).hom (cochainsGerm k i W hx) fun o =>
      ((congrArg (fun a => (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).app
        ((cochainPresheaf k U).obj o) ≫ a)
          (((moduleStalk k x).mapHomologicalComplex (ComplexShape.up ℤ)).map_id _)).trans
            (Category.comp_id _)).symm

/-- Every germ of the vanishing cycles is the germ of a cone of odd cochains. -/
theorem exists_coneGerm_eq (m : ℤ) (x : P)
    (b : (moduleStalk k x).obj ((oddVanishingCycles k f i q τ).X m)) :
    ∃ (W : Opens U) (hx : i x ∈ W) (c : (coneOver k f τ W).X m),
      (coneGerm k f i τ W hx).f m c = b := by
  let E := (moduleStalk k x).mapIso
    ((HomologicalComplex.eval _ _ m).mapIso (restrictedConeIso k f i τ))
  obtain ⟨W, hx, c, hc⟩ :=
    exists_germ_sheafifiedSection_eq (k := k) (i := i) ((conePresheaf k f τ).X m) x (E.inv b)
  refine ⟨W, hx, (oddConeObjIso (cochainPresheaf k U) _ ((logProjection f).naturality τ)
    (valueAt k W)).hom.f m c, ?_⟩
  refine (ConcreteCategory.congr_hom (congrArg (HomologicalComplex.Hom.f · m)
    (oddConeObjIso_coneGerm k f i τ W hx)) c).trans ?_
  exact (congrArg E.hom hc).trans (E.inv_hom_id_apply b)

end FurtherTheory.LagrangianFloer

end
