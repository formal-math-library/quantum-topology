/-
Restriction of cones of odd cochains to smaller open sets.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ConeGerm

/-!
# Restriction of cones of odd cochains

Cones of odd cochains over an open set restrict to smaller open sets, and the germ of a cone at a
point vanishes exactly if the cone restricts to zero on a neighbourhood of the point.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (oddConeNat oddConeNat_comp valueRes valueAt oddConeObjIso
  app_oddConeObjIso valueRes_comp_sheafifiedGerm germ_sheafifiedSection_eq_zero_iff cochainPresheaf)

variable (k : Type) [Field k] {U : TopCat.{0}}

/-- Restriction of cochains to the part over a smaller open set. -/
abbrev cochainsOverRes {V W : Opens U} (h : V ≤ W) : cochainsOver k W ⟶ cochainsOver k V :=
  Functor.whiskerLeft (cochainPresheaf k U) (NatTrans.mapHomologicalComplex (valueRes k h) _)

variable (f : U → ℂ) {q : Over U} (τ : q ⟶ q)

/-- Restriction of cones. -/
def coneRes {V W : Opens U} (h : V ≤ W) : coneOver k f τ W ⟶ coneOver k f τ V :=
  oddConeNat _ ((logProjection f).naturality τ) (cochainsOverRes k h)

variable {P : TopCat.{0}} (i : P ⟶ U) {x : P}

/-- The germ of a restricted cone. -/
theorem coneRes_coneGerm {V W : Opens U} (h : V ≤ W) (hx : i x ∈ V) :
    coneRes k f τ h ≫ coneGerm k f i τ V hx = coneGerm k f i τ W (h hx) := by
  have e : cochainsOverRes k h ≫ cochainsGerm k i V hx = cochainsGerm k i W (h hx) := by
    ext o n : 3
    exact NatTrans.congr_app (valueRes_comp_sheafifiedGerm i h hx)
      (((cochainPresheaf k U).obj o).X n)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (oddConeNat_comp _ _ _ _).trans (congrArg (oddConeNat _ _) e)

/-- A cone whose germ vanishes has a vanishing restriction. -/
theorem exists_coneRes_eq_zero {W : Opens U} (hx : i x ∈ W) (n : ℤ) (c : (coneOver k f τ W).X n)
    (hc : (coneGerm k f i τ W hx).f n c = 0) :
    ∃ (V : Opens U) (h : V ≤ W), i x ∈ V ∧ (coneRes k f τ h).f n c = 0 := by
  let v := fun V : Opens U => (HomologicalComplex.eval _ _ n).mapIso
    (oddConeObjIso (cochainPresheaf k U) _ ((logProjection f).naturality τ) (valueAt k V))
  let E := (moduleStalk k x).mapIso
    ((HomologicalComplex.eval _ _ n).mapIso (restrictedConeIso k f i τ))
  obtain ⟨c, rfl⟩ : ∃ c₀, (v W).hom c₀ = c := ⟨(v W).inv c, (v W).inv_hom_id_apply c⟩
  have h₀ := (ConcreteCategory.congr_hom (congrArg (HomologicalComplex.Hom.f · n)
    (oddConeObjIso_coneGerm k f i τ W hx)) c).symm.trans hc
  have h₁ := ((ConcreteCategory.isIso_iff_bijective E.hom).1 inferInstance).1
    (h₀.trans (map_zero E.hom.hom).symm)
  obtain ⟨V, h, hxV, h₂⟩ := (germ_sheafifiedSection_eq_zero_iff (k := k) (i := i)
    ((conePresheaf k f τ).X n) W hx c).1 h₁
  refine ⟨V, h, hxV, ?_⟩
  refine (ConcreteCategory.congr_hom (congrArg (HomologicalComplex.Hom.f · n)
    (app_oddConeObjIso (A := cochainPresheaf k U) _ ((logProjection f).naturality τ)
      (valueRes k h))) c).symm.trans ?_
  exact (congrArg (v V).hom h₂).trans (map_zero (v V).hom.hom)

end FurtherTheory.LagrangianFloer

end
