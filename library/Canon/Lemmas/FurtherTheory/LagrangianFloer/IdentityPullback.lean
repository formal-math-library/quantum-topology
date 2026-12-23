/-
Pull back of vanishing cycles along the identity.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ComposePullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingPullback

/-!
# Pull back of vanishing cycles along the identity

In the derived category the pull back of vanishing cycles along the identity is the identity.

## Main definitions

* `FurtherTheory.LagrangianFloer.inverseImageId K`: the inverse image along the identity is `K`.

## Main results

* `FurtherTheory.LagrangianFloer.Q_map_vanishingCyclesPullback_id`
-/

open CategoryTheory

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Sheaf

variable (k : Type) [Ring k] (P : TopCat.{0}) (F : P.Sheaf (ModuleCat.{0} k))

theorem homEquiv_sheafPullbackId :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (𝟙 P)).homEquiv F F
      ((sheafPullbackId k P).hom.app F) = 𝟙 F :=
  (Category.comp_id _).symm.trans ((Adjunction.homEquiv_ofNatIsoRight_apply _ _ _).symm.trans
    (Adjunction.homEquiv_leftAdjointUniq_hom_app
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (𝟙 P)).ofNatIsoRight
        (NatIso.ofComponents fun _ => Iso.refl _)) Adjunction.id F))

/-- The inverse images along the identity and itself. -/
theorem sheafPullbackComp_id : (sheafPullbackComp k (𝟙 P) (𝟙 P)).hom.app F =
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) (𝟙 P)).map ((sheafPullbackId k P).hom.app F) := by
  let A := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (𝟙 P)
  let ι := (sheafPullbackId k P).hom.app F
  refine (A.homEquiv _ _).injective ((A.homEquiv _ _).injective ?_)
  refine (congrArg (fun y => A.homEquiv _ _ (A.homEquiv _ _ y)) (Category.comp_id _).symm).trans
    ((homEquiv_sheafPullbackComp_hom_comp k (𝟙 P) (𝟙 P) (F := F) (𝟙 _)).trans ?_)
  refine (A.homEquiv_id F).trans (Eq.symm ?_)
  refine (congrArg (A.homEquiv _ _) ((A.homEquiv_unit _ _ _).trans
    (A.unit.naturality ι).symm)).trans ?_
  refine (A.homEquiv_naturality_right ι (A.unit.app F)).trans ?_
  exact (congrArg (· ≫ _) (homEquiv_sheafPullbackId k P F)).trans (Category.id_comp _)

end Sheaf

variable {k : Type} [CommRing k] {P : TopCat.{0}} {K L : SheafComplex k P}

/-- The inverse image of a complex along the identity is the complex. -/
def inverseImageId (K : SheafComplex k P) : inverseImage k (𝟙 P) K ≅ K :=
  (NatIso.mapHomologicalComplex (sheafPullbackId k P) (ComplexShape.up ℤ)).app K

theorem map_comp_inverseImageId (a : K ⟶ L) :
    (inverseImageFunctor k (𝟙 P)).map a ≫ (inverseImageId L).hom = (inverseImageId K).hom ≫ a :=
  (NatIso.mapHomologicalComplex (sheafPullbackId k P) (ComplexShape.up ℤ)).hom.naturality a

/-- An invertible pull back which composes with itself is the identity. -/
theorem Q_map_eq_inverseImageId {p : inverseImage k (𝟙 P) K ⟶ K}
    (hp : IsIso (DerivedCategory.Q.map p))
    (h : DerivedCategory.Q.map ((inverseImageFunctor k (𝟙 P)).map p) ≫ DerivedCategory.Q.map p =
      DerivedCategory.Q.map ((inverseImageComp (𝟙 P) (𝟙 P)).hom.app K) ≫
        DerivedCategory.Q.map p) :
    DerivedCategory.Q.map p = DerivedCategory.Q.map (inverseImageId K).hom := by
  have e : (inverseImageComp (𝟙 P) (𝟙 P)).hom.app K =
      (inverseImageFunctor k (𝟙 P)).map (inverseImageId K).hom :=
    HomologicalComplex.Hom.ext (funext fun n => sheafPullbackComp_id k P (K.X n))
  have h' : DerivedCategory.Q.map ((inverseImageFunctor k (𝟙 P)).map p) =
      DerivedCategory.Q.map ((inverseImageFunctor k (𝟙 P)).map (inverseImageId K).hom) :=
    ((IsIso.mono_of_iso (DerivedCategory.Q.map p)).right_cancellation _ _ h).trans
      (congrArg DerivedCategory.Q.map e)
  refine (cancel_epi (DerivedCategory.Q.map (inverseImageId (inverseImage k (𝟙 P) K)).hom)).1 ?_
  refine (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
    (map_comp_inverseImageId p).symm).trans ((DerivedCategory.Q.map_comp _ _).trans
      ((congrArg (· ≫ _) h').trans ?_)))
  exact (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
    (map_comp_inverseImageId (inverseImageId K).hom)).trans (DerivedCategory.Q.map_comp _ _))

section Manifold

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U Q : Type} [TopologicalSpace U]
  [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ω U] {f : C^ω⟮𝓘(ℂ, E), U; 𝓘(ℂ), ℂ⟯} [TopologicalSpace Q]
  {p : Q → U} {hp : IsDoubleCovering p} {X : Set U} {hX : ∀ x ∈ X, f x = 0}

/-- **Pull back of vanishing cycles along the identity.** -/
theorem Q_map_vanishingCyclesPullback_id :
    DerivedCategory.Q.map (vanishingCyclesPullback k (hp := hp) (hp' := hp) (hX := hX) (hX' := hX)
        (.id U) (.id Q) (fun _ => rfl) (mapsTo_id X) (fun _ => rfl) fun _ _ _ h => h) =
      DerivedCategory.Q.map (inverseImageId (vanishingCycles k f hp hX)).hom :=
  Q_map_eq_inverseImageId (K := vanishingCycles k f hp hX)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (quasiIso_vanishingCyclesPullback _ _ _ _ _ _ .id))
    (Q_map_vanishingCyclesPullback_comp (hp := hp) (hp' := hp) (hp'' := hp) (hX := hX) (hX' := hX)
      (hX'' := hX) (G := .id U) (m := .id Q) (hf := fun _ => rfl) (hG := mapsTo_id X)
      (hm := fun _ => rfl) (hm' := fun _ _ _ h => h) (G' := .id U) (m' := .id Q)
      (hf' := fun _ => rfl) (hG' := mapsTo_id X) (hn := fun _ => rfl) (hn' := fun _ _ _ h => h)
      _ _ _ _)

end Manifold

end FurtherTheory.LagrangianFloer

end
