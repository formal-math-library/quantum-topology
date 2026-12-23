import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistComplex

/-!
# The hypercohomology of twisted complexes

The twist of a complex of Weil systems by a unit has the hypercohomology of the complex. The
geometric Frobenius automorphism acts on it with the unit as an additional factor.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_derivedPushforward_unitTwist_iso`
-/

open CategoryTheory ModuleCat WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

instance (R : Type) [CommRing R] : HasFrobeniusForm R R :=
  ⟨LinearMap.id, fun x y h ↦ by simpa using congr($h 1), fun f ↦ ⟨f 1, by ext; simp⟩⟩

/-- The linear maps from a ring to a module are its elements. -/
def coextendSelfEquiv {R : Type} [CommRing R] (M : ModuleCat.{1} R) :
    (coextendScalars.{0, 0, 1} (algebraMap R R)).obj M ≃ₗ[R] M where
  toFun g := g (1 : R)
  map_add' _ _ := rfl
  map_smul' r g := (congrArg _ (mul_comm (1 : R) r)).trans
    ((CoextendScalars.equiv (algebraMap R R) M g).map_smul r (1 : R))
  invFun m := (CoextendScalars.equiv _ _).symm
    { toFun r := (show R from r) • m
      map_add' _ _ := add_smul _ _ _
      map_smul' _ _ := mul_smul _ _ _ }
  left_inv g := CoextendScalars.ext (LinearMap.ext fun r : R ↦
    ((CoextendScalars.equiv (algebraMap R R) M g).map_smul r (1 : R)).symm.trans
      (congrArg _ (mul_one r)))
  right_inv m := one_smul R m

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  {R : Type} [CommRing R] (u : Rˣ)

/-- The geometric Frobenius automorphism of the global sections of a twist. -/
theorem coextendSelfEquiv_generator [Algebra.IsAlgebraic k F] {V : WeilSystem S F R}
    (s : (repExtension.{1} R u).obj ((Weil.pushforward S F R).obj V)) :
    coextendSelfEquiv (.of R (Weil.globalSections V.obj.a))
        (((repExtension.{1} R u).obj ((Weil.pushforward S F R).obj V)).ρ (.ofAdd 1) s) =
      Weil.globalSections.representation ((Weil.unitTwist S F u).obj V) (.ofAdd 1)
        (coextendSelfEquiv (.of R (Weil.globalSections V.obj.a)) s) := by
  let e := coextendSelfEquiv (.of R (Weil.globalSections V.obj.a))
  have h : e (((repExtension.{1} R u).obj ((Weil.pushforward S F R).obj V)).ρ (.ofAdd 1) s) =
      (u ^ (1 : ℤ) : Rˣ).1 • Weil.globalSections.representation V (.ofAdd 1) (e s) :=
    map_smul e _ _
  refine h.trans (Eq.trans ?_ (Weil.globalSections.representation_generator
    (V := (Weil.unitTwist S F u).obj V) (e s)).symm)
  refine Eq.trans (congr($(congrArg Units.val (zpow_one u)) •
    $(Weil.globalSections.representation_generator (V := V) (e s)))) ?_
  exact Subtype.ext (funext₂ fun _ _ ↦ rfl)

/-- The global sections of a twist. -/
def pushforwardTwistIso [Algebra.IsAlgebraic k F] :
    Weil.pushforward S F R ⋙ repExtension.{1} R u ≅ Weil.unitTwist S F u ⋙ Weil.pushforward S F R :=
  NatIso.ofComponents (fun V ↦ Rep.mkIso
    (.mk (coextendSelfEquiv (.of R (Weil.globalSections V.obj.a))) fun n ↦ LinearMap.ext fun s ↦
      Representation.map_apply_of_generator
        (ρ := ((repExtension.{1} R u).obj ((Weil.pushforward S F R).obj V)).ρ)
        (ρ' := Weil.globalSections.representation ((Weil.unitTwist S F u).obj V))
        (f := (coextendSelfEquiv _).toLinearMap) (coextendSelfEquiv_generator S F u) n s))
          fun _ ↦ rfl

/-- **The hypercohomology of a twist.** -/
theorem nonempty_derivedPushforward_unitTwist_iso [IsAlgClosure k F] (j : ℤ) :
    Nonempty ((Weil.unitTwist S F u).mapDerivedPlus ⋙ Weil.derivedPushforward S F R j ≅
      Weil.derivedPushforward S F R j ⋙ repExtension.{1} R u) := by
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  have := preservesFiniteLimits_pushforward_systems S F R
  have := enoughInjectives_rep.{1} R
  obtain ⟨e⟩ := nonempty_rightDerived_mapDerivedPlus_iso (pushforwardTwistIso S F (R := R) u)
    fun X _ ↦ ((Weil.unitTwistEquivalence S F u).map_injective_iff X).2 ‹_›
  exact ⟨Functor.isoWhiskerRight e.symm (DerivedCategory.Plus.homologyFunctor _ j) ≪≫
    Functor.isoWhiskerLeft (Weil.pushforward S F R).rightDerivedFunctorPlus
      ((repExtension.{1} R u).mapDerivedPlusHomologyIso j)⟩

end FurtherNotions.WebsterWilliamson
