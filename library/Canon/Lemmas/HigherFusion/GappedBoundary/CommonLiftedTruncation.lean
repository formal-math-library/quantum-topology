/-
The truncation of a small framed theory, one universe up, depends on the bordisms of dimensions one
to three alone.
-/
import Canon.HigherFusion.GappedBoundary.TruncationInCatC
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.HigherFusion.GappedBoundary.CommonTruncation

/-!
# Small theories with the same truncation

A path of symmetric monoidal functors between small 3-categories is one of their lifts to the next
universe. So framed theories that agree, up to equivalence, on the bordisms of dimensions one to
three still do so one universe up, and have there the same truncation, up to equivalence.

* `HigherFusion.exists_liftedTruncation_span`: one functor gives both truncations, by equivalences
  of targets.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord Supplements CobordismLow.DualLink
open CobordismLurie (liftGamma)

noncomputable section

namespace HigherFusion

section Families

variable {F F' A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A family of symmetric monoidal functors between small 3-categories, one universe up. -/
def liftedFamily {L : SimplexCategoryᵒᵖ} (T : (symmMonoidalFun F A).core.obj L) :
    (symmMonoidalFun (liftGamma.{1} F) (liftGamma.{1} A)).core.obj L :=
  ⟨fun m σ =>
    { app := fun q => ↾fun z => ULift.up.{1} ((T.1 m σ).app q (lowerArgs z))
      naturality := fun _ _ f => by
        ext z
        exact congrArg ULift.up (NatTrans.naturality_apply (T.1 m σ) f (lowerArgs z)) },
    fun k m θ σ => by
      ext q z
      exact congrArg ULift.up
        (ConcreteCategory.congr_hom (congr_app (T.2 k m θ σ) q) (lowerArgs z))⟩

theorem map_liftedFamily {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (T : (symmMonoidalFun F A).core.obj L) :
    (symmMonoidalFun (liftGamma.{1} F) (liftGamma.{1} A)).core.map f (liftedFamily T) =
      liftedFamily ((symmMonoidalFun F A).core.map f T) :=
  Subtype.ext (funext fun _ => funext fun _ => rfl)

/-- Functors in one path component lie in one path component one universe up. -/
theorem π₀_mk_liftedFamily {T T' : (symmMonoidalFun F A).core _⦋0⦌}
    (h : SSet.π₀.mk T = SSet.π₀.mk T') :
    SSet.π₀.mk (liftedFamily T) = SSet.π₀.mk (liftedFamily T') :=
  congrArg (SSet.π₀.lift (fun T => SSet.π₀.mk (liftedFamily T)) fun _ _ e => SSet.π₀.sound
    { edge := liftedFamily e.edge
      src_eq := (map_liftedFamily _ _).trans (congrArg liftedFamily e.src_eq)
      tgt_eq := (map_liftedFamily _ _).trans (congrArg liftedFamily e.tgt_eq) }) h

/-- A map of small 3-categories, one universe up. -/
def liftedMap (j : F' ⟶ F) : liftGamma.{1} F' ⟶ liftGamma.{1} F :=
  Functor.whiskerRight j _

theorem restrictAlong_liftedFamily (j : F' ⟶ F) (T : (symmMonoidalFun F A).core _⦋0⦌) :
    (symmMonoidalFun.restrictAlong (liftedMap j) (liftGamma.{1} A)).app (op ⦋0⦌) (liftedFamily T) =
      liftedFamily ((symmMonoidalFun.restrictAlong j A).app (op ⦋0⦌) T) :=
  Subtype.ext (funext fun _ => funext fun _ => rfl)

end Families

/-- The lift of an inclusion of path components is one. -/
theorem isComponentInclusion_uliftFunctor_map {X Y : SSet.{0}} {i : X ⟶ Y}
    (hi : IsComponentInclusion i) : IsComponentInclusion (SSet.uliftFunctor.{1, 0}.map i) where
  injective l _ _ e := ULift.ext _ _ (hi.injective l (congrArg ULift.down e))
  mem_range s v := fun ⟨a, ha⟩ =>
    have ⟨b, hb⟩ := hi.mem_range s.down v ⟨a.down, congrArg ULift.down ha⟩
    ⟨ULift.up b, congrArg ULift.up hb⟩

/-- **The truncation of a framed theory is determined by the bordisms of dimensions one to three**,
also one universe up. -/
theorem exists_liftedTruncation_span {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    {T T' : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj} (h : HaveSameTruncation T T') :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (t : framedBordLoop.{1} ⟶ W)
      (a : W ⟶ truncationTarget emptyBordBase (liftedTheory T))
      (a' : W ⟶ truncationTarget emptyBordBase (liftedTheory T')),
      (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((a'.app m).app K)) ∧
          symmMonoidalFun.ofNatTrans (t ≫ a) = liftedTruncation T ∧
            symmMonoidalFun.ofNatTrans (t ≫ a') = liftedTruncation T' := by
  let ι := subGamma.ι (PBordFrGamma 3 3) {x | x.1.2 = fun _ => ∅} Set.univ
  obtain ⟨e₀, he⟩ := exists_objMap_ι_emptyObjects emptyBordBase.{1}.down
  have hι := ObjectSub.isComponentInclusion_ι (PBordFrGamma 3 3) {x | x.1.2 = fun _ => ∅}
    mem_emptyObjects_of_π₀_mk_eq
  refine exists_truncation_span_of_isIso
    (fun m K => have := kA m K; CobordismGeneral.Localisation.kanComplex_ulift.{1} _) (liftedMap ι)
      ?_ (e' := ULift.up e₀) (congrArg ULift.up he) (isIso_loopGammaMap (liftedMap ι)
        (fun m M => isComponentInclusion_uliftFunctor_map (hι m M)) (fun m K z hz => ?_) _)
  swap
  · obtain ⟨a, ha⟩ := ObjectSub.mem_range_ι_of_ends (PBordFrGamma 3 3) _ m K z.down fun j =>
      have ⟨b, hb⟩ := hz j
      ⟨b.down, congrArg ULift.down hb⟩
    exact ⟨ULift.up a, congrArg ULift.up ha⟩
  exact (congrArg SSet.π₀.mk (restrictAlong_liftedFamily ι T)).trans
    ((π₀_mk_liftedFamily h).trans (congrArg SSet.π₀.mk (restrictAlong_liftedFamily ι T')).symm)

end HigherFusion
