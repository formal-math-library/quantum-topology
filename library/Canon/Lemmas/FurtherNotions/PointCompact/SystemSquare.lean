import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseInitial
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.Straightening.TransportData

/-!
# The object of a left system of dimension zero

A left system over `T` of dimension zero gives a functor `F` from `T` to the universe of left
families and a left fibration over `T`.  The left fibration is the base change along `F` of the
tautological family of the universe.

## Main results

* `FurtherNotions.isPullback_toUniversal`: the family of a map into the universe is a base change.
* `FurtherNotions.exists_isPullback_systemObject`: so is the object of a left system.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftStraighten InfinityCat.LeftStraighten.Family
open FoundationalLemmas.SigmaInfinity

namespace FurtherNotions

variable {K T : SSet.{u}}

/-- The family of a map into the universe is the base change of the tautological family. -/
theorem isPullback_toUniversal (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ leftUniverse.{u}) :
    IsPullback (toUniversal F) (SSet.uliftFunctor.{u + 1, u}.map (classified F).proj)
      spaceFamily.proj F :=
  IsPullback.of_forall_isPullback_app fun d => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨rfl, by
    rintro ⟨⟨k, v⟩⟩ ⟨⟨k', v'⟩⟩ ⟨h₁, h₂⟩
    obtain rfl : k = k' := congrArg ULift.down h₂
    exact congrArg (fun w => ULift.up (Sigma.mk k w))
      (eq_of_heq (universalFamily_total_eq_iff.1 h₁).2), by
    rintro ⟨σ, ⟨v⟩⟩ ⟨k⟩ (rfl : σ = F.app d ⟨k⟩)
    exact ⟨⟨⟨k, v⟩⟩, rfl, rfl⟩⟩

/-- The family of a system of dimension zero is its object. -/
instance isIso_objMap (r : SystemSimplex T ⦋0⦌) : IsIso (Straightening.objMap r) := by
  have : ∀ d, IsIso ((Straightening.objMap r).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun t t' h => ?_, fun x => ⟨(r.system.map 0).app d (x, out.single 0 d),
      r.system.point_eq 0 _ (Straightening.snd_eq_const _) rfl⟩⟩
    exact ((r.system.map_point 0 t (Straightening.snd_eq_const _)).symm.trans
      (congrArg (fun y => (r.system.map 0).app d (y, out.single 0 d)) h)).trans
        (r.system.map_point 0 t' (Straightening.snd_eq_const _))
  exact NatIso.isIso_of_isIso_app _

/-- The object of a left system of dimension zero with functor `F` is the base change along `F` of
the tautological family. -/
theorem exists_isPullback_systemObject (r : (leftSystems T) _⦋0⦌)
    (F : SSet.uliftFunctor.{u + 1, u}.obj T ⟶ leftUniverse.{u})
    (h : (leftSystemsToFunctors T).app _ r = MapEdge.mapVertex F) :
    ∃ g, IsPullback g (SSet.uliftFunctor.{u + 1, u}.map (r.1.obj 0).hom) spaceFamily.proj F := by
  let E : Family (T ⊗ Δ[0]) := r.1.family
  have hE : OnSimplices (fun _ e => e.IsLeft) E := IsLeftSimplex.onSimplices _ _ r.2
  have hF : classify IsLeft.property E hE = SSet.uliftFunctor.{u + 1, u}.map (fst T Δ[0]) ≫ F := by
    refine (cancel_epi (uliftTensorIso T ⦋0⦌).hom).1 ?_
    refine MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective ?_)
    refine (familyCategoryEquiv_apply (hP := IsLeft.property) (op ⦋0⦌) ⟨E, hE⟩).symm.trans
      (h.trans ?_)
    exact TwoCells.funSimplex_eq_yonedaEquiv_curry _
  obtain ⟨g, hg⟩ : ∃ g, IsPullback g (SSet.uliftFunctor.{u + 1, u}.map E.proj) spaceFamily.proj
      (classify IsLeft.property E hE) := by
    have key : ∀ E', classified (classify IsLeft.property E hE) = E' →
        ∃ g, IsPullback g (SSet.uliftFunctor.{u + 1, u}.map E'.proj) spaceFamily.proj
          (classify IsLeft.property E hE) := by
      rintro _ rfl
      exact ⟨_, isPullback_toUniversal _⟩
    exact key E (classified_classify E hE)
  rw [hF] at hg
  have : IsIso (fst T (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T), CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
  have hw : Straightening.objMap r.1 ≫ (r.1.obj 0).hom = E.proj ≫ fst T Δ[0] :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => Straightening.hom_objMap t
  refine ⟨_, hg.of_iso (SSet.uliftFunctor.{u + 1, u}.mapIso (asIso (Straightening.objMap r.1)))
    (Iso.refl _) (SSet.uliftFunctor.{u + 1, u}.mapIso (asIso (fst T (Δ[0] : SSet.{u}))))
    (Iso.refl _) (Iso.hom_inv_id_assoc _ g).symm ?_ ?_ ?_⟩
  · exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans ((congrArg _ hw.symm).trans
      (CategoryTheory.Functor.map_comp _ _ _))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact Category.comp_id _

end FurtherNotions
