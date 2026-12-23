import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor

/-!
# Prescribed restrictions of classifying maps

A left family with small members and chosen labels is classified by a map into the universe of left
families. If over a map `g : A ⟶ T` the labels are those of a map `F : A ⟶ leftUniverse`, then the
classifying map restricts to `F` itself, not only to an equivalent map.

## Main results

* `comp_classifyLabelled_eq`: the restriction of the classifying map.
* `comp_classifyLabelledIso`: the restriction of the map to the tautological family.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.LeftStraighten Family
open FoundationalLemmas.SigmaInfinity FurtherNotions.MappingSpectrum

noncomputable section

namespace InfinityCat.YonedaEvaluation

variable {T A : SSet.{u + 1}} {e : Family.{u + 1} T} {P : SmallLabelling e}

/-- The label of a member over an equal simplex is its label. -/
theorem labelAt_heq {d : SimplexCategoryᵒᵖ} {t b : T.obj d} (h : t = b) (v : e.Fibre t) :
    HEq (labelAt e P h v).down ((P d t).2.symm v) := by
  subst h
  exact heq_of_eq (congrArg (P d t).2.symm (e.transport_self rfl v))

variable {g : A ⟶ T} {F : A ⟶ leftUniverse.{u}}
  (ψ : Family.Iso (spaceFamily.{u}.pull F) (e.pull g))

/-- A labelled family whose restriction is that of a map into the universe, with the members as
labels, has this map as restriction of its classifying map. -/
theorem comp_classifyLabelled_eq (he : e.IsLeft)
    (hP : ∀ d a, P d (g.app d a) =
      ⟨(F.app d a).1.Fibre (tautSimplex d), Equiv.ulift.symm.trans (ψ.equiv a)⟩) :
    g ≫ classifyLabelled e P he = F := by
  have hU : spaceFamily.{u}.IsLeft := leftFibrations_universalFamily
  refine (comp_classifyLabelled e P he g).trans ((classifyLabelled_congr _ _ ψ
    (fun d a => universalLabelling d (F.app d a)) hP _ (hU.pull F)).trans ?_)
  rw [← comp_classifyLabelled _ universalLabelling hU F, classifyLabelled_universalFamily,
    Category.comp_id]

/-- On such a restriction the map to the tautological family keeps the members. -/
theorem comp_classifyLabelledIso (he : e.IsLeft)
    (hP : ∀ d a, P d (g.app d a) =
      ⟨(F.app d a).1.Fibre (tautSimplex d), Equiv.ulift.symm.trans (ψ.equiv a)⟩) :
    ψ.totalMap ≫ e.pullMap g ≫ (classifyLabelledIso e P he).totalMap ≫
      spaceFamily.{u}.pullMap (classifyLabelled e P he) = spaceFamily.{u}.pullMap F := by
  refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨a, v⟩ => ?_
  refine universalFamily_total_eq_iff.2 ⟨?_, (labelAt_heq _ _).trans ?_⟩
  · exact congrArg (fun φ : A ⟶ leftUniverse.{u} => φ.app d a) (comp_classifyLabelled_eq ψ he hP)
  · have key : ∀ (p q : Σ L : Type u, L ≃ e.Fibre (g.app d a)) (_ : p = q) (x),
        HEq (p.2.symm x) (q.2.symm x) := by
      rintro p _ rfl x
      exact HEq.rfl
    refine (key _ _ (hP d a) _).trans (heq_of_eq ?_)
    exact congrArg ULift.down ((ψ.equiv a).symm_apply_apply v)

end InfinityCat.YonedaEvaluation
