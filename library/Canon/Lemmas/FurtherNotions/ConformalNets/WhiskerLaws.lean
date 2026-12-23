/-
The whiskers of vacuum sectors are vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ChoicesExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Expansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftFunctor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightFunctor
import Canon.FieldTheoryResults.Dicategory

/-!
# Whiskers of vacuum sectors

The vacuum sector of a defect, whiskered on either side with another defect, is the vacuum sector of
their composite. The isomorphisms are natural in both defects and lie over the identities of the
composite.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_whiskerRight_vacuum`: the right whisker.
* `FieldTheoryResults.ConformalNets.Operations.exists_whiskerLeft_vacuum`: the left whisker.
-/

open CategoryTheory

noncomputable section

namespace FieldTheoryResults.ConformalNets.Operations

open SectorObj (upperFunctor lowerFunctor)
open DefectObj (srcFunctor tgtFunctor)
open StrictPullback (lift π₁ π₂)

variable (O : Operations)

/-- **The right whisker of a vacuum sector is a vacuum sector.** -/
theorem exists_whiskerRight_vacuum :
    ∃ (w : (π₁ tgtFunctor srcFunctor ⋙ O.vacuumFunctor) ⋙ lowerFunctor ⋙ tgtFunctor =
        π₂ tgtFunctor srcFunctor ⋙ srcFunctor)
      (e : lift (π₁ tgtFunctor srcFunctor ⋙ O.vacuumFunctor) (π₂ tgtFunctor srcFunctor) w ⋙
        O.whiskerRightFunctor ≅ O.compFunctor ⋙ O.vacuumFunctor),
      ∀ x, IsEqToHom (upperFunctor.map (e.hom.app x)) ∧
        IsEqToHom (lowerFunctor.map (e.hom.app x)) := by
  obtain ⟨K, rfl, -⟩ := exists_choices O
  have w : (π₁ tgtFunctor srcFunctor ⋙ K.op.vacuumFunctor) ⋙ lowerFunctor ⋙ tgtFunctor =
      π₂ tgtFunctor srcFunctor ⋙ srcFunctor :=
    (congrArg (fun G => π₁ tgtFunctor srcFunctor ⋙ G ⋙ tgtFunctor)
      K.op.vacuumFunctor_lower).trans StrictPullback.π₁_comp_eq
  exact ⟨w, NatIso.ofComponents (fun x => K.expandRight x.eq) fun {x y} m =>
    K.expandRight_natural x.eq y.eq m.fst m.snd m.w _, fun x =>
    ⟨⟨rfl, (K.expandRight_boundary x.eq).1⟩, ⟨rfl, (K.expandRight_boundary x.eq).2⟩⟩⟩

/-- **The left whisker of a vacuum sector is a vacuum sector.** -/
theorem exists_whiskerLeft_vacuum :
    ∃ (w : π₁ tgtFunctor srcFunctor ⋙ tgtFunctor =
        (π₂ tgtFunctor srcFunctor ⋙ O.vacuumFunctor) ⋙ upperFunctor ⋙ srcFunctor)
      (e : lift (π₁ tgtFunctor srcFunctor) (π₂ tgtFunctor srcFunctor ⋙ O.vacuumFunctor) w ⋙
        O.whiskerLeftFunctor ≅ O.compFunctor ⋙ O.vacuumFunctor),
      ∀ x, IsEqToHom (upperFunctor.map (e.hom.app x)) ∧
        IsEqToHom (lowerFunctor.map (e.hom.app x)) := by
  obtain ⟨K, rfl, -⟩ := exists_choices O
  have w : π₁ tgtFunctor srcFunctor ⋙ tgtFunctor =
      (π₂ tgtFunctor srcFunctor ⋙ K.op.vacuumFunctor) ⋙ upperFunctor ⋙ srcFunctor :=
    StrictPullback.π₁_comp_eq.trans (congrArg (fun G => π₂ tgtFunctor srcFunctor ⋙ G ⋙ srcFunctor)
      K.op.vacuumFunctor_upper).symm
  exact ⟨w, NatIso.ofComponents (fun x => K.expandLeft x.eq) fun {x y} m =>
    K.expandLeft_natural x.eq y.eq m.fst m.snd m.w _, fun x =>
    ⟨⟨rfl, (K.expandLeft_boundary x.eq).1⟩, ⟨rfl, (K.expandLeft_boundary x.eq).2⟩⟩⟩

end FieldTheoryResults.ConformalNets.Operations

end
