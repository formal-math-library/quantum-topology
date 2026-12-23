import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Proofs.AtlasPresentable
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.RightAdjointValueExists
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField

/-!
# Existence of skyscrapers

Over a field of characteristic zero pullback to a point preserves small colimits and the sheaves
on the point have small mapping spaces.  So when the sheaves on a prestack are presentable, every
point has a skyscraper.

## Main results

* `DerivedGeometry.Prestack.exists_isSkyscraper_of_presentable`.
* `DerivedGeometry.Prestack.exists_isSkyscraper_of_isArtinStack`: on an Artin stack.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- A point of a prestack with presentable category of sheaves has a skyscraper. -/
theorem exists_isSkyscraper_of_presentable {Y : Prestack k}
    [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1})) (σ : point k ⟶ Y) :
    ∃ s, IsSkyscraper σ s := by
  have := quasicategory_dgAlgebra k
  have hS := (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (point k)).isCoCartesianFibration
  have := hS.1
  have : Quasicategory (QCoh (point k) : SSet.{u + 1}) :=
    quasicategory_fibre (qcohProj (point k)) _
  obtain ⟨s, hs⟩ := exists_isRightAdjointValueAt hY
    (hasSmallFillers_of_locallySmall (isPresentable_qcoh_point inferInstance).2.1)
    (preservesSmallColimits_underlyingPullback_field σ) (structureSheaf (point k))
  exact ⟨s, structureSheaf (point k),
    (congrArg (fun v => IsTensorOf (qcohProj (point k)) v _) (funext fun i => i.elim0)).mp
      ((isUnitVertex_structureSheaf_point k).isTensorOf_const hS 0), hs⟩

/-- Every point of an Artin stack has a skyscraper. -/
theorem exists_isSkyscraper_of_isArtinStack {Y : Prestack k} (hY : IsArtinStack Y)
    (σ : point k ⟶ Y) : ∃ s, IsSkyscraper σ s := by
  obtain ⟨-, -, ι, hι, v, hv⟩ := hY
  obtain ⟨_, h⟩ := exists_isPresentable_qcoh_of_isSmoothAtlas Y v hv
  exact exists_isSkyscraper_of_presentable h σ

end DerivedGeometry.Prestack

end
