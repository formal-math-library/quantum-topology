import Canon.Lemmas.LanglandsStatement.LocalSystemPoints.Neighbourhoods
import Canon.Lemmas.SatakeTheory.Tori.Characters.DistinctFibre

/-!
# The spectral spaces over distinct points

Over distinct rational points of a Hecke colour with one cluster the space of
`LanglandsStatement.localSystemPoints` restricts to the maps to `W` out of the de Rham stack of
their formal neighbourhood, a disjoint union of points, and so is a power of `W`.

## Main results

* `LanglandsStatement.LocalSystemPoints.exists_isPointwiseEquivalence`: the power, by the values at
  the points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration
open SatakeTheory.Tori (entryValue rationalTuple)

noncomputable section

namespace LanglandsStatement.LocalSystemPoints

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {ρ : HeckeOperation.{u}} (hρ : ∀ i j, (outputSlot ρ).SameCluster i j)
  (hs : SeesGraphs (outputSlot ρ)) {W B F : Prestack k}
  {x : OutputLabels ρ → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}

/-- **Over distinct rational points of a Hecke colour the space is the power of `W`**, by the values
at the points. -/
theorem exists_isPointwiseEquivalence (hx : Function.Injective x) (hW : IsDerivedStack W.obj)
    {p : OutputLabels ρ → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    {a : F.points ⟶ pullback (localSystemPoints X W).hom (outputTuples X hρ)}
    (sq : IsPullback a F.proj (pullback.snd _ _) (Prestack.Hom.points (rationalTuple x))) :
    ∃ v : F ⟶ B, Prestack.IsPointwiseEquivalence v ∧ ∀ i, Prestack.Hom.points (v ≫ p i) =
      (a ≫ (neighbourhoodRestriction X hρ hs W).left) ≫
        Prestack.Hom.points (entryValue X W i) := by
  let q := Prestack.Hom.points (spreadProj X W (OutputLabels ρ))
  let r : pullback (localSystemPoints X W).hom (outputTuples X hρ) ⟶
      (spreadPrestack X W (OutputLabels ρ)).points := (neighbourhoodRestriction X hρ hs W).left
  have hr : r ≫ q = pullback.snd _ _ := Over.w (neighbourhoodRestriction X hρ hs W)
  have hq : leftFibrations q := mappingFibration.leftFibrations_hom
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ W.property)
  let s : animatedAlgebras k ⟶ (tuplesDeRham X (OutputLabels ρ)).points :=
    Prestack.Hom.points (rationalTuple x)
  have hs' : s ≫ (tuplesDeRham X (OutputLabels ρ)).proj = 𝟙 _ :=
    Prestack.Hom.points_proj (rationalTuple x)
  let F' : Prestack k := ⟨Over.mk (pullback.snd q s),
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) q s hq⟩
  let b : F' ⟶ spreadPrestack X W (OutputLabels ρ) := ObjectProperty.homMk
    (Over.homMk (pullback.fst q s) ((congrArg (pullback.fst q s ≫ ·)
      (Prestack.Hom.points_proj (spreadProj X W (OutputLabels ρ))).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs').trans (Category.comp_id _)))))))
  let c : F' ⟶ Prestack.point k :=
    ObjectProperty.homMk (Over.homMk (pullback.snd q s) (Category.comp_id _))
  have sq' : IsPullback (Prestack.Hom.points b) (Prestack.Hom.points c) q
      (Prestack.Hom.points (rationalTuple x)) := IsPullback.of_hasPullback q s
  let t : F ⟶ F' := ObjectProperty.homMk (Over.homMk (pullback.lift (a ≫ r) F.proj
    ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hr).trans sq.w))) (pullback.lift_snd _ _ _))
  have ht : IsPullback a (Prestack.Hom.points t) r (Prestack.Hom.points b) := by
    refine IsPullback.of_bot (v₂₁ := Prestack.Hom.points c) (v₂₂ := q)
      (h₃₁ := Prestack.Hom.points (rationalTuple x)) ?_ (pullback.lift_fst _ _ _).symm sq'
    rw [hr, show Prestack.Hom.points t ≫ Prestack.Hom.points c = F.proj from
      pullback.lift_snd _ _ _]
    exact sq
  refine ⟨t ≫ hB.lift (Fan.mk F' fun i => b ≫ entryValue X W i),
    (Prestack.isPointwiseEquivalence_of_rlp (MorphismProperty.of_isPullback ht
      (trivialFibrations_neighbourhoodRestriction X hρ hs W))).comp
        (SatakeTheory.Tori.isPointwiseEquivalence_rationalFibre hW hB hx sq'), fun i => ?_⟩
  have h : (t ≫ hB.lift (Fan.mk F' fun i => b ≫ entryValue X W i)) ≫ p i =
      t ≫ b ≫ entryValue X W i :=
    (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (hB.fac _ ⟨i⟩))
  rw [h]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ht.w.symm)

end LanglandsStatement.LocalSystemPoints

end
