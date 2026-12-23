import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LiftsAlongBaseChange

/-!
# Maps of lifts on dg points are maps of lifts on points

A left fibration over the dg points of a prestack `Y` is, up to equivalence over the base, the dg
points of a prestack over `Y`.  So a map of lifts read on dg points is bijective on homotopy
classes for all such left fibrations when it is on points for all prestacks over `Y`.

## Main results

* `LanglandsSpectral.bijective_mapπ₀_liftsAlong_dgPointsMap`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- Maps of prestacks with the same map of points are equal. -/
theorem prestackHom_ext {X Y : Prestack k} {a b : X ⟶ Y} (h : Hom.points a = Hom.points b) :
    a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)

/-- The map from dg points to points. -/
theorem dgPointsMap_fst {X Y : Prestack k} (g : X ⟶ Y) :
    ((dgPoints X).ι ≫ fst _ _) ≫ Hom.points g = dgPointsMap g ≫ (dgPoints Y).ι ≫ fst _ _ :=
  (isPullback_dgPointsMap g).w

variable [Algebra ℚ k] {Y Y' P P' Z : Prestack k} {f : Y' ⟶ Y} {q : P ⟶ Y} {q' : P' ⟶ Y'}
  {gP : P' ⟶ P}
  {c : P' ⟶ Z} {r : Z ⟶ Y'}
  (hq : SSet.leftFibrations (Hom.points q)) (hr : SSet.leftFibrations (Hom.points r))
  (sqP : IsPullback (Hom.points gP) (Hom.points q') (Hom.points q) (Hom.points f))
  (hc : Hom.points c ≫ Hom.points r = Hom.points q')
include hq hr sqP hc

/-- **Maps of lifts on dg points.**  They are bijective on homotopy classes for every left
fibration over the dg points if they are on points for every prestack over the base. -/
theorem bijective_mapπ₀_liftsAlong_dgPointsMap
    (H : ∀ {T : Prestack k} (τ : T ⟶ Y), SSet.leftFibrations (Hom.points τ) →
      ∃ (T' : Prestack k) (τ' : T' ⟶ Y') (g : T' ⟶ T)
        (sqT : IsPullback (Hom.points g) (Hom.points τ') (Hom.points τ) (Hom.points f)),
        Function.Bijective (SSet.mapπ₀ (liftsAlong sqP (Hom.points c) hc sqT.w.symm)))
    (sqD : IsPullback (dgPointsMap gP) (dgPointsMap q') (dgPointsMap q) (dgPointsMap f))
    (hcD : dgPointsMap c ≫ dgPointsMap r = dgPointsMap q') {A : SSet.{u + 1}}
    (z : A ⟶ (dgPoints Y : SSet.{u + 1})) (hz : SSet.leftFibrations z) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong sqD (dgPointsMap c) hcD
      (z' := pullback.snd z (dgPointsMap f)) (g := pullback.fst z (dgPointsMap f))
      pullback.condition.symm)) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  obtain ⟨hdY, hYq, G, hG, -⟩ := id (isEquivalence_dgPoints_fst hT Y)
  obtain ⟨hdY', hY'q, -⟩ := id (isEquivalence_dgPoints_fst hT Y')
  let T : Prestack k := ⟨Over.mk (pullback.snd z G ≫ Y.proj),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hz) Y.property⟩
  let τ : T ⟶ Y := ObjectProperty.homMk (Over.homMk (pullback.snd z G) rfl)
  have hτ : SSet.leftFibrations (Hom.points τ) :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hz
  have hτd := leftFibrations_dgPointsMap τ hτ
  have hzc := leftFibrations.isCoCartesianFibration hz
  obtain ⟨e, he, -⟩ := hzc.exists_isEquivalenceOver_of_areNaturallyEquivalent hG.symm
    ((isPullback_dgPointsMap τ).paste_horiz (IsPullback.of_hasPullback z G))
    (IsPullback.of_horiz_isIso (fst := 𝟙 A) (g := 𝟙 _) ⟨by simp⟩ : IsPullback (𝟙 A) z z (𝟙 _))
  obtain ⟨T', τ', g, sqT, hbij⟩ := H τ hτ
  have sqTd : IsPullback (dgPointsMap g) (dgPointsMap τ') (dgPointsMap τ) (dgPointsMap f) :=
    isPullback_dgPointsMap_of_points sqT (prestackHom_ext sqT.w)
  have hbase := bijective_mapπ₀_liftsAlong_baseChange sqP (Hom.points c) hc sqT.w.symm sqD
    (dgPointsMap c) hcD sqTd.w.symm (isPullback_dgPointsMap q) (isPullback_dgPointsMap r)
    (dgPointsMap_fst gP) (dgPointsMap_fst q') (dgPointsMap_fst c).symm hq hr
    (isEquivalence_dgPoints_fst hT T) (dgPointsMap_fst τ)
    (isEquivalence_dgPoints_fst hT T') (dgPointsMap_fst τ') (dgPointsMap_fst g) hbij
  have : InnerFibration (dgPointsMap τ) := hτd.innerFibration
  have : InnerFibration z := hz.innerFibration
  have := quasicategory_of_innerFibration (dgPointsMap τ)
  have := quasicategory_of_innerFibration z
  let e' : (dgPoints T' : SSet.{u + 1}) ⟶ pullback z (dgPointsMap f) :=
    pullback.lift (dgPointsMap g ≫ e) (dgPointsMap τ') (by rw [Category.assoc, he.1, sqTd.w])
  have he' : IsEquivalence e' := he.isEquivalence_baseChange sqTd
    (IsPullback.of_hasPullback z (dgPointsMap f)) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
  exact (bijective_mapπ₀_liftsAlong_iff sqD (dgPointsMap c) hcD pullback.condition.symm
    (leftFibrations_dgPointsMap q hq) (leftFibrations_dgPointsMap r hr) sqTd.w.symm
    he.isEquivalence he.1 he' (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)).2 hbase

end LanglandsSpectral

end
