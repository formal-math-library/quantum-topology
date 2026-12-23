import Canon.LanglandsStatement.RanEvaluation
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.InfinityCat.MappingBaseChangePullback

/-!
# The squares of restriction to tuples of points

Along a surjection of labels `φ : ι → κ` a point lies in the graphs of `x` exactly when it lies in
those of `x ∘ φ`.  So `W_{X^κ}` and `Maps(X_dR, W) × (X^κ)_dR` are the pullbacks of the ones of
`ι` along the diagonal `(X^κ)_dR ⟶ (X^ι)_dR`, and the square of the two restrictions to tuples
with the two diagonals is a pullback.

See more: Gaitsgory's outline for `GL(2)`, section 4.3.

## Main results

* `LanglandsStatement.isPullback_spreadDiagonal`, `LanglandsStatement.isPullback_tupleChange`,
  `LanglandsStatement.isPullback_forgetTuple`: the base changes.
* `LanglandsStatement.isPullback_restrictToTuple`: the square of the restrictions to tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ι κ : Type u}

/-- Along a surjection of labels the incidences are those pulled back. -/
theorem isIso_incidenceOfPair {φ : ι → κ} (hφ : Function.Surjective φ) :
    IsIso (incidenceOfPair X φ) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun R => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨⟨a, b⟩, h⟩⟩, ⟨x⟩⟩, hp⟩ ⟨⟨⟨⟨⟨a', b'⟩, h'⟩⟩, ⟨x'⟩⟩, hp'⟩ e
    obtain ⟨rfl, rfl⟩ : x = x' ∧ b = b' :=
      Prod.ext_iff.1 (congrArg Subtype.val (congrArg ULift.down e))
    obtain rfl : a = a' := congrArg ULift.down (hp.trans hp'.symm)
    rfl
  · rintro ⟨p⟩
    exact ⟨⟨(ULift.up ((ClassicalLanglands.markedIncidenceDiagonal X φ hφ).app _ p),
      ULift.up p.1.1), rfl⟩, rfl⟩

/-- Along a surjection of labels the restriction of incidences is an isomorphism. -/
theorem isIso_incidenceRestrict {φ : ι → κ} (hφ : Function.Surjective φ) :
    IsIso (incidenceRestrict X φ) := by
  have := isIso_incidenceOfPair X hφ
  have := isIso_elementPairsComparison (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι)
    (tupleDiagonal X φ)
  have : IsIso (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceOfPair X φ)).left :=
    ⟨(elementsOverMap (animatedAlgebras.reducedPiZero k) (inv (incidenceOfPair X φ))).left,
      by rw [← Over.comp_left, ← elementsOverMap_comp, IsIso.hom_inv_id, elementsOverMap_id,
        Over.id_left],
      by rw [← Over.comp_left, ← elementsOverMap_comp, IsIso.inv_hom_id, elementsOverMap_id,
        Over.id_left]⟩
  have : IsIso ((Over.forget _).map (incidenceRestrict X φ)) :=
    inferInstanceAs (IsIso (inv (elementPairsComparison (animatedAlgebras.reducedPiZero k)
      (incidenceTuple X ι) (tupleDiagonal X φ)) ≫
      (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceOfPair X φ)).left))
  exact isIso_of_reflects_iso (incidenceRestrict X φ) (Over.forget _)

/-- The target over a power pulls back along a diagonal. -/
theorem isPullback_targetRestrict (φ : ι → κ) :
    IsPullback (targetRestrict X W φ).left (targetOverTuples X W κ).hom
      (targetOverTuples X W ι).hom (Prestack.Hom.points (tuplesDiagonal X φ)) := by
  refine IsPullback.of_right ?_ (Over.w (targetRestrict X W φ))
    (IsPullback.of_hasPullback W.proj (tuplesDeRham X ι).proj)
  have h := IsPullback.of_hasPullback W.proj (tuplesDeRham X κ).proj
  rw [show (targetRestrict X W φ).left ≫ pullback.fst _ _ = pullback.fst _ _ from
      pullback.lift_fst _ _ _,
    Prestack.Hom.points_proj]
  exact h

/-- **The spread prestack of a diagonal is the base change of that of the powers.** -/
theorem isPullback_spreadDiagonal {φ : ι → κ} (hφ : Function.Surjective φ) :
    IsPullback (spreadDiagonal X W φ).hom.left (spreadProj X W κ).hom.left
      (spreadProj X W ι).hom.left (tuplesDiagonal X φ).hom.left :=
  have := isIso_incidenceRestrict X hφ
  mappingFibration.isPullback_pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
    (incidenceRestrict X φ) (targetRestrict X W φ) (isPullback_targetRestrict X W φ)

/-- The local systems with a tuple pull back along a diagonal. -/
theorem isPullback_tupleChange (φ : ι → κ) :
    IsPullback (tupleChange X W φ).hom.left
      (pullback.snd (localSystems X W).proj (tuplesDeRham X κ).proj)
      (pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj)
      (tuplesDiagonal X φ).hom.left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (localSystems X W).proj (tuplesDeRham X ι).proj)
  have h := IsPullback.of_hasPullback (localSystems X W).proj (tuplesDeRham X κ).proj
  rw [show (tupleChange X W φ).hom.left ≫
        pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj = pullback.fst _ _ from
      pullback.lift_fst _ _ _,
    show (tuplesDiagonal X φ).hom.left ≫ (tuplesDeRham X ι).proj = (tuplesDeRham X κ).proj from
      Prestack.Hom.points_proj (tuplesDiagonal X φ)]
  exact h

/-- Restriction to a tuple lies over the powers. -/
theorem restrictToTuple_spreadProj (ι : Type u) :
    (restrictToTuple X W ι).hom.left ≫ (spreadProj X W ι).hom.left =
      pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj :=
  Over.w (mappingFibration.comap (tuplesDeRham X ι).proj (incidencePoint X ι) W.obj)

/-- **Restriction to tuples and the diagonals form a pullback square.** -/
theorem isPullback_restrictToTuple {φ : ι → κ} (hφ : Function.Surjective φ) :
    IsPullback (tupleChange X W φ).hom.left (restrictToTuple X W κ).hom.left
      (restrictToTuple X W ι).hom.left (spreadDiagonal X W φ).hom.left := by
  refine IsPullback.of_bot ?_
    (congrArg (fun a => a.hom.left) (restrictToTuple_spreadDiagonal X W φ)).symm
    (isPullback_spreadDiagonal X W hφ)
  rw [restrictToTuple_spreadProj, restrictToTuple_spreadProj]
  exact isPullback_tupleChange X W φ

/-- The local systems with a tuple are the product with the power. -/
theorem isPullback_forgetTuple (ι : Type u) :
    IsPullback (forgetTuple X W ι).hom.left
      (pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj)
      (Prestack.toPoint (localSystems X W)).hom.left
      (Prestack.toPoint (tuplesDeRham X ι)).hom.left :=
  IsPullback.of_hasPullback (localSystems X W).proj (tuplesDeRham X ι).proj

end LanglandsStatement

end
