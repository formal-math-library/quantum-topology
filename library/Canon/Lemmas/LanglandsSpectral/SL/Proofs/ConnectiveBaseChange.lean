import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal

/-!
# Left adjoints of pullback keep connective sheaves, tested on affines

Let `T` be a prestack whose projections `S × T ⟶ S` are universally left adjointable.  An arrow
universal to pullback along such a projection stays universal over each affine point of `S`, so its
target is connective for connective source as soon as this holds over affines.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5 and 2.2.

## Main results

* `LanglandsSpectral.isPullback_prodMap_fst`: the square.
* `LanglandsSpectral.connectiveHo_of_isUniversalArrowTo_prodFst`: the reduction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

/-- The product with `T` of a map is a strict base change of it. -/
theorem isPullback_prodMap_fst {k : Type u} [CommRing k] {U S : Prestack k} (g : U ⟶ S)
    (T : Prestack k) :
    IsPullback (Hom.points (Prestack.prod.map g (𝟙 T))) (Hom.points (prod.fst U T))
      (Hom.points (prod.fst S T)) (Hom.points g) := by
  have hA : IsPullback (Hom.points (prod.fst U T)) (Hom.points (prod.snd U T)) U.proj T.proj :=
    IsPullback.of_hasPullback _ _
  have hB : IsPullback (Hom.points (prod.fst S T)) (Hom.points (prod.snd S T)) S.proj T.proj :=
    IsPullback.of_hasPullback _ _
  refine (IsPullback.of_bot (h₁₁ := Hom.points (prod.fst U T))
    (v₁₁ := Hom.points (Prestack.prod.map g (𝟙 T))) ?_ ?_ hB).flip
  · have e : Hom.points (Prestack.prod.map g (𝟙 T)) ≫ Hom.points (prod.snd S T) =
        Hom.points (prod.snd U T) :=
      congrArg (fun m : prod U T ⟶ T => Hom.points m)
        ((Prestack.prod.map_snd _ _).trans (Category.comp_id _))
    rw [e, Hom.points_proj]
    exact hA
  · exact (congrArg (fun m : prod U T ⟶ S => Hom.points m) (Prestack.prod.map_fst _ _)).symm

variable {k : Type u} [Field k] [CharZero k] {S T : Prestack k}

/-- **The target of a universal arrow out of a connective sheaf is connective when it is over
affines.** -/
theorem connectiveHo_of_isUniversalArrowTo_prodFst
    (hT : IsUniversallyLeftAdjointable (prod.fst S T))
    (hU : ∀ (U : Prestack k), (∃ w : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w) →
      ∀ (N : qcohHo.obj (op (prod U T))) (A : qcohHo.obj (op U))
        (a : N ⟶ (sheafPullback (prod.fst U T)).obj A), connectiveHo _ N →
          (sheafPullback (prod.fst U T)).IsUniversalArrowTo a → connectiveHo U A)
    {N : qcohHo.obj (op (prod S T))} (hN : connectiveHo _ N) {A : qcohHo.obj (op S)}
    {a : N ⟶ (sheafPullback (prod.fst S T)).obj A}
    (ha : (sheafPullback (prod.fst S T)).IsUniversalArrowTo a) : connectiveHo S A := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  intro y b n hn
  obtain ⟨R, t, y', rfl⟩ := exists_dgPoint_spec y
  have hU' := hU (Spec R) ((exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) (Spec R))).2
      ⟨Spec.identityPoint R, HomInitial.isStronglyInitial_identity R⟩) _ _ _
    (connectiveHo_pullback (Prestack.prod.map t (𝟙 T)) hN)
    ((hT.isLeftAdjointableAt_field (𝟙 S)).isKeptUniversal_of_isPullback
      (leftFibrations_points_prodFst S T) (isPullback_prodMap_fst t T)
      (Prestack.prod.map_fst t (𝟙 T)) ha)
  exact (congrArg (fun V : SemifreeTuple k => ∀ b, (V.obj b).toDGModule.HomologyVanishes n)
    (valueTuple_pullback t A.as.as y')).mp (fun b => hU' y' b n hn) b

end LanglandsSpectral

end
