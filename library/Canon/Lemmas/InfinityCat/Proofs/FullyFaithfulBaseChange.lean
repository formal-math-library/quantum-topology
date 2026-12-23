import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence

/-!
# Base changes of fully faithful functors along left fibrations

For a left fibration `π : S ⟶ X` and a fully faithful `G : A ⟶ X`, the projection of the strict
fibre product to `S` is fully faithful: the objects under a point along it map to the objects
under its image along `G` by a trivial fibration, so identities are universal arrows to it.

## Main results

* `InfinityCat.isFullyFaithful_pullback_fst`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

open underObjects in
/-- **The base change of a fully faithful functor along a left fibration is fully faithful.** -/
theorem isFullyFaithful_pullback_fst {A S X : SSet.{u}} [Quasicategory A] [Quasicategory X]
    [Quasicategory S] {π : S ⟶ X} (hπ : leftFibrations π) {G : A ⟶ X} (hG : IsFullyFaithful G)
    [Quasicategory (pullback π G : SSet.{u})] : IsFullyFaithful (pullback.fst π G) := by
  refine isFullyFaithful_iff.2 fun v y => ?_
  let d := (pullback.snd π G).app _ v
  have hd : π.app _ ((pullback.fst π G).app _ v) = G.app _ d :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := G)) _) v
  let f : Edge ((pullback.fst π G).app _ v) ((pullback.fst π G).app _ v) := Edge.id _
  let e : Edge (π.app _ ((pullback.fst π G).app _ v)) (G.app _ d) :=
    (f.map π).ofEq rfl hd
  have key : ∀ {c : X _⦋0⦌} (_ : c = G.app _ d) (e' : Edge c (G.app _ d)),
      e'.edge = (Edge.id c).edge → IsUniversalArrow G e' := by
    rintro _ rfl e' he'
    rw [Edge.ext he']
    exact isUniversalArrow_id_of_isHomotopyEquivalence G (isFullyFaithful_iff.1 hG d)
  have hu : IsUniversalArrow G e :=
    key hd e (by change π.app _ f.edge = _; exact congrArg Edge.edge (Edge.map_id _ π))
  have hq : IsStronglyInitial (ofEdge (G := pullback.fst π G) f) :=
    (isStronglyInitial_app_iff_of_trivialFibration
      (trivialFibrations_toBaseObjects hπ G _) _).1
      (toBaseObjects_app_ofEdge v f e rfl ▸ isStronglyInitial_of_isUniversalArrow hu)
  exact (underObjects.isUniversalArrow_of_isStronglyInitial hq).isHomotopyEquivalence
    (isComparisonMap_id_mapSpaceMap (pullback.fst π G) v y)

end InfinityCat

end
