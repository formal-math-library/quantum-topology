import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.StratumTriangle
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound

/-!
# Exhausting a sheaf by its parts on an increasing sequence of cut-out loci

For loci `S 0 ⊆ S 1 ⊆ ⋯` cut out in `W` a sheaf on a prestack over `W_dR` receives compatible maps
from its parts supported on the `S j`, invertible at the points over `S j`.  If every field point
lies over some `S j`, the parts exhaust it in the sense used for bounds on pushes from ind-schemes.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.exists_exhaustion`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : ℕ → Set W.obj}
  {U : Prestack k} (t : U ⟶ ClassicalPrestack.deRham W)

/-- **The parts of a sheaf on an increasing sequence of cut-out loci exhaust it.** -/
theorem CutOut.exists_exhaustion (h : ∀ j, CutOut W (S j) (O j)) (hS : ∀ j, S j ⊆ S (j + 1))
    (hO : ∀ j, O (j + 1) ⊆ O j) (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))
    (hcover : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌), (dgPoints.algebra U).app _ p = algebraVertex R →
        IsFieldAlgebra R → ∃ j, p ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j))) :
    ∃ (N : ℕ → SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (s : ∀ j, N j ⟶ N (j + 1))
      (a : ∀ j, N j ⟶ M), (∀ j, s j ≫ a (j + 1) = a j) ∧
      (∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints U : SSet.{u + 1}) _⦋0⦌)
        (hp : (dgPoints.algebra U).app _ p = algebraVertex R), IsFieldAlgebra R →
          ∃ j₀, ∀ j, j₀ ≤ j →
            IsIso ((SSet.hoFunctor.map (pointValue hp)).toFunctor.map (a j))) ∧
      (∀ j, ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O j)), ∀ n i,
        ((valueTuple U (N j).as.as y).obj i).toDGModule.HomologyVanishes n) ∧
      ∀ j, ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S j)), ∀ n,
        (∀ i, ((valueTuple U (N j).as.as y).obj i).toDGModule.HomologyVanishes n) ↔
          ∀ i, ((valueTuple U M.as.as y).obj i).toDGModule.HomologyVanishes n := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  choose N a hN hres hpt using fun j => (h j).exists_supportedPart t M
  have hbij : ∀ j (V : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
      Function.Bijective fun g : N j ⟶ V => (sheafPullback (subprestackMap _
        (subprestack.preimage_closed (h (j + 1)).deRhamSet_closed t))).map g := fun j V => by
    obtain ⟨L, hL, hff, himg⟩ := (h (j + 1)).exists_isLeftAdjoint_restriction t
    exact bijective_map_of_zeroValuesOn (h (j + 1)).deRhamSet_closed hM _ t hL hff himg (N j)
      (fun y hy => hN j y (hO j hy)) V
  choose s hs using fun j => (hbij j (N (j + 1))).2 ((sheafPullback _).map (a j) ≫
    @inv _ _ _ _ _ (hres (j + 1)))
  refine ⟨N, s, a, fun j => (hbij j M).1 ?_, fun R p hp hR => ?_,
    fun j y hy n => homologyVanishes_of_mem_zeroSections (hN j) hy n, fun j y hy n => ?_⟩
  · have := hres (j + 1)
    exact (Functor.map_comp _ _ _).trans
      ((congrArg (· ≫ _) (hs j)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))))
  · obtain ⟨j₀, hj₀⟩ := hcover R p hp hR
    exact ⟨j₀, fun j hj => hpt j R p hp (monotone_nat_of_le_succ hS hj hj₀)⟩
  · have hR := CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra U).app _ y)
    exact forall_homologyVanishes_iff_of_iso hR (@asIso _ _ _ _ _ (hpt j _ y hR hy)) n

end LanglandsTheory.Kashiwara

end
