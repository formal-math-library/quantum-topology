/-
Every algebra is a bimodule over itself.
-/
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.FromHomotopies
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy

/-!
# Every algebra is a bimodule over itself

Let `A` be an algebra in a symmetric monoidal infinity-category.  The values of `A` at the doubles
have a pushforward along the pairing, and the result has one along the removal of the marked cell.
They make the regular bimodule of `A`.

## Main results

* `FoundationalLemmas.RegularBimodule.exists_regularBimodule`.
-/

namespace FoundationalLemmas.RegularBimodule

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

/-- **Every algebra has a regular bimodule**, in every symmetric monoidal infinity-category. -/
theorem exists_regularBimodule {V : SSet.{u}} (q : V ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q]
    (A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}) :
    ∃ M, IsRegularBimodule q A M := by
  let θ : DeltaN.addMarked.{u}.op ⟶ 𝟭 _ := NatTrans.op DeltaN.skipMarked
  obtain ⟨G₁, hG₁q, hG₁, hc₁⟩ := hq.isCoCartesianFibration.exists_coCartesian_homotopy
    (nerveMap DeltaN.double.op ≫ A.1 ≫ pullback.fst q (NDelta.cut.{u} 1))
    (nerveHomotopy DeltaN.pairing.{u})
    (by
      refine (ι₀_nerveHomotopy _).trans ?_
      exact ((congrArg (nerveMap DeltaN.double.{u}.op ≫ ·) (fst_comp_eq_cut q A.1 A.2.1)).symm.trans
        (Category.assoc _ _ _).symm))
  have hS : (ι₁ ≫ G₁) ≫ q = NDelta.addMarked.{u} ≫ NDelta.cut.{u} 1 := by
    rw [Category.assoc, hG₁q]
    exact ι₁_nerveHomotopy DeltaN.pairing.{u}
  obtain ⟨G₂, hG₂q, hG₂, hc₂⟩ := hq.isCoCartesianFibration.exists_coCartesian_homotopy
    (ι₁ ≫ G₁) (nerveHomotopy θ ≫ NDelta.cut.{u} 1)
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ NDelta.cut.{u} 1) (ι₀_nerveHomotopy θ))).trans hS.symm)
  obtain ⟨M, hM, -⟩ :=
    exists_regularBimodule_of_homotopies q A G₁ G₂ hG₁q hG₁ hG₂q hG₂ hc₁ hc₂
  exact ⟨M, hM⟩

end FoundationalLemmas.RegularBimodule
