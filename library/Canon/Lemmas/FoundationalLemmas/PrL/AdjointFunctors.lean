import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.PrLDuality.CounitAdjunction
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies

/-!
# Cocontinuous maps of presentable infinity-categories are the left adjoints

A map between presentable infinity-categories preserves small colimits exactly when it has a
right adjoint: the adjoint functor theorem, assembled from the terminal arrows of a cocontinuous
map and from the preservation of colimits by left adjoints.

## Main results

* `FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FoundationalLemmas.PrL

/-- A map between presentable infinity-categories preserves small colimits exactly when it is a
left adjoint. -/
theorem preservesSmallColimits_iff_exists_adjunction {X Y : PresentableObj.{w, u}}
    (f : X.carrier ⟶ Y.carrier) :
    PreservesSmallColimits.{w} f ↔
      ∃ g : (⟨Y.carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨X.carrier, inferInstance⟩,
        Nonempty (InfinityCat.Adjunction
          (ObjectProperty.homMk f : (⟨X.carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨Y.carrier, inferInstance⟩) g) := by
  refine ⟨fun hf => ?_, fun ⟨g, ⟨adj⟩⟩ => preservesSmallColimits_of_adjunction adj⟩
  let F : X.carrier ⊗ (Δ[0] : SSet.{u}) ⟶ Y.carrier := fst X.carrier Δ[0] ≫ f
  have hm : ∀ k, memberAt F k = f := fun k => by simp [memberAt, F]
  have hF : IsInvertibleFamily F := by
    intro c e
    exact cast (congrArg Y.carrier.IsInvertibleEdge
      (NatTrans.naturality_apply f (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c).symm)
      (isInvertibleEdge_map_const (f.app _ c))
  obtain ⟨G, ε, hG⟩ := exists_isCounitFamily hF fun k => (hm k).symm ▸
    hasTerminalArrows_of_preservesSmallColimits X.isPresentable Y.isPresentable hf
  obtain ⟨η, -, -, hη⟩ := hG.exists_unit hF
  let k₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨adj, -⟩ := hη k₀
  exact ⟨ObjectProperty.homMk (memberAt G k₀), hm k₀ ▸ ⟨adj⟩⟩

end FoundationalLemmas.PrL
