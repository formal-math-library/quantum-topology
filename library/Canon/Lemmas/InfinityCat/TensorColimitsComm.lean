import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.RhoFold

/-!
# Compatibility with colimits over the commutative infinity-operad

Over the identity of `N(Fin_*)`, the commutative infinity-operad, the objects are the single
vertex `{*, 1}` and the operations with `n` variables are the single edge from
`{*, 1, …, n}` to `{*, 1}` sending every point other than the base point to `1`, with the
edges `ρ^j` as coordinates.  So a map `p : C ⟶ N(Fin_*)` is compatible with `K`-indexed
colimits over it exactly when its underlying infinity-category has them and the `n`-fold
tensor products preserve them separately in each variable.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

variable {C : SSet.{u}}

/-- Over the identity of `N(Fin_*)`, a map `p : C ⟶ N(Fin_*)` is compatible with `K`-indexed
colimits exactly when its underlying infinity-category admits `K`-indexed colimits and, for
every `n`, every functor given by the `n`-fold tensor product in one variable, the others
being fixed, preserves `K`-indexed colimits. -/
theorem isCompatibleWithColimitsOfShape_id_iff (K : SSet.{u}) (p : C ⟶ NFin.{u}) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) p ↔
      HasColimitsOfShape K (underlying p : SSet.{u}) ∧
        ∀ (n : ℕ) (i : Fin n) (V : {j : Fin n // j ≠ i} → (underlying p : SSet.{u}) _⦋0⦌)
          (G : (underlying p : SSet.{u}) ⟶ underlying p),
          IsCompatibleWithColimitsOfShape.IsTensorFunctor p (NFin.rho n) (NFin.fold n) i V G →
            PreservesColimitsOfShape K G := by
  constructor
  · intro h
    exact ⟨h.1 _ rfl, fun n i V G hG => h.2 n _ _ _ (NFin.rho n) (NFin.fold n)
      (fun j => ⟨rfl, isCoCartesianEdge_id _⟩) rfl i V G hG⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun Y hY => ?_, fun n Xs Y X e f he hf i V G hG => ?_⟩
    · obtain rfl : Y = NFin.pt 1 := hY
      exact h1
    · obtain ⟨rfl, rfl, rfl, he', hf'⟩ :=
        NFin.exists_heq_rho_fold e f (fun j => (he j).1) hf
      obtain rfl := eq_of_heq he'
      obtain rfl := eq_of_heq hf'
      exact h2 n i V G hG

end InfinityCat
