import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness

/-!
# The square of a natural transformation over an edge

A natural transformation `H : K ⊗ Δ[1] ⟶ X` gives a square in `X` over every edge `e` of `K`.  Two
opposite sides are the images of `e` under the two ends of `H`, and the other two are the
components of `H` at the ends of `e`.

## Main result

* `FurtherNotions.HomotopyPrism.app_intervalEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits InfinityCat

namespace FurtherNotions.HomotopyPrism

variable {K X : SSet.{u}}

open CatTransfer in
/-- The sides of the square of a natural transformation over an edge of its shape. -/
theorem app_intervalEdge (H : K ⊗ Δ[1] ⟶ X) {k k' : K _⦋0⦌} (e : Edge k k') :
    ((SSet.yonedaEquiv.symm e.edge ▷ Δ[1] ≫ H).app (op ⦋1⦌)
        (intervalEdge 0 1 zero_le_one, intervalEdge 0 0 le_rfl) = (ι₀ ≫ H).app _ e.edge ∧
      (SSet.yonedaEquiv.symm e.edge ▷ Δ[1] ≫ H).app (op ⦋1⦌)
        (intervalEdge 0 1 zero_le_one, intervalEdge 1 1 le_rfl) = (ι₁ ≫ H).app _ e.edge) ∧
    ((SSet.yonedaEquiv.symm e.edge ▷ Δ[1] ≫ H).app (op ⦋1⦌)
        (intervalEdge 0 0 le_rfl, intervalEdge 0 1 zero_le_one) =
          H.app (op ⦋1⦌) (K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) ∧
      (SSet.yonedaEquiv.symm e.edge ▷ Δ[1] ≫ H).app (op ⦋1⦌)
        (intervalEdge 1 1 le_rfl, intervalEdge 0 1 zero_le_one) =
          H.app (op ⦋1⦌) (K.σ 0 k', SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := by
  have ha : (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌) (intervalEdge 0 1 zero_le_one) =
      e.edge := by
    rw [intervalEdge_zero_one]
    exact SSet.yonedaEquiv.apply_symm_apply e.edge
  have hs : ∀ (i : Fin 2) (x : K _⦋0⦌),
      (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i) = x →
        (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌) (intervalEdge i i le_rfl) = K.σ 0 x := by
    intro i x hx
    rw [intervalEdge_self, σ_naturality_apply, hx]
  have hc : ∀ i : Fin 2, intervalEdge.{u} i i le_rfl =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : K ⟶ Δ[1]).app (op ⦋1⦌) e.edge := fun i =>
    (intervalEdge_self i).trans (CatTransfer.const_app_one _ _).symm
  obtain ⟨hk, hk'⟩ := symm_app_vertex e
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact congrArg (H.app (op ⦋1⦌)) (Prod.ext ha (hc 0))
  · exact congrArg (H.app (op ⦋1⦌)) (Prod.ext ha (hc 1))
  · exact congrArg (H.app (op ⦋1⦌)) (Prod.ext (hs 0 k hk) intervalEdge_zero_one)
  · exact congrArg (H.app (op ⦋1⦌)) (Prod.ext (hs 1 k' hk') intervalEdge_zero_one)

end FurtherNotions.HomotopyPrism
