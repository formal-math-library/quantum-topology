import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Exchange maps of isomorphic squares

A square of left adjoints isomorphic to one with invertible exchange map has an invertible
exchange map, for any right adjoints: images of counits are final in both or in neither.

## Main results

* `InfinityCat.Adjunction.isExchangeEquivalence_of_isIso_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

namespace Adjunction

attribute [local instance] Adjunction.quasicategory_obj

variable {C D C' D' C₀ D₀ C₀' D₀' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'}
  {G' : D' ⟶ C'} {F₀ : C₀ ⟶ D₀} {G₀ : D₀ ⟶ C₀} {F₀' : C₀' ⟶ D₀'} {G₀' : D₀' ⟶ C₀'}

/-- **An isomorphic square has an invertible exchange map** when the square has one. -/
theorem isExchangeEquivalence_of_isIso_square (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
    (w : F.hom ≫ b.hom = a.hom ≫ F'.hom) (adj₀ : InfinityCat.Adjunction F₀ G₀)
    (adj₀' : InfinityCat.Adjunction F₀' G₀') (a₀ : C₀ ⟶ C₀') (b₀ : D₀ ⟶ D₀')
    (w₀ : F₀.hom ≫ b₀.hom = a₀.hom ≫ F₀'.hom) (φC : C.obj ⟶ C₀.obj) (φD : D.obj ⟶ D₀.obj)
    (φC' : C'.obj ⟶ C₀'.obj) (φD' : D'.obj ⟶ D₀'.obj) [IsIso φC] [IsIso φD] [IsIso φC']
    [IsIso φD'] (hF : F.hom ≫ φD = φC ≫ F₀.hom) (hF' : F'.hom ≫ φD' = φC' ≫ F₀'.hom)
    (ha : a.hom ≫ φC' = φC ≫ a₀.hom) (hb : b.hom ≫ φD' = φD ≫ b₀.hom)
    (h : IsExchangeEquivalence adj adj' a b (fst _ Δ[1] ≫ (a ≫ F').hom)) :
    IsExchangeEquivalence adj₀ adj₀' a₀ b₀ (fst _ Δ[1] ≫ (a₀ ≫ F₀').hom) := by
  refine adj₀.isExchangeEquivalence_of_isStronglyFinal adj₀' a₀ b₀ w₀ fun y₀ => ?_
  obtain ⟨y, rfl⟩ : ∃ y, φD.app _ y = y₀ := ⟨(inv φD).app _ y₀, by
    rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
    rfl⟩
  have hy : b₀.hom.app _ (φD.app _ y) = φD'.app _ (b.hom.app _ y) := by
    rw [← NatTrans.comp_app_apply, ← hb, NatTrans.comp_app_apply]
  let Φ := overObjects.mapSquare φC φD hF (rfl : φD.app _ y = _)
  let Φ' := overObjects.mapSquare φC' φD' hF' hy.symm
  let Ψ₀ := overObjects.mapSquare a₀.hom b₀.hom w₀ (rfl : b₀.hom.app _ (φD.app _ y) = _)
  let Ψ := overObjects.mapSquare a.hom b.hom w (rfl : b.hom.app _ y = _)
  have e : Φ ≫ Ψ₀ = Ψ ≫ Φ' := overObjects.mapSquare_comp_eq ha.symm hb.symm
  have hΦ : IsStronglyFinal (Φ.app _ (adj.counitObject y)) :=
    (adj.isStronglyFinal_counitObject y).app_of_trivialFibration
      (overObjects.trivialFibrations_mapSquare (trivialFibrations_of_isIso φC)
        (trivialFibrations_of_isIso φD))
  have hΨ : IsStronglyFinal (Ψ₀.app _ (Φ.app _ (adj.counitObject y))) := by
    refine (congrArg IsStronglyFinal
      (congrArg (fun χ => χ.app (Opposite.op ⦋0⦌) (adj.counitObject y)) e)).mpr ?_
    exact (adj.isStronglyFinal_mapSquare_counitObject adj' a b w h y).app_of_trivialFibration
      (overObjects.trivialFibrations_mapSquare (trivialFibrations_of_isIso φC')
        (trivialFibrations_of_isIso φD'))
  have h₀ := adj₀.isStronglyFinal_counitObject (φD.app _ y)
  obtain ⟨e'⟩ := h₀.nonempty_edge (Φ.app _ (adj.counitObject y))
  exact hΨ.of_edge_from ((hΦ.isInvertibleEdge h₀ e').map Ψ₀)

end Adjunction

end InfinityCat
