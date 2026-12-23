import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.FurtherTheory.IntegralTransform.SpansTrivial
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# Families of a monoidal infinity-category and their last entries

Let `E` be a monoidal infinity-category.  An object of `E` over `[n + 2]` has two coCartesian edges
to the family over `[n + 1]` without the last entry and to the last entry.  By the Segal condition
these spans are trivially fibred over the pairs of a family over `[n + 1]` and an object.

## Main results

* `FurtherTheory.IntegralTransform.trivialFibrations_toEnds_lastInterval`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheory.IntegralTransform

/-- The edge that keeps the last entry starts at a family with two further entries. -/
theorem lastIntervalArrow_arrowEnd_zero :
    NDelta.lastIntervalArrow.{u} ≫ arrowEnd _ 0 = NDelta.addMarked ≫ NDelta.addMarked := by
  rw [NDelta.lastIntervalArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy (NatTrans.op DeltaN.lastInterval.{u} :
    (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _)

/-- The edge that keeps the last entry ends at `[1]`. -/
theorem lastIntervalArrow_arrowEnd_one :
    NDelta.lastIntervalArrow.{u} ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1) := by
  rw [NDelta.lastIntervalArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  refine (ι₁_nerveHomotopy (NatTrans.op DeltaN.lastInterval.{u} :
    (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _)).trans ?_
  rfl

/-- At `[n]` the edge that keeps the last entry is the last interval of `[n + 2]`. -/
theorem ihomEdge_lastIntervalArrow_pt (n : ℕ) :
    ihomEdge (NDelta.lastIntervalArrow.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) =
      (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋n + 2⦌) fun _ => Fin.last (n + 1)).edge := by
  have h : DeltaN.lastInterval.{u}.app (DeltaN.of fun _ : Fin 1 => ⦋n⦌) =
      DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋n + 2⦌) fun _ => Fin.last (n + 1) := funext fun k => by
    ext i : 3
    fin_cases i <;> rfl
  exact (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋n⦌))).trans
    (congrArg (fun f => ComposableArrows.mk₁ (Quiver.Hom.op f)) h)

/-- The functors associated to two edges given by the families split the fibre if the families
have these edges as values. -/
theorem SplitsStarts.of_edges {X S T : SSet.{u}} {p : X ⟶ S}
    {a b : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {t : T _⦋0⦌} {s y y' : S _⦋0⦌} (e : Edge s y)
    (e' : Edge s y') (he : ihomEdge (a.app _ t) = e.edge) (he' : ihomEdge (b.app _ t) = e'.edge)
    {F : (fibre p s : SSet.{u}) ⟶ fibre p y} {G : (fibre p s : SSet.{u}) ⟶ fibre p y'}
    (hF : IsAssociatedFunctor p e F) (hG : IsAssociatedFunctor p e' G)
    (hFG : InfinityCat.IsEquivalence (lift F G)) : SplitsStarts p a b t := by
  have h : ∀ {g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {y : S _⦋0⦌} (e : Edge s y),
      ihomEdge (g.app _ t) = e.edge → y = (g ≫ arrowEnd S 1).app _ t := fun e he => by
    rw [← e.tgt_eq, ← he, ihomEdge_δ_zero_eq]
    rfl
  obtain rfl := h e he
  obtain rfl := h e' he'
  exact ⟨s, e, e', F, G, he.symm, he'.symm, hF, hG, hFG⟩

variable {E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- A family over `[n + 2]` is determined by the family without the last entry and by the last
entry. -/
theorem splitsStarts (hE : IsDeltaMonoidal 1 qE) (t : (NDelta.{u} 1) _⦋0⦌) :
    SplitsStarts qE (NDelta.addMarked ≫ NDelta.markedArrow) NDelta.lastIntervalArrow t := by
  obtain ⟨n, rfl⟩ := NDelta.exists_pt_eq t
  obtain ⟨F, hF⟩ := hE.isCoCartesianFibration.exists_isAssociatedFunctor
    (LanglandsTheory.RankOne.forgetMarkedEdge.{u} (n + 1))
  obtain ⟨G, hG⟩ := hE.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋n + 2⦌) fun _ => Fin.last (n + 1))
  refine .of_edges _ _ ?_ ?_ hF hG
    (LanglandsTheory.RankOne.isEquivalence_lift_forgetMarked hE (n + 1) hF hG)
  · rw [NatTrans.comp_app_apply, LanglandsTheory.RankOne.addMarked_app_pt]
    exact ihomEdge_markedArrow _
  · exact ihomEdge_lastIntervalArrow_pt n

/-- **A family and its last entry.**  The families over `[n + 2]`, with their edges to the family
without the last entry and to the last entry, are trivially fibred over these pairs. -/
theorem trivialFibrations_toEnds_lastInterval (hE : IsDeltaMonoidal 1 qE) :
    trivialFibrations (edgeSpans.toEnds qE (NDelta.addMarked ≫ NDelta.markedArrow)
      NDelta.lastIntervalArrow) := by
  have := quasicategory_nDelta_one.{u}
  refine trivialFibrations_toEnds ?_ hE.isCoCartesianFibration (splitsStarts hE)
  rw [Category.assoc, NDelta.markedArrow_arrowEnd_zero, lastIntervalArrow_arrowEnd_zero]

end FurtherTheory.IntegralTransform
