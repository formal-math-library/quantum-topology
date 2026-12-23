import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.Lemmas.InfinityCat.LocallyCoCartesian

/-!
# Locally coCartesian edges are those that fill horns over their images

Every horn in the pullback along the image of an edge that starts with the edge lies over the
interval collapsed after its first vertex, so filling horns over the collapsed image is enough.

## Main results

* `LanglandsTheory.isLocallyCoCartesianEdge_of_fillsHornsOverEdge`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

noncomputable section

namespace LanglandsTheory

/-- A simplex of the interval whose first edge is the interval collapses all later vertices to
the end. -/
theorem eq_map_collapseFirst {n : ℕ} (τ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1])
    (h : τ.app _ (hornInitialEdge.{u} n).1 = SSet.yonedaEquiv (𝟙 Δ[1])) :
    τ = stdSimplex.map (collapseFirst n) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋1⦌, stdSimplex.map φ = τ :=
    stdSimplex.map_surjective τ
  have h0 : φ.toOrderHom 0 = 0 := by
    have := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋1⦌ =>
      (stdSimplex.objEquiv x).toOrderHom 0) h
    exact this
  have h1 : φ.toOrderHom 1 = 1 := by
    have := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋1⦌ =>
      (stdSimplex.objEquiv x).toOrderHom 1) h
    exact this
  congr 1
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change φ.toOrderHom i = if i = 0 then (0 : Fin 2) else 1
  split_ifs with hi
  · rw [hi, h0]
  · refine le_antisymm (Fin.le_last _) (h1 ▸ φ.toOrderHom.monotone ?_)
    exact Fin.one_le_of_ne_zero hi

/-- An edge that fills the horns over its image is locally coCartesian. -/
theorem isLocallyCoCartesianEdge_of_fillsHornsOverEdge {X S : SSet.{u}} {p : X ⟶ S}
    {e : X _⦋1⦌} (h : FillsHornsOverEdge p e) : IsLocallyCoCartesianEdge p e := by
  intro n σ₀ τ hσ₀ hd
  let a := SSet.yonedaEquiv.symm (p.app _ e)
  have hs : (edgeOverImage p e : (pullback p a) _⦋1⦌) =
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e) (𝟙 _)
        (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp])) := rfl
  have hfst : (pullback.fst p a).app _ (edgeOverImage p e) = e := by
    rw [hs, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hsnd : (pullback.snd p a).app _ (edgeOverImage p e) = SSet.yonedaEquiv (𝟙 Δ[1]) := by
    rw [hs, ← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hτ : τ = stdSimplex.map (collapseFirst n) := by
    refine eq_map_collapseFirst τ ?_
    refine Eq.trans ?_ hsnd
    rw [← hd]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n)).symm
  subst hτ
  have hbase : (σ₀ ≫ pullback.fst p a) ≫ p = Λ[n + 2, 0].ι ≫
      stdSimplex.map (collapseFirst n) ≫ a := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hσ₀, Category.assoc]
  obtain ⟨σ, hσ, hσp⟩ := h n (σ₀ ≫ pullback.fst p a) hbase
    ((congrArg ((pullback.fst p a).app _) hd).trans hfst)
  refine ⟨pullback.lift σ (stdSimplex.map (collapseFirst n)) hσp,
    pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst, hσ]
  · rw [Category.assoc, pullback.lift_snd, hσ₀]

end LanglandsTheory
