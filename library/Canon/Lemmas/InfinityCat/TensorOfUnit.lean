import Canon.DerivedGeometry.AmpleSheaf
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.UnitVertexMap

/-!
# Tensor products of units

A map over pointed finite sets that preserves coCartesian edges preserves tensor products given
by coCartesian edges, and in a coCartesian fibration a unit is the tensor product of any number
of copies of itself.

## Main results

* `InfinityCat.IsTensorOf.map`.
* `InfinityCat.IsUnitVertex.isTensorOf_const`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {V W : SSet.{u}} {p : V ⟶ NFin.{u}} {q : W ⟶ NFin.{u}} {F : V ⟶ W}

/-- A map that preserves coCartesian edges preserves tensor products. -/
theorem IsTensorOf.map (hF : IsSymMonFunctor p q F) {n : ℕ} {x : Fin n → V _⦋0⦌} {t : V _⦋0⦌}
    (h : IsTensorOf p x t) : IsTensorOf q (fun i => F.app _ (x i)) (F.app _ t) := by
  obtain ⟨w, hw, e, hc, he⟩ := h
  refine ⟨F.app _ w, fun i => ?_, e.map F, hF.2 _ hc, ?_⟩
  · obtain ⟨e', hc', he'⟩ := hw i
    exact ⟨e'.map F, hF.2 _ hc',
      (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) e'.edge).trans he'⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) e.edge).trans he

/-- In a coCartesian fibration a unit is the tensor product of any number of copies of
itself. -/
theorem IsUnitVertex.isTensorOf_const (hp : IsCoCartesianFibration p) {t : V _⦋0⦌}
    (h : IsUnitVertex p t) (n : ℕ) : IsTensorOf p (fun _ : Fin n => t) t := by
  obtain ⟨e, he, hc, h0⟩ := h
  let z : FinPtd.of.{u} 0 ⟶ FinPtd.of n := fun a => a.elim0
  obtain ⟨g, hg₁, hgp, hgc⟩ := hp.2 (V.δ 1 e) (ComposableArrows.mk₁ z) (by
    rw [δ_naturality_apply, he]
    exact (nerve.edgeMk z).src_eq.trans (NFin.fold.{u} 0).src_eq.symm)
  have key : ∀ α : FinPtd.of.{u} n ⟶ FinPtd.of 1,
      ∃ e' : SSet.Edge (V.δ 0 g) t, IsCoCartesianEdge p e'.edge ∧
        p.app _ e'.edge = ComposableArrows.mk₁ α := fun α => by
    obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hgc.exists_two_simplex e hg₁.symm (ComposableArrows.mk₂ z α)
      ((nerve.δ₂_mk₂_eq z α).trans hgp.symm)
      ((nerve.δ₁_mk₂_eq z α).trans ((congrArg ComposableArrows.mk₁
        (funext fun a => a.elim0 : z ≫ α = FinPtd.fold 0)).trans he.symm))
    refine ⟨SSet.Edge.mk (V.δ 0 σ) ?_ ?_, ?_, ?_⟩
    · rw [← hσ₂]
      exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm
    · rw [← h0, ← hσ₁]
      exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm
    · exact IsCoCartesianEdge.of_triangle hp.1 σ (hσ₂ ▸ hgc) (hσ₁ ▸ hc)
    · exact (SSet.δ_naturality_apply p 0 σ).trans
        ((congrArg (NFin.{u}.δ 0) hσ).trans (nerve.δ₀_mk₂_eq z α))
  exact ⟨V.δ 0 g, fun i => key (FinPtd.rho n i), key (FinPtd.fold n)⟩

end InfinityCat
