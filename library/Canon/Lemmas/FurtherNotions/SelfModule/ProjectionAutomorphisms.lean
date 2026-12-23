import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.NerveSquares

/-!
# The projection of a symmetric monoidal infinity-category has no automorphisms

A natural automorphism of the projection to pointed finite sets permutes the positions of every
family.  It commutes with the maps to the single members, so it keeps every position.

See more: Lurie, *Higher algebra*, Section 2.1.2.

## Main results

* `InfinityCat.IsSymmetricMonoidal.transformation_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open LanglandsTheory.Hecke

namespace InfinityCat

/-- A pointed map that commutes with all maps to `{*, 1}` that keep one point is the identity. -/
theorem FinPtd.eq_id_of_comp_rho {X : FinPtd.{u}} {σ : X ⟶ X}
    (h : ∀ i : Fin X.card, σ ≫ FinPtd.rho.{u} X.card i = FinPtd.rho.{u} X.card i) : σ = 𝟙 X := by
  funext i
  have hi : (σ i).bind (FinPtd.rho.{u} X.card i) = FinPtd.rho.{u} X.card i i := congrFun (h i) i
  cases hσ : σ i with
  | none =>
    rw [hσ] at hi
    simp [FinPtd.rho] at hi
  | some j =>
    rw [hσ] at hi
    change (if j = i then some (0 : Fin 1) else none) = if i = i then some 0 else none at hi
    by_cases hj : j = i
    · exact congrArg some hj
    · simp [hj] at hi

/-- The set `{*, 1}` has no automorphism but the identity. -/
theorem FinPtd.eq_id_of_isIso {σ : FinPtd.of.{u} 1 ⟶ FinPtd.of 1} [IsIso σ] : σ = 𝟙 _ := by
  funext i
  have h : (σ i).bind (inv σ) = some i := congrFun (IsIso.hom_inv_id σ) i
  cases hσ : σ i with
  | none => rw [hσ] at h; exact absurd h (by simp)
  | some j => exact congrArg some (Subsingleton.elim (α := Fin 1) j i)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **The projection has no automorphisms**: an invertible transformation from the projection of a
symmetric monoidal infinity-category to itself is constant. -/
theorem IsSymmetricMonoidal.transformation_eq (hq : IsSymmetricMonoidal q)
    {w : V ⊗ Δ[1] ⟶ NFin.{u}} (h₀ : ι₀ ≫ w = q) (h₁ : ι₁ ≫ w = q)
    (hw : IsInvertibleTransformation w) : w = fst V Δ[1] ≫ q := by
  have hs : ∀ v : V _⦋0⦌, w.app _ (V.σ 0 v, verticalEdge) =
      yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ w) := fun v => by
    rw [yonedaEquiv_comp]
    refine congrArg (w.app _) (Prod.ext ?_ ?_)
    · exact congrArg (fun f => V.map (Quiver.Hom.op f) v)
        (Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    · change verticalEdge = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
      decide
  have key : ∀ v : V _⦋0⦌, ∃ (X : FinPtd.{u}) (σ : X ⟶ X), IsIso σ ∧
      q.app _ v = nerveEquiv.symm X ∧
      w.app _ (V.σ 0 v, verticalEdge) = ComposableArrows.mk₁ σ := by
    intro v
    obtain ⟨X, Y, σ, hσ⟩ := ComposableArrows.mk₁_surjective (w.app _ (V.σ 0 v, verticalEdge))
    have e₁ : (nerve FinPtd.{u}).δ 1 (ComposableArrows.mk₁ σ) = q.app _ v := by
      rw [← hσ]
      refine (δ_naturality_apply w 1 _).symm.trans (Eq.trans ?_ (congrArg (fun f => f.app _ v) h₀))
      rw [NatTrans.comp_app_apply]
      refine congrArg (w.app _) (Prod.ext (SSet.δ_comp_σ_succ_apply (i := 0) v) ?_)
      change (Δ[1] : SSet.{u}).δ 1 verticalEdge = stdSimplex.const 1 0 (op ⦋0⦌)
      decide
    have e₀ : (nerve FinPtd.{u}).δ 0 (ComposableArrows.mk₁ σ) = q.app _ v := by
      rw [← hσ]
      refine (δ_naturality_apply w 0 _).symm.trans (Eq.trans ?_ (congrArg (fun f => f.app _ v) h₁))
      rw [NatTrans.comp_app_apply]
      refine congrArg (w.app _) (Prod.ext (SSet.δ_comp_σ_self_apply (i := 0) v) ?_)
      change (Δ[1] : SSet.{u}).δ 0 verticalEdge = stdSimplex.const 1 1 (op ⦋0⦌)
      decide
    have hX : q.app _ v = nerveEquiv.symm X := e₁.symm.trans (nerveEquiv.injective rfl)
    have hY : q.app _ v = nerveEquiv.symm Y := e₀.symm.trans (nerveEquiv.injective rfl)
    obtain rfl : X = Y := nerveEquiv.symm.injective (hX.symm.trans hY)
    exact ⟨X, σ, isIso_of_isInvertibleEdge_edgeMk _ (isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (f' := nerve.edgeMk σ) ((hs v).symm.trans hσ) (hw v)), hX, hσ⟩
  refine nerve_cylinder_ext (D := FinPtd.{u}) (h₀.trans (ι₀_fst_assoc _ _).symm)
    (h₁.trans (ι₁_fst_assoc _ _).symm) fun v => ?_
  obtain ⟨X, σ, hσ, hX, hv⟩ := key v
  obtain rfl : σ = 𝟙 X := FinPtd.eq_id_of_comp_rho fun i => by
    obtain ⟨e, rfl, hρ, -⟩ := hq.isCoCartesianFibration.2 v (NFin.rho.{u} X.card i).edge
      ((NFin.rho.{u} X.card i).src_eq.trans hX.symm)
    obtain ⟨Y, τ, hτ, hY, hv'⟩ := key (V.δ 0 e)
    obtain rfl : FinPtd.of 1 = Y :=
      nerveEquiv.symm.injective ((NFin.rho.{u} X.card i).tgt_eq.symm.trans
        ((congrArg (NFin.{u}.δ 0) hρ.symm).trans ((δ_naturality_apply q 0 e).symm.trans hY)))
    have h := nerve_cylinder_naturality w e (a := FinPtd.rho.{u} X.card i) (b := τ) (c := σ)
      (d := FinPtd.rho.{u} X.card i) ((congrArg (fun f => f.app _ e) h₀).trans hρ) hv' hv
      ((congrArg (fun f => f.app _ e) h₁).trans hρ)
    rw [FinPtd.eq_id_of_isIso (σ := τ), Category.comp_id] at h
    exact h.symm
  refine hv.trans (Eq.trans ?_ (σ_naturality_apply q 0 v).symm)
  rw [hX]
  exact ComposableArrows.ext₁ rfl rfl rfl

end InfinityCat
