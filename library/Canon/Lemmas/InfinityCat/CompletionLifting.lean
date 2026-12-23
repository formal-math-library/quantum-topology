import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Lifting completions of a triangle

A completion of a triangle `t` is a tetrahedron with `t` opposite to its last vertex, whose last
edge is invertible, together with a triangle on the first and last vertices with degenerate last
edge.  Along an inner fibration of quasicategories completions of the image of a triangle lift
to completions of it as soon as the last edge lifts to an invertible edge.

## Main results

* `InfinityCat.exists_completion_lift`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- A completion of the image of a triangle lifts to one of the triangle when its last edge has an
invertible lift. -/
theorem exists_completion_lift (q : X ⟶ S) [InnerFibration q] [Quasicategory S] (t : X _⦋2⦌)
    (T : S _⦋3⦌) (ρ : S _⦋2⦌) (hT : S.δ 3 T = q.app _ t)
    (hρ₁ : S.δ 1 ρ = S.δ 1 (S.δ 1 T)) (y : S _⦋0⦌) (hρ₀ : S.δ 0 ρ = S.σ 0 y)
    (e : X _⦋1⦌) (he : X.δ 1 e = X.δ 0 (X.δ 0 t)) (heq : q.app _ e = S.δ 0 (S.δ 0 T)) :
    ∃ (Z : X _⦋3⦌) (r : X _⦋2⦌), X.δ 3 Z = t ∧ X.δ 1 r = X.δ 1 (X.δ 1 Z) ∧
      X.δ 0 r = X.σ 0 (X.δ 0 e) ∧ X.δ 0 (X.δ 0 Z) = e ∧ q.app _ Z = T ∧ q.app _ r = ρ := by
  have hS : ∀ (i j : Fin 3), i ≤ j → S.δ i (S.δ j.succ T) = S.δ j (S.δ i.castSucc T) :=
    fun i j h => δ_comp_δ_apply h T
  -- the triangle on the first, third and last vertices
  obtain ⟨t₁, ht₁₂, ht₁₀, ht₁⟩ := exists_triangle_over q (X.δ 1 t) e
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).trans he.symm) (S.δ 1 T)
    ((hS 1 2 (by decide)).symm.trans ((congrArg (S.δ 1) hT).trans (δ_naturality_apply q 1 t).symm))
    ((hS 0 0 le_rfl).trans heq.symm)
  -- the triangle on the second, third and last vertices
  obtain ⟨t₀, ht₀₂, ht₀₀, ht₀⟩ := exists_triangle_over q (X.δ 0 t) e he.symm (S.δ 0 T)
    ((hS 0 2 (by decide)).symm.trans ((congrArg (S.δ 0) hT).trans (δ_naturality_apply q 0 t).symm))
    heq.symm
  obtain ⟨Z, hZ₀, hZ₁, hZ₃, hZ⟩ := exists_tetrahedron_over₂ q t₀ t₁ t ht₁₂ ht₀₂
    (ht₀₀.trans ht₁₀.symm) T ht₀.symm ht₁.symm hT
  let g : X _⦋1⦌ := X.δ 1 t₁
  let x : X _⦋0⦌ := X.δ 0 e
  have hg : X.δ 0 g = x := by
    refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t₁).trans ?_
    exact congrArg (X.δ 0) ht₁₀
  have hy : q.app _ x = y := by
    have h : S.δ 1 (S.δ 0 ρ) = y :=
      (congrArg (S.δ 1) hρ₀).trans (δ_comp_σ_succ_apply (0 : Fin 1) y)
    refine (δ_naturality_apply q 0 e).trans ?_
    rw [heq, ← h]
    have e₁ : S.δ 0 (S.δ 1 ρ) = S.δ 0 (S.δ 0 ρ) := (δ_comp_δ_self_apply (i := (0 : Fin 2)) ρ).symm
    have e₂ : S.δ 0 (S.δ 0 ρ) = S.δ 1 (S.δ 0 ρ) := by
      rw [hρ₀]
      exact (δ_comp_σ_self_apply (0 : Fin 1) y).trans (δ_comp_σ_succ_apply (0 : Fin 1) y).symm
    rw [← e₂, ← e₁, hρ₁]
    exact (congrArg (S.δ 0) (hS 0 0 le_rfl).symm).trans
      (δ_comp_δ_self_apply (i := (0 : Fin 2)) (S.δ 1 T))
  -- the triangle on the first and the last vertices, a horn with degenerate last edge
  obtain ⟨φ, hφ₁, hφ₀⟩ : ∃ φ : (Λ[2, 2] : SSet.{u}) ⟶ X,
      horn₂₂.ι₀₂ ≫ φ = yonedaEquiv.symm g ∧ horn₂₂.ι₁₂ ≫ φ = yonedaEquiv.symm (X.σ 0 x) := by
    have hcompat : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm g =
        stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm (X.σ 0 x) := by
      rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, hg]
      exact congrArg SSet.yonedaEquiv.symm (δ_comp_σ_self_apply (0 : Fin 1) x).symm
    exact ⟨horn₂₂.isPushout.desc _ _ hcompat, horn₂₂.isPushout.inl_desc _ _ _,
      horn₂₂.isPushout.inr_desc _ _ _⟩
  have w : φ ≫ q = (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm ρ := by
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hφ₁, horn.ι_ι_assoc, yonedaEquiv_symm_δ, SSet.yonedaEquiv_symm_comp,
        hρ₁, ← ht₁, δ_naturality_apply]
    · rw [← Category.assoc, hφ₀, horn.ι_ι_assoc, yonedaEquiv_symm_δ, SSet.yonedaEquiv_symm_comp,
        hρ₀, σ_naturality_apply, hy]
  obtain ⟨τ, hτ, hτq⟩ := JoyalHorn.exists_lift_horn_last_of_isEquivalenceEdge (k := 0) φ
    (yonedaEquiv.symm ρ) w (horn₂₂.ι₁₂.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) rfl rfl (by
      refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
      change X.σ 0 x = SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ φ)
      rw [hφ₀, Equiv.apply_symm_apply])
  refine ⟨Z, yonedaEquiv τ, hZ₃, ?_, ?_, ?_, hZ, ?_⟩
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc]
    refine (congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ φ)) hτ).trans ?_
    rw [hφ₁, Equiv.apply_symm_apply, hZ₁]
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc]
    refine (congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ φ)) hτ).trans ?_
    rw [hφ₀, Equiv.apply_symm_apply]
  · rw [hZ₀, ht₀₀]
  · rw [← SSet.yonedaEquiv_comp, hτq, Equiv.apply_symm_apply]

end InfinityCat
