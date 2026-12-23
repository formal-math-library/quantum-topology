/-
Degenerate edges of an inner fibration over the nerve of a category.
-/
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.SSet.JoyalHorn.Basic

/-!
# CoCartesian degenerate edges over the nerve of a category

For an inner fibration over the nerve of a category a degenerate edge is coCartesian, and so is
an edge which differs from a coCartesian edge by a degenerate triangle.

## Main results

* `InfinityCat.isCoCartesianEdge_σ_zero`
* `InfinityCat.IsCoCartesianEdge.of_degenerate_triangle`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {q : X ⟶ nerve D}

/-- A degenerate edge is coCartesian. -/
theorem isCoCartesianEdge_σ_zero (hq : InnerFibration q) (x : X _⦋0⦌) :
    IsCoCartesianEdge q (X.σ 0 x) :=
  fun n σ₀ τ w hd => by
    have := hq
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨(Edge.InvStruct.invStructId x).ofEq hd.symm⟩

/-- A triangle of the nerve whose first edge is degenerate is degenerate. -/
theorem nerve_two_eq_σ_zero {y : (nerve D) _⦋2⦌} {c : (nerve D) _⦋0⦌}
    (h : (nerve D).δ 2 y = (nerve D).σ 0 c) : y = (nerve D).σ 0 ((nerve D).δ 1 y) := by
  obtain ⟨x₀, x₁, x₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective y
  obtain ⟨z, rfl⟩ := ComposableArrows.mk₀_surjective c
  rw [nerve.δ₂_mk₂_eq, nerve.σ₀_mk₀_eq] at h
  obtain ⟨rfl, rfl, hf⟩ := (mk₁_eq_mk₁_iff f (𝟙 z)).1 h
  simp only [eqToHom_refl, Category.comp_id] at hf
  subst hf
  rw [nerve.δ₁_mk₂_eq, Category.id_comp]
  refine ComposableArrows.ext₂_of_arrow ?_ ?_ <;> rfl

/-- If a triangle has a degenerate first edge and a coCartesian last edge, its long edge is
coCartesian. -/
theorem IsCoCartesianEdge.of_degenerate_triangle (hq : InnerFibration q) (t : X _⦋2⦌)
    (x : X _⦋0⦌) (hx : X.δ 2 t = X.σ 0 x) (he : IsCoCartesianEdge q (X.δ 0 t)) :
    IsCoCartesianEdge q (X.δ 1 t) := by
  have hσ : IsCoCartesianEdge q (X.σ 0 x) := isCoCartesianEdge_σ_zero hq x
  have hd₁ : X.δ 1 (X.δ 1 t) = x := by
    refine (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm.trans ?_
    exact (congrArg (X.δ 1) hx).trans (δ_comp_σ_succ_apply (i := 0) x)
  have hy : q.app _ t = (nerve D).σ 0 (q.app _ (X.δ 1 t)) := by
    rw [δ_naturality_apply]
    refine nerve_two_eq_σ_zero (c := q.app _ x) ?_
    rw [← δ_naturality_apply, hx, σ_naturality_apply]
  have h3 : X.δ 2 (X.σ 0 (X.δ 1 t)) = X.δ 1 (X.σ 0 (X.σ 0 x)) := by
    refine (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans ?_
    exact (congrArg (X.σ 0) hd₁).trans (δ_comp_σ_succ_apply (i := 0) _).symm
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, -⟩ := hσ.exists_three_simplex (X.σ 0 (X.δ 1 t)) t (X.σ 0 (X.σ 0 x))
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      (congrArg (X.σ 0) (δ_comp_σ_succ_apply (i := 0) x)))
    (hx.trans ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      (congrArg (X.σ 0) (δ_comp_σ_succ_apply (i := 0) x))).symm)
    h3 (δ_comp_σ_succ_apply (i := 0) _)
    ((nerve D).σ 0 ((nerve D).σ 0 (q.app _ (X.δ 1 t))))
    ((δ_comp_σ_succ_apply (i := 0) _).trans (σ_naturality_apply q 0 _).symm)
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      ((congrArg ((nerve D).σ 0) (δ_comp_σ_succ_apply (i := 0) _)).trans hy.symm))
    ((δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      ((congrArg ((nerve D).σ 0) ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg ((nerve D).σ 0) ((δ_naturality_apply q 1 _).symm.trans
          (congrArg (q.app _) hd₁))))).trans
        ((σ_naturality_apply q 0 _).trans
          (congrArg ((nerve D).σ 0) (σ_naturality_apply q 0 _))).symm))
  have e2 : X.δ 2 (X.δ 0 ρ) = X.σ 0 x := by
    refine (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (Fin.zero_le _) ρ).symm.trans ?_
    rw [show ((2 : Fin 3).succ : Fin 4) = 3 from rfl, hρ₃]
    exact δ_comp_σ_self_apply (i := 0) _
  have e1 : X.δ 1 (X.δ 0 ρ) = X.δ 0 t := by
    refine (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (Fin.zero_le _) ρ).symm.trans ?_
    rw [show ((1 : Fin 3).succ : Fin 4) = 2 from rfl, hρ₂]
  have e0 : X.δ 0 (X.δ 0 ρ) = X.δ 1 t := by
    refine (δ_comp_δ_self_apply (i := (0 : Fin 3)) ρ).trans ?_
    rw [show ((0 : Fin 3).succ : Fin 4) = 1 from rfl, hρ₁]
    exact δ_comp_σ_self_apply (i := 0) _
  exact e0 ▸ IsCoCartesianEdge.of_triangle hq (X.δ 0 ρ) (e2 ▸ hσ) (e1 ▸ he)

end InfinityCat
