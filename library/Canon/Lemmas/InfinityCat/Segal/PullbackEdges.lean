import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# CoCartesian edges of a base change

In a pullback square the top map carries coCartesian edges of a base change of a coCartesian
fibration to coCartesian edges: such an edge differs from one whose image is coCartesian by an
invertible edge.

## Main results

* `InfinityCat.IsCoCartesianFibration.isCoCartesianEdge_app_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- The top map of a pullback square carries coCartesian edges to coCartesian edges. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_app_of_isPullback [Quasicategory S]
    [Quasicategory S'] (hp : IsCoCartesianFibration p) (sq : IsPullback t p' p g)
    {e : X' _⦋1⦌} (he : IsCoCartesianEdge p' e) : IsCoCartesianEdge p (t.app _ e) := by
  have := hp.1
  have := (hp.of_isPullback sq).1
  have hw : ∀ {Δ} (a : X'.obj Δ), p.app Δ (t.app Δ a) = g.app Δ (p'.app Δ a) :=
    fun {Δ} a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := hp.2 (t.app _ (X'.δ 1 e)) (g.app _ (p'.app _ e))
    (by rw [hw, δ_naturality_apply, δ_naturality_apply])
  obtain ⟨h, hh₁, hh₂⟩ := exists_app_of_isPullback sq l (p'.app _ e) hl₂
  have hsrc : X'.δ 1 h = X'.δ 1 e := app_ext_of_isPullback sq
    (by rw [δ_naturality_apply, hh₁, hl₁]) (by rw [δ_naturality_apply, δ_naturality_apply, hh₂])
  have hhc : IsCoCartesianEdge p' h := IsCoCartesianEdge.of_isPullback sq (hh₁ ▸ hl₃)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hhc.exists_two_simplex e hsrc.symm (S'.σ 1 (p'.app _ e))
    ((δ_comp_σ_succ_apply (i := 1) _).trans hh₂.symm) (δ_comp_σ_self_apply (i := 1) _)
  have hr : IsCoCartesianEdge p' (X'.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle inferInstance σ (hσ₂ ▸ hhc) (hσ₁ ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := S'.δ 0 (p'.app _ e))
    ((δ_naturality_apply p' 0 σ).trans ((congrArg (S'.δ 0) hσ).trans
      (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _)))
  rw [← hσ₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hp.1 _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₂, hh₁]
    exact hl₃
  · rw [← δ_naturality_apply]
    intro n σ₀ τ w hd
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨(I.map t).ofEq hd.symm⟩

end InfinityCat
