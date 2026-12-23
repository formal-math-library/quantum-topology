import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# Maps that keep coCartesian edges

A map keeps a coCartesian edge as soon as it keeps one with the same source and image.

## Main results

* `InfinityCat.IsCoCartesianEdge.app_of_same_source`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A map keeps a coCartesian edge as soon as it keeps one with the same source and image. -/
theorem IsCoCartesianEdge.app_of_same_source {X Y S T : SSet.{u}} [Quasicategory S]
    [Quasicategory T] {p : X ⟶ S} {r : Y ⟶ T} (hp : InnerFibration p) (hr : InnerFibration r)
    (F : X ⟶ Y) {e w : X _⦋1⦌} (he : IsCoCartesianEdge p e) (hw : IsCoCartesianEdge p w)
    (hs : X.δ 1 e = X.δ 1 w) (hb : p.app _ w = p.app _ e) (hF : IsCoCartesianEdge r (F.app _ w)) :
    IsCoCartesianEdge r (F.app _ e) := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := hw.exists_two_simplex e hs (S.σ 1 (p.app _ w))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hb)
  have hc : IsCoCartesianEdge p (X.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp σ (h₂.symm ▸ hw) (h₁.symm ▸ he)
  obtain ⟨I⟩ := hc.invStruct_of_degenerate (s := S.δ 0 (p.app _ w)) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _)
  have h := IsCoCartesianEdge.long_of_triangle hr (F.app _ σ)
    (by rwa [← δ_naturality_apply, h₂])
    (by
      rw [← δ_naturality_apply]
      exact isCoCartesianEdge_of_isInvertibleEdge hr ((Edge.mk' (X.δ 0 σ)).map F)
        ⟨(I.map F).ofEq rfl⟩)
  rwa [← δ_naturality_apply, h₁] at h

end InfinityCat
