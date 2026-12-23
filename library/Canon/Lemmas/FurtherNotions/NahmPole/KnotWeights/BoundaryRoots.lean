/-
The indicial roots at the boundary off a link.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.IndicialRoot
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Boundary

/-!
# Indicial roots off a link

Near a boundary point off the link the fields have a Nahm pole, so the indicial roots next to zero
are `-1` and `1`.

## Main results

* `FurtherNotions.NahmPole.isGreatest_and_isLeast_isIndicialRoot_of_isKnotPole`: the roots next to
  zero.
-/

open KapustinWitten FurtherTheorems.NahmPole
open scoped Manifold ContDiff Bundle Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

universe u v w

noncomputable section

namespace FurtherNotions.NahmPole

/-- **The indicial roots next to zero** at a boundary point off the link are `-1` and `1`. -/
theorem isGreatest_and_isLeast_isIndicialRoot_of_isKnotPole {n : Type u} [Fintype n]
    [DecidableEq n] {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t)
    {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}
    {k : ℕ} {K : Fin k → Set W} {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x}
    {H : Fin k → Matrix n n ℂ} (hpole : IsKnotPole g o t K d H F) {x : W}
    (hx : x ∈ (𝓡∂ 4).boundary W) (hxK : x ∉ ⋃ j, K j) :
    IsGreatest {r | r < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x r} (-1) ∧
      IsLeast {r | 0 < r ∧ IsIndicialRoot P o (scaledLinearization g F) x r} 1 := by
  let _ := Gauge.frobeniusInner n
  obtain ⟨hlie, proj, cl, hproj, hcl, hskew, htr, hC⟩ := exists_poleModel hG ht
  obtain ⟨ε, hε, hoff⟩ := hpole.exists_isPoleChart_off
  exact isGreatest_and_isLeast_isIndicialRoot ⟨ε, hε, hoff x hx hxK⟩
    (ne_zero_of_isPrincipalTriple hG ht) ⟨fun a => Submodule.subset_span (ht.1 a), ht.2.1⟩
    (Submodule.range_subtype _) hproj hlie hcl hskew htr hC hx

end FurtherNotions.NahmPole

end
