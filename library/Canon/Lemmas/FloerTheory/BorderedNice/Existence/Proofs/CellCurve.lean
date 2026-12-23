/-
The curve of a cell.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.Proofs.HolomorphicCell

/-!
# Every cell carries a curve

For a cell that has the corners of a domain from `x` to `y` the biholomorphic parametrisation keeps
the order of the corners, as otherwise its curve would give the domain the corners of a domain from
`y` to `x`.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_isCurve`: every cell carries a curve.
-/

open Set HeegaardFloer BorderedFloer
open scoped Manifold

namespace FloerTheory.BorderedNice.Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- **Every cell carries a curve.**  For the constant path of the complex structure of the surface
a cell with the corners of a positive domain is the domain of a curve. -/
theorem exists_isCurve (C : Cell H x y ρs n) (hn : Boundedness.IsPositiveDomain H x y n)
    {V : Set H.Surface} {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (J s a v : ℂ) = Complex.I * v) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v ∧ H.IsDomain u n := by
  rcases C.exists_isHolomorphic with ⟨C', hC'⟩ | ⟨C', hC'⟩
  · obtain ⟨g, hg⟩ := EdgeCover.exists_isEdgeCover C'.sides_eq C'.corner_lt C'.corner_last
    exact ⟨_, _, _, _, _, _, _, _, C'.exists_isCurve_of_isHolomorphic hg hC' hn.eq_on_regions hj⟩
  · -- the curve in the other direction would give the domain the opposite corners
    exfalso
    obtain ⟨g, hg⟩ := EdgeCover.exists_isEdgeCover C'.sides_eq C'.corner_lt C'.corner_last
    obtain ⟨hcurve, hdom⟩ := C'.exists_isCurve_of_isHolomorphic hg hC' hn.eq_on_regions hj
    obtain ⟨hax, hay⟩ := C.bot_mem (Nat.zero_le _)
    set a := C.param (circlePoint (C.corner (2 * 0)))
    have hab : a ∈ H.alphaSet ∩ H.betaSet := ⟨(x.2.1 hax).1.1, (x.2.1 hax).2⟩
    obtain ⟨Ψ, hΨ, haxΨ, he⟩ := hn.corners a hab
    obtain ⟨Ψ', hΨ', haxΨ', he'⟩ :=
      (Boundedness.isPositiveDomain_of_isCurve hcurve hJ hdom).corners a hab
    rw [← FloerAnalysis.CornerChart.alternatingSum_eq_of_isStraightening hn.eq_on_regions
      one_ne_zero one_ne_zero hΨ hΨ' haxΨ haxΨ', he] at he'
    simp [hax, hay] at he'

end FloerTheory.BorderedNice.Cell
