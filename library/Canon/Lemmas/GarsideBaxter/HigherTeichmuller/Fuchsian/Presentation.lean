/-
The fundamental group of a closed surface has the standard presentation.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Basic

/-!
# The group of a closed surface

The fundamental group of a closed orientable surface of genus `g`, at any point, is the group
`⟨a₀, b₀, …, a_{g-1}, b_{g-1} | [a₀, b₀] ⋯ [a_{g-1}, b_{g-1}]⟩`.

## Main statement

* `GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup`
-/

open Surface

namespace GarsideBaxter.HigherTeichmuller

/-- The fundamental group of a closed orientable surface of genus `g` is the standard surface
group. -/
theorem nonempty_fundamentalGroup_mulEquiv_surfaceGroup {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (x₀ : S) :
    Nonempty (FundamentalGroup S x₀ ≃* surfaceGroup g) := by
  obtain ⟨D, pts, -, -, -, hpts, ⟨h₀⟩⟩ := hS
  obtain rfl : pts = ∅ := Finset.card_eq_zero.1 hpts
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = Set.univ := by simp
  let h : S ≃ₜ standard g :=
    h₀.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ (standard g)))
  obtain ⟨e₀⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (h x₀)
  exact ⟨(MulEquiv.ofBijective (FundamentalGroup.map (h : C(S, standard g)) x₀)
    (FundamentalGroup.map_homeomorph_bijective h x₀)).trans e₀⟩

end GarsideBaxter.HigherTeichmuller
