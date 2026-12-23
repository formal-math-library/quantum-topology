/-
The fundamental group of a closed surface with loops running through the first factor first.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# The group of loops of a closed surface

The opposite of the fundamental group of a closed orientable surface of genus `g` is the surface
group `SurfaceGroup g`.

## Main results

* `Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv`
-/

open scoped commutatorElement

namespace Goldman

/-- The relators of the two presentations of the surface group agree. -/
theorem surfaceRelator_eq_relator (g : ℕ) : Surface.surfaceRelator g = SurfaceGroup.relator g := by
  simp [Surface.surfaceRelator, SurfaceGroup.relator, commutatorElement_def]

/-- The opposite of the fundamental group of a closed surface of genus `g` is the surface group. -/
theorem nonempty_fundamentalGroup_mulOpposite_mulEquiv {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (x : S) :
    Nonempty ((FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨h₀⟩⟩ := id hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (Surface.standard g)) : Set (Surface.standard g)))ᶜ = Set.univ := by simp
  let h : S ≃ₜ Surface.standard g :=
    h₀.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ (Surface.standard g)))
  obtain ⟨e₀⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g (h x)
  rw [surfaceRelator_eq_relator] at e₀
  exact ⟨(MulEquiv.inv' (FundamentalGroup S x)).symm.trans
    ((MulEquiv.ofBijective (FundamentalGroup.map (h : C(S, Surface.standard g)) x)
      (FundamentalGroup.map_homeomorph_bijective h x)).trans e₀)⟩

end Goldman
