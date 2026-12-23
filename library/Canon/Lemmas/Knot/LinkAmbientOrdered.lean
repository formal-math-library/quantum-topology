import Canon.Knot.OrderedLinkAmbient
import Canon.Lemmas.Knot.LinkAmbientCircle

/-!
# Numbered components and ambient isotopy

Ambient isotopy of links with numbered components is compared with ambient isotopy of links whose
components have no order, and with ambient isotopy of knots.

## Main results

* `Knot.orientedLinkAmbientIsotopic_iff_exists_ordered`: links without an order of the components.
* `Knot.orderedLinkAmbientIsotopic_circle_iff`: knots.
-/

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- `Knot.OrientedLinkAmbientIsotopic` is `Knot.OrderedLinkAmbientIsotopic` up to the numbers of the
components: two oriented links are ambient isotopic exactly when they are so with their numbers,
after a permutation of the components of the second. -/
theorem orientedLinkAmbientIsotopic_iff_exists_ordered {l : ℕ} {γ γ' : Fin l → ℝ → M} :
    OrientedLinkAmbientIsotopic γ γ' ↔
      ∃ σ : Equiv.Perm (Fin l), OrderedLinkAmbientIsotopic γ fun i => γ' (σ i) :=
  ⟨fun ⟨g, σ, θ, h⟩ => ⟨σ, g, θ, h⟩, fun ⟨σ, g, θ, h⟩ => ⟨g, σ, θ, h⟩⟩

/-- `Knot.OrderedLinkAmbientIsotopic` and `Knot.OrientedAmbientIsotopic` agree on knots: for maps
`γ`, `γ'` of the unit circle, the closed curves `t ↦ γ (exp (i t))` and `t ↦ γ' (exp (i t))` are
ambient isotopic as links with one component exactly when `γ` and `γ'` are so as oriented knots. -/
theorem orderedLinkAmbientIsotopic_circle_iff {γ γ' : Circle → M} :
    OrderedLinkAmbientIsotopic (fun (_ : Fin 1) (t : ℝ) => γ (Circle.exp t))
      (fun (_ : Fin 1) (t : ℝ) => γ' (Circle.exp t)) ↔ OrientedAmbientIsotopic γ γ' :=
  Iff.trans ⟨fun h => orientedLinkAmbientIsotopic_iff_exists_ordered.2 ⟨1, h⟩,
    fun h => (orientedLinkAmbientIsotopic_iff_exists_ordered.1 h).choose_spec⟩
    orientedLinkAmbientIsotopic_circle_iff

end Knot
