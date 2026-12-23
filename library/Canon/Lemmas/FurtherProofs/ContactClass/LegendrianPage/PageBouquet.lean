/-
Bouquets of loops in a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.BouquetBook
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Bouquets of loops in a page

Smooth loops through a point of a page of an open book belong to a system of loops dual to strips if
the rest of the page is joined to the binding off them.

## Main definitions

* `FurtherProofs.ContactClass.IsPageBouquet π L w g`: the loops `g` at `w` in the page.
* `FurtherProofs.ContactClass.ReachesBinding π L Γ`: the page off `Γ` is joined to the binding.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The curves `g i` are smooth loops at `w` in the page of angle `π` of the open book with binding
`L`, embedded and disjoint but for `w`, which they leave and reach along different rays of a disc in
the page. -/
structure IsPageBouquet {κ : Type*} (π : M → ℂ) (L : Knot.Link (𝓡 3) M n) (w : M)
    (g : κ → ℝ → M) : Prop where
  /-- The loops are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g i)
  /-- They are immersed. -/
  mfderiv_ne_zero : ∀ i u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ) ≠ 0
  /-- They lie in the page. -/
  mem_page : ∀ i u, g i u ∈ openPage L π
  /-- They begin at the point. -/
  apply_zero : ∀ i, g i 0 = w
  /-- They end at the point. -/
  apply_one : ∀ i, g i 1 = w
  /-- They meet nowhere else. -/
  eq_of_eq : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g i u = g k v → i = k ∧ u = v
  /-- Near the point they are different rays. -/
  exists_star : ∃ (χ : ℂ → M) (a : κ × Bool → ℂ), IsStar g χ a ∧ ∀ᶠ z in 𝓝 0, π (χ z) = -1

/-- The points of the open page off `Γ` are joined to the binding in the page off `Γ`. -/
def ReachesBinding (π : M → ℂ) (L : Knot.Link (𝓡 3) M n) (Γ : Set M) : Prop :=
  ∀ x ∈ openPage L π \ Γ, ∃ C ⊆ ((⋃ j, range (L j)) ∪ {q | π q = -1}) \ Γ,
    IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ j, range (L j)).Nonempty

end FurtherProofs.ContactClass
