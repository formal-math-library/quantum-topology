/-
Ribbons in a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Ribbons

A thin neighbourhood of loops in a page crosses the strips that the loops cross and misses the
others.

## Main definitions

* `FurtherProofs.ContactClass.IsRibbon L π F j ρ τ Q`: the part `Q` of the page is a ribbon.
-/

open Set Function
open scoped Manifold

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {ι κ : Type*}

/-- The open part `Q` of the page of angle `π` is a *ribbon*: it stays away from the binding, meets
the middle halves of the strips `F (j k)` near the line over `1 / 2` only, and in the square of radius
`ρ` about the middle exactly where the first coordinate differs by less than `τ` from `1 / 2`, and it
misses the other strips.  The arcs of the strips near the middle lines do not disconnect it, and every
other point of the page is joined to the binding off the ribbon. -/
structure IsRibbon (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (F : ι → ℝ × ℝ → M) (j : κ → ι)
    (ρ τ : ℝ) (Q : Set M) : Prop where
  exists_isOpen : ∃ O, IsOpen O ∧ Q = O ∩ openPage L π
  closure_subset : closure Q ⊆ openPage L π
  mem_iff : ∀ k, ∀ p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ,
    F (j k) p ∈ Q ↔ |p.1 - 1 / 2| < τ
  le_of_mem_closure : ∀ k, ∀ p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ,
    F (j k) p ∈ closure Q → |p.1 - 1 / 2| ≤ τ
  notMem_closure : ∀ k, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), ρ / 8 ≤ |p.1 - 1 / 2| →
    F (j k) p ∉ closure Q
  notMem_closure_other : ∀ i ∉ range j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
    F i p ∉ closure Q
  isPreconnected : ∀ h ∈ Icc (-ρ) ρ,
    IsPreconnected (Q \ ⋃ k, (fun s => F (j k) (s, h)) '' Icc (0 : ℝ) 1)
  exists_isPreconnected : ∀ x ∈ openPage L π \ closure Q,
    ∃ C ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ closure Q,
      IsPreconnected C ∧ x ∈ C ∧ (C ∩ ⋃ i, range (L i)).Nonempty

end FurtherProofs.ContactClass
