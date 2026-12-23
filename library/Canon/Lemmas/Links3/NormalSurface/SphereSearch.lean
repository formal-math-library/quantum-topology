/-
The search for an almost normal sphere in terms of piece coordinates.
-/
import Canon.Lemmas.Links3.NormalSurface.FundamentalSphere
import Canon.Published3.NormalSurface.SphereSearch

/-!
# The search for an almost normal sphere in coordinates

* `Published3.FundamentalSphere.hasFundamentalSphere_iff`
-/

open Published3.NormalSurface

namespace Published3.FundamentalSphere

/-- **The search in coordinates**: a fundamental almost normal sphere has as its coordinates an
element of the minimal Hilbert basis with one octagon and the Euler characteristic two. -/
theorem hasFundamentalSphere_iff {τ : Type} [Fintype τ] [DecidableEq τ] {g : TetrahedralGluing τ}
    (hrev : g.HasNoReversedEdge) : HasFundamentalSphere g ↔ ∃ x,
      IsHilbertBasisElement (matchingEquations g) x ∧ IsOctagonal x ∧
        eulerCharacteristic g x = 2 := by
  constructor
  · rintro ⟨S, x, ⟨hS, hsphere⟩, hx, h⟩
    have ho := (isOctagonal_iff hx).2 hS
    exact ⟨x, (forall_ne_add_iff hx ho).1 h, ho,
      ((nonempty_homeomorph_sphere_iff hx hrev (octagons_le_one ho)).1 hsphere).2⟩
  · rintro ⟨x, hx, ho, hχ⟩
    obtain ⟨S, hS, hS'⟩ := exists_sphere hrev hx ho hχ
    exact ⟨S, x, hS', hS, (forall_ne_add_iff hS ho).2 hx⟩

end Published3.FundamentalSphere
