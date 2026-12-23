/-
Every knot group has a presentation with one relator less than generators.
-/
import Canon.Lemmas.Knot.ArcDecomposition
import Canon.Lemmas.Knot.BridgeOfDecomposition
import Canon.Lemmas.Knot.BridgePresentation
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Knot.Complement
/-!
# Every knot group has a presentation of deficiency one

The fundamental group of the complement of a knot in the 3-sphere has a presentation with one
relator less than generators (`Knot.Link.exists_deficiency_one_presentation`).

The knot is isotopic to the image of a knot of `ℝ³` with regular vertical projection.  Such a knot
is cut into monotone arcs, each passing over or under all the arcs that it crosses, and a
homeomorphism of space carries it onto a bridge system, whose complement has such a presentation
by the theorem of Seifert and van Kampen.  Homeomorphisms of the ambient space carry complements
onto complements, and removing the point at infinity does not change the group.
-/

open scoped Manifold
open Set Metric

namespace Knot

section Compl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism that carries a set onto another induces an isomorphism of the fundamental
groups of the complements, at corresponding base points. -/
theorem nonempty_mulEquiv_fundamentalGroup_compl_image (f : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (h : B = f '' A) (x : ↥Aᶜ) :
    Nonempty (FundamentalGroup ↥Aᶜ x ≃* FundamentalGroup ↥Bᶜ (complHomeomorph f h x)) :=
  ⟨FundamentalGroup.mulEquivOfHomotopyEquiv (complHomeomorph f h).toHomotopyEquiv x⟩

/-- A homeomorphism that carries a set onto another carries a path connected complement onto a
path connected complement. -/
theorem isPathConnected_compl_image (f : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : B = f '' A)
    (hA : IsPathConnected Aᶜ) : IsPathConnected Bᶜ := by
  rw [h, ← image_compl_eq f.bijective]
  exact hA.image f.continuous

end Compl

namespace Link

/-- **Every knot group has a presentation of deficiency one**: the fundamental group of the
complement of a knot in the 3-sphere, at any base point, has a presentation with `n + 1`
generators and `n` relators. -/
theorem exists_deficiency_one_presentation
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥K.complement) :
    ∃ (n : ℕ) (r : Fin n → FreeGroup (Fin (n + 1))),
      Nonempty (PresentedGroup (Set.range r) ≃* FundamentalGroup ↥K.complement x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- a knot of space with regular vertical projection, cut into arcs and carried onto a bridge
  -- system by a homeomorphism of space
  obtain ⟨k, hKk⟩ := exists_isotopic_toSphere K
  obtain ⟨k', hkk', h1, h2, h3⟩ := RegularProjection.exists_isotopic_vertProj_regular k
  obtain ⟨N, θ, arc, up, hN, hdec⟩ :=
    exists_isArcDecomposition_of_regular k' (h1 0) (h2 0 0) (h3 0 0 0)
  obtain ⟨S, e, he⟩ := exists_bridgeSystem_of_isArcDecomposition k' hN hdec
  obtain ⟨hSpc, n, r, hS⟩ := S.exists_presentation
  obtain ⟨φ, hφ⟩ := hkk'.exists_homeomorph_image_carrier
  have hψ : S.carrier = (φ.trans e) '' k.carrier := by
    rw [← he, ← hφ, image_image]
    rfl
  have hψ' : k.carrier = (φ.trans e).symm '' S.carrier := by
    rw [hψ, Homeomorph.image_symm, Homeomorph.preimage_image]
  -- the complement in space, then in the sphere
  have hkpc : IsPathConnected k.carrierᶜ := isPathConnected_compl_image _ hψ' hSpc
  obtain ⟨-, hW⟩ := nonempty_mulEquiv_fundamentalGroup_compl_stereoInv k.isCompact_carrier hkpc
  obtain ⟨Φ, hΦ⟩ := hKk.exists_homeomorph_sphere
  have hΦ' : stereoInv '' k.carrier = Φ '' K.carrier := by
    rw [image_carrier_eq_of_forall hΦ, carrier_toSphere]
  obtain ⟨x₀, hx₀⟩ := hkpc.nonempty
  obtain ⟨E₁⟩ := nonempty_mulEquiv_fundamentalGroup_compl_image Φ hΦ' x
  obtain ⟨E₂⟩ := hW ⟨x₀, hx₀⟩ (complHomeomorph Φ hΦ' x)
  obtain ⟨E₃⟩ := nonempty_mulEquiv_fundamentalGroup_compl_image _ hψ ⟨x₀, hx₀⟩
  obtain ⟨E₄⟩ := hS (complHomeomorph _ hψ ⟨x₀, hx₀⟩)
  exact ⟨n, r, ⟨(((E₁.trans E₂).trans E₃).trans E₄).symm⟩⟩

end Link

end Knot
