/-
The fibres of a fibred link.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.CrowellMurasugi.FibredMonic
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.KernelCovering.Basic

/-!
# The fibres of a fibred link

A fibre of a fibred link with `n` components is a surface with `n` punctures.  The 3-sphere does not
fibre over the circle, so a fibred link has at least one component.

## Main results

* `Knot.Link.IsFibred.exists_isOfType_fibre`: the type of a fibre.
* `Knot.Link.IsFibred.pos`: a fibred link is not empty.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {p : ↥(L.carrierᶜ) → Circle}

/-- A fibre of a fibred link is a compact surface without its boundary circles. -/
theorem IsFibred.exists_isOfType_fibre (hp : Continuous p) {z : Circle}
    (hs : IsFibred.IsOrientedSurface L (closure (Subtype.val '' (p ⁻¹' {z})))) :
    ∃ g, Surface.IsOfType ↥(p ⁻¹' {z}) g 0 n := by
  obtain ⟨⟨g, hT⟩, hint, hedge, -⟩ := hs
  have hpl : ∀ x : ↥(closure (Subtype.val '' (p ⁻¹' {z}))),
      Surface.IsPlanarAt x ↔ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ L.carrier :=
    fun x => ⟨fun h hx => (hedge x hx).not_isPlanarAt hx h, fun hx => (hint x ⟨x.2, hx⟩).isPlanarAt⟩
  have hmem : ∀ x : ↥(closure (Subtype.val '' (p ⁻¹' {z}))),
      ∀ hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ L.carrierᶜ,
        (⟨x, hx⟩ : ↥(L.carrierᶜ)) ∈ p ⁻¹' {z} := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := (closure_fibre_diff_carrier hp z).subset ⟨x.2, hx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  refine ⟨g, hT.setOf_isPlanarAt.of_homeomorph ?_⟩
  exact
    { toFun := fun x => ⟨⟨x.1.1, (hpl _).1 x.2⟩, hmem _ _⟩
      invFun := fun y => ⟨⟨y.1.1, subset_closure ⟨y.1, y.2, rfl⟩⟩, (hpl _).2 y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- A fibred link is not the whole sphere. -/
theorem IsFibred.exists_notMem_carrier (h : L.IsFibred) : ∃ x, x ∉ L.carrier := by
  obtain ⟨p, hp, hS⟩ := h
  obtain ⟨g, hT⟩ := exists_isOfType_fibre (Bundle.continuous_of_trivialization hp) (hS 1)
  have := hT.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty ↥(p ⁻¹' {1}) := inferInstance
  exact ⟨_, x.1.2⟩

/-- **A fibred link is not empty.** -/
theorem IsFibred.pos (h : L.IsFibred) : 0 < n := by
  obtain ⟨p, hp, hS⟩ := h
  obtain ⟨g, hT⟩ := exists_isOfType_fibre (Bundle.continuous_of_trivialization hp) (hS 1)
  have := hT.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty ↥(p ⁻¹' {1}) := inferInstance
  refine Nat.pos_of_ne_zero fun hn => ?_
  subst hn
  have hc : L.carrierᶜ = univ := by simp [carrier]
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace ↥(L.carrierᶜ) :=
    ((Homeomorph.setCongr hc).trans (Homeomorph.Set.univ _)).toHomotopyEquiv.simplyConnectedSpace
  have hs := Bundle.surjective_fundamentalGroup_map hp 1
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) x
  have h1 : Subsingleton (FundamentalGroup Circle (p x)) := hs.subsingleton
  exact not_subsingleton (Multiplicative ℤ)
    ((Circle.fundamentalGroupEquiv (p x)).symm.injective.subsingleton)

end Knot.Link

end
