/-
Lemmas only: the exterior of a link with a meridian sheet, from which the first piece is cut.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut

/-!
# The exterior of a link with a meridian sheet

Tubes about the components of a link of the sphere are adapted to a sheet of their exterior when
near the edge the sheet is the ray `1` in every disc of every tube. So the sheet crosses each
torus of the edge in one parallel and its map to the circle winds once about every component: it is
a spanning surface of the link cut off by the tubes, without asking how many components it has.
The exterior has the whole edge in `R₊` and nothing to fill.

## Main definitions

* `FloerLinks.Detection.IsLinkExterior`

## Main results

* `FloerLinks.Detection.IsLinkExterior.edge_eq`
* `FloerLinks.Detection.IsLinkExterior.side_subset_complement`
* `FloerLinks.Detection.IsLinkExterior.sutures_eq`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The tubes `τ` are about the components of `L`, `E` is their exterior with the whole edge in
`R₊`, and `φ` is a sheet of it which near the edge is the angle of the discs of the tubes. -/
structure IsLinkExterior (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (τ : Fin n → Circle × ℂ → SphereThree) (E : Piece SphereThree) (φ : SphereThree → ℂ) :
    Prop where
  /-- Every tube is an open embedding. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (τ i)
  /-- Every tube is a local diffeomorphism. -/
  isLocalDiffeomorph :
    ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i)
  /-- The tubes are disjoint. -/
  disjoint : Pairwise (Disjoint on fun i => range (τ i))
  /-- The cores are the components. -/
  range_core : ∀ i, range (fun z : Circle => τ i (z, 0)) = range (L i)
  /-- The side is what the open unit tubes leave out. -/
  side_eq : E.side = (⋃ i, τ i '' (univ ×ˢ ball 0 1))ᶜ
  /-- The height in the tubes. -/
  height_tube : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → E.height (τ i (z, w)) = ‖w‖ ^ 2 - 1
  /-- The height outside the tubes. -/
  one_le_height : ∀ x, (∀ i, x ∉ τ i '' (univ ×ˢ ball 0 2)) → 1 ≤ E.height x
  /-- The whole edge is in `R₊`. -/
  sign_eq : ∀ x, E.sign x = 2
  /-- There is nothing to fill. -/
  filled_eq : E.filled = ∅
  /-- The map is a sheet. -/
  isSheet : E.IsSheet φ
  /-- Near the edge it is the angle of the discs. -/
  angle_tube : ∀ i z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ (τ i (z, w)) = w / (‖w‖ : ℂ)

namespace IsLinkExterior

variable {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The edge is made of the unit tori of the tubes. -/
theorem edge_eq (hX : IsLinkExterior L τ E φ) :
    E.edge = ⋃ i, τ i '' (univ ×ˢ sphere 0 1) := by
  refine Set.ext fun x => ⟨fun (hx : E.height x = 0) => ?_, ?_⟩
  · obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : ∃ i, x ∈ τ i '' (univ ×ˢ ball 0 2) := by
      by_contra! h
      linarith [hX.one_le_height x h]
    rw [hX.height_tube i z w (mem_ball_zero_iff.1 hw)] at hx
    exact mem_iUnion.2 ⟨i, (z, w), ⟨trivial, mem_sphere_zero_iff_norm.2 (by
      nlinarith [norm_nonneg w])⟩, rfl⟩
  · rintro h
    obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
    rw [mem_sphere_zero_iff_norm] at hw
    show E.height (τ i (z, w)) = 0
    rw [hX.height_tube i z w (by linarith), hw]
    norm_num

/-- The exterior lies in the complement of the link. -/
theorem side_subset_complement (hX : IsLinkExterior L τ E φ) :
    E.side ⊆ (L.complement : Set SphereThree) := fun x hx => by
  rw [SetLike.mem_coe, L.mem_complement]
  intro i t h
  obtain ⟨z, hz⟩ := (hX.range_core i).symm.subset (mem_range_self t)
  exact hX.side_eq.subset hx
    (mem_iUnion.2 ⟨i, (z, 0), ⟨trivial, mem_ball_self one_pos⟩, hz.trans h⟩)

/-- The exterior has no suture. -/
theorem sutures_eq (hX : IsLinkExterior L τ E φ) : E.sutures = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    have h : E.sign x = 0 := hx.2
    rw [hX.sign_eq] at h
    exact two_ne_zero h

end IsLinkExterior

end FloerLinks.Detection

end
