/-
The ball without the discs of dotted circles: the notions of the proofs and the official ones.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelCorner
import Canon.Published2.DottedLink.DottedBall

/-!
# The ball without the discs of dotted circles

The proofs push discs in `ℝ³` into the unit ball of `ℝ⁴` by inverse stereographic projection, with
collars over the components of a link.  In the official notion the collar of a disc stands over the
boundary circle of the disc.  So the two agree exactly if the boundary circles make up the chosen
components, as they do for spanning discs.

## Main results

* `Published2.Links.Kirby.pushedDiscs_eq_iff`: the pushed discs.
* `Published2.Links.Kirby.dottedBall_eq_iff`: the ball without them.
* `Published2.Links.Kirby.modelBall_eq`: the ball of the standard unlink.
-/

open Set Metric Published2.DottedLink
open Canon (toSphereThree)

namespace Published2.Links.Kirby

/-- The part of the cone over a set of the 3-sphere between the radii `1 / 2` and `1`. -/
private def collar (C : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 4)) :=
  (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1 • (toSphereThree q.2).1) '' (Icc (1 / 2) 1 ×ˢ C)

variable (L : Canon.Link) (S : Finset (Fin L.numComponents))
  (Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))

/-- The copies of the discs at the radius `1 / 2`. -/
private def innerDiscs : Set (EuclideanSpace ℝ (Fin 4)) :=
  ⋃ i ∈ S, (fun z => (1 / 2 : ℝ) • (toSphereThree (Δ i z)).1) '' closedBall 0 1

private theorem pushedDiscs_eq_union :
    L.pushedDiscs S Δ = collar (⋃ i ∈ S, range (L.curve i)) ∪ innerDiscs L S Δ := by
  ext x
  constructor
  · rintro (⟨i, hi, t, s, hs, rfl⟩ | ⟨i, hi, z, hz, rfl⟩)
    · exact Or.inl ⟨(s, L.curve i t), ⟨hs, mem_iUnion₂.2 ⟨i, hi, t, rfl⟩⟩, rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, z, hz, rfl⟩)
  · rintro (⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩ | h)
    · obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hp
      exact Or.inl ⟨i, hi, t, s, hs, rfl⟩
    · obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 h
      exact Or.inr ⟨i, hi, z, hz, rfl⟩

private theorem iUnion_pushedDisc_eq_union :
    ⋃ i ∈ (S : Set (Fin L.numComponents)), pushedDisc (1 / 2) (fun z => toSphereThree (Δ i z)) =
      collar (⋃ i ∈ S, Δ i '' sphere 0 1) ∪ innerDiscs L S Δ := by
  ext x
  constructor
  · intro h
    obtain ⟨i, hi, ⟨s, z⟩, ⟨hs, hz⟩ | ⟨rfl, hz⟩, rfl⟩ := mem_iUnion₂.1 h
    · exact Or.inl ⟨(s, Δ i z), ⟨hs, mem_iUnion₂.2 ⟨i, hi, z, hz, rfl⟩⟩, rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, z, hz, rfl⟩)
  · rintro (⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩ | h)
    · obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion₂.2 ⟨i, hi, (s, z), Or.inl ⟨hs, hz⟩, rfl⟩
    · obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨i, hi, (1 / 2, z), Or.inr ⟨rfl, hz⟩, rfl⟩

private theorem norm_smul_toSphereThree {s : ℝ} (hs : 0 ≤ s) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖s • (toSphereThree p).1‖ = s := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs]

/-- The ball without a collar and the inner discs determines the set under the collar. -/
private theorem subset_of_sdiff_eq {C C' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ball 0 1 \ (collar C ∪ innerDiscs L S Δ) = ball 0 1 \ (collar C' ∪ innerDiscs L S Δ)) :
    C ⊆ C' := by
  intro c hc
  have hn := norm_smul_toSphereThree (s := 3 / 4) (by norm_num) c
  have hx : (3 / 4 : ℝ) • (toSphereThree c).1 ∈ collar C' ∪ innerDiscs L S Δ := by
    by_contra hx
    have hb : (3 / 4 : ℝ) • (toSphereThree c).1 ∈ ball 0 1 \ (collar C ∪ innerDiscs L S Δ) :=
      h ▸ ⟨mem_ball_zero_iff.2 (by rw [hn]; norm_num), hx⟩
    exact hb.2 (Or.inl ⟨(3 / 4, c), ⟨⟨by norm_num, by norm_num⟩, hc⟩, rfl⟩)
  rcases hx with ⟨⟨s, c'⟩, ⟨hs, hc'⟩, he⟩ | hx
  · have hs' : s = 3 / 4 := by
      rw [← hn, ← he, norm_smul_toSphereThree ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1)]
    subst hs'
    have := Canon.toSphereThree_injective
      (Subtype.ext (smul_right_injective _ (by norm_num : (3 / 4 : ℝ) ≠ 0) he))
    exact this ▸ hc'
  · obtain ⟨i, -, z, -, he⟩ := mem_iUnion₂.1 hx
    have := hn.symm.trans ((congrArg norm he.symm).trans
      (norm_smul_toSphereThree (s := 1 / 2) (by norm_num) (Δ i z)))
    norm_num at this

/-- The pushed discs of the proofs are the official ones exactly if the boundary circles of the
discs make up the chosen components of the link. -/
theorem pushedDiscs_eq_iff :
    L.pushedDiscs S Δ = ⋃ i ∈ (S : Set (Fin L.numComponents)),
        pushedDisc (1 / 2) (fun z => toSphereThree (Δ i z)) ↔
      ⋃ i ∈ S, range (L.curve i) = ⋃ i ∈ S, Δ i '' sphere 0 1 := by
  rw [pushedDiscs_eq_union, iUnion_pushedDisc_eq_union]
  exact ⟨fun h => (subset_of_sdiff_eq L S Δ (by rw [h])).antisymm
    (subset_of_sdiff_eq L S Δ (by rw [h])), fun h => by rw [h]⟩

/-- The ball without the pushed discs is the official dotted ball exactly if the boundary circles of
the discs make up the chosen components of the link. -/
theorem dottedBall_eq_iff :
    L.dottedBall S Δ = dottedBall (1 / 2) (S : Set (Fin L.numComponents))
        (fun i z => toSphereThree (Δ i z)) ↔
      ⋃ i ∈ S, range (L.curve i) = ⋃ i ∈ S, Δ i '' sphere 0 1 := by
  rw [Canon.Link.dottedBall, dottedBall, pushedDiscs_eq_union, iUnion_pushedDisc_eq_union]
  exact ⟨fun h => (subset_of_sdiff_eq L S Δ h).antisymm (subset_of_sdiff_eq L S Δ h.symm),
    fun h => by rw [h]⟩

/-- The ball without the flat discs of the standard unlink is an official dotted ball. -/
theorem modelBall_eq (k : ℕ) :
    Canon.DottedModel.modelBall k = dottedBall (1 / 2) (univ : Set (Fin k))
      (fun i z => toSphereThree (Canon.SampleDiscs.shiftedDisc ((i : ℕ) : ℝ) z)) := by
  have h := (dottedBall_eq_iff (Canon.Link.unlink k) Finset.univ
    fun i => Canon.SampleDiscs.shiftedDisc ((i : ℕ) : ℝ)).2
    (iUnion₂_congr fun i _ => (Canon.SampleDiscs.image_shiftedDisc_sphere i).symm)
  rw [Finset.coe_univ] at h
  exact h

end Published2.Links.Kirby
