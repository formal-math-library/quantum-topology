/-
The validity of gluing data made of the tiles of forgotten planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileClasses
import Canon.Lemmas.Kleinian.Gluing.DomainComplement

/-!
# Gluing data from tiles

When the group of one piece is that of the symmetries and the kept reflections of a family of
planes, and its discs are the filled domains of the classes of forgotten planes, the hypotheses of
gluing data on precise invariance, boundaries and nullity hold; so does connectedness, once the
discs are Jordan discs.

## Main results

* `Kleinian.Gluing.GluingData.IsTiledBy`: the discs of a piece come from a tile.
* `Kleinian.Gluing.GluingData.IsTiledBy.precise`,
  `Kleinian.Gluing.GluingData.IsTiledBy.frontier_subset`,
  `Kleinian.Gluing.GluingData.IsTiledBy.null`: the three fields.
* `Kleinian.Gluing.GluingData.IsTiledBy.stab_eq`: the stabiliser of a disc.
-/

open Set MeasureTheory Hyperbolic
open scoped OnePoint

noncomputable section

namespace Kleinian.Gluing.GluingData

variable {I J : Type*} (𝒢 : GluingData I J) {i : I} {ι : Type*}

/-- The group and the discs of the piece `i` are those of a tile. -/
structure IsTiledBy (i : I) (P : RightAngledWalls ι)
    (π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (K : Set ι)
    (A : {j // 𝒢.piece j = i} → Set ι)
    (πA : {j // 𝒢.piece j = i} → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop where
  /-- The family is locally finite. -/
  locallyFinite : P.IsLocallyFinite
  /-- The symmetries permute the planes. -/
  permuted : P.IsPermutedBy π
  /-- They permute the kept planes. -/
  permuted_kept : (P.restrict K).IsPermutedBy π
  /-- The classes represent the forgotten planes. -/
  classes : P.IsClassFamily π K A πA
  /-- Each class has a plane. -/
  nonempty : ∀ j, (A j).Nonempty
  /-- The group. -/
  G_eq : 𝒢.G i = π ⊔ (P.restrict K).group
  /-- The discs. -/
  U_eq : ∀ j, 𝒢.U j.1 = P.filledDomain K (A j) (πA j)

variable {𝒢} {P : RightAngledWalls ι} {π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {K : Set ι} {A : {j // 𝒢.piece j = i} → Set ι}
  {πA : {j // 𝒢.piece j = i} → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

namespace IsTiledBy

variable (h : 𝒢.IsTiledBy i P π K A πA)
include h

/-- **The stabiliser of a disc** is the group of its class. -/
theorem stab_eq {j : J} (hj : 𝒢.piece j = i) :
    𝒢.stab j = P.tileStab K (A ⟨j, hj⟩) (πA ⟨j, hj⟩) := by
  ext g
  have hU := h.U_eq ⟨j, hj⟩
  rw [stab, Subgroup.mem_inf, mem_setStabiliser, hj, h.G_eq, hU]
  refine ⟨fun ⟨hg, hgU⟩ => ?_, fun hg =>
    ⟨(h.classes.isForgottenClass _).tileStab_le hg,
      RightAngledWalls.sphereMap_image_filledDomain hg⟩⟩
  refine (h.classes.isForgottenClass _).mem_tileStab_of_filled h.locallyFinite h.permuted
    h.permuted_kept hg ?_
  obtain ⟨i', hi'⟩ := h.nonempty ⟨j, hj⟩
  obtain ⟨x, hx⟩ := (P.wall i').nonempty_cap P.base
  rw [hgU, inter_self]
  exact ⟨x, RightAngledWalls.tileDomain_subset_filledDomain
    (RightAngledWalls.caps_subset_tileDomain (mem_iUnion₂.2 ⟨i', hi', hx⟩))⟩

/-- **Translates of discs are equal or disjoint**, and equal only for one disc. -/
theorem precise {j k : J} (hj : 𝒢.piece j = i) (hjk : 𝒢.piece j = 𝒢.piece k)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ 𝒢.G (𝒢.piece j))
    (hne : (sphereMap g '' 𝒢.U j ∩ 𝒢.U k).Nonempty) : j = k ∧ g ∈ 𝒢.stab j := by
  have hk : 𝒢.piece k = i := hjk ▸ hj
  rw [h.U_eq ⟨j, hj⟩, h.U_eq ⟨k, hk⟩] at hne
  rw [hj, h.G_eq] at hg
  obtain ⟨e, hst⟩ :=
    h.classes.eq_and_mem_tileStab h.locallyFinite h.permuted h.permuted_kept hg hne
  exact ⟨congrArg Subtype.val e, by rwa [h.stab_eq hj]⟩

/-- **The boundaries of the discs lie outside the domain.** -/
theorem frontier_subset {j : J} (hj : 𝒢.piece j = i) :
    frontier (𝒢.U j) ⊆ (𝒢.domain (𝒢.piece j))ᶜ := by
  intro x hx hdom
  simp only [domain, mem_iUnion] at hdom
  obtain ⟨k, hk, g, hg, hxg⟩ := hdom
  rw [h.U_eq ⟨k, hk.trans hj⟩] at hxg
  rw [h.U_eq ⟨j, hj⟩] at hx
  rw [hj, h.G_eq] at hg
  exact (h.classes.disjoint_frontier h.locallyFinite h.permuted h.permuted_kept _ _
    hg).notMem_of_mem_left hx hxg

/-- **The rest of the sphere is null**, if almost every point at infinity is conical for the
group of all planes. -/
theorem null (hc : ∀ᵐ z : ℂ, Kleinian.IsConical ((π ⊔ P.group).comap moebius) z) {j : J}
    (hj : 𝒢.piece j = i) : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' (𝒢.domain i)ᶜ) = 0 := by
  refine measure_mono_null (preimage_mono ?_)
    (h.classes.volume_preimage_compl_eq_zero h.locallyFinite h.permuted h.permuted_kept hc
      (h.nonempty ⟨j, hj⟩))
  intro x hx k g hg hxg
  refine hx ?_
  simp only [domain, mem_iUnion]
  exact ⟨k, k.2, g, h.G_eq ▸ hg, h.U_eq k ▸ hxg⟩

end IsTiledBy

end Kleinian.Gluing.GluingData
