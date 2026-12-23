import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.RootCover
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The deck transformation and lifted maps

The deck transformation of a double cover in a closed four-manifold is a positive local
diffeomorphism, and it commutes with the lifted maps.

## Main definitions

* `HandleCalculus.Gompf.RootCover.flip`: the deck transformation as a map of the closed manifold.
* `HandleCalculus.Gompf.RootCover.Lift.deck`: its restriction to the part over a part of the cover.

## Main results

* `HandleCalculus.Gompf.RootCover.isLocalDiffeomorphAt_flip`,
  `HandleCalculus.Gompf.RootCover.preservesAt_flip`: it is a positive local diffeomorphism.
* `HandleCalculus.Gompf.RootCover.Lift.map_flip`: it commutes with lifted maps.
-/

open Set Topology Filter
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf.RootCover

variable {M Z : ClosedFour} (c : RootCover M Z)

open Classical in
/-- **The deck transformation** on the closed manifold: the identity off the cover. -/
def flip (z : Z.carrier) : Z.carrier :=
  if hz : z ∈ c.liftSet univ then c.deck univ ⟨z, hz⟩ else z

variable {c}

/-- The deck transformation in coordinates. -/
theorem flip_incl (q : {q : M.carrier × Circle // q.1 ∈ c.base ∧ q.2 ^ 2 = c.value q.1}) :
    ∃ h, c.flip (c.incl q) = c.incl ⟨(q.1.1, -q.1.2), h⟩ := by
  have h1 : c.incl q ∈ c.liftSet univ := c.incl_mem_liftSet.2 trivial
  have h2 : c.coords univ ⟨_, h1⟩ = q := c.isOpenEmbedding_incl.injective (c.incl_coords univ _)
  refine ⟨⟨q.2.1, (neg_sq _).trans q.2.2⟩, (dif_pos h1).trans (congrArg c.incl (Subtype.ext ?_))⟩
  exact congrArg (fun q => (q.1.1, -q.1.2)) h2

/-- The deck transformation of a part of the cover is a restriction. -/
theorem flip_eq_deck {A : Set M.carrier} (z : c.liftSet A) : c.flip z = c.deck A z := by
  obtain ⟨h, e⟩ := flip_incl (c.coords A z)
  rw [c.incl_coords A z] at e
  exact e

/-- The deck transformation is the identity off the cover. -/
theorem flip_of_notMem {z : Z.carrier} (hz : z ∉ range c.incl) : c.flip z = z :=
  dif_neg fun h => hz (image_subset_range _ _ h)

/-- The deck transformation is an involution. -/
theorem flip_flip (z : Z.carrier) : c.flip (c.flip z) = z := by
  by_cases hz : z ∈ range c.incl
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨h, e⟩ := flip_incl q
    obtain ⟨h', e'⟩ := flip_incl ⟨(q.1.1, -q.1.2), h⟩
    rw [e, e']
    exact congrArg c.incl (Subtype.ext (Prod.ext rfl (neg_neg _)))
  · rw [flip_of_notMem hz, flip_of_notMem hz]

/-- The deck transformation keeps the projection. -/
theorem proj_flip (z : Z.carrier) : c.proj (c.flip z) = c.proj z := by
  by_cases hz : z ∈ range c.incl
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨h, e⟩ := flip_incl q
    rw [e, c.proj_incl, c.proj_incl]
  · rw [flip_of_notMem hz]

/-- The deck transformation keeps the part of the cover over a set. -/
theorem flip_mem_liftSet {A : Set M.carrier} {z : Z.carrier} :
    c.flip z ∈ c.liftSet A ↔ z ∈ c.liftSet A := by
  by_cases hz : z ∈ range c.incl
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨h, e⟩ := flip_incl q
    rw [e, c.incl_mem_liftSet, c.incl_mem_liftSet]
  · rw [flip_of_notMem hz]

/-- The deck transformation is continuous on the cover. -/
theorem continuousAt_flip {z : Z.carrier} (hz : z ∈ range c.incl) : ContinuousAt c.flip z := by
  obtain ⟨q, rfl⟩ := hz
  refine c.isOpenEmbedding_incl.continuousAt_iff.1 ?_
  have h : Continuous fun q : {q : M.carrier × Circle // q.1 ∈ c.base ∧ q.2 ^ 2 = c.value q.1} =>
      c.incl ⟨(q.1.1, -q.1.2), q.2.1, (neg_sq _).trans q.2.2⟩ :=
    c.isOpenEmbedding_incl.continuous.comp (by fun_prop)
  exact (h.congr fun q => (flip_incl q).2.symm).continuousAt

/-- **The deck transformation is a local diffeomorphism** of the cover. -/
theorem isLocalDiffeomorphAt_flip {z : Z.carrier} (hz : z ∈ range c.incl) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ c.flip z := by
  refine .of_comp_left (I₃ := 𝓡∂ 4) (q := c.proj) (continuousAt_flip hz) ?_ ?_
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨h, e⟩ := flip_incl q
    exact e ▸ c.isLocalDiffeomorphAt_proj _
  · rw [show c.proj ∘ c.flip = c.proj from funext proj_flip]
    obtain ⟨q, rfl⟩ := hz
    exact c.isLocalDiffeomorphAt_proj q

/-- The deck transformation keeps the orientation. -/
theorem preservesAt_flip {z : Z.carrier} (hz : z ∈ range c.incl) :
    Z.orientation.PreservesAt Z.orientation c.flip z := by
  have h1 := isLocalDiffeomorphAt_flip hz
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨h, e⟩ := flip_incl q
  refine .of_comp_left (g := c.proj) (e ▸ c.preservesAt_proj _) ?_
    ((e ▸ c.isLocalDiffeomorphAt_proj _ : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ c.proj
      (c.flip (c.incl q))).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  rw [show c.proj ∘ c.flip = c.proj from funext proj_flip]
  exact c.preservesAt_proj q

namespace Lift

variable {f : M.carrier → M.carrier} (L : c.Lift f)

/-- **The deck transformation commutes with lifted maps.** -/
theorem map_flip (z : Z.carrier) : L.map (c.flip z) = c.flip (L.map z) := by
  by_cases hz : z ∈ range c.incl
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨h, e⟩ := flip_incl q
    obtain ⟨h1, e1⟩ := L.map_incl q
    obtain ⟨h2, e2⟩ := L.map_incl ⟨(q.1.1, -q.1.2), h⟩
    obtain ⟨h3, e3⟩ := flip_incl ⟨(f q.1.1, L.factor q.1.1 * q.1.2), h1⟩
    rw [e, e1, e2, e3]
    exact congrArg c.incl (Subtype.ext (Prod.ext rfl (mul_neg _ _)))
  · rw [flip_of_notMem hz, L.map_eq z hz, flip_of_notMem hz]

/-- The deck transformation keeps the part over a part of the cover. -/
theorem flip_mem_preimage {A : Set M.carrier} {z : Z.carrier} (hz : z ∈ L.map ⁻¹' c.liftSet A) :
    c.flip z ∈ L.map ⁻¹' c.liftSet A := by
  rw [mem_preimage, L.map_flip]
  exact flip_mem_liftSet.2 hz

/-- The deck transformation of the part over a part of the cover. -/
def deck (A : Set M.carrier) : C(L.map ⁻¹' c.liftSet A, L.map ⁻¹' c.liftSet A) :=
  ⟨fun z => ⟨c.flip z, L.flip_mem_preimage z.2⟩, Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun z =>
      (continuousAt_flip (image_subset_range _ _ ((L.preimage_liftSet A).subset z.2))).comp
        continuous_subtype_val.continuousAt) _⟩

/-- The deck transformation lies over that of the part of the cover. -/
theorem restrictPreimage_comp_deck (A : Set M.carrier) :
    (L.map.restrictPreimage (c.liftSet A)).comp (L.deck A) =
      (c.deck A).comp (L.map.restrictPreimage (c.liftSet A)) :=
  ContinuousMap.ext fun z => Subtype.ext ((L.map_flip z).trans
    (flip_eq_deck (L.map.restrictPreimage (c.liftSet A) z)))

end Lift

end HandleCalculus.Gompf.RootCover
