import Canon.Lemmas.CombinatorialMap.FaceSetInvariance

/-!
# Cell decompositions of the sphere with discs

Some 2-cells of a cell decomposition of the sphere are discs, given by their first sides `m j`.
The other side of a side of a disc lies in an ordinary 2-cell, and no vertex starts two sides of
discs. Erasing or inserting edges between ordinary 2-cells and vertices of valency two keeps this.

## Main definitions

* `FurtherNotions.SphereDiscs.IsSide`: the sides of the discs.
* `FurtherNotions.SphereDiscs.IsDiscSphere`: the decompositions in question.
* `FurtherNotions.SphereDiscs.Keeps`: a decomposition some of whose darts are left, with the discs.

## Main results

* `FurtherNotions.SphereDiscs.keeps_of_isEdgeErasure`, `keeps_of_isVertexErasure`: the two moves.
* `FurtherNotions.SphereDiscs.Keeps.isDiscSphere`, `Keeps.isDiscSphere_iff`: they keep the discs.
-/

universe u

namespace FurtherNotions.SphereDiscs

open CombinatorialMapB

variable {J : Type*} {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {m : J → D} {m' : J → D'}
  {ι : D' → D} {d : D}

/-- A side of one of the discs with the first sides `m j`. -/
def IsSide (M : CombinatorialMapB D V E F) (m : J → D) (z : D) : Prop :=
  ∃ j, M.face z = M.face (m j)

/-- A cell decomposition of the sphere in which the 2-cells of the darts `m j` are discs: they are
different, behind a side of a disc lies no disc, and no vertex starts two sides of discs. -/
structure IsDiscSphere (M : CombinatorialMapB D V E F) (m : J → D) : Prop where
  hasGenus : M.HasGenus 0
  face_injective : Function.Injective fun j => M.face (m j)
  opposite : ∀ z, IsSide M m z → ¬ IsSide M m (M.flip z)
  vert_injective : ∀ z z', IsSide M m z → IsSide M m z' → M.vert z = M.vert z' → z = z'

/-- A decomposition `M'` of the same surface that has some of the darts of `M`, among them the
first sides of the discs, at the vertices and on the sides of the discs where they were. -/
structure Keeps (M : CombinatorialMapB D V E F) (m : J → D) (M' : CombinatorialMapB D' V' E' F')
    (m' : J → D') (ι : D' → D) : Prop where
  hasGenus_iff : M.HasGenus 0 ↔ M'.HasGenus 0
  injective : Function.Injective ι
  apply_eq : ∀ j, ι (m' j) = m j
  vert_iff : ∀ x y, M'.vert x = M'.vert y ↔ M.vert (ι x) = M.vert (ι y)
  face_iff : ∀ x j, M'.face x = M'.face (m' j) ↔ M.face (ι x) = M.face (m j)
  face_flip_iff : ∀ x j, M'.face (M'.flip x) = M'.face (m' j) ↔ M.face (M.flip (ι x)) = M.face (m j)

/-- Erasing an edge between two ordinary 2-cells keeps the discs. -/
theorem keeps_of_isEdgeErasure (he : M.IsEdgeErasure M' ι d) (h₁ : ¬ IsSide M m d)
    (h₂ : ¬ IsSide M m (M.flip d)) (hm : ∀ j, ι (m' j) = m j) : Keeps M m M' m' ι := by
  have hface : ∀ x j, M'.face x = M'.face (m' j) ↔ M.face (ι x) = M.face (m j) := fun x j => by
    rw [he.face_eq_iff, hm]
    exact ⟨fun h => h.resolve_right fun k => k.2.elim (fun e => h₁ ⟨j, e⟩) fun e => h₂ ⟨j, e⟩,
      Or.inl⟩
  refine ⟨?_, he.injective, hm, he.vert_eq_iff, hface, fun x j => by rw [hface, he.flip_apply]⟩
  obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
  simp only [HasGenus, ← and_assoc, connected_iff_of_component M M' ι σ hσ,
    he.card_sub_card_add_card]

/-- Erasing a vertex of valency two keeps the discs when it keeps their first sides. -/
theorem keeps_of_isVertexErasure (he : M.IsVertexErasure M' ι d) (hm : ∀ j, ι (m' j) = m j) :
    Keeps M m M' m' ι := by
  have hface : ∀ x j, M'.face x = M'.face (m' j) ↔ M.face (ι x) = M.face (m j) := fun x j => by
    rw [he.face_eq_iff, hm]
  refine ⟨?_, he.injective, hm, he.vert_eq_iff, hface, fun x j => by
    rw [hface, he.face_flip_apply]⟩
  obtain ⟨σ, hσ⟩ := he.exists_componentEquiv
  simp only [HasGenus, ← and_assoc, connected_iff_of_component M M' ι σ hσ,
    he.card_sub_card_add_card]

namespace Keeps

/-- The sides of the discs among the darts that are left. -/
theorem isSide_iff (h : Keeps M m M' m' ι) (x : D') : IsSide M' m' x ↔ IsSide M m (ι x) :=
  exists_congr fun j => h.face_iff x j

/-- The darts of `M'` behind the sides of the discs. -/
theorem isSide_flip_iff (h : Keeps M m M' m' ι) (x : D') :
    IsSide M' m' (M'.flip x) ↔ IsSide M m (M.flip (ι x)) :=
  exists_congr fun j => h.face_flip_iff x j

/-- A decomposition with fewer darts is one of the sphere with discs as well. -/
theorem isDiscSphere (h : Keeps M m M' m' ι) (hM : IsDiscSphere M m) : IsDiscSphere M' m' where
  hasGenus := h.hasGenus_iff.1 hM.hasGenus
  face_injective j j' e := hM.face_injective (by
    show M.face (m j) = M.face (m j')
    rw [← h.apply_eq j]
    exact (h.face_iff _ _).1 e)
  opposite z hz := by
    rw [h.isSide_flip_iff]
    exact hM.opposite _ ((h.isSide_iff z).1 hz)
  vert_injective z z' hz hz' hv := h.injective (hM.vert_injective _ _ ((h.isSide_iff z).1 hz)
    ((h.isSide_iff z').1 hz') ((h.vert_iff _ _).1 hv))

/-- When all sides of the discs are left, the converse holds. -/
theorem isDiscSphere_iff (h : Keeps M m M' m' ι) (hs : ∀ z, IsSide M m z → ∃ x, ι x = z) :
    IsDiscSphere M m ↔ IsDiscSphere M' m' := by
  refine ⟨h.isDiscSphere, fun hM => ⟨h.hasGenus_iff.2 hM.hasGenus, fun j j' e => ?_,
    fun z hz => ?_, fun z z' hz hz' hv => ?_⟩⟩
  · exact hM.face_injective ((h.face_iff _ _).2 (by rw [h.apply_eq]; exact e))
  · obtain ⟨x, rfl⟩ := hs z hz
    rw [← h.isSide_flip_iff]
    exact hM.opposite _ ((h.isSide_iff x).2 hz)
  · obtain ⟨x, rfl⟩ := hs z hz
    obtain ⟨x', rfl⟩ := hs z' hz'
    exact congrArg ι (hM.vert_injective _ _ ((h.isSide_iff x).2 hz) ((h.isSide_iff x').2 hz')
      ((h.vert_iff _ _).2 hv))

/-- The discs have as many sides as before when all sides are left. -/
theorem ncard_side (h : Keeps M m M' m' ι) (hs : ∀ z, IsSide M m z → ∃ x, ι x = z) :
    {x | IsSide M' m' x}.ncard = {z | IsSide M m z}.ncard := by
  rw [← Set.ncard_image_of_injective _ h.injective]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.isSide_iff x).1 hx
  · intro hz
    obtain ⟨x, rfl⟩ := hs z hz
    exact ⟨x, (h.isSide_iff x).2 hz, rfl⟩

/-- They have fewer sides when one is not left. -/
theorem ncard_side_lt (h : Keeps M m M' m' ι) {z : D} (hz : IsSide M m z) (hι : ∀ x, ι x ≠ z) :
    {x | IsSide M' m' x}.ncard < {z | IsSide M m z}.ncard := by
  rw [← Set.ncard_image_of_injective _ h.injective]
  refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h.isSide_iff x).1 hx
  · obtain ⟨x, -, hx⟩ := hsub hz
    exact hι x hx

end Keeps

end FurtherNotions.SphereDiscs
