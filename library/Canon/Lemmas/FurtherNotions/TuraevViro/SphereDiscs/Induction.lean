import Canon.Lemmas.CombinatorialMap.VertexReduction
import Canon.Lemmas.FurtherNotions.TuraevViro.SphereDiscs.Basic

/-!
# Reducing the sphere with discs by moves

A property of decompositions of the sphere with discs that does not change when an edge between
ordinary 2-cells or a vertex of valency two is erased holds of all of them, if it holds when every
disc has one side and there is one ordinary 2-cell.

A vertex of a disc next to its first side gives its other edges away one by one: such an edge is cut
by a new vertex, this is joined to the start of the first side by a new edge, and the half of the
old edge is erased. Then the vertex has valency two and is erased. When every disc has one side,
edges between different ordinary 2-cells are cut by a new vertex, and one half is erased.

## Main definitions

* `FurtherNotions.SphereDiscs.IsInvariant`: the properties in question.

## Main results

* `FurtherNotions.SphereDiscs.IsInvariant.induction`: the induction principle.
-/

universe u

namespace FurtherNotions.SphereDiscs

open CombinatorialMapB Equiv

variable {J : Type*} {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {m : J → D} {m' : J → D'}
  {ι : D' → D} {d : D}

/-- A property of decompositions of the sphere with discs that the moves do not change. -/
structure IsInvariant
    (P : ∀ {D V E F : Type u} [Finite D], CombinatorialMapB D V E F → (J → D) → Prop) : Prop where
  edge : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {m : J → D} {m' : J → D'}
    {ι : D' → D} {d : D}, M.IsEdgeErasure M' ι d → IsDiscSphere M m → ¬ IsSide M m d →
      ¬ IsSide M m (M.flip d) → (∀ j, ι (m' j) = m j) → (P M m ↔ P M' m')
  vertex : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {m : J → D} {m' : J → D'}
    {ι : D' → D} {d : D}, M.IsVertexErasure M' ι d → IsDiscSphere M m → (∀ j, ι (m' j) = m j) →
      (P M m ↔ P M' m')

/-- The side of a disc before its first side, when that is another one. In an `IsDiscSphere`, where
a disc passes no vertex twice, it is the only side of the disc that ends where the first side
starts. -/
structure IsLast (M : CombinatorialMapB D V E F) (m : J → D) (j : J) (w : D) : Prop where
  ne : w ≠ m j
  face_eq : M.face w = M.face (m j)
  vert_flip : M.vert (M.flip w) = M.vert (m j)

/-- A disc with a second side has a last one. -/
theorem exists_isLast {z : D} {j : J} (hz : M.face z = M.face (m j)) (hne : z ≠ m j) :
    ∃ w, IsLast M m j w := by
  refine ⟨M.flip (M.rot (m j)), fun e => hne ?_, (M.face_flip_eq _).trans
    (congrArg M.face (M.rot.symm_apply_apply _)), by
    rw [M.flip_flip, M.vert_rot_eq]⟩
  have hfix : (M.rot⁻¹ * M.flip) (m j) = m j := by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, ← e, M.flip_flip, e]
  exact (((M.face_eq_iff _ _).1 hz.symm).eq_of_left hfix).symm

/-- An edge between ordinary 2-cells can be cut by a new vertex. -/
theorem exists_cut (M : CombinatorialMapB D V E F) (m : J → D) {c : D} (h₁ : ¬ IsSide M m c)
    (h₂ : ¬ IsSide M m (M.flip c)) :
    ∃ (V₁ E₁ F₁ : Type u) (M₁ : CombinatorialMapB (D ⊕ Bool) V₁ E₁ F₁),
      M₁.IsVertexErasure M Sum.inl (Sum.inr false) ∧ M₁.flip (Sum.inl c) = Sum.inr true ∧
        Keeps M₁ (fun j => Sum.inl (m j)) M m Sum.inl ∧
        ∀ z, IsSide M₁ (fun j => Sum.inl (m j)) z → ∃ x, Sum.inl x = z := by
  obtain ⟨V₁, E₁, F₁, M₁, h, hc⟩ := M.exists_isVertexErasure_inl c
  have hk : Keeps M₁ (fun j => Sum.inl (m j)) M m Sum.inl :=
    keeps_of_isVertexErasure h fun _ => rfl
  refine ⟨V₁, E₁, F₁, M₁, h, hc, hk, ?_⟩
  have hf : M₁.flip (Sum.inr true) = Sum.inl c := by rw [← hc, M₁.flip_flip]
  rintro (x | (_ | _)) hz
  · exact ⟨x, rfl⟩
  · refine absurd ?_ h₁
    rw [hk.isSide_iff, ← hf, ← h.rot_inr_false]
    obtain ⟨j, hj⟩ := hz
    exact ⟨j, h.face_flip_right.trans hj⟩
  · refine absurd ?_ h₂
    rw [hk.isSide_flip_iff, hc]
    exact hz

variable {P : ∀ {D V E F : Type u} [Finite D], CombinatorialMapB D V E F → (J → D) → Prop}

/-- **An edge leaves the last vertex of a disc.** -/
theorem IsInvariant.exists_slide (hP : IsInvariant P) (h : IsDiscSphere M m) {j : J} {w : D}
    (hw : IsLast M m j w) (hrr : M.rot (M.rot w) ≠ w) :
    ∃ (D' V' E' F' : Type u) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F') (m' : J → D')
      (w' : D'), IsDiscSphere M' m' ∧ IsLast M' m' j w' ∧
        {z | IsSide M' m' z}.ncard = {z | IsSide M m z}.ncard ∧
        {z | M'.vert z = M'.vert w'}.ncard < {z | M.vert z = M.vert w}.ncard ∧
        (P M' m' → P M m) := by
  classical
  set c := M.rot.symm w with hc
  have hrc : M.rot c = w := M.rot.apply_symm_apply w
  have hws : IsSide M m w := ⟨j, hw.face_eq⟩
  have hvc : M.vert c = M.vert w := by rw [← hrc, M.vert_rot_eq]
  have hcw : c ≠ w := fun e => hrr (by rw [e] at hrc; rw [hrc, hrc])
  have hpq : M.vert (M.flip w) ≠ M.vert w := fun e => hw.ne
    (h.vert_injective _ _ hws ⟨j, rfl⟩ (by rw [← e, hw.vert_flip]))
  have hc₁ : ¬ IsSide M m c := fun k => hcw (h.vert_injective _ _ k hws hvc)
  have hc₂ : ¬ IsSide M m (M.flip c) := fun ⟨i, hi⟩ => by
    rw [M.face_flip_eq] at hi
    have hv : M.vert (M.rot.symm c) = M.vert w := by
      rw [← hvc, ← M.vert_rot_eq (M.rot.symm c), apply_symm_apply]
    have e := h.vert_injective _ w ⟨i, hi⟩ hws hv
    rw [symm_apply_eq] at e
    exact hrr (by rw [← e, hrc])
  have hne₁ : M.flip w ≠ c := fun e => hpq (by rw [e, hvc])
  have hne₂ : M.flip w ≠ M.flip c := fun e => hcw (M.flip.injective e).symm
  -- the edge of `c` is cut
  obtain ⟨V₁, E₁, F₁, M₁, h1, hfc, k1, hs1⟩ := exists_cut M m hc₁ hc₂
  have hM₁ : IsDiscSphere M₁ (fun j => Sum.inl (m j)) := (k1.isDiscSphere_iff hs1).2 h
  have hr : M₁.rot (Sum.inr true) = Sum.inr false := by rw [← h1.rot_inr_false, h1.rot_rot]
  have hft : M₁.flip (Sum.inr true) = Sum.inl c := by rw [← hfc, M₁.flip_flip]
  have hff : M₁.flip (Sum.inr false) = Sum.inl (M.flip c) := by
    obtain ⟨x, hx⟩ := h1.exists_eq_flip
    have e := h1.flip_apply_flip x hx
    rw [h1.rot_inr_false, hft] at e
    rw [← hx, ← Sum.inl_injective e, M.flip_flip]
  have hfw : M₁.flip (Sum.inl (M.flip w)) = Sum.inl w := by
    rw [← h1.flip_apply, M.flip_flip]
    · rw [hff]
      exact fun e => hne₂ (Sum.inl_injective e)
    · rw [h1.rot_inr_false, hft]
      exact fun e => hne₁ (Sum.inl_injective e)
  -- the new vertex is joined to the start of the first side
  set x : D ⊕ Bool := Sum.inl (M.flip w) with hx
  set y : D ⊕ Bool := Sum.inr false with hy
  have hφx : (M₁.rot⁻¹ * M₁.flip) x = Sum.inl c := by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hfw, ← h1.rot_apply, hrc]
  have hφc : (M₁.rot⁻¹ * M₁.flip) (Sum.inl c) = y := by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hfc, h1.rot_inr_false]
  have hfxy : M₁.face x = M₁.face y := by
    rw [M₁.face_eq_iff, ← hφc, ← hφx]
    exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  have hvxy : M₁.vert x ≠ M₁.vert y := h1.vert_apply_ne _
  have hxy : x ≠ y := fun e => hvxy (by rw [e])
  have h2 := M₁.chordMap_isEdgeErasure hfxy hvxy
  set M₂ := M₁.chordMap x y
  have hy₁ : ¬ IsSide M₁ (fun j => Sum.inl (m j)) y := fun k => by
    obtain ⟨z, hz⟩ := hs1 _ k
    exact Sum.inl_ne_inr hz
  have hx₁ : ¬ IsSide M₁ (fun j => Sum.inl (m j)) x := fun k =>
    h.opposite _ hws ((k1.isSide_iff _).2 k)
  have hpush : ∀ z, IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) (Sum.inl z) →
      IsSide M₁ (fun j => Sum.inl (m j)) z := fun z ⟨i, hi⟩ =>
    ⟨i, (h2.face_eq_iff _ _).2 (Or.inl hi)⟩
  have hstep : ∀ z, M₂.face ((M₂.rot⁻¹ * M₂.flip) z) = M₂.face z := fun z =>
    ((M₂.face_eq_iff _ _).2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))).symm
  have hy₂ : ¬ IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) (Sum.inr false) := fun ⟨i, hi⟩ => by
    rw [← hstep, M₁.chordMap_faceStep_inr_false] at hi
    exact hy₁ (hpush y ⟨i, hi⟩)
  have hx₂ : ¬ IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) (Sum.inr true) := fun ⟨i, hi⟩ => by
    rw [← hstep, M₁.chordMap_faceStep_inr_true hxy] at hi
    exact hx₁ (hpush x ⟨i, hi⟩)
  have k2 : Keeps M₂ (fun j => Sum.inl (Sum.inl (m j))) M₁ (fun j => Sum.inl (m j)) Sum.inl :=
    keeps_of_isEdgeErasure h2 hy₂ hx₂ fun _ => rfl
  have hs2 : ∀ z, IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) z → ∃ x, Sum.inl x = z := by
    rintro (z | (_ | _)) hz
    exacts [⟨z, rfl⟩, absurd hz hy₂, absurd hz hx₂]
  have hM₂ := (k2.isDiscSphere_iff hs2).2 hM₁
  -- the half of the edge at the vertex is erased
  set a : (D ⊕ Bool) ⊕ Bool := Sum.inl (Sum.inl c) with ha
  have hfa : M₂.flip a = Sum.inl (Sum.inr true) := (h2.flip_apply _).symm.trans (congrArg _ hfc)
  have hS : Set.MapsTo (M₂.rot⁻¹ * M₂.flip) ({a, Sum.inr true, Sum.inl x} : Set _)
      {a, Sum.inr true, Sum.inl x} := by
    rintro z (rfl | rfl | rfl)
    · rw [M₁.chordMap_faceStep_inl hxy, hφc, if_neg hxy.symm, if_pos rfl]
      simp
    · rw [M₁.chordMap_faceStep_inr_true hxy]
      simp
    · rw [M₁.chordMap_faceStep_inl hxy, hφx, if_neg fun e => hne₁ (Sum.inl_injective e).symm,
        if_neg Sum.inl_ne_inr]
      simp [ha]
  have hva : M₂.vert a ≠ M₂.vert (M₂.flip a) := by
    rw [hfa, Ne, ← h2.vert_eq_iff, ← M₁.vert_rot_eq (Sum.inr true), hr]
    exact h1.vert_apply_ne c
  have hfa' : M₂.face a ≠ M₂.face (M₂.flip a) := fun e => by
    have h' := mem_of_sameCycle_of_mapsTo hS (Set.mem_insert _ _) ((M₂.face_eq_iff _ _).1 e)
    rw [hfa] at h'
    simp [a, x] at h'
  obtain ⟨D₃, V₃, E₃, F₃, _, M₃, ι, h3⟩ := M₂.exists_isEdgeErasure hva hfa'
  have ha₁ : ¬ IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) a := fun k =>
    hc₁ ((k1.isSide_iff _).2 ((k2.isSide_iff _).2 k))
  have ha₂ : ¬ IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) (M₂.flip a) := fun k => by
    rw [hfa, ← k2.isSide_iff] at k
    obtain ⟨z, hz⟩ := hs1 _ k
    exact Sum.inl_ne_inr hz
  have hs3 : ∀ z, IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) z → ∃ x, ι x = z := fun z hz =>
    h3.exists_eq (fun e => ha₁ (e ▸ hz)) fun e => ha₂ (e ▸ hz)
  choose m₃ hm₃ using fun i => hs3 (Sum.inl (Sum.inl (m i))) ⟨i, rfl⟩
  have k3 : Keeps M₂ (fun j => Sum.inl (Sum.inl (m j))) M₃ m₃ ι :=
    keeps_of_isEdgeErasure h3 ha₁ ha₂ hm₃
  have hww : IsSide M₂ (fun j => Sum.inl (Sum.inl (m j))) (Sum.inl (Sum.inl w)) :=
    (k2.isSide_iff _).1 ((k1.isSide_iff _).1 hws)
  obtain ⟨w₃, hw₃⟩ := hs3 _ hww
  refine ⟨D₃, V₃, E₃, F₃, ‹_›, M₃, m₃, w₃, k3.isDiscSphere hM₂, ⟨fun e => hw.ne ?_, ?_, ?_⟩, ?_, ?_,
    fun H => (hP.vertex h1 hM₁ fun _ => rfl).1 ((hP.edge h2 hM₂ hy₂ hx₂ fun _ => rfl).1
      ((hP.edge h3 hM₂ ha₁ ha₂ hm₃).2 H))⟩
  · have := congrArg ι e
    rw [hw₃, hm₃] at this
    exact Sum.inl_injective (Sum.inl_injective this)
  · rw [k3.face_iff, hw₃, ← k2.face_iff, ← k1.face_iff, hw.face_eq]
  · have hwf : M₁.flip (Sum.inl w) = Sum.inl (M.flip w) := by rw [← hfw, M₁.flip_flip]
    rw [k3.vert_iff, h3.flip_apply, hw₃, hm₃, ← h2.flip_apply, hwf, ← k2.vert_iff, ← k1.vert_iff,
      hw.vert_flip]
  · rw [k3.ncard_side hs3, ← k2.ncard_side hs2, ← k1.ncard_side hs1]
  · -- one dart has left the vertex
    have hsub : {z | M₂.vert z = M₂.vert (ι w₃)} ⊆
        (fun c => Sum.inl (Sum.inl c)) '' {c | M.vert c = M.vert w} := by
      intro z hz
      have hz' := vert_eq_of_chordMap_vert_eq M₁ hxy (hz.trans (congrArg M₂.vert hw₃))
      rcases z with z | (_ | _)
      · obtain ⟨b, rfl, hb⟩ := h1.exists_eq_of_vert_eq hz'
        exact ⟨b, hb, rfl⟩
      · exact absurd ((k1.vert_iff _ _).2 hz') hpq
      · exact absurd hz'.symm (h1.vert_apply_ne w)
    have haw : M₂.vert a = M₂.vert (ι w₃) := by
      rw [hw₃, ← k2.vert_iff, ← k1.vert_iff, hvc]
    rw [← Set.ncard_image_of_injective _ h3.injective]
    refine lt_of_lt_of_le (Set.ncard_lt_ncard ⟨?_, fun hsup => ?_⟩)
      ((Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (Set.toFinite _)))
    · rintro _ ⟨z, hz, rfl⟩
      exact (h3.vert_eq_iff _ _).1 hz
    · obtain ⟨z, -, hz⟩ := hsup haw
      exact h3.ne_left z hz

/-- **The last vertex of a disc is erased.** -/
theorem IsInvariant.exists_fewer_sides (hP : IsInvariant P) (h : IsDiscSphere M m) {j : J} {w : D}
    (hw : IsLast M m j w) :
    ∃ (D' V' E' F' : Type u) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F') (m' : J → D'),
      IsDiscSphere M' m' ∧ {z | IsSide M' m' z}.ncard < {z | IsSide M m z}.ncard ∧
        (P M' m' → P M m) := by
  induction hn : {z | M.vert z = M.vert w}.ncard using Nat.strong_induction_on
    generalizing D V E F with
  | _ n ih =>
  by_cases hrr : M.rot (M.rot w) = w
  · have hws : IsSide M m w := ⟨j, hw.face_eq⟩
    have hv : ∀ z, M.vert (M.rot z) = M.vert z := M.vert_rot_eq
    have hne : M.rot w ≠ w := fun e => h.opposite w hws ⟨j, by
      rw [M.face_flip_eq, show M.rot.symm w = w by rw [symm_apply_eq, e], hw.face_eq]⟩
    have hnf : M.rot w ≠ M.flip w := fun e => hw.ne
      (h.vert_injective _ _ hws ⟨j, rfl⟩ (by rw [← hv w, e, hw.vert_flip]))
    obtain ⟨D', V', E', F', _, M', ι, he⟩ := M.exists_isVertexErasure hrr hne hnf
    have hmw : ∀ i, m i ≠ w := fun i e => hw.ne (by
      have hi : i = j := h.face_injective (by
        show M.face (m i) = M.face (m j)
        rw [e, hw.face_eq])
      rw [← e, hi])
    choose m' hm' using fun i => he.exists_eq (hmw i) fun e => hmw i
      (h.vert_injective _ _ ⟨i, rfl⟩ hws (by rw [e, hv]))
    have hk := keeps_of_isVertexErasure he hm'
    exact ⟨D', V', E', F', ‹_›, M', m', hk.isDiscSphere h, hk.ncard_side_lt hws he.ne_left,
      (hP.vertex he h hm').2⟩
  · obtain ⟨D₁, V₁, E₁, F₁, _, M₁, m₁, w₁, h₁, hw₁, hs, hlt, himp⟩ := hP.exists_slide h hw hrr
    obtain ⟨D', V', E', F', _, M', m', h', hs', himp'⟩ := ih _ (hn ▸ hlt) h₁ hw₁ rfl
    exact ⟨D', V', E', F', ‹_›, M', m', h', hs ▸ hs', fun H => himp (himp' H)⟩

/-- **Two ordinary 2-cells become one.** -/
theorem IsInvariant.exists_fewer_faces (hP : IsInvariant P) (h : IsDiscSphere M m)
    (hm : ∀ z j, M.face z = M.face (m j) → z = m j) {d : D} (h₁ : ¬ IsSide M m d)
    (h₂ : ¬ IsSide M m (M.flip d)) (hne : M.face d ≠ M.face (M.flip d)) :
    ∃ (D' V' E' F' : Type u) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F') (m' : J → D'),
      IsDiscSphere M' m' ∧ (∀ z j, M'.face z = M'.face (m' j) → z = m' j) ∧
        Nat.card F' < Nat.card F ∧ (P M' m' → P M m) := by
  obtain ⟨V₁, E₁, F₁, M₁, h1, hfd, k1, hs1⟩ := exists_cut M m h₁ h₂
  have hM₁ : IsDiscSphere M₁ (fun j => Sum.inl (m j)) := (k1.isDiscSphere_iff hs1).2 h
  have hr : M₁.rot (Sum.inr true) = Sum.inr false := by rw [← h1.rot_inr_false, h1.rot_rot]
  have hv : M₁.vert (Sum.inl d) ≠ M₁.vert (M₁.flip (Sum.inl d)) := by
    rw [hfd, ← M₁.vert_rot_eq (Sum.inr true), hr]
    exact h1.vert_apply_ne d
  have hf : M₁.face (Sum.inl d) ≠ M₁.face (M₁.flip (Sum.inl d)) := fun e =>
    hne ((h1.face_eq_iff _ _).2 (e.trans (h1.face_flip_apply d).symm))
  obtain ⟨D', V', E', F', _, M', ι, h2⟩ := M₁.exists_isEdgeErasure hv hf
  have hd₁ := mt (k1.isSide_iff d).2 h₁
  have hd₂ := mt (k1.isSide_flip_iff d).2 h₂
  choose m' hm' using fun i => h2.exists_eq (y := Sum.inl (m i))
    (fun e => hd₁ ⟨i, congrArg M₁.face e.symm⟩) fun e => hd₂ ⟨i, congrArg M₁.face e.symm⟩
  have k2 := keeps_of_isEdgeErasure h2 hd₁ hd₂ hm'
  refine ⟨D', V', E', F', ‹_›, M', m', k2.isDiscSphere hM₁, fun z j e => ?_, ?_,
    fun H => (hP.vertex h1 hM₁ fun _ => rfl).1 ((hP.edge h2 hM₁ hd₁ hd₂ hm').2 H)⟩
  · rw [k2.face_iff] at e
    obtain ⟨x, hx⟩ := hs1 _ ⟨j, e⟩
    refine k2.injective ?_
    rw [hm', ← hx, hm x j ((k1.face_iff _ _).2 (by rw [hx, e]))]
  · have := h1.card_face
    have := h2.card_face
    omega

/-- When every disc has one side and no edge separates two ordinary 2-cells, there is one ordinary
2-cell. -/
theorem face_eq_of_not_isSide (h : IsDiscSphere M m) (hm : ∀ z j, M.face z = M.face (m j) → z = m j)
    (hf : ∀ d, ¬ IsSide M m d → ¬ IsSide M m (M.flip d) → M.face d = M.face (M.flip d)) {z z' : D}
    (hz : ¬ IsSide M m z) (hz' : ¬ IsSide M m z') : M.face z = M.face z' := by
  classical
  let g : D → F := fun z => if IsSide M m z then M.face (M.flip z) else M.face z
  have hflip : ∀ x, g (M.flip x) = g x := fun x => by
    by_cases hx : IsSide M m x
    · simp only [g, if_pos hx, if_neg (h.opposite x hx)]
    by_cases hx' : IsSide M m (M.flip x)
    · simp only [g, if_neg hx, if_pos hx', M.flip_flip]
    · simp only [g, if_neg hx, if_neg hx', hf x hx hx']
  have hrot : ∀ x, g (M.rot x) = g x := fun x => by
    have e : M.face (M.flip (M.rot x)) = M.face x := by rw [M.face_flip_eq, symm_apply_apply]
    by_cases hx : IsSide M m x
    · obtain ⟨j, hj⟩ := hx
      rw [← M.flip_flip (M.rot x), hm _ j (e.trans hj), ← hm x j hj, hflip]
    · have hx' : ¬ IsSide M m (M.flip (M.rot x)) := fun ⟨j, hj⟩ => hx ⟨j, e ▸ hj⟩
      rw [← hflip (M.rot x)]
      simp only [g, if_neg hx, if_neg hx', e]
  obtain ⟨s, hs, hsz⟩ := h.hasGenus.2.1 z z'
  have := eq_of_component_eq (M := M) g hrot hflip (x := z) (y := z')
    (Quotient.sound' ⟨⟨s⁻¹, inv_mem hs⟩, by rw [← hsz]; exact s.symm_apply_apply z⟩)
  simpa only [g, if_neg hz, if_neg hz'] using this

/-- **Reduction of the sphere with discs.** A property that the moves do not change holds of all
decompositions of the sphere with discs when it holds of those with one ordinary 2-cell in which
every disc has one side. -/
theorem IsInvariant.induction (hP : IsInvariant P)
    (hbase : ∀ {D V E F : Type u} [Finite D] {M : CombinatorialMapB D V E F} {m : J → D},
      IsDiscSphere M m → (∀ z j, M.face z = M.face (m j) → z = m j) →
      (∀ z z', ¬ IsSide M m z → ¬ IsSide M m z' → M.face z = M.face z') → P M m)
    (h : IsDiscSphere M m) : P M m := by
  induction hn : {z | IsSide M m z}.ncard using Nat.strong_induction_on generalizing D V E F with
  | _ n ih =>
  by_cases hm : ∀ z j, M.face z = M.face (m j) → z = m j
  swap
  · push Not at hm
    obtain ⟨z, j, hz, hne⟩ := hm
    obtain ⟨w, hw⟩ := exists_isLast hz hne
    obtain ⟨D', V', E', F', _, M', m', h', hlt, himp⟩ := hP.exists_fewer_sides h hw
    exact himp (ih _ (hn ▸ hlt) h' rfl)
  clear ih hn
  induction hn : Nat.card F using Nat.strong_induction_on generalizing D V E F with
  | _ n ih =>
  by_cases hf : ∀ d, ¬ IsSide M m d → ¬ IsSide M m (M.flip d) → M.face d = M.face (M.flip d)
  · exact hbase h hm fun z z' => face_eq_of_not_isSide h hm hf
  · push Not at hf
    obtain ⟨d, h₁, h₂, hne⟩ := hf
    obtain ⟨D', V', E', F', _, M', m', h', hm', hlt, himp⟩ := hP.exists_fewer_faces h hm h₁ h₂ hne
    exact himp (ih _ (hn ▸ hlt) h' hm' rfl)

end FurtherNotions.SphereDiscs
