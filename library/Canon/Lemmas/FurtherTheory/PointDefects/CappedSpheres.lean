import Canon.Lemmas.FurtherTheory.PointDefects.Balls
import Canon.Lemmas.FurtherTheory.PointDefects.Rest

/-!
# Capping a sphere in the boundary of a bordism

A piece glued to a part of the incoming end of a bordism gives a bordism in which it lies away from
both ends, and around which the given bordism is left.

* `FurtherTheory.isDecorated_capped`: the bordism with the piece glued to it.
* `FurtherTheory.exists_isInsertion_of_fill`: every morphism out of `M ⊗ S` is the rest of a bordism
  around a ball with the boundary `S`.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

section Part

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι ρ : ℕ → ℕ}

/-- The simplices of a summand, renamed, lie in the disjoint union and keep their labels. -/
theorem label_image_of_part {K T : StratifiedComplex L c} (hρ : Function.LeftInverse ρ ι)
    (hs : Sub (K.map ι) T) {t : Finset ℕ} (ht : t ∈ K.faces) :
    t.image ι ∈ T.faces ∧ T.label (t.image ι) = K.label t := by
  have hι := hρ.injective.injOn (s := K.vertices)
  have h := (mem_faces_map hι).2 ⟨t, ht, rfl⟩
  exact ⟨hs.mem_faces h,
    (hs.label_eq _ h).trans (label_map_image hι (subset_vertexFinset ht))⟩

/-- A cone over the link of a vertex in a disjoint union is one over its link in the summand. -/
theorem equivalentRel_of_part {K T X : StratifiedComplex L (c + 1)} {m : ℕ → ℕ}
    (hρ : Function.LeftInverse ρ ι) (hs : Sub (K.map ι) T) {v : ℕ} (hv : v ∈ K.vertices)
    (hl : T.link (ι v) = (K.map ι).link (ι v)) {κ : ℤˣ}
    (h : EquivalentRel (T.link (ι v)).faces (X, m) (T.endCone (ι v) κ, (· + 1))) :
    EquivalentRel (K.link v).faces (X, m ∘ ι) (K.endCone v κ, (· + 1)) := by
  have hι := hρ.injective.injOn (s := K.vertices)
  have hmem : ι v ∈ (K.map ι).vertices := (vertices_map hι).ge ⟨v, hv, rfl⟩
  have hinj : Set.InjOn ρ (ι '' K.vertices) := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    rw [hρ, hρ] at h
    rw [h]
  rw [hl, endCone_of_sub hs hmem hl] at h
  have h' := h.transport (f := ρ) (g := id) (m' := m ∘ ι) (vertices_map hι ▸ hinj) hmem
    (Set.injOn_id _) fun w hw => by
      obtain ⟨a, -, rfl⟩ := (vertices_map hι).subset hw
      simp [hρ a]
  rwa [map_map hι hinj, show ρ ∘ ι = id from hρ.comp_eq_id, map_id, map_id, hρ v] at h'

end Part

section Capped

variable {n : ℕ} {D : DefectData.{u} n} {M N S : DefectObj D}

/-- The vertices of the first summand of a disjoint union are read back by halving. -/
theorem leftInverse_two_mul : Function.LeftInverse (· / 2) (2 * ·) := fun v => by
  simp

/-- The vertices of the second summand of a disjoint union are read back by halving. -/
theorem leftInverse_two_mul_add_one : Function.LeftInverse (· / 2) (2 * · + 1) := fun v => by
  show (2 * v + 1) / 2 = v
  omega

/-- A piece glued to a part of the incoming end of a bordism meets it along that part. -/
theorem meetAlong_capped {V : DefectBordism (M.tensor S) N}
    {B : DefectBordism (DefectObj.empty D) S} {f : ℕ → ℕ} (hf : Set.InjOn f B.complex.vertices)
    (hmid : ∀ v ∈ S.complex.vertices, f (B.outMap v) = V.inMap (2 * v + 1))
    (hcap : ∀ s ∈ V.complex.faces, s ∈ (B.complex.map f).faces →
      ∃ t ∈ S.complex.faces, t.image (f ∘ B.outMap) = s) :
    MeetAlong V.complex (B.complex.map f) S.complex.faces (f ∘ B.outMap) := by
  have hout : ∀ t ∈ S.complex.faces, t.image B.outMap ∈ B.complex.faces := fun t ht =>
    Prebordism.image_out_mem_faces B.hasEnds ht
  refine Prebordism.meetAlong_of_end fun s hsV hsB => ?_
  obtain ⟨t, ht, rfl⟩ := hcap s hsV hsB
  refine ⟨t, ht, rfl, hf.comp (B.injOn_out.mono (coe_subset_vertices ht)) fun v hv =>
    mem_vertices_of_mem (hout t ht) (mem_image_of_mem _ hv), ?_, ?_⟩
  · obtain ⟨h, h'⟩ := label_image_of_part leftInverse_two_mul_add_one
      (Sub.union_right_of_disjoint (disjoint_map_two M.complex S.complex)) ht
    rw [← h']
    refine Eq.trans ?_ (V.label_in _ h)
    rw [image_image]
    exact congrArg _ (image_congr fun v hv => hmid v (mem_vertices_of_mem ht hv))
  · rw [← image_image, label_map_image hf (subset_vertexFinset (hout t ht))]
    exact B.label_out t ht

/-- A decorated bordism with a piece glued to a part of its incoming end is a decorated bordism. -/
theorem isDecorated_capped {V : DefectBordism (M.tensor S) N}
    {B : DefectBordism (DefectObj.empty D) S} {f : ℕ → ℕ} (hf : Set.InjOn f B.complex.vertices)
    (hmid : ∀ v ∈ S.complex.vertices, f (B.outMap v) = V.inMap (2 * v + 1))
    (hcap : ∀ s ∈ V.complex.faces, s ∈ (B.complex.map f).faces →
      ∃ t ∈ S.complex.faces, t.image (f ∘ B.outMap) = s) :
    (Prebordism.mk (V.complex.union (B.complex.map f)) (fun v => V.inMap (2 * v)) V.outMap :
      Prebordism M N).IsDecorated := by
  have hV := V.hasEnds
  have hB := B.hasEnds
  have s₁ : Sub (M.complex.map (2 * ·)) (M.tensor S).complex := Sub.union_left _ _
  have s₂ : Sub (S.complex.map (2 * · + 1)) (M.tensor S).complex :=
    Sub.union_right_of_disjoint (disjoint_map_two _ _)
  have m₁ : ∀ v ∈ M.complex.vertices, 2 * v ∈ (M.tensor S).complex.vertices := fun v hv =>
    s₁.mem_faces ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩)
  have m₂ : ∀ v ∈ S.complex.vertices, 2 * v + 1 ∈ (M.tensor S).complex.vertices := fun v hv =>
    s₂.mem_faces ((vertices_map (injOn_two_mul_add_one _)).ge ⟨v, hv, rfl⟩)
  have hoV : ∀ v ∈ S.complex.vertices, B.outMap v ∈ B.complex.vertices := fun v hv =>
    Prebordism.outMap_mem_vertices hB hv
  have hg : Set.InjOn (f ∘ B.outMap) S.complex.vertices := hf.comp B.injOn_out hoV
  have meet := meetAlong_capped hf hmid hcap
  have sA : Sub V.complex (V.complex.union (B.complex.map f)) := Sub.union_left _ _
  have sB : Sub (B.complex.map f) (V.complex.union (B.complex.map f)) :=
    Sub.union_right meet.label_eq meet.orient_eq
  -- a common vertex is one of the capped part
  have hcom : ∀ u ∈ V.complex.vertices, u ∈ (B.complex.map f).vertices →
      ∃ v ∈ S.complex.vertices, V.inMap (2 * v + 1) = u := fun u hu hu' => by
    obtain ⟨t, ht, hts⟩ := hcap {u} hu hu'
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces ht
    have hvS := mem_vertices_of_mem ht hv
    exact ⟨v, hvS, (hmid v hvS).symm.trans
      (mem_singleton.1 (hts ▸ mem_image_of_mem (f ∘ B.outMap) hv))⟩
  have nM : ∀ v ∈ M.complex.vertices, V.inMap (2 * v) ∉ (B.complex.map f).vertices :=
    fun v hv h => by
      obtain ⟨w, hw, he⟩ := hcom _ (Prebordism.inMap_mem_vertices hV (m₁ v hv)) h
      have := V.injOn_in (m₂ w hw) (m₁ v hv) he
      omega
  have nN : ∀ v ∈ N.complex.vertices, V.outMap v ∉ (B.complex.map f).vertices :=
    fun v hv h => by
      obtain ⟨w, hw, he⟩ := hcom _ (Prebordism.outMap_mem_vertices hV hv) h
      exact Set.disjoint_left.1 V.disjoint_ends ⟨_, m₂ w hw, he⟩ ⟨v, hv, rfl⟩
  have interface : ∀ v ∈ S.complex.vertices, IsModelledAt D.adjacency
      (V.complex.union (B.complex.map f)) (V.inMap (2 * v + 1)) := fun v hv => by
    have hl : (M.tensor S).complex.link (2 * v + 1) =
        (S.complex.map (2 * · + 1)).link (2 * v + 1) :=
      link_union_right_of_notMem fun h => by
        obtain ⟨w, -, hw⟩ := (vertices_map (injOn_two_mul _)).subset h
        simp only at hw
        omega
    obtain ⟨a, ha⟩ := equivalentRel_of_part leftInverse_two_mul_add_one s₂ hv hl
      (V.cone_in _ (m₂ v hv))
    have e₂ := (B.cone_out v hv).map (hf.mono vertices_link_subset)
    rw [← link_map hf (hoV v hv), hmid v hv] at e₂
    refine isModelledAt_of_link_cones hv _ _ ?_ _ _ (sA.link _) (sB.link _) ?_ (f ∘ B.outMap)
      (fun s hs₁ hs₂ => ?_) ⟨a, ha.congr (fun s hs w hw => (hmid w
        (vertices_link_subset (mem_vertices_of_mem hs hw))).symm) fun _ _ _ _ => rfl⟩ e₂
    · obtain ⟨h, h'⟩ := label_image_of_part leftInverse_two_mul_add_one s₂ (t := {v}) hv
      rw [← h', ← V.label_in _ h, image_singleton, image_singleton]
      exact sA.label_eq _ (Prebordism.inMap_mem_vertices hV (m₂ v hv))
    · rw [link_union, faces_union]
    · rw [← hmid v hv] at hs₁ hs₂
      exact Prebordism.exists_link_of_meet meet hg hv hs₁ hs₂
  refine
    { injOn_in := fun a ha b hb h => ?_
      injOn_out := V.injOn_out
      label_in := fun s hs => ?_
      label_out := fun s hs => ?_
      disjoint_ends := ?_
      isModelled := fun u hu hui huo => ?_
      cone_in := fun v hv => ?_
      cone_out := fun v hv => ?_ }
  · have := V.injOn_in (m₁ a ha) (m₁ b hb) h
    omega
  · obtain ⟨h, h'⟩ := label_image_of_part leftInverse_two_mul s₁ hs
    rw [← h', ← V.label_in _ h, image_image]
    exact sA.label_eq _ (by
      have := Prebordism.image_in_mem_faces hV h
      rwa [image_image] at this)
  · exact (sA.label_eq _ (Prebordism.image_out_mem_faces hV hs)).trans (V.label_out s hs)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ hb
    exact Set.disjoint_left.1 V.disjoint_ends ⟨_, m₁ a ha, rfl⟩ hb
  · rcases vertices_union.subset hu with h | h
    · by_cases hS : ∃ v ∈ S.complex.vertices, V.inMap (2 * v + 1) = u
      · obtain ⟨v, hv, rfl⟩ := hS
        exact interface v hv
      · refine (V.isModelled u h ?_ huo).of_sub sA h
          (link_union_left_of_notMem fun h' => hS (hcom u h h'))
        rintro ⟨p, hp, rfl⟩
        rcases mem_vertices_tensor M S p hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact hui ⟨v, hv, rfl⟩
        · exact hS ⟨v, hv, rfl⟩
    · by_cases hS : ∃ v ∈ S.complex.vertices, V.inMap (2 * v + 1) = u
      · obtain ⟨v, hv, rfl⟩ := hS
        exact interface v hv
      · obtain ⟨a, ha, rfl⟩ := (vertices_map hf).subset h
        refine ((B.isModelled a ha (fun ⟨_, hv, _⟩ => nomatch (show false = true from hv))
          ?_).map hf ha).of_sub sB h (link_union_right_of_notMem fun h' => hS (hcom _ h' h))
        rintro ⟨v, hv, rfl⟩
        exact hS ⟨v, hv, (hmid v hv).symm⟩
  · have hl : (M.tensor S).complex.link (2 * v) = (M.complex.map (2 * ·)).link (2 * v) :=
      link_union_left_of_notMem fun h => by
        obtain ⟨w, -, hw⟩ := (vertices_map (injOn_two_mul_add_one _)).subset h
        simp only at hw
        omega
    have h := equivalentRel_of_part leftInverse_two_mul s₁ hv hl (V.cone_in _ (m₁ v hv))
    rwa [← link_union_left_of_notMem (nM v hv)] at h
  · have h := V.cone_out v hv
    rwa [← link_union_left_of_notMem (nN v hv)] at h

end Capped

section Rest

variable {n : ℕ} {E : DefectData.{u} (n + 1)} {M N S : DefectObj E}

/-- Around a piece glued to a part of the incoming end of `V` the bordism `V` is left. -/
theorem toHom_rest_eq {V : DefectBordism (M.tensor S) N} {P : DefectBordism M N}
    {B : DefectBordism (DefectObj.empty E) S} {f : ℕ → ℕ} (h : IsInsertion P B f V.complex)
    (hi : ∀ v ∈ M.complex.vertices, P.inMap v = V.inMap (2 * v))
    (hf : ∀ v ∈ S.complex.vertices, f v = V.inMap (2 * v + 1))
    (ho : ∀ v ∈ N.complex.vertices, P.outMap v = V.outMap v) : (rest h).toHom = V.toHom := by
  have hC := Prebordism.hasEnds_cylinder (M.tensor S)
  have hR := h.hasEnds_remainder
  have e : V.toPrebordism.IsoRelEnds
      (DefectBordism.remainder M N S V.complex P.inMap f P.outMap) := by
    refine Prebordism.isoRelEnds_of_eqOn V.hasEnds rfl (fun u hu => ?_) ho
    rcases mem_vertices_tensor M S u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [DefectBordism.remainder_inMap_two_mul]
      exact hi v hv
    · rw [DefectBordism.remainder_inMap_two_mul_add_one]
      exact hf v hv
  exact DefectBordism.toHom_eq_of_isoRelEnds (((Prebordism.isoRelEnds_attach hR).trans
    (Prebordism.IsoRelEnds.comp hC hC hR V.hasEnds (.refl hC) e.symm)).trans
      (Prebordism.isoRelEnds_cylinder_comp V.hasEnds V.cone_in))

/-- Every bordism out of `M ⊗ S` is left around a piece with the boundary `S`, if that boundary is
full: each simplex of the piece with all its vertices there lies in it. -/
theorem exists_isInsertion_of_full (V : DefectBordism (M.tensor S) N)
    {B : DefectBordism (DefectObj.empty E) S} (hB : Set.EqOn B.outMap id S.complex.vertices)
    (hfull : ∀ t ∈ B.complex.faces, (∀ v ∈ t, v ∈ S.complex.vertices) → t ∈ S.complex.faces) :
    ∃ (P : DefectBordism M N) (f : ℕ → ℕ) (h : IsInsertion P B f V.complex),
      (rest h).toHom = V.toHom := by
  classical
  obtain ⟨K, hK⟩ := V.complex.finite_vertices.bddAbove
  let f : ℕ → ℕ := fun p => if p ∈ S.complex.vertices then V.inMap (2 * p + 1) else K + 1 + p
  have m₂ : ∀ v ∈ S.complex.vertices, 2 * v + 1 ∈ (M.tensor S).complex.vertices := fun v hv =>
    vertices_union.ge (.inr ((vertices_map (injOn_two_mul_add_one _)).ge ⟨v, hv, rfl⟩))
  have m₁ : ∀ v ∈ M.complex.vertices, 2 * v ∈ (M.tensor S).complex.vertices := fun v hv =>
    vertices_union.ge (.inl ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩))
  have hfS : ∀ v ∈ S.complex.vertices, f v = V.inMap (2 * v + 1) := fun v hv => if_pos hv
  have hfV : ∀ v, f v ∈ V.complex.vertices → v ∈ S.complex.vertices := fun v h => by
    by_contra hv
    have := hK h
    simp only [f, if_neg hv] at this
    omega
  have hSV : ∀ v ∈ S.complex.vertices, f v ∈ V.complex.vertices := fun v hv =>
    hfS v hv ▸ Prebordism.inMap_mem_vertices V.hasEnds (m₂ v hv)
  have hf : Function.Injective f := fun a b h => by
    by_cases ha : a ∈ S.complex.vertices
    · have hb := hfV b (h ▸ hSV a ha)
      have := V.injOn_in (m₂ a ha) (m₂ b hb) ((hfS a ha).symm.trans (h.trans (hfS b hb)))
      omega
    · have hb : b ∉ S.complex.vertices := fun hb => ha (hfV a (h ▸ hSV b hb))
      simp only [f, if_neg ha, if_neg hb] at h
      omega
  have hcap : ∀ s ∈ V.complex.faces, s ∈ (B.complex.map f).faces →
      ∃ t ∈ S.complex.faces, t.image f = s := fun s hs hs' => by
    obtain ⟨t, ht, rfl⟩ := (mem_faces_map hf.injOn).1 hs'
    exact ⟨t, hfull t ht fun v hv =>
      hfV v (mem_vertices_of_mem hs (mem_image_of_mem f hv)), rfl⟩
  have hmid : ∀ v ∈ S.complex.vertices, f (B.outMap v) = V.inMap (2 * v + 1) := fun v hv =>
    (congrArg f (hB hv)).trans (hfS v hv)
  have himg : ∀ t ∈ S.complex.faces, t.image (f ∘ B.outMap) = t.image f := fun t ht =>
    image_congr fun v hv => congrArg f (hB (mem_vertices_of_mem ht hv))
  have hcap' : ∀ s ∈ V.complex.faces, s ∈ (B.complex.map f).faces →
      ∃ t ∈ S.complex.faces, t.image (f ∘ B.outMap) = s := fun s hs hs' => by
    obtain ⟨t, ht, h⟩ := hcap s hs hs'
    exact ⟨t, ht, (himg t ht).trans h⟩
  have hd := isDecorated_capped hf.injOn hmid hcap'
  have hm := meetAlong_capped hf.injOn hmid hcap'
  let P : DefectBordism M N :=
    { complex := V.complex.union (B.complex.map f)
      inMap := fun v => V.inMap (2 * v)
      outMap := V.outMap
      injOn_in := hd.injOn_in
      injOn_out := hd.injOn_out
      label_in := hd.label_in
      label_out := hd.label_out
      disjoint_ends := hd.disjoint_ends
      isModelled := hd.isModelled
      cone_in := hd.cone_in
      cone_out := hd.cone_out }
  have h : IsInsertion P B f V.complex :=
    { outMap_eq := hB
      injOn := hf.injOn
      complex_eq := rfl
      meet := ⟨fun s hs hs' => by
        obtain ⟨t, ht, h⟩ := hcap s hs hs'
        exact ⟨t, ht, h, hf.injOn⟩, hm.label_eq, hm.orient_eq⟩
      image_mem := fun t ht => by
        have h' := Prebordism.image_in_mem_faces V.hasEnds (label_image_of_part
          leftInverse_two_mul_add_one (Sub.union_right_of_disjoint (disjoint_map_two _ _)) ht).1
        rw [image_image] at h'
        exact (image_congr fun v hv => (hfS v (mem_vertices_of_mem ht hv)).symm :
          t.image _ = t.image f) ▸ h'
      disjoint_in := Set.disjoint_left.2 fun _ ⟨b, _, hb⟩ ⟨v, hv, hvb⟩ => by
        have hbS := hfV b (hb ▸ hvb ▸ Prebordism.inMap_mem_vertices V.hasEnds (m₁ v hv))
        have := V.injOn_in (m₂ b hbS) (m₁ v hv) ((hfS b hbS).symm.trans (hb.trans hvb.symm))
        omega
      disjoint_out := Set.disjoint_left.2 fun _ ⟨b, _, hb⟩ ⟨v, hv, hvb⟩ => by
        have hbS := hfV b (hb ▸ hvb ▸ Prebordism.outMap_mem_vertices V.hasEnds hv)
        exact Set.disjoint_left.1 V.disjoint_ends ⟨_, m₂ b hbS, (hfS b hbS).symm.trans hb⟩
          ⟨v, hv, hvb⟩ }
  exact ⟨P, f, h, toHom_rest_eq h (fun _ _ => rfl) hfS fun _ _ => rfl⟩

/-- Every morphism out of `M ⊗ S`, for the sphere `S` around a point, is what is left of a bordism
around a ball around such a point. -/
theorem exists_isInsertion_of_fill (v : M ⊗ S ⟶ N) {B : DefectBordism (DefectObj.empty E) S}
    {x : E.Label 0} {ε : ℤˣ} (hB : IsPointBall B x ε) :
    ∃ (P : DefectBordism M N) (B' : DefectBordism (DefectObj.empty E) S) (f : ℕ → ℕ)
      (R : StratifiedComplex E.Label 0) (h : IsInsertion P B' f R), IsPointBall B' x ε ∧
        (rest h).toHom = v := by
  induction v using Quotient.ind with
  | _ V =>
  obtain ⟨a, ha⟩ := S.complex.finite_vertices.exists_notMem
  have hS := class_mk_eq_of_isPointBall hB
  obtain ⟨P, f, h, hV⟩ := exists_isInsertion_of_full V (B := pointBall S a ha x ε hS)
    (fun _ _ => rfl) fun t ht hts => by
      have hat : a ∉ t := fun h => ha (hts a h)
      have := (mem_faces_ballComplex.1 ht).resolve_left fun h => hat (h ▸ mem_singleton_self a)
      rwa [erase_eq_of_notMem hat] at this
  exact ⟨P, _, f, _, h, isPointBall_pointBall hS, hV⟩

end Rest

end FurtherTheory
