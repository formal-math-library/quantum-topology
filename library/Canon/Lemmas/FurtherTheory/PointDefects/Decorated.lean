import Canon.Lemmas.DefectTQFT.Gray.Realise.PictureBordism
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherTheory.RTDefect.IsoAlong

/-!
# Decorated bordisms do not depend on the triangulation

A complex with ends that is isomorphic to a decorated bordism, along isomorphisms of the ends, is a
decorated bordism.  Away from the ends the local models are invariant.  Near an end the bordism is a
cylinder, which the charts compare with the cylinder on the other triangulation of that end.

## Main results

* `FurtherTheory.PointDefects.restrictChart`: the chart of a subcomplex.
* `FurtherTheory.PointDefects.end_of_isAlong`: ends, seen in a complex isomorphic near the end.
* `FurtherTheory.PointDefects.isDecorated_of_isoAlong`: the invariance.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism
open FurtherTheory.RTDefect

noncomputable section

universe u

namespace FurtherTheory.PointDefects

section Charts

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*} [Fintype ι] {X : Set (ι → ℝ)}
  {lab : (ι → ℝ) → Option (Σ i, L i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ}
  {P₁ P : StratifiedComplex L c}

/-- The chart of a complex on a subcomplex, onto the places of its points. -/
def placesOfSub (C : SpaceChart P X lab vol) (h : Sub P₁ P) :
    P₁.Space ≃ₜ range fun y => (C.toHomeomorph (h.point y)).1 :=
  IsEmbedding.toHomeomorph (f := fun y => (C.toHomeomorph (h.point y)).1)
    (IsEmbedding.subtypeVal.comp (C.toHomeomorph.isEmbedding.comp
      (.of_comp h.continuous_point continuous_subtype_val .subtypeVal)))

/-- A chart of a complex restricts to a subcomplex. -/
def restrictChart (C : SpaceChart P X lab vol) (h : Sub P₁ P) :
    SpaceChart P₁ (range fun y => (C.toHomeomorph (h.point y)).1) lab vol where
  toHomeomorph := placesOfSub C h
  isPL x := by
    obtain ⟨U, hU, A, hA⟩ := C.isPL (h.point x)
    exact ⟨_, h.continuous_point.continuousAt hU, A, fun y hy => hA _ hy⟩
  isPL_symm y := by
    have hr : ∀ z : range fun y => (C.toHomeomorph (h.point y)).1, z.1 ∈ X := by
      rintro ⟨_, w, rfl⟩
      exact (C.toHomeomorph _).2
    obtain ⟨U, hU, A, hA⟩ := C.isPL_symm ⟨y.1, hr y⟩
    refine ⟨_, (continuous_subtype_val.subtype_mk hr).continuousAt hU, A, fun z hz => ?_⟩
    obtain ⟨a, ha, hza⟩ := hA _ hz
    refine ⟨a, ha, Eq.trans ?_ hza⟩
    obtain ⟨w, rfl⟩ := (placesOfSub C h).surjective z
    exact (congrArg Subtype.val ((placesOfSub C h).symm_apply_apply w)).trans
      (congrArg Subtype.val (C.toHomeomorph.symm_apply_apply (h.point w))).symm
  labelAt_eq x := (h.labelAt_point x).symm.trans (C.labelAt_eq _)
  pos s σ k hs p hsT hσ hps haff h0 := by
    rw [← h.orient_eq s hsT]
    refine C.pos s σ k hs (fun a => h.point (p a)) (h.isTop hsT)
      ((h.label_eq s hsT.mem_faces).trans hσ) (fun a => (h.support_point (p a)).trans (hps a))
      (fun w hw => ?_) h0
    obtain ⟨x, hx, hx'⟩ := haff w hw
    exact ⟨h.point x, hx, hx'⟩

omit [Fintype ι] in
/-- A chart of a complex takes a point of a subcomplex to its place. -/
theorem restrictChart_apply (C : SpaceChart P X lab vol) (h : Sub P₁ P) (x : P₁.Space) :
    ((restrictChart C h).toHomeomorph x).1 = (C.toHomeomorph (h.point x)).1 :=
  rfl

end Charts

section Ends

variable {n : ℕ} {L : Fin (n + 1) → Type u} {P P₁ Q K : StratifiedComplex L 0}
  {M M' : StratifiedComplex L 1} {m m' k : ℕ → ℕ}

/-- A complex marked in another is an end of it if the latter is isomorphic, near the marked points,
to a complex with this end. -/
theorem end_of_isAlong (hP : Sub P₁ P) (hm : Marks M P₁ m)
    (hstar : ∀ s ∈ P.faces, ∀ u ∈ M.vertices, m u ∈ s → s ∈ P₁.faces) (e : Iso K P)
    (E : Iso Q P₁) {f : M'.Space → M.Space} (he : IsAlong e k m f) (hE : IsAlong E m' m f)
    (hk : Marks M' K k) (hm' : Set.InjOn m' M'.vertices)
    (hlab : ∀ s ∈ M'.faces, Q.label (s.image m') = M'.label s) {R : ℕ → StratifiedComplex L 1}
    {fR : ℕ → ℕ} (hQ : ∀ u ∈ M'.vertices,
      EquivalentRel (M'.link u).faces (Q.link (m' u), m') (R u, fR)) :
    ∀ u ∈ M'.vertices, EquivalentRel (M'.link u).faces (K.link (k u), k) (R u, fR) := by
  have hvol : ∀ X : Set (P.vertexFinset → ℝ), IsVolume X (selfLabel P) (topVol P) :=
    fun _ _ _ q W _ _ _ => topVol_sum_smul q W
  obtain ⟨CP, hCP⟩ := exists_topDrawing P
  obtain ⟨C, hC⟩ := CP.exists_comp_iso e (hvol _)
  obtain ⟨C', hC'⟩ := (restrictChart CP hP).exists_comp_iso E (hvol _)
  refine (C.end_of_marking (ρ := fun x v => markPoint m M.vertexFinset (f x).1 v) hk.injOn
    hk.image_mem (fun x y hy => funext fun v => ?_) C' hm' hlab
    (fun x y hy => funext fun v => ?_) (fun x => ?_) hQ).2
  · rw [hC, hCP, he x y hy]
  · rw [hC', restrictChart_apply, hCP]
    exact congrFun (hE x y hy) v
  · obtain ⟨u, hu⟩ := nonempty_of_mem_faces (f x).2.2.2.1
    have huM : u ∈ M.vertices := mem_vertices_of_mem (f x).2.2.2.1 hu
    have huP : m u ∈ P.vertexFinset := subset_vertexFinset (hP.mem_faces (hm.image_mem {u} huM))
      (Finset.mem_image_of_mem m (Finset.mem_singleton_self u))
    have hpos : 0 < markPoint m M.vertexFinset (f x).1 (m u) := Finset.sum_pos'
      (fun v _ => (f x).2.1 v) ⟨u, Finset.mem_filter.2 ⟨mem_vertexFinset.2 huM, rfl⟩,
        ((f x).2.1 u).lt_of_ne' ((ne_zero_iff_mem_support _ u).2 hu)⟩
    filter_upwards [(continuous_apply (⟨m u, huP⟩ : P.vertexFinset)).continuousAt.eventually
      (lt_mem_nhds hpos)] with r hr
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      have hz := hP.mem_points_of_support z (hstar _ z.2.2.2.1 u huM
        ((ne_zero_iff_mem_support z _).1 hr.ne')) subset_rfl
      exact ⟨⟨z.1, hz⟩, funext fun v => hCP _ v⟩
    · rintro ⟨y, rfl⟩
      exact (CP.toHomeomorph _).2

/-- A vertex that an isomorphism along a map of the ends takes into the end is in the end. -/
theorem mem_image_of_isAlong (hm : Marks M P m) (e : Iso K P) {f : M'.Space → M.Space}
    (hf : Function.Surjective f) (he : IsAlong e k m f) (hk : Marks M' K k) {v : ℕ} (x : K.Space)
    (hx : x.1 = Pi.single v 1) {t : Finset ℕ} (ht : t ∈ M.faces)
    (hts : t.image m = P.support (e.toHomeomorph x).1) : v ∈ k '' M'.vertices := by
  obtain ⟨hy, hsum⟩ := eq_markPoint_of_support (e.toHomeomorph x) (hm.image_mem t ht) hts.ge
    (hm.injOn.mono fun u hu => mem_vertices_of_mem ht hu)
  obtain ⟨y, -, hy'⟩ := exists_point_markPoint ht (fun u => (e.toHomeomorph x).2.1 (m u)) hsum
  obtain ⟨y, rfl⟩ := hf y
  obtain ⟨z, hz⟩ := hk.exists_point y
  obtain rfl : z = x := e.toHomeomorph.injective (Subtype.ext
    ((he y z hz).trans ((hy' m).trans hy.symm)))
  have h1 : markPoint k M'.vertexFinset y.1 v ≠ 0 := by rw [← hz, hx]; simp
  obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨u, mem_vertexFinset.1 (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩

end Ends

section Composites

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {M N P : DefectObj D} {W : Prebordism M N}
  {V : Prebordism N P}

/-- A simplex of a composite with a vertex in the incoming end lies in the first bordism. -/
theorem mem_faces_of_inMap_mem (hW : W.HasEnds) (hV : V.HasEnds) {s : Finset ℕ}
    (hs : s ∈ (W.comp V).complex.faces) {u : ℕ} (hu : u ∈ M.complex.vertices)
    (h : 3 * W.inMap u ∈ s) : s ∈ (W.complex.map (3 * ·)).faces := by
  rcases (faces_union _ _).subset hs with hs | hs
  · refine ((faces_union _ _).subset hs).resolve_right fun hs => ?_
    obtain ⟨v, hv, h | h | h⟩ := mem_vertices_collar hW hV (mem_vertices_of_mem hs h)
    · exact Set.disjoint_left.1 hW.disjoint_ends ⟨u, hu, rfl⟩ ⟨v, hv, by omega⟩
    all_goals omega
  · have := mod_of_mem_map_three_add_two (mem_vertices_of_mem hs h)
    omega

/-- A simplex of a composite with a vertex in the outgoing end lies in the second bordism. -/
theorem mem_faces_of_outMap_mem (hW : W.HasEnds) (hV : V.HasEnds) {s : Finset ℕ}
    (hs : s ∈ (W.comp V).complex.faces) {u : ℕ} (hu : u ∈ P.complex.vertices)
    (h : 3 * V.outMap u + 2 ∈ s) : s ∈ (V.complex.map (3 * · + 2)).faces := by
  refine ((faces_union _ _).subset hs).resolve_left fun hs => ?_
  rcases (faces_union _ _).subset hs with hs | hs
  · have := mod_of_mem_map_three (mem_vertices_of_mem hs h)
    omega
  · obtain ⟨v, hv, h | h | h⟩ := mem_vertices_collar hW hV (mem_vertices_of_mem hs h)
    iterate 2 omega
    exact Set.disjoint_left.1 hV.disjoint_ends ⟨v, hv, by omega⟩ ⟨u, hu, rfl⟩

/-- Between two cylinders a bordism has no simplices with all vertices in the ends but those of the
ends. -/
theorem exists_face_of_ends (hW : W.HasEnds) {s : Finset ℕ}
    (hs : s ∈ ((cylinder M).comp (W.comp (cylinder N))).complex.faces)
    (h : ∀ v ∈ s, (∃ u ∈ M.complex.vertices, 3 * (3 * u) = v) ∨
      ∃ u ∈ N.complex.vertices, 3 * (3 * (3 * u + 2) + 2) + 2 = v) :
    (∃ t ∈ M.complex.faces, t.image (3 * (3 * ·)) = s) ∨
      ∃ t ∈ N.complex.faces, t.image (3 * (3 * (3 * · + 2) + 2) + 2) = s := by
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  have hWN := hW.comp hN
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  rcases h v hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map (mem_faces_of_inMap_mem hM hWN hs hu hv)
    obtain ⟨h1, h2, -⟩ := exists_of_level (N := M) ht (r := 0) fun p hp => by
      rcases h (3 * p) (Finset.mem_image_of_mem _ hp) with ⟨w, -, hw⟩ | ⟨w, -, hw⟩ <;> omega
    refine .inl ⟨_, h1, ?_⟩
    conv_rhs => rw [← h2, Finset.image_image]
    rfl
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map (mem_faces_of_outMap_mem hM hWN hs hu hv)
    obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 hv
    obtain rfl : w = 3 * (3 * u + 2) + 2 := by omega
    obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map (mem_faces_of_outMap_mem hW hN ht hu hw)
    obtain ⟨h1, h2, -⟩ := exists_of_level (N := N) hr (r := 2) fun p hp => by
      rcases h (3 * (3 * p + 2) + 2) (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)) with
        ⟨w, -, hw⟩ | ⟨w, -, hw⟩ <;> omega
    refine .inr ⟨_, h1, ?_⟩
    conv_rhs => rw [← h2, Finset.image_image, Finset.image_image]
    rfl

variable {M' N' : DefectObj D} {K : Prebordism M' N'}

/-- **Being a decorated bordism does not depend on the triangulation**: a complex with ends that is
isomorphic to a decorated bordism, by isomorphisms of the ends, is one. -/
theorem isDecorated_of_isoAlong (hW : W.IsDecorated) (hK : K.HasEnds)
    (f : Iso M'.complex M.complex) (g : Iso N'.complex N.complex)
    (h : IsoAlong K W f.toHomeomorph g.toHomeomorph) : K.IsDecorated where
  toHasEnds := hK
  isModelled v hv hvi hvo := by
    have hWN := hW.comp (isDecorated_cylinder N)
    have hX := (isDecorated_cylinder M).comp hWN
    obtain ⟨e, hi, ho⟩ := h.trans (.of_isoRelEnds
      ((isoRelEnds_cylinder_comp hWN.toHasEnds hWN.cone_in).trans
        (isoRelEnds_comp_cylinder hW.toHasEnds hW.cone_out)).symm)
    let x : K.complex.Space := ⟨_, single_mem_points hv⟩
    by_contra hno
    have hend := exists_face_of_ends hW.toHasEnds (e.toHomeomorph x).2.2.2.1 fun a ha => by
      by_contra ha'
      obtain ⟨hai, hao⟩ := not_or.1 ha'
      exact hno (isModelledAt_of_iso e (hX.isModelled a
        (mem_vertices_of_mem (e.toHomeomorph x).2.2.2.1 ha) hai hao) x rfl
        (((e.toHomeomorph x).2.1 a).lt_of_ne' ((ne_zero_iff_mem_support _ a).2 ha)))
    rcases hend with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
    · exact hvi (mem_image_of_isAlong (marks_in hX.toHasEnds) e f.toHomeomorph.surjective hi
        (marks_in hK) x rfl ht hts)
    · exact hvo (mem_image_of_isAlong (marks_out hX.toHasEnds) e g.toHomeomorph.surjective ho
        (marks_out hK) x rfl ht hts)
  cone_in u hu := by
    have hM := hasEnds_cylinder M
    obtain ⟨e, hi, -⟩ := h.trans (.of_isoRelEnds
      (isoRelEnds_cylinder_comp hW.toHasEnds hW.cone_in).symm)
    obtain ⟨Φ, hΦ, -⟩ := IsoAlong.cylinder f
    have hE := exists_isAlong_map Φ (Set.injOn_id _) (injOn_three _)
    rw [StratifiedComplex.map_id] at hE
    obtain ⟨E, hE⟩ := hE
    exact end_of_isAlong (subs_comp hM hW.toHasEnds).1 ((marks_in hM).map (injOn_three _))
      (fun s hs u hu h => mem_faces_of_inMap_mem hM hW.toHasEnds hs hu h) e E hi
      (hE (marks_in (hasEnds_cylinder M')) (marks_in hM) hΦ) (marks_in hK)
      (hasEnds_cylinder M').injOn_in (hasEnds_cylinder M').label_in
      (fun u hu => cone_in_cylinder M' hu) u hu
  cone_out u hu := by
    have hN := hasEnds_cylinder N
    obtain ⟨e, -, ho⟩ := h.trans (.of_isoRelEnds
      (isoRelEnds_comp_cylinder hW.toHasEnds hW.cone_out).symm)
    obtain ⟨Φ, -, hΦ⟩ := IsoAlong.cylinder g
    have hE := exists_isAlong_map Φ (Set.injOn_id _) (injOn_three_add_two _)
    rw [StratifiedComplex.map_id] at hE
    obtain ⟨E, hE⟩ := hE
    exact end_of_isAlong (subs_comp hW.toHasEnds hN).2.2
      ((marks_out hN).map (injOn_three_add_two _))
      (fun s hs u hu h => mem_faces_of_outMap_mem hW.toHasEnds hN hs hu h) e E ho
      (hE (marks_out (hasEnds_cylinder N')) (marks_out hN) hΦ) (marks_out hK)
      (hasEnds_cylinder N').injOn_out (hasEnds_cylinder N').label_out
      (fun u hu => cone_out_cylinder N' hu) u hu

end Composites

end FurtherTheory.PointDefects

end
