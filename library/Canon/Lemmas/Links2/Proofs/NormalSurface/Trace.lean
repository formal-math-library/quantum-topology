import Canon.Lemmas.Links2.Proofs.NormalPattern.Pattern
import Canon.Lemmas.Links2.Proofs.NormalSurface.CutArcs
import Canon.Lemmas.Links2.Proofs.Triangulation.Weights
import Canon.Published2.NormalSurface.Trace

/-!
# The trace of a surface on the triangles

The proofs number the points in which a surface meets the edges of a triangulated 3-manifold and
join them by the arcs of the surface in the triangles. The result is the official trace of the
surface, unless the surface has a closed curve inside a triangle: such a curve is no part of a
trace, and the pattern of the proofs leaves it out.

## Main definitions

* `Published2.Links.NormalSurface.cutPattern`: the pattern of the proofs as a pattern of arcs.

## Main results

* `Published2.Links.NormalSurface.isTrace_iff`, `Published2.Links.NormalSurface.exists_isTrace_iff`
-/

open Set Topology Geometry Canon Published2.Triangulation
open Published2.Links.Triangulation (equiv)

noncomputable section

namespace Published2.Links.NormalSurface

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An arc in the image of an embedding is the image of an injective path. -/
theorem exists_path_of_isArc {f : X → Y} (hf : IsEmbedding f) {A : Set Y} (hA : A ⊆ range f)
    {p q : X} (h : Jordan.IsArc A (f p) (f q)) :
    ∃ γ : Path p q, Function.Injective γ ∧ range γ = f ⁻¹' A := by
  obtain ⟨γ, hγ, hinj, rfl, h0, h1⟩ := h
  choose g hg using fun t : unitInterval => hA (mem_image_of_mem γ t.2)
  have hcont : Continuous g := hf.isInducing.continuous_iff.2
    ((hγ.domRestrict).congr fun t => (hg t).symm)
  refine ⟨⟨⟨g, hcont⟩, hf.injective ((hg 0).trans h0), hf.injective ((hg 1).trans h1)⟩,
    fun s t hst => Subtype.ext (hinj s.2 t.2 ?_), ?_⟩
  · rw [← hg s, ← hg t]
    exact congrArg f hst
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, (hg t).symm⟩
    · rintro ⟨t, ht, htx⟩
      exact ⟨⟨t, ht⟩, hf.injective ((hg _).trans htx)⟩

/-- A closed and connected part of a set, with closed complement in it, is a component. -/
theorem connectedComponentIn_union_eq {A V : Set X} (hA : IsPreconnected A) (hAc : IsClosed A)
    (hV : IsClosed V) (hd : Disjoint A V) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ V) x = A := by
  refine Subset.antisymm ?_ (hA.subset_connectedComponentIn hx subset_union_left)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn A V hAc
    hV (connectedComponentIn_subset (A ∪ V) x) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (Or.inl hx))) (disjoint_left.1 hd hx)

end General

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M}

/-- In a 3-manifold every simplex lies in a tetrahedron. -/
theorem toComplex_tetraComplex (hT : IsPLManifoldSet 3 T.geometricComplex.space) :
    NormalPattern.toComplex T.tetraComplex = (equiv T).complex.toPreAbstractSimplicialComplex := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  constructor
  · rintro ⟨hs, t, ht, hst⟩
    exact Canon.Triangulation.mem_faces_of_subset_tet ht hst hs
  · intro hs
    exact ⟨(T.complex.isRelLowerSet_faces hs).1, Canon.Triangulation.exists_tet_superset hT hs⟩

variable {K' : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ)}
  {h : (Fin T.numVertices → ℝ) → ℝ} {D : Set (Fin T.numVertices → ℝ)} (C : T.IsDiscCut K' h D)

/-- The pattern of a surface of the proofs, as an official pattern of arcs. -/
def cutPattern : Export.ArcPattern (equiv T).complex.toPreAbstractSimplicialComplex :=
  toComplex_tetraComplex C.manifold ▸ NormalPattern.toArcPattern C.pattern

private theorem points_cast {V : Type*} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (e : K = L) (P : Export.ArcPattern K) :
    (e ▸ P : Export.ArcPattern L).points = P.points ∧
      (e ▸ P : Export.ArcPattern L).partner = P.partner := by
  subst e
  exact ⟨rfl, rfl⟩

/-- It has the points of the pattern of the proofs. -/
theorem points_cutPattern : (cutPattern C).points = C.pattern.pts :=
  (points_cast _ _).1

/-- It has the arcs of the pattern of the proofs. -/
theorem partner_cutPattern {F : Finset (Fin T.numVertices)} {x : Finset (Fin T.numVertices) × ℤ}
    (hx : C.pattern.IsIncidence F x) : (cutPattern C).partner F x = C.pattern.partner F x :=
  (congrFun (congrFun (points_cast _ _).2 F) x).trans (NormalPattern.partner_toArcPattern hx)

/-- The barycentric coordinates embed the triangulated space. -/
theorem isEmbedding_weights (T : Canon.Triangulation M) :
    IsEmbedding (T.weights) :=
  IsEmbedding.subtypeVal.comp T.homeo.symm.isEmbedding

/-- A simplex is given by the barycentric coordinates of its points. -/
theorem mem_simplex_iff {q : M} {s : Finset (Fin T.numVertices)} :
    q ∈ (equiv T).simplex s ↔ T.weights q ∈ closedSimplex s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (congrArg (fun z : Canon.geometricRealization T.complex => z.1 ∈ closedSimplex s)
      (T.homeo.symm_apply_apply y)).mpr hy
  · exact fun hq => ⟨T.homeo.symm q, hq, T.homeo.apply_symm_apply q⟩

/-- The points of a simplex are the barycentric coordinates of points. -/
theorem closedSimplex_subset_range {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    closedSimplex s ⊆ range (T.weights) := fun x hx =>
  ⟨T.homeo ⟨x, mem_iUnion₂.2 ⟨s, hs, hx⟩⟩, congrArg Subtype.val (T.homeo.symm_apply_apply _)⟩

variable {τ : Finset (Fin T.numVertices) × ℤ → M} {F : Finset (Fin T.numVertices)}
  {a : Finset (Fin T.numVertices → ℝ)}

/-- The component of the surface in a triangle at a point on the rim is formed by the segments
joined to this point. -/
theorem connectedComponentIn_eq (hF : F ∈ T.tetraComplex.triangles) (ha : a ∈ C.nodes F)
    (hne : T.carrier a ≠ F) {p q : M} (hp : T.weights p = zeroPoint K' h a)
    (hq : T.weights q = zeroPoint K' h (C.endAt F a)) :
    (∃ γ : Path p q, Function.Injective γ ∧ range γ =
      connectedComponentIn (T.weights ⁻¹' D ∩ (equiv T).simplex F) p) ∧
    connectedComponentIn (T.weights ⁻¹' D ∩ (equiv T).simplex F) p =
      T.weights ⁻¹'
        {x | ∃ τ ∈ C.links F, (∃ c ⊆ τ, C.Joined F a c) ∧ x ∈ zeroCell K' h τ} := by
  classical
  have hFf := ((Canon.Triangulation.mem_triangles_iff C.manifold).1 hF).1
  have hj := isEmbedding_weights T
  have hclosed : ∀ Q : Finset (Fin T.numVertices → ℝ) → Prop,
      IsClosed {x | ∃ τ ∈ C.links F, Q τ ∧ x ∈ zeroCell K' h τ} := fun Q => by
    have e : {x | ∃ τ ∈ C.links F, Q τ ∧ x ∈ zeroCell K' h τ} =
        ⋃ τ ∈ (C.links F).filter Q, zeroCell K' h τ := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion₂, Finset.mem_filter, exists_prop, and_assoc]
    rw [e]
    exact isClosed_biUnion_finset fun τ hτ => isClosed_zeroCell C.piece.finite
      (C.piece.mem_faces.1 (C.mem_links.1 (Finset.mem_filter.1 hτ).1).1).1
  set A := {x | ∃ τ ∈ C.links F, (∃ c ⊆ τ, C.Joined F a c) ∧ x ∈ zeroCell K' h τ} with hA
  set V := {x | ∃ τ ∈ C.links F, (¬ ∃ c ⊆ τ, C.Joined F a c) ∧ x ∈ zeroCell K' h τ} with hV
  have hunion : D ∩ closedSimplex F = A ∪ V := by
    rw [inter_closedSimplex_eq C hF]
    ext x
    simp only [mem_iUnion₂, exists_prop, hA, hV, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨τ, hτ, hx⟩
      by_cases hj : ∃ c ⊆ τ, C.Joined F a c
      · exact Or.inl ⟨τ, hτ, hj, hx⟩
      · exact Or.inr ⟨τ, hτ, hj, hx⟩
    · rintro (⟨τ, hτ, -, hx⟩ | ⟨τ, hτ, -, hx⟩) <;> exact ⟨τ, hτ, hx⟩
  have hdisj : Disjoint A V := by
    refine disjoint_left.2 ?_
    rintro x ⟨τ, hτ, ⟨c, hcτ, hac⟩, hx⟩ ⟨τ', hτ', hnot, hx'⟩
    obtain ⟨d, hd, hdτ, hdτ', -⟩ := exists_eq_zeroPoint C hτ hτ'
      (fun e => hnot ⟨c, e ▸ hcτ, hac⟩) hx hx'
    exact hnot ⟨d, hdτ', C.joined_trans hac (C.joined_of_link hτ hcτ hdτ hac.2.1 hd)⟩
  have harc : Jordan.IsArc A (T.weights p) (T.weights q) := by
    rw [hp, hq]
    exact isArc_of_mem_nodes C hF ha hne
  obtain ⟨γ, hγ, hγA⟩ := exists_path_of_isArc hj
    ((subset_union_left.trans (hunion.symm.subset.trans inter_subset_right)).trans
      (closedSimplex_subset_range hFf)) harc
  have hW : T.weights ⁻¹' D ∩ (equiv T).simplex F =
      T.weights ⁻¹' A ∪ T.weights ⁻¹' V := by
    rw [← preimage_union, ← hunion]
    exact Set.ext fun q => and_congr_right fun _ => mem_simplex_iff
  have hcomp : connectedComponentIn (T.weights ⁻¹' D ∩ (equiv T).simplex F) p =
      T.weights ⁻¹' A := by
    rw [hW]
    exact connectedComponentIn_union_eq (hγA ▸ isPreconnected_range γ.continuous)
      ((hclosed _).preimage hj.continuous) ((hclosed _).preimage hj.continuous) (hdisj.preimage _)
      harc.left_mem
  exact ⟨⟨γ, hγ, hγA.trans hcomp.symm⟩, hcomp⟩

/-- **The trace of a surface.** With the numbered points at the places of their zeros, the pattern
of the proofs is the official trace of the surface exactly when no component of the surface in a
triangle misses the rim of the triangle. -/
theorem isTrace_iff (hτ : ∀ x ∈ C.pattern.pts,
      T.weights (τ x) = zeroPoint K' h (C.cellOf x)) :
    NormalSurface.IsTrace (equiv T) (T.weights ⁻¹' D) (cutPattern C) τ ↔
      ∀ F ∈ T.tetraComplex.triangles, ∀ a ∈ C.nodes F, ∃ b, T.carrier b ≠ F ∧ C.Joined F a b := by
  classical
  have hj := isEmbedding_weights T
  have hrim : ∀ {F x}, F ∈ T.complex.faces → F.card = 3 → x ∈ C.pattern.pts → x.1 ⊆ F →
      F ∈ T.tetraComplex.triangles ∧ ∃ a ∈ C.nodes F, T.carrier a ≠ F ∧ C.pointOf a = x ∧
        C.cellOf x = a := fun {F x} hF hF₃ hx hxF => by
    have hF' := (Canon.Triangulation.mem_triangles_iff C.manifold).2 ⟨hF, hF₃⟩
    obtain ⟨a, ha, haF, h1, h2⟩ := C.exists_rim_of_mem_edgePoints hF' hx hxF
    exact ⟨hF', a, ha, haF, h1, h2⟩
  -- the component at a point on the rim
  have hcomp : ∀ {F x}, F ∈ T.complex.faces → F.card = 3 → x ∈ C.pattern.pts → x.1 ⊆ F →
      (∃ γ : Path (τ x) (τ (C.pattern.partner F x)), Function.Injective γ ∧ range γ =
        connectedComponentIn (T.weights ⁻¹' D ∩ (equiv T).simplex F) (τ x)) ∧
      connectedComponentIn (T.weights ⁻¹' D ∩ (equiv T).simplex F) (τ x) =
        T.weights ⁻¹' {y | ∃ σ ∈ C.links F, (∃ c ⊆ σ, C.Joined F (C.cellOf x) c) ∧
          y ∈ zeroCell K' h σ} := fun {F x} hF hF₃ hx hxF => by
    obtain ⟨hF', a, ha, haF, rfl, hcell⟩ := hrim hF hF₃ hx hxF
    rw [hcell]
    refine connectedComponentIn_eq C hF' ha haF (by rw [hτ _ hx, hcell]) ?_
    obtain ⟨-, hb, hab⟩ := C.endAt_spec hF' ha haF
    obtain ⟨hbP, hb₂, -⟩ := C.mem_nodes.1 hab.2.1
    show T.weights (τ (C.pointOf (C.endAt F (C.cellOf (C.pointOf a))))) = _
    rw [hcell, hτ _ (C.pointOf_mem_edgePoints hF' hab.2.1 hb),
      C.cellOf_pointOf hbP hb₂ (C.card_carrier_of_rim hF' hab.2.1 hb)]
  constructor
  · intro H F hF a ha
    obtain ⟨hFf, hF₃⟩ := (Canon.Triangulation.mem_triangles_iff C.manifold).1 hF
    obtain ⟨haP, -, haF⟩ := C.mem_nodes.1 ha
    obtain ⟨h1, h2, h3⟩ := C.zeroPoint_spec haP
    have haK := (C.piece.mem_faces.1 haP).1
    have hmem := C.convexHull_subset_of_carrier_subset haK haF h2.1
    obtain ⟨q, hq⟩ := closedSimplex_subset_range hFf hmem
    obtain ⟨x, hx, hxF, hqx⟩ := H.exists_arc F hFf hF₃ q
      ⟨by rw [mem_preimage, hq]; exact h3, mem_simplex_iff.2 (hq ▸ hmem)⟩
    rw [points_cutPattern] at hx
    obtain ⟨-, b, hb, hbF, -, hcell⟩ := hrim hFf hF₃ hx hxF
    rw [(hcomp hFf hF₃ hx hxF).2, hcell, mem_preimage, hq] at hqx
    obtain ⟨σ, hσ, ⟨c, hcσ, hbc⟩, haσ⟩ := hqx
    have haσ' := face_subset_of_mem haK (C.piece.mem_faces.1 (C.mem_links.1 hσ).1).1 h1 haσ.1
    exact ⟨b, hbF, C.joined_symm (C.joined_trans hbc (C.joined_of_link hσ hcσ haσ' hbc.2.1 ha))⟩
  · intro H
    refine ⟨fun (v : Fin T.numVertices) => ?_, fun (e : Finset (Fin T.numVertices)) he he₂ => ?_,
      fun (u v : Fin T.numVertices) i j huv hi hj' hij => ?_,
      fun (F : Finset (Fin T.numVertices)) hF hF₃ x hx hxF => ?_,
      fun (F : Finset (Fin T.numVertices)) hF hF₃ q hq => ?_⟩
    · refine disjoint_left.2 fun q hq hqv => ?_
      replace hqv := mem_simplex_iff.1 hqv
      obtain ⟨s, hs, hqs⟩ := C.piece.exists_mem_faces hq
      obtain ⟨hsK, hsc, -⟩ := C.piece.mem_faces.1 hs
      have h1 := Finset.card_le_card
        (C.carrier_subset_of_mem hsK (T.complex.singleton_mem v) hqs hqv)
      have h2 := (C.card_carrier hsK).1
      have h3 := hsc.two_le_card
      rw [Finset.card_singleton] at h1
      omega
    · replace he₂ : e.card = 2 := he₂
      rw [points_cutPattern]
      refine Subset.antisymm ?_ ?_
      · rintro q ⟨hq, hqe⟩
        replace hqe := mem_simplex_iff.1 hqe
        obtain ⟨s, hs, hqs⟩ := C.piece.exists_mem_faces hq
        obtain ⟨hsK, hsc, -⟩ := C.piece.mem_faces.1 hs
        have hse := C.carrier_subset_of_mem hsK he hqs hqe
        have h1 := Finset.card_le_card hse
        have h2 := (C.card_carrier hsK).1
        have h3 := hsc.two_le_card
        have hs₂ : s.card = 2 := by omega
        have hse' := Finset.eq_of_subset_of_card_le hse (by omega)
        have hx : C.pointOf s ∈ C.pattern.pts := Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨hs, hs₂, hse' ▸ he₂⟩)
        refine ⟨C.pointOf s, ⟨hx, hse'⟩, hj.injective ?_⟩
        rw [hτ _ hx, C.cellOf_pointOf hs hs₂ (hse' ▸ he₂)]
        exact eq_of_mem_zeroCell hsK hs₂ hsc (C.zeroPoint_spec hs).2.1
          ⟨openFace_subset_convexHull s hqs, (C.piece.mem_space hq).2⟩
      · rintro _ ⟨x, ⟨hx, rfl⟩, rfl⟩
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hsP, hs₂, hse⟩ := Finset.mem_filter.1 hs
        have h1 := C.zeroPoint_spec hsP
        have h2 := hτ _ hx
        rw [C.cellOf_pointOf hsP hs₂ hse] at h2
        exact ⟨by rw [mem_preimage, h2]; exact h1.2.2, mem_simplex_iff.2 (h2 ▸
          C.convexHull_subset (C.piece.mem_faces.1 hsP).1 h1.2.1.1)⟩
    · rw [points_cutPattern] at hi hj'
      obtain ⟨s, hs, hsi⟩ := Finset.mem_image.1 hi
      obtain ⟨t, ht, htj⟩ := Finset.mem_image.1 hj'
      obtain ⟨hsP, hs₂, hse⟩ := Finset.mem_filter.1 hs
      obtain ⟨htP, ht₂, hte⟩ := Finset.mem_filter.1 ht
      have e₁ : T.weights (τ ({u, v}, i)) = zeroPoint K' h s := (hτ _ hi).trans
        (congrArg _ ((congrArg C.cellOf hsi).symm.trans (C.cellOf_pointOf hsP hs₂ hse)))
      have e₂ : T.weights (τ ({u, v}, j)) = zeroPoint K' h t := (hτ _ hj').trans
        (congrArg _ ((congrArg C.cellOf htj).symm.trans (C.cellOf_pointOf htP ht₂ hte)))
      refine lt_of_eq_of_lt (congrFun e₁ v) (lt_of_lt_of_eq ?_ (congrFun e₂ v).symm)
      rw [← Canon.Triangulation.place_eq huv (zeroPoint K' h s),
        ← Canon.Triangulation.place_eq huv (zeroPoint K' h t)]
      refine (C.rank_lt_iff (C.mem_nodesOn.2 ⟨hsP, hs₂, congrArg Prod.fst hsi⟩)
        (C.mem_nodesOn.2 ⟨htP, ht₂, congrArg Prod.fst htj⟩)).1 ?_
      rwa [show C.rank s = i from congrArg Prod.snd hsi,
        show C.rank t = j from congrArg Prod.snd htj]
    · rw [points_cutPattern] at hx
      rw [partner_cutPattern C ⟨(hrim hF hF₃ hx hxF).1, hx, hxF⟩]
      exact (hcomp hF hF₃ hx hxF).1
    · have hF' := (Canon.Triangulation.mem_triangles_iff C.manifold).2 ⟨hF, hF₃⟩
      have hq' := (inter_closedSimplex_eq C hF').subset ⟨hq.1, mem_simplex_iff.1 hq.2⟩
      obtain ⟨σ, hσ, hqσ⟩ := mem_iUnion₂.1 hq'
      obtain ⟨a, ha, -, -, -, haσ, -⟩ := exists_isArc_zeroCell C hσ
      obtain ⟨b, hbF, hab⟩ := H F hF' a ha
      obtain ⟨hbP, hb₂, hbF'⟩ := C.mem_nodes.1 hab.2.1
      have hx := C.pointOf_mem_edgePoints hF' hab.2.1 hbF
      refine ⟨C.pointOf b, points_cutPattern C ▸ hx, hbF', ?_⟩
      rw [(hcomp hF hF₃ hx hbF').2,
        C.cellOf_pointOf hbP hb₂ (C.card_carrier_of_rim hF' hab.2.1 hbF)]
      exact ⟨σ, hσ, ⟨a, haσ, C.joined_symm hab⟩, hqσ⟩

/-- The numbered points have places in the triangulated space, so that the pattern of the proofs is
a trace of the surface exactly when the surface has no closed curve inside a triangle. -/
theorem exists_isTrace_iff [Nonempty M] :
    (∃ τ : Finset (Fin T.numVertices) × ℤ → M,
      (∀ x ∈ C.pattern.pts, T.weights (τ x) = zeroPoint K' h (C.cellOf x)) ∧
        NormalSurface.IsTrace (equiv T) (T.weights ⁻¹' D) (cutPattern C) τ) ↔
      ∀ F ∈ T.tetraComplex.triangles, ∀ a ∈ C.nodes F, ∃ b, T.carrier b ≠ F ∧ C.Joined F a b := by
  classical
  refine ⟨fun ⟨τ, hτ, H⟩ => (isTrace_iff C hτ).1 H, fun H => ?_⟩
  have hτ : ∀ x ∈ C.pattern.pts,
      T.weights (Function.invFun T.weights (zeroPoint K' h (C.cellOf x))) =
        zeroPoint K' h (C.cellOf x) := fun x hx => Function.invFun_eq <| by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hsP, hs₂, hse⟩ := Finset.mem_filter.1 hs
    have hsK := (C.piece.mem_faces.1 hsP).1
    rw [C.cellOf_pointOf hsP hs₂ hse]
    exact closedSimplex_subset_range (C.carrier_spec hsK).1
      (C.convexHull_subset hsK (C.zeroPoint_spec hsP).2.1.1)
  exact ⟨_, hτ, (isTrace_iff C hτ).2 H⟩

end Published2.Links.NormalSurface
