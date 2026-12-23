/-
The boundary curves of simple product discs.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Basic
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.CurveVertices
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Edges
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Simple product discs

A product disc is simple when the only white face on one of its sides is a bigon.  Then the disc
passes through the two corners of this bigon: near a corner off the disc both white faces would be
the bigon, and the polyhedron would have only one ideal vertex.  Conversely, let the disc pass
through the two corners of a white bigon.  Together with each of the two edges of the bigon its
boundary curve bounds a part of a shaded face, and the bigon with these two parts is one side of the
curve.

## Main results

* `FurtherTheory.MapSurface.IsProductCurve.exists_bigon_iff`: the simple discs are the edges of the
  graph of simple discs.
-/

open Equiv Equiv.Perm Jordan Metric Set Topology

namespace FurtherTheory.MapSurface

/-- A surface that is drawn on the sphere is connected. -/
theorem preconnectedSpace_of_homeomorph {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ TameDisc.Sphere) : PreconnectedSpace X := by
  have : PreconnectedSpace TameDisc.Sphere :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) _ _)
  exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}

/-- The white faces are off the shaded part. -/
theorem disjoint_shadedPart (W : WhiteFace) :
    Disjoint (openFace (medialMap Q) (.inl W)) (shadedPart (medialMap Q)) := by
  rw [disjoint_left, shadedPart_eq]
  rintro _ hW (⟨v, rfl⟩ | h)
  · exact vertex_notMem_openFace _ _ _ hW
  · obtain ⟨F, hF⟩ := mem_iUnion.1 h
    exact (disjoint_openFace _ Sum.inl_ne_inr).le_bot ⟨hW, hF⟩

/-- Two white faces that meet at an ideal vertex off a curve in the shaded part are on the same side
of the curve. -/
theorem inter_openFace_nonempty {c : Set (Surface (medialMap Q))}
    (hc : c ⊆ shadedPart (medialMap Q)) {b : Surface (medialMap Q)} {v : IdealVertex}
    (hv : vertex (medialMap Q) v ∉ c)
    {W W' : WhiteFace} (hW : vertex (medialMap Q) v ∈ closure (openFace (medialMap Q) (.inl W)))
    (hW' : vertex (medialMap Q) v ∈ closure (openFace (medialMap Q) (.inl W')))
    (h : (connectedComponentIn cᶜ b ∩ openFace (medialMap Q) (.inl W)).Nonempty) :
    (connectedComponentIn cᶜ b ∩ openFace (medialMap Q) (.inl W')).Nonempty := by
  have hpre {W : WhiteFace} (hW : vertex (medialMap Q) v ∈
      closure (openFace (medialMap Q) (.inl W))) :
      IsPreconnected (insert (vertex (medialMap Q) v) (openFace (medialMap Q) (.inl W))) :=
    (isConnected_openFace _ _).isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset hW subset_closure)
  have hsub {W : WhiteFace} : insert (vertex (medialMap Q) v) (openFace (medialMap Q) (.inl W)) ⊆
      cᶜ := insert_subset hv fun x hx hxc => disjoint_left.1 (disjoint_shadedPart W) hx (hc hxc)
  obtain ⟨x, hx, hxW⟩ := h
  have hx' := connectedComponentIn_eq hx
  have h₁ := (hpre hW).subset_connectedComponentIn (Or.inr hxW) hsub (mem_insert _ _)
  rw [← hx'] at h₁
  have h₂ := (hpre hW').subset_connectedComponentIn (mem_insert _ _) hsub
  rw [← connectedComponentIn_eq h₁] at h₂
  obtain ⟨y, hy⟩ := (isConnected_openFace (medialMap Q) (.inl W')).nonempty
  exact ⟨y, h₂ (Or.inr hy), hy⟩

/-- An edge of the given map whose two sides belong to one bigon is the only edge. -/
theorem edge_eq_edge [PreconnectedSpace (Surface (medialMap Q))] {d : IdealEdge}
    (h : Q.rot d = d) (h' : Q.rot (Q.flip d) = Q.flip d) (x : IdealEdge) : Q.edge x = Q.edge d := by
  have hrot (y : IdealEdge) : (Q.rot y = d ∨ Q.rot y = Q.flip d) ↔ (y = d ∨ y = Q.flip d) :=
    or_congr ⟨fun e => Q.rot.injective (e.trans h.symm), fun e => e ▸ h⟩
      ⟨fun e => Q.rot.injective (e.trans h'.symm), fun e => e ▸ h'⟩
  have hflip (y : IdealEdge) : (Q.flip y = d ∨ Q.flip y = Q.flip d) ↔ (y = d ∨ y = Q.flip d) := by
    rw [Q.flip.injective.eq_iff, or_comm, show Q.flip y = d ↔ y = Q.flip d from
      ⟨fun h => by rw [← h, Q.flip_flip], fun h => by rw [h, Q.flip_flip]⟩]
  have := apply_eq_apply (P := medialMap Q) (f := fun y => y.1 = d ∨ y.1 = Q.flip d)
    (fun _ => rfl) (fun y => ?_) (x, false) (d, false)
  · rcases (this.ge (Or.inl rfl) : x = d ∨ x = Q.flip d) with rfl | rfl
    exacts [rfl, edge_flip _]
  · obtain ⟨y, _ | _⟩ := y
    · exact propext (hrot y)
    · refine propext (((hrot _).symm.trans ?_).trans (hflip y))
      rw [show Q.rot ((((medialMap Q).rot⁻¹ * (medialMap Q).flip) (y, true)).1) = Q.flip y from
        Q.rot.apply_symm_apply _]

/-- A face that closes after two steps has only two darts. -/
theorem eq_or_eq_of_face_eq {d x : IdealEdge}
    (h : (Q.rot⁻¹ * Q.flip) ((Q.rot⁻¹ * Q.flip) d) = d) (hx : Q.face x = Q.face d) :
    x = d ∨ x = (Q.rot⁻¹ * Q.flip) d := by
  obtain ⟨k, rfl⟩ := ((Q.face_eq_iff _ _).1 hx.symm).exists_nat_pow_eq
  clear hx
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact ih.symm.imp (fun ih => (congrArg _ ih).trans h) (congrArg _)

/-- The white bigons, in terms of the given map. -/
theorem ncard_face_eq_two_iff {W : WhiteFace} :
    {d | (medialMap Q).face d = .inl W}.ncard = 2 ↔ ∃ d, Q.face d = W ∧
      (Q.rot⁻¹ * Q.flip) d ≠ d ∧ (Q.rot⁻¹ * Q.flip) ((Q.rot⁻¹ * Q.flip) d) = d := by
  set φ := Q.rot⁻¹ * Q.flip with hφ
  have hset : {d | (medialMap Q).face d = .inl W} = (fun x => (x, true)) '' {x | Q.face x = W} := by
    ext ⟨x, _ | _⟩
    · exact ⟨fun h => (Sum.inr_ne_inl h).elim, fun ⟨y, _, h⟩ => by simp at h⟩
    · exact ⟨fun h => ⟨x, Sum.inl_injective h, rfl⟩, fun ⟨y, hy, h⟩ => by
        obtain rfl : y = x := congrArg Prod.fst h
        exact congrArg Sum.inl hy⟩
  rw [hset, ncard_image_of_injective _ fun x y h => congrArg Prod.fst h, ncard_eq_two]
  constructor
  · rintro ⟨d, d', hne, h⟩
    have hd : Q.face d = W := h.ge (Or.inl rfl)
    have hd' : Q.face d' = W := h.ge (Or.inr rfl)
    have hstep (x : IdealEdge) (hx : Q.face x = W) : φ x = d ∨ φ x = d' :=
      h.le (((Q.face_eq_iff _ _).2 (sameCycle_apply_left.2 .rfl)).trans hx)
    have h₁ : φ d = d' := (hstep d hd).resolve_left fun h => hne
      (((Q.face_eq_iff d d').1 (hd.trans hd'.symm)).eq_of_left h)
    exact ⟨d, hd, h₁ ▸ hne.symm, (hstep _ (h₁ ▸ hd')).resolve_right fun h =>
      hne (φ.injective (h₁.trans (h.symm.trans (congrArg φ h₁))))⟩
  · rintro ⟨d, rfl, hne, h⟩
    refine ⟨d, φ d, hne.symm, Subset.antisymm (fun x hx => eq_or_eq_of_face_eq h hx) ?_⟩
    rintro x (rfl | rfl)
    exacts [rfl, (Q.face_eq_iff _ _).2 (sameCycle_apply_left.2 .rfl)]

/-- An arc across a shaded face between the ends of one of its edges bounds a part of the face with
this edge.  Inner points of this part have a neighbourhood in it, and near inner points of the edge
all of the face is in it. -/
theorem exists_part (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) {x : IdealEdge}
    {p q : Surface (medialMap Q)} {γ : Set (Surface (medialMap Q))} (hγ : IsArc γ p q)
    (hγF : γ \ {p, q} ⊆ openFace (medialMap Q) (.inr (Q.vert x)))
    (hE : IsArc (closedEdge (medialMap Q) (x, true)) q p) :
    ∃ K ⊆ closure (openFace (medialMap Q) (.inr (Q.vert x))), IsClosed K ∧
      closedEdge (medialMap Q) (x, true) ⊆ K ∧ ∀ y ∈ K, y ∉ γ → K ∈ 𝓝 y ∨
        y ∈ closedEdge (medialMap Q) (x, true) ∧
          ∃ N ∈ 𝓝 y, N ∩ openFace (medialMap Q) (.inr (Q.vert x)) ⊆ K := by
  obtain ⟨χ, hχ, hχF, hχr, -⟩ := exists_faceChart hne x
  set E := closedEdge (medialMap Q) (x, true) with hEdef
  set F := openFace (medialMap Q) (.inr (Q.vert x))
  have hEF : Disjoint E F := disjoint_closedEdge _ _ _
  have hEcl : E ⊆ closure F := by
    rw [hEdef, ← closedEdge_flip]
    exact closedEdge_subset_closure _ _
  have hC : IsJordanCurve (γ ∪ E) := by
    refine hγ.isJordanCurve_union hE (Subset.antisymm (fun y hy => ?_)
      (pair_subset ⟨hγ.left_mem, hE.right_mem⟩ ⟨hγ.right_mem, hE.left_mem⟩))
    by_contra h
    exact disjoint_left.1 hEF hy.2 (hγF ⟨hy.1, h⟩)
  have hCcl : γ ∪ E ⊆ closure F := by
    refine union_subset (fun y hy => ?_) hEcl
    by_cases h : y ∈ ({p, q} : Set _)
    · rcases h with rfl | rfl
      exacts [hEcl hE.right_mem, hEcl hE.left_mem]
    · exact subset_closure (hγF ⟨hy, h⟩)
  obtain ⟨V, hVF, hV, -, hVC, hCV⟩ := hC.exists_isOpen_subset hχ (hχF ▸ isOpen_openFace _ _)
    (hCcl.trans hχr.ge)
  refine ⟨V ∪ (γ ∪ E), union_subset (hVF.trans (hχF.trans_subset subset_closure)) hCcl, hVC,
    subset_union_right.trans subset_union_right, fun y hy hyγ => ?_⟩
  rcases hy with hy | hy | hy
  · exact Or.inl (Filter.mem_of_superset (hV.mem_nhds hy) subset_union_left)
  · exact (hyγ hy).elim
  · refine Or.inr ⟨hy, ?_⟩
    obtain ⟨z, rfl⟩ := hχr.ge (hEcl hy)
    obtain ⟨N, hN, hNV⟩ := exists_mem_nhds_inter_subset hχ hVF hV hVC hCV (Or.inr hy)
      ((hχ.continuous.continuousAt.eventually
        (hγ.isCompact.isClosed.isOpen_compl.eventually_mem hyγ)).mono
          fun w hw hw1 h => h.elim hw fun h => disjoint_left.1 hEF h (hχF.le ⟨w, hw1, rfl⟩))
    exact ⟨N, hN, hχF ▸ hNV.trans subset_union_left⟩

/-- **The simple product discs** pass through the two corners of a white bigon. -/
theorem IsProductCurve.exists_bigon_iff (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
    (e : Surface (medialMap Q) ≃ₜ TameDisc.Sphere) {c : Set (Surface (medialMap Q))}
    (hc : IsProductCurve c) {s : Sym2 IdealVertex} (h : Joins c s) :
    (∃ W, {d | (medialMap Q).face d = .inl W}.ncard = 2 ∧ ∃ b ∉ c, ∀ W',
      (connectedComponentIn cᶜ b ∩ openFace (medialMap Q) (.inl W')).Nonempty ↔ W' = W) ↔
      s ∈ (simpleDiscGraph Q).edgeSet := by
  have := preconnectedSpace_of_homeomorph e
  simp only [ncard_face_eq_two_iff]
  set φ := Q.rot⁻¹ * Q.flip with hφ
  obtain ⟨s', hs', h'⟩ := hc.exists_joins hne
  obtain rfl : s = s' := Sym2.ext fun v => (h v).symm.trans (h' v)
  have hφr (x : IdealEdge) : Q.rot (φ x) = Q.flip x := Q.rot.apply_symm_apply _
  have hφf (x : IdealEdge) : Q.face (φ x) = Q.face x :=
    (Q.face_eq_iff _ _).2 (sameCycle_apply_left.2 .rfl)
  constructor
  · rintro ⟨_, ⟨d, rfl, hd, hd'⟩, b, hb, hbW⟩
    -- no edge has the bigon on both sides
    have hedge (x : IdealEdge) (hx : φ x = Q.flip x) (hx' : φ (φ x) = x) : False := by
      have h₁ : Q.rot (Q.flip x) = Q.flip x := by rw [← hx, hφr, hx]
      have h₂ : Q.rot x = x := by rw [← hx', hφr, hx', hx, Q.flip_flip]
      induction s with
      | _ u v =>
      obtain ⟨y, rfl⟩ := Q.edge_surjective u
      obtain ⟨z, rfl⟩ := Q.edge_surjective v
      exact ((SimpleGraph.mem_edgeSet _).1 hs').ne
        ((edge_eq_edge h₂ h₁ y).trans (edge_eq_edge h₂ h₁ z).symm)
    -- the disc passes through its corners
    have key (x : IdealEdge) (hx : Q.face x = Q.face d) (hx' : φ (φ x) = x) :
        Q.edge x ∈ s := by
      rw [← h]
      by_contra hxc
      have := (hbW _).1 (inter_openFace_nonempty hc.subset_shadedPart hxc
        (W' := Q.face (Q.flip x)) ((vertex_mem_closure_iff _).2 ⟨(φ x, true), ?_, ?_⟩)
        ((vertex_mem_closure_iff _).2 ⟨(φ (Q.flip x), true), ?_, ?_⟩) ((hbW _).2 rfl))
      · rcases eq_or_eq_of_face_eq hx' (this.trans hx.symm) with h | h
        exacts [Q.flip_ne x h, hedge x h.symm hx']
      · exact (congrArg Q.edge (hφr x)).trans (edge_flip x)
      · exact congrArg Sum.inl ((hφf x).trans hx)
      · exact congrArg Q.edge ((hφr _).trans (Q.flip_flip x))
      · exact congrArg Sum.inl (hφf _)
    obtain rfl := (Sym2.mem_and_mem_iff fun h => ((Q.edge_eq_iff _ _).1 h).elim hd
      fun h => hedge d h hd').1 ⟨key d rfl hd', key (φ d) (hφf d) (congrArg φ hd')⟩
    exact ⟨hs', d, rfl, rfl, hd'⟩
  · induction s with
    | _ u v =>
    rintro ⟨hadj, d, rfl, rfl, hdd⟩
    have hrot : Q.rot d = Q.flip (φ d) := by rw [← hφr, hdd]
    -- the two arcs of the curve
    obtain ⟨α, β, rfl, hα, hβ, hαF, hβF⟩ : ∃ α β, c = α ∪ β ∧
        IsArc α (vertex _ (Q.edge d)) (vertex _ (Q.edge (φ d))) ∧
        IsArc β (vertex _ (Q.edge d)) (vertex _ (Q.edge (φ d))) ∧
        α \ {vertex _ (Q.edge d), vertex _ (Q.edge (φ d))} ⊆ openFace _ (.inr (Q.vert d)) ∧
        β \ {vertex _ (Q.edge d), vertex _ (Q.edge (φ d))} ⊆ openFace _ (.inr (Q.vert (φ d))) := by
      have hv : Q.vert (φ d) = Q.vert (Q.flip d) := (Q.vert_eq_iff _ _).2 ⟨1, hφr d⟩
      obtain ⟨-, d₀, _, hd₀, -, -, -, α, β, hαβ, hα, hβ, hαF, hβF⟩ := hc.exists_arcs hne h
      rcases (Q.edge_eq_iff _ _).1 hd₀.symm with rfl | rfl
      · exact ⟨α, β, hαβ, hα, hβ, hαF, hv ▸ hβF⟩
      · rw [Q.flip_flip] at hβF
        exact ⟨β, α, hαβ.trans (union_comm _ _), hβ, hα, hβF, hv ▸ hαF⟩
    -- the bigon and the parts of the two shaded faces up to the curve
    have hv₁ : (medialMap Q).vert (d, true) = Q.edge (φ d) :=
      (congrArg Q.edge hrot).trans (edge_flip _)
    have hv₂ : (medialMap Q).vert (φ d, true) = Q.edge d :=
      (congrArg Q.edge (hφr d)).trans (edge_flip _)
    obtain ⟨K₁, hK₁F, hK₁, hEK₁, hloc₁⟩ := exists_part hne hα hαF
      (hv₁ ▸ isArc_closedEdge (medialMap Q) (d := (d, true)) (hv₁.trans_ne hadj.ne.symm))
    obtain ⟨K₂, hK₂F, hK₂, hEK₂, hloc₂⟩ := exists_part hne hβ hβF
      (hv₂ ▸ (isArc_closedEdge (medialMap Q) (d := (φ d, true)) (hv₂.trans_ne hadj.ne)).symm)
    set K := closure (openFace (medialMap Q) (.inl (Q.face d))) ∪ K₁ ∪ K₂ with hKdef
    have hK : IsClosed K := (isClosed_closure.union hK₁).union hK₂
    have hloc {x : IdealEdge} {γ K' : Set (Surface (medialMap Q))} (hx : Q.face x = Q.face d)
        (hK' : K' ⊆ K) (hγ : γ ⊆ α ∪ β) (hE : closedEdge (medialMap Q) (x, true) ⊆ K')
        (hEv : ∀ v, vertex _ v ∈ closedEdge (medialMap Q) (x, true) → vertex _ v ∈ α ∪ β)
        (hloc : ∀ y ∈ K', y ∉ γ → K' ∈ 𝓝 y ∨ y ∈ closedEdge (medialMap Q) (x, true) ∧
          ∃ N ∈ 𝓝 y, N ∩ openFace (medialMap Q) (.inr (Q.vert x)) ⊆ K') :
        ∀ y ∈ K', y ∉ α ∪ β → K ∈ 𝓝 y := by
      intro y hy hyc
      rcases hloc y hy fun h => hyc (hγ h) with h | ⟨hyE, N, hN, hNK⟩
      · exact Filter.mem_of_superset h hK'
      · filter_upwards [hN, union_mem_nhds hyE (by rintro ⟨v, rfl⟩; exact hyc (hEv v hyE))]
        rintro z hz ((h | h) | h)
        · exact Or.inl (Or.inl (subset_closure (hx ▸ h)))
        · exact hK' (hE h)
        · exact hK' (hNK ⟨hz, h⟩)
    have h₁ := hloc rfl (subset_union_right.trans subset_union_left) subset_union_left hEK₁ (by
      rintro v ⟨x, -, hx⟩
      rw [h, Sym2.mem_iff]
      rcases point_eq_vertex_iff.1 hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [Or.inr hv₁, Or.inl rfl]) hloc₁
    have h₂ := hloc (hφf d) subset_union_right subset_union_right hEK₂ (by
      rintro v ⟨x, -, hx⟩
      rw [h, Sym2.mem_iff]
      rcases point_eq_vertex_iff.1 hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [Or.inl hv₂, Or.inr rfl]) hloc₂
    have hnhds : ∀ y ∈ K, y ∉ α ∪ β → y ∈ interior K := by
      simp only [mem_interior_iff_mem_nhds]
      rintro y ((hy | hy) | hy) hyc
      · by_cases hyo : y ∈ openFace _ (.inl (Q.face d))
        · exact Filter.mem_of_superset ((isOpen_openFace _ _).mem_nhds hyo)
            (subset_closure.trans (subset_union_left.trans subset_union_left))
        · obtain ⟨⟨x, _ | _⟩, hx, hyx⟩ := exists_mem_closedEdge hy hyo
          · exact (Sum.inr_ne_inl hx).elim
          · rcases eq_or_eq_of_face_eq hdd (Sum.inl_injective hx) with rfl | rfl
            exacts [h₁ y (hEK₁ hyx) hyc, h₂ y (hEK₂ hyx) hyc]
      exacts [h₁ y hy hyc, h₂ y hy hyc]
    -- they make one side of the curve
    obtain ⟨b, hb⟩ := (isConnected_openFace (medialMap Q) (.inl (Q.face d))).nonempty
    have hbc : b ∉ α ∪ β := fun h =>
      disjoint_left.1 (disjoint_shadedPart _) hb (hc.subset_shadedPart h)
    have hbK : b ∈ K := Or.inl (Or.inl (subset_closure hb))
    have hU : connectedComponentIn (α ∪ β)ᶜ b ⊆ interior K :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
        hK.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun y hy => by
          by_cases hyK : y ∈ K
          exacts [Or.inl (hnhds y hyK (connectedComponentIn_subset _ _ hy)), Or.inr hyK])
        ⟨b, mem_connectedComponentIn hbc, hnhds b hbK hbc⟩
    refine ⟨Q.face d, ⟨d, rfl, fun h => hadj.ne (congrArg Q.edge h).symm, hdd⟩, b, hbc, fun W =>
      ⟨fun ⟨y, hy, hyW⟩ => ?_, fun hW => ⟨b, mem_connectedComponentIn hbc, hW ▸ hb⟩⟩⟩
    have hoff {F : WhiteFace ⊕ ShadedFace} (hF : .inl W ≠ F)
        (hy : y ∈ closure (openFace (medialMap Q) F)) : False :=
      disjoint_left.1 ((disjoint_openFace _ hF).closure_right (isOpen_openFace _ _)) hyW hy
    rcases interior_subset (hU hy) with (hy | hy) | hy
    · by_contra hW
      exact hoff (Sum.inl_injective.ne hW) hy
    exacts [(hoff Sum.inl_ne_inr (hK₁F hy)).elim, (hoff Sum.inl_ne_inr (hK₂F hy)).elim]

end FurtherTheory.MapSurface
