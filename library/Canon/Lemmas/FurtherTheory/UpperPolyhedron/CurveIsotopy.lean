/-
The boundary curves of product discs with given ideal vertices.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Sides
import Canon.Lemmas.FurtherTheory.TameDisc.Slide
import Canon.Lemmas.FurtherTheory.TameDisc.Spoke
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.CurveVertices

/-!
# Product curves through two ideal vertices

Two arcs between two ideal vertices, across two different shaded faces, make the boundary curve of
an essential product disc.  If the same two shaded faces meet at two ideal vertices, radii of these
faces give such a curve.  Every other one through these ideal vertices is isotopic to it, because an
arc across a disc slides to every other one with the same ends.

## Main definitions

* `FurtherTheory.MapSurface.IsFaceChart`: a closed disc that covers a shaded face.

## Main results

* `FurtherTheory.MapSurface.isProductCurve_union`: product curves from arcs.
* `FurtherTheory.MapSurface.exists_isProductCurve`: product curves exist.
* `FurtherTheory.MapSurface.IsProductCurve.exists_isotopy`: they are unique up to isotopy.
-/

open Jordan Metric Set Topology

namespace FurtherTheory.MapSurface

open TameDisc

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}

/-- A Jordan curve has white faces on both sides if it runs in two different shaded faces. -/
theorem whitePart_inter_nonempty (e : Surface (medialMap Q) ≃ₜ Sphere)
    {c : Set (Surface (medialMap Q))} (hc : IsJordanCurve c) {F F' : ShadedFace} (hF : F ≠ F')
    (h : (c ∩ openFace (medialMap Q) (.inr F)).Nonempty)
    (h' : (c ∩ openFace (medialMap Q) (.inr F')).Nonempty) {b : Surface (medialMap Q)}
    (hb : b ∉ c) : (connectedComponentIn cᶜ b ∩ whitePart (medialMap Q)).Nonempty := by
  by_contra! hW
  have hcl : c ⊆ closure (connectedComponentIn cᶜ b) := by
    obtain ⟨γ, hγ, hγi, rfl⟩ := hc
    have := subset_closure_connectedComponentIn (c := e '' range γ)
      ⟨e ∘ γ, e.continuous.comp hγ, e.injective.comp hγi, range_comp e γ⟩ (y := e b)
      (fun h => hb (e.injective.mem_set_image.1 h))
    rw [← e.image_compl, ← e.image_connectedComponentIn hb, ← e.image_closure] at this
    exact (image_subset_image_iff e.injective).1 this
  have hVo : IsOpen (connectedComponentIn cᶜ b) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : LocallyConnectedSpace Sphere :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    have : LocallyConnectedSpace (Surface (medialMap Q)) := e.isOpenEmbedding.locallyConnectedSpace
    obtain ⟨γ, hγ, -, rfl⟩ := hc
    exact (isCompact_range hγ).isClosed.isOpen_compl.connectedComponentIn
  have hVc : IsPreconnected (connectedComponentIn cᶜ b) := isPreconnected_connectedComponentIn
  set V := connectedComponentIn cᶜ b
  have hsub : V ⊆ ⋃ F, openFace (medialMap Q) (.inr F) := fun v hv => by
    by_contra hvF
    exact (mem_closure_iff.1 (mem_closure_whitePart hvF) V hVo hv).ne_empty hW
  have hmeet {F : ShadedFace} (h : (c ∩ openFace (medialMap Q) (.inr F)).Nonempty) :
      (V ∩ openFace (medialMap Q) (.inr F)).Nonempty := by
    obtain ⟨v, hv, hvF⟩ := h
    exact inter_comm _ _ ▸ mem_closure_iff.1 (hcl hv) _ (isOpen_openFace _ _) hvF
  obtain ⟨v, -, hv, hv'⟩ := hVc _ (⋃ G ∈ {G | G ≠ F}, openFace (medialMap Q) (.inr G))
    (isOpen_openFace _ (.inr F)) (isOpen_biUnion fun G _ => isOpen_openFace _ _) (fun v hv => by
      obtain ⟨G, hG⟩ := mem_iUnion.1 (hsub hv)
      by_cases h : G = F
      · exact Or.inl (h ▸ hG)
      · exact Or.inr (mem_biUnion h hG)) (hmeet h) ((hmeet h').mono
        (inter_subset_inter_right _ fun v hv => mem_biUnion hF.symm hv))
  obtain ⟨G, hG, hvG⟩ := mem_iUnion₂.1 hv'
  exact Set.disjoint_left.1 (disjoint_openFace _ fun h => hG (Sum.inr_injective h)) hvG hv

/-- **Product curves from arcs.**  Two arcs between two ideal vertices, across two different shaded
faces, make a product curve. -/
theorem isProductCurve_union (e : Surface (medialMap Q) ≃ₜ Sphere) {F F' : ShadedFace} (hF : F ≠ F')
    {u v : IdealVertex} {α β : Set (Surface (medialMap Q))}
    (hα : IsArc α (vertex _ u) (vertex _ v)) (hβ : IsArc β (vertex _ u) (vertex _ v))
    (hαF : α \ {vertex _ u, vertex _ v} ⊆ openFace _ (.inr F))
    (hβF : β \ {vertex _ u, vertex _ v} ⊆ openFace _ (.inr F')) :
    IsProductCurve (α ∪ β) ∧ Joins (α ∪ β) s(u, v) := by
  have hd := disjoint_openFace (medialMap Q) (F := .inr F) (F' := .inr F') fun h =>
    hF (Sum.inr_injective h)
  have hJ : IsJordanCurve (α ∪ β) := by
    refine hα.isJordanCurve_union hβ.symm (Subset.antisymm (fun x hx => ?_)
      (pair_subset ⟨hα.left_mem, hβ.left_mem⟩ ⟨hα.right_mem, hβ.right_mem⟩))
    by_contra h
    exact Set.disjoint_left.1 hd (hαF ⟨hx.1, h⟩) (hβF ⟨hx.2, h⟩)
  have hmeet {α : Set (Surface (medialMap Q))} {F : ShadedFace}
      (hα : IsArc α (vertex _ u) (vertex _ v))
      (hαF : α \ {vertex _ u, vertex _ v} ⊆ openFace _ (.inr F)) :
      (α ∩ openFace (medialMap Q) (.inr F)).Nonempty := by
    obtain ⟨x, hx, hxu, hxv⟩ := hα.exists_mem_ne
    exact ⟨x, hx, hαF ⟨hx, fun h => h.elim hxu hxv⟩⟩
  have hj : Joins (α ∪ β) s(u, v) := fun x => by
    rw [Sym2.mem_iff, ← (vertex_injective (medialMap Q)).eq_iff,
      ← (vertex_injective (medialMap Q)).eq_iff]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hx
      exact h.elim (fun h => vertex_notMem_openFace _ _ _ (hαF ⟨h, hx⟩))
        fun h => vertex_notMem_openFace _ _ _ (hβF ⟨h, hx⟩)
    · rintro (h | h) <;> rw [h]
      exacts [Or.inl hα.left_mem, Or.inl hα.right_mem]
  refine ⟨⟨hJ, ?_, ?_, fun b => whitePart_inter_nonempty e hJ hF
    ((hmeet hα hαF).mono (inter_subset_inter_left _ subset_union_left))
    ((hmeet hβ hβF).mono (inter_subset_inter_left _ subset_union_right))⟩, hj⟩
  · have hsub {α : Set (Surface (medialMap Q))} {F : ShadedFace}
        (hαF : α \ {vertex _ u, vertex _ v} ⊆ openFace _ (.inr F)) : α ⊆ shadedPart _ := by
      intro x hx
      rw [shadedPart_eq]
      by_cases h : x ∈ ({vertex _ u, vertex _ v} : Set _)
      · exact Or.inl (h.elim (fun h => ⟨u, h.symm⟩) fun h => ⟨v, h.symm⟩)
      · exact Or.inr (mem_iUnion.2 ⟨F, hαF ⟨hx, h⟩⟩)
    exact union_subset (hsub hαF) (hsub hβF)
  · rw [show {w | vertex (medialMap Q) w ∈ α ∪ β} = {u, v} from
      Set.ext fun w => (hj w).trans Sym2.mem_iff, ncard_pair]
    exact fun h => hα.ne (congrArg _ h)

/-- The closed disc `χ` covers the shaded face `F`. -/
structure IsFaceChart (χ : closedBall (0 : ℂ) 1 → Surface (medialMap Q)) (F : ShadedFace) :
    Prop where
  /-- The disc is embedded. -/
  isEmbedding : IsEmbedding χ
  /-- The open disc covers the open face. -/
  image_eq : χ '' {z | ‖z.1‖ < 1} = openFace _ (.inr F)
  /-- The closed disc covers the closed face. -/
  range_eq : range χ = closure (openFace _ (.inr F))

/-- The shaded faces are discs, with their ideal vertices on the circle. -/
theorem exists_isFaceChart (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) (d : IdealEdge) :
    ∃ χ, IsFaceChart χ (Q.vert d) ∧ ∀ d', Q.vert d' = Q.vert d →
      ∃ z, ‖z.1‖ = 1 ∧ χ z = vertex (medialMap Q) (Q.edge d') := by
  obtain ⟨χ, hχ, hχF, hχr, hχv, -⟩ := exists_faceChart hne d
  refine ⟨χ, ⟨hχ, hχF, hχr⟩, fun d' hd' => ?_⟩
  obtain ⟨k, rfl⟩ := ((Q.vert_eq_iff _ _).1 hd'.symm).exists_nat_pow_eq
  exact ⟨⟨Polygon.turn _ k, mem_closedBall_zero_iff.2 Polygon.norm_turn.le⟩, Polygon.norm_turn,
    hχv k _ rfl⟩

variable {χ ψ : closedBall (0 : ℂ) 1 → Surface (medialMap Q)} {F F' : ShadedFace}
  {u v : IdealVertex} {z z' w w' : closedBall (0 : ℂ) 1}

/-- The inside of a shaded face is off the other ones. -/
theorem IsFaceChart.disjoint (hχ : IsFaceChart χ F) (hψ : IsFaceChart ψ F') (hF : F ≠ F') :
    Disjoint (χ '' {z | ‖z.1‖ < 1}) (range ψ) := by
  rw [hχ.image_eq, hψ.range_eq]
  exact (disjoint_openFace _ fun h => hF (Sum.inr_injective h)).closure_right (isOpen_openFace _ _)

/-- Two radii make an arc across the face. -/
theorem IsFaceChart.spoke_union_sdiff_subset (hχ : IsFaceChart χ F) (hz : ‖z.1‖ = 1)
    (hz' : ‖z'.1‖ = 1) : (spoke χ z ∪ spoke χ z') \ {χ z, χ z'} ⊆ openFace _ (.inr F) := by
  rw [← hχ.image_eq]
  rintro x ⟨hx | hx, h⟩
  · exact (spoke_subset hz hx).resolve_left fun h' => h (Or.inl h')
  · exact (spoke_subset hz' hx).resolve_left fun h' => h (Or.inr h')

/-- **The standard curve** through two ideal vertices that two shaded faces share consists of radii
of the faces. -/
theorem isProductCurve_spoke (e : Surface (medialMap Q) ≃ₜ Sphere) (hχ : IsFaceChart χ F)
    (hψ : IsFaceChart ψ F') (hF : F ≠ F') (hz : ‖z.1‖ = 1) (hz' : ‖z'.1‖ = 1) (hw : ‖w.1‖ = 1)
    (hw' : ‖w'.1‖ = 1) (hzu : χ z = vertex _ u) (hzv : χ z' = vertex _ v) (hwu : ψ w = vertex _ u)
    (hwv : ψ w' = vertex _ v) (huv : u ≠ v) :
    IsProductCurve (spoke χ z ∪ spoke ψ w ∪ (spoke χ z' ∪ spoke ψ w')) ∧
      Joins (spoke χ z ∪ spoke ψ w ∪ (spoke χ z' ∪ spoke ψ w')) s(u, v) := by
  have hzz : z ≠ z' := fun h => huv (vertex_injective _ (hzu.symm.trans (h ▸ hzv)))
  have hww : w ≠ w' := fun h => huv (vertex_injective _ (hwu.symm.trans (h ▸ hwv)))
  rw [union_union_union_comm]
  exact isProductCurve_union e hF (hzu ▸ hzv ▸ isArc_spoke_union hχ.isEmbedding hz hz' hzz)
    (hwu ▸ hwv ▸ isArc_spoke_union hψ.isEmbedding hw hw' hww)
    (hzu ▸ hzv ▸ hχ.spoke_union_sdiff_subset hz hz')
    (hwu ▸ hwv ▸ hψ.spoke_union_sdiff_subset hw hw')

/-- Two adjacent ideal vertices lie on edges of `Q` between the same two vertices. -/
theorem exists_parallel {a : IdealEdge} (h : (discGraph Q).Adj (Q.edge a) v) :
    ∃ b, Q.edge b = v ∧ Q.vert b = Q.vert a ∧ Q.vert (Q.flip b) = Q.vert (Q.flip a) := by
  obtain ⟨-, a', b, ha, rfl, h₁, h₂, -⟩ := h
  obtain rfl | rfl := (Q.edge_eq_iff _ _).1 ha
  · exact ⟨b, rfl, h₁.symm, h₂.symm⟩
  · exact ⟨Q.flip b, edge_flip b, h₂.symm, by rw [Q.flip_flip, Q.flip_flip, h₁]⟩

/-- **Existence of product curves.**  Two ideal vertices at which the same two shaded faces meet are
joined by a product curve. -/
theorem exists_isProductCurve (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
    (e : Surface (medialMap Q) ≃ₜ Sphere) {s : Sym2 IdealVertex} (hs : s ∈ (discGraph Q).edgeSet) :
    ∃ c : Set (Surface (medialMap Q)), IsProductCurve c ∧ Joins c s := by
  induction s with
  | _ u v =>
  obtain ⟨a, rfl⟩ := Q.edge_surjective u
  have hab : (discGraph Q).Adj (Q.edge a) v := hs
  obtain ⟨b, rfl, h₁, h₂⟩ := exists_parallel hab
  obtain ⟨χ, hχ, hχv⟩ := exists_isFaceChart hne a
  obtain ⟨ψ, hψ, hψv⟩ := exists_isFaceChart hne (Q.flip a)
  obtain ⟨z, hz, hza⟩ := hχv a rfl
  obtain ⟨z', hz', hzb⟩ := hχv b h₁
  obtain ⟨w, hw, hwa⟩ := hψv (Q.flip a) rfl
  obtain ⟨w', hw', hwb⟩ := hψv (Q.flip b) h₂
  rw [edge_flip] at hwa hwb
  exact ⟨_, isProductCurve_spoke e hχ hψ (hne a) hz hz' hw hw' hza hzb hwa hwb hab.ne⟩

/-- **Uniqueness of product curves.**  Two product curves through the same ideal vertices are
isotopic. -/
theorem IsProductCurve.exists_isotopy (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
    {c c' : Set (Surface (medialMap Q))} (hc : IsProductCurve c) (hc' : IsProductCurve c')
    {s : Sym2 IdealVertex} (h : Joins c s) (h' : Joins c' s) :
    ∃ g : unitInterval → Surface (medialMap Q) ≃ₜ Surface (medialMap Q),
      Continuous (fun p : unitInterval × Surface (medialMap Q) => g p.1 p.2) ∧
      g 0 = Homeomorph.refl _ ∧
      (∀ t, g t '' shadedPart (medialMap Q) = shadedPart (medialMap Q)) ∧ g 1 '' c = c' := by
  induction s with
  | _ u v =>
  obtain ⟨-, a, b, rfl, rfl, -, -, α, β, rfl, hα, hβ, hαF, hβF⟩ := hc.exists_arcs hne h
  obtain ⟨α', β', rfl, hα', hβ', hαF', hβF'⟩ : ∃ α' β' : Set (Surface (medialMap Q)), c' = α' ∪ β' ∧
      IsArc α' (vertex (medialMap Q) (Q.edge a)) (vertex (medialMap Q) (Q.edge b)) ∧
      IsArc β' (vertex (medialMap Q) (Q.edge a)) (vertex (medialMap Q) (Q.edge b)) ∧
      α' \ {vertex (medialMap Q) (Q.edge a), vertex (medialMap Q) (Q.edge b)} ⊆
        openFace (medialMap Q) (.inr (Q.vert a)) ∧
      β' \ {vertex (medialMap Q) (Q.edge a), vertex (medialMap Q) (Q.edge b)} ⊆
        openFace (medialMap Q) (.inr (Q.vert (Q.flip a))) := by
    obtain ⟨-, a', b', ha, -, -, -, α', β', h₁, h₂, h₃, h₄, h₅⟩ := hc'.exists_arcs hne h'
    obtain rfl | rfl := (Q.edge_eq_iff _ _).1 ha
    · exact ⟨α', β', h₁, h₂, h₃, h₄, h₅⟩
    · exact ⟨β', α', h₁.trans (union_comm _ _), h₃, h₂, h₅, by rwa [Q.flip_flip]⟩
  obtain ⟨χ, hχ, -⟩ := exists_isFaceChart hne a
  obtain ⟨ψ, hψ, -⟩ := exists_isFaceChart hne (Q.flip a)
  have hoff (v : IdealVertex) :
      vertex (medialMap Q) v ∉ χ '' {z | ‖z.1‖ < 1} ∪ ψ '' {z | ‖z.1‖ < 1} := by
    rw [hχ.image_eq, hψ.image_eq]
    exact fun h => h.elim (vertex_notMem_openFace _ _ _) (vertex_notMem_openFace _ _ _)
  obtain ⟨g, hg, hg0, hgO, hg1⟩ := exists_slide_union hχ.isEmbedding hψ.isEmbedding
    (hχ.image_eq ▸ isOpen_openFace _ _) (hψ.image_eq ▸ isOpen_openFace _ _)
    ((hχ.disjoint hψ (hne a)).mono_right (image_subset_range _ _)) (hoff _) (hoff _) hα hα'
    (hχ.image_eq ▸ hαF) (hχ.image_eq ▸ hαF') hβ hβ' (hψ.image_eq ▸ hβF) (hψ.image_eq ▸ hβF')
  refine ⟨g, hg, hg0, fun t => image_eq_of_forall_notMem (hgO t) ?_, hg1⟩
  rw [hχ.image_eq, hψ.image_eq]
  exact union_subset (fun x hx => Or.inr (mem_iUnion.2 ⟨_, hx⟩))
    fun x hx => Or.inr (mem_iUnion.2 ⟨_, hx⟩)

end FurtherTheory.MapSurface
