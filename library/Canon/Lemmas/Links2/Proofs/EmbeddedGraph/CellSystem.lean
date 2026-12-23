import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Published2.EmbeddedGraph
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.CellSystem
import Mathlib.Combinatorics.Graph.Simple

/-!
# Cell systems and embedded graphs

A cell system of the proofs consists of closed discs and arcs that cut a space into cells. The
finite cell systems are the official embedded graphs without loops all of whose faces are closed
2-cells.

## Main definitions and results

* `Published2.Links.CellSystem.graph`: the graph of the arcs.
* `Published2.Links.CellSystem.exists_graph_eq_iff`: which graphs arise.
-/

open Set Metric Topology Graph
open NormalSurfaces.Conjugacy (CellSystem)
open Published2.EmbeddedGraph

namespace Published2.Links.CellSystem

universe u

variable {X : Type u} [TopologicalSpace X] {ι κ : Type*} (C : CellSystem X ι κ)

/-- An arc that contains an inner point of another arc is that arc. -/
theorem eq_of_mem_range {a b : κ} {s : unitInterval} (h0 : 0 < s) (h1 : s < 1)
    (h : C.arc a s ∈ range (C.arc b)) : a = b := by
  obtain ⟨t, ht⟩ := h
  by_contra hab
  exact (C.eq_zero_or_one a b s t hab ht.symm).elim h0.ne' h1.ne

/-- The graph whose edges are the arcs of a cell system. -/
def graph : Graph X (Set X) where
  vertexSet := {x | ∃ a, x = C.arc a 0 ∨ x = C.arc a 1}
  IsLink e x y := ∃ a, e = range (C.arc a) ∧
    (x = C.arc a 0 ∧ y = C.arc a 1 ∨ x = C.arc a 1 ∧ y = C.arc a 0)
  isLink_symm e _ := ⟨fun x y ⟨a, he, h⟩ => ⟨a, he, h.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨a, rfl, h⟩ ⟨b, he, h'⟩
    obtain ⟨s, h0, h1⟩ := exists_between (zero_lt_one (α := unitInterval))
    obtain rfl := eq_of_mem_range C h0 h1 (he ▸ mem_range_self s)
    grind
  left_mem_of_isLink := by
    rintro e x y ⟨a, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    exacts [⟨a, .inl rfl⟩, ⟨a, .inr rfl⟩]

/-- The edges are the arcs. -/
theorem mem_edgeSet {e : Set X} : e ∈ E(graph C) ↔ ∃ a, e = range (C.arc a) :=
  ⟨fun ⟨_, _, a, h, _⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨_, _, a, h, .inl ⟨rfl, rfl⟩⟩⟩

/-- The points of the graph are those of the arcs. -/
theorem carrier_graph : carrier (graph C) = ⋃ a, range (C.arc a) := by
  refine (union_subset ?_ (sUnion_subset fun e he => ?_)).antisymm
    (iUnion_subset fun a => subset_union_of_subset_right
      (subset_sUnion_of_mem ((mem_edgeSet C).2 ⟨a, rfl⟩)) _)
  · rintro _ ⟨a, rfl | rfl⟩ <;> exact mem_iUnion_of_mem a (mem_range_self _)
  · obtain ⟨a, rfl⟩ := (mem_edgeSet C).1 he
    exact subset_iUnion (fun a => range (C.arc a)) a

/-- The graph has no loops. -/
instance : (graph C).Loopless where
  not_isLoopAt := by
    rintro e x ⟨a, -, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact zero_ne_one (C.injective_arc a (h.symm.trans h'))
    · exact zero_ne_one (C.injective_arc a (h'.symm.trans h))

/-- The graph of a finite cell system is embedded. -/
theorem isEmbedded_graph [Finite κ] : IsEmbedded (graph C) where
  finite_vertexSet := ((finite_range fun a => C.arc a 0).union
    (finite_range fun a => C.arc a 1)).subset fun _ ⟨a, h⟩ =>
      h.imp (fun h => ⟨a, h.symm⟩) fun h => ⟨a, h.symm⟩
  finite_edgeSet := (finite_range fun a => range (C.arc a)).subset fun _ he =>
    let ⟨a, h⟩ := (mem_edgeSet C).1 he
    ⟨a, h.symm⟩
  exists_path := by
    rintro e x y ⟨a, rfl, h⟩
    let γ : Path (C.arc a 0) (C.arc a 1) := ⟨C.arc a, rfl, rfl⟩
    have hi : Function.Injective γ := C.injective_arc a
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · exact ⟨γ, rfl, hi.injOn, hi.injOn⟩
    · have hi' : Function.Injective γ.symm := hi.comp unitInterval.symm_bijective.injective
      exact ⟨γ.symm, γ.symm_range, hi'.injOn, hi'.injOn⟩
  eq_or_eq_of_mem := by
    rintro e x y z ⟨a, rfl, h⟩ ⟨b, hz⟩ ⟨s, rfl⟩
    have : s = 0 ∨ s = 1 := by
      by_cases hab : a = b
      · subst hab
        exact hz.imp (C.injective_arc a ·) (C.injective_arc a ·)
      · exact hz.elim (C.eq_zero_or_one a b s 0 hab) (C.eq_zero_or_one a b s 1 hab)
    grind
  inter_subset := by
    intro e f he hf hne x hx
    obtain ⟨a, rfl⟩ := (mem_edgeSet C).1 he
    obtain ⟨b, rfl⟩ := (mem_edgeSet C).1 hf
    obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
    obtain rfl | rfl := C.eq_zero_or_one a b s t (fun h => hne (h ▸ rfl)) ht.symm
    exacts [⟨a, .inl rfl⟩, ⟨a, .inr rfl⟩]

/-- The open disc of a cell system. -/
abbrev openCell (i : ι) : Set X := C.cell i '' {z | (z : ℂ) ∈ ball 0 1}

/-- The open discs avoid the graph. -/
theorem openCell_subset (i : ι) : openCell C i ⊆ (carrier (graph C))ᶜ := by
  rintro _ ⟨z, hz, rfl⟩ h
  obtain ⟨a, ha⟩ := mem_iUnion.1 (carrier_graph C ▸ h)
  exact C.notMem_arc i z a (mem_ball_zero_iff.1 hz) ha

/-- A point off the graph lies in an open disc. -/
theorem exists_mem_openCell {x : X} (hx : x ∉ carrier (graph C)) : ∃ i, x ∈ openCell C i := by
  obtain ⟨i, z, rfl⟩ := C.cover x
  refine ⟨i, z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h => hx ?_), rfl⟩
  rw [carrier_graph]
  exact mem_iUnion.2 (C.rim_subset i z h)

/-- The open disc as a part of the closed disc. -/
theorem image_val_ball : (Subtype.val '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball 0 1}) =
    ball 0 1 :=
  (Subtype.image_preimage_coe _ _).trans (inter_eq_self_of_subset_right ball_subset_closedBall)

/-- The open disc is dense in the closed disc. -/
theorem dense_ball : Dense {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball 0 1} := by
  rw [Subtype.dense_iff, image_val_ball, closure_ball _ one_ne_zero]

/-- The open discs are connected. -/
theorem isPreconnected_openCell (i : ι) : IsPreconnected (openCell C i) := by
  refine IsPreconnected.image ?_ _ (C.cell i).continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_val_ball]
  exact (convex_ball 0 1).isPreconnected

variable [T2Space X] [Finite ι]

/-- The component of a point of an open disc is that disc. -/
theorem connectedComponentIn_eq_openCell {i : ι} {x : X} (hx : x ∈ openCell C i) :
    connectedComponentIn (carrier (graph C))ᶜ x = openCell C i := by
  refine subset_antisymm ?_
    ((isPreconnected_openCell C i).subset_connectedComponentIn hx (openCell_subset C i))
  have hx' := mem_connectedComponentIn (openCell_subset C i hx)
  have hcl (j : ι) : IsClosed (range (C.cell j)) := (isCompact_range (C.cell j).continuous).isClosed
  have hmem {j : ι} {y : X} (hy : y ∉ carrier (graph C)) (hj : y ∈ range (C.cell j)) :
      y ∈ openCell C j := by
    obtain ⟨z, rfl⟩ := hj
    refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h => hy ?_), rfl⟩
    exact carrier_graph C ▸ mem_iUnion.2 (C.rim_subset j z h)
  have heq {j : ι} {y : X} (hi : y ∈ openCell C i) (hj : y ∈ range (C.cell j)) : i = j := by
    obtain ⟨z, hz, rfl⟩ := hi
    obtain ⟨w, hw⟩ := hj
    exact C.eq_of_cell_eq i j z w (mem_ball_zero_iff.1 hz) hw.symm
  have hcov : connectedComponentIn (carrier (graph C))ᶜ x ⊆
      range (C.cell i) ∪ ⋃ j ∈ {j | j ≠ i}, range (C.cell j) := fun y _ => by
    obtain ⟨j, hj⟩ := C.cover y
    by_cases hji : j = i
    · exact .inl (hji ▸ hj)
    · exact .inr (mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj)
  have hdis : connectedComponentIn (carrier (graph C))ᶜ x ∩
      (range (C.cell i) ∩ ⋃ j ∈ {j | j ≠ i}, range (C.cell j)) = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨hy, hyi, hyj⟩ => ?_
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyj
    exact hj (heq (hmem (connectedComponentIn_subset _ _ hy) hyi) hyj).symm
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (hcl i) ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hcl j) hcov hdis with h | h
  · exact fun y hy => hmem (connectedComponentIn_subset _ _ hy) (h hy)
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h hx')
    exact absurd (heq hx hxj).symm hj

/-- The faces are the open discs. -/
theorem mem_faces {F : Set X} : F ∈ faces (graph C) ↔ ∃ i, F = openCell C i := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := exists_mem_openCell C hx
    exact ⟨i, connectedComponentIn_eq_openCell C hi⟩
  · rintro ⟨i, rfl⟩
    have h : C.cell i ⟨0, by simp⟩ ∈ openCell C i := ⟨_, by simp, rfl⟩
    exact ⟨_, openCell_subset C i h, connectedComponentIn_eq_openCell C h⟩

/-- The faces are closed 2-cells. -/
theorem isClosedTwoCell {F : Set X} (hF : F ∈ faces (graph C)) : IsClosedTwoCell (graph C) F := by
  refine ⟨hF, ?_⟩
  obtain ⟨i, rfl⟩ := (mem_faces C).1 hF
  exact ⟨C.cell i,
    ((C.cell i).continuous.isClosedEmbedding (C.injective_cell i)).isEmbedding, rfl⟩

omit [T2Space X] [Finite ι] in
/-- The graph is nowhere dense. -/
theorem dense_compl_carrier : Dense (carrier (graph C))ᶜ := fun x => by
  obtain ⟨i, hi⟩ := C.cover x
  exact closure_mono (openCell_subset C i)
    ((C.cell i).continuous.range_subset_closure_image_dense dense_ball hi)

omit [Finite ι] [T2Space X]

variable {G : Graph X (Set X)} {F : Set X} {φ : closedBall (0 : ℂ) 1 → X}

/-- The rim of a closed 2-cell lies on the graph. -/
theorem rim_mem_carrier (hF : F ∈ faces G) (hφ : IsEmbedding φ)
    (hφF : φ '' {z | (z : ℂ) ∈ ball 0 1} = F) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    φ z ∈ carrier G := by
  by_contra hn
  obtain ⟨x, hx, rfl⟩ := hF
  have hcl : φ z ∈ closure (connectedComponentIn (carrier G)ᶜ x) :=
    hφF ▸ hφ.continuous.range_subset_closure_image_dense dense_ball (mem_range_self z)
  have hsub : insert (φ z) (connectedComponentIn (carrier G)ᶜ x) ⊆
      connectedComponentIn (carrier G)ᶜ x :=
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset hn (connectedComponentIn_subset _ _))
  obtain ⟨w, hw, he⟩ := hφF ▸ hsub (mem_insert _ _)
  exact (mem_ball_zero_iff.1 (hφ.injective he ▸ hw)).ne hz

/-- A piece of the rim of a disc around a point off a closed set. -/
theorem exists_rim_curve (hφ : IsEmbedding φ) {Y K : Set X} (hK : IsClosed K)
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z ∈ K ∪ Y) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) (hzK : φ z ∉ K) : ∃ ψ : ℝ → X, Continuous ψ ∧ ψ 0 = φ z ∧
      ∃ δ > 0, InjOn ψ (Ioo (-δ) δ) ∧ ∀ t ∈ Ioo (-δ) δ, ψ t ∈ Y ∩ range φ := by
  have hn (t : ℝ) : ‖(z : ℂ) * Complex.exp (t * Complex.I)‖ = 1 := by
    rw [norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul]
  let c (t : ℝ) : closedBall (0 : ℂ) 1 :=
    ⟨z * Complex.exp (t * Complex.I), mem_closedBall_zero_iff.2 (hn t).le⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have h0 : c 0 = z := Subtype.ext (by simp [c])
  have hO : (φ ∘ c) ⁻¹' Kᶜ ∈ 𝓝 0 :=
    (hK.isOpen_compl.preimage (hφ.continuous.comp hc)).mem_nhds (by simpa [h0] using hzK)
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨φ ∘ c, hφ.continuous.comp hc, congrArg φ h0, min ε Real.pi, lt_min hε Real.pi_pos,
    fun s hs t ht hst => ?_, fun t ht => ⟨(h (c t) (hn t)).resolve_left (hεK ?_), mem_range_self _⟩⟩
  · have he := congrArg Subtype.val (hφ.injective hst)
    have hz0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    have := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by simpa using (neg_le_neg (min_le_right _ _)).trans_lt hs.1)
      (by simpa using (hs.2.trans_le (min_le_right _ _)).le)
      (by simpa using (neg_le_neg (min_le_right _ _)).trans_lt ht.1)
      (by simpa using (ht.2.trans_le (min_le_right _ _)).le) (mul_left_cancel₀ hz0 he)
    simpa using this
  · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩

variable [T2Space X]

/-- The edges of an embedded graph are closed sets. -/
theorem isClosed_of_mem_edgeSet (hG : IsEmbedded G) {e : Set X} (he : e ∈ E(G)) : IsClosed e := by
  obtain ⟨x, y, h⟩ := (G.edge_mem_iff_exists_isLink e).1 he
  obtain ⟨γ, rfl, -⟩ := hG.exists_path h
  exact (isCompact_range γ.continuous).isClosed

/-- An edge with an inner point in a closed 2-cell lies in that disc. -/
theorem range_subset_range (hG : IsEmbedded G) (hF : F ∈ faces G) (hφ : IsEmbedding φ)
    (hφF : φ '' {z | (z : ℂ) ∈ ball 0 1} = F) {γ : C(unitInterval, X)}
    (hγ : Function.Injective γ) (hl : G.IsLink (range γ) (γ 0) (γ 1)) {s : unitInterval}
    (h0 : 0 < s) (h1 : s < 1) (hs : γ s ∈ range φ) : range γ ⊆ range φ := by
  have hcl : IsClosed (γ ⁻¹' range φ) :=
    (isCompact_range hφ.continuous).isClosed.preimage γ.continuous
  have hemb : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  have hnhds (s : unitInterval) (h0 : 0 < s) (h1 : s < 1) (hs : γ s ∈ range φ) :
      γ ⁻¹' range φ ∈ 𝓝 s := by
    obtain ⟨z, hz⟩ := hs
    have hz1 : ‖(z : ℂ)‖ = 1 := (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun h => by
      obtain ⟨x, hx, hxF⟩ := hF
      have hzF : φ z ∈ F := hφF ▸ mem_image_of_mem φ (mem_ball_zero_iff.2 h)
      have hzG : φ z ∉ carrier G := connectedComponentIn_subset _ _ (hxF ▸ hzF)
      exact hzG (.inr ⟨_, hl.edge_mem, hz ▸ mem_range_self s⟩)
    have hK : IsClosed (V(G) ∪ ⋃ f ∈ E(G) \ {range γ}, f) := hG.finite_vertexSet.isClosed.union
      ((hG.finite_edgeSet.sdiff).isClosed_biUnion fun f hf => isClosed_of_mem_edgeSet hG hf.1)
    have hV : γ s ∉ V(G) := fun h => (hG.eq_or_eq_of_mem hl h (mem_range_self s)).elim
      (fun h => h0.ne' (hγ h)) fun h => h1.ne (hγ h)
    obtain ⟨ψ, hψ, hψ0, δ, hδ, hi, hψY⟩ := exists_rim_curve hφ (Y := range γ) hK
      (fun w hw => (rim_mem_carrier hF hφ hφF hw).elim (fun h => .inl (.inl h)) fun ⟨f, hf, h⟩ => by
        by_cases hfe : f = range γ
        · exact .inr (hfe ▸ h)
        · exact .inl (.inr (mem_biUnion ⟨hf, hfe⟩ h))) hz1 (by
      rw [hz]
      rintro (h | h)
      · exact hV h
      · obtain ⟨f, ⟨hf, hfe⟩, h⟩ := mem_iUnion₂.1 h
        exact hV (hG.inter_subset hf hl.edge_mem hfe ⟨h, mem_range_self s⟩))
    have hinv (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : γ (γ.toFun.invFun (ψ t)) = ψ t :=
      Function.invFun_eq (hψY t ht).1
    have hc : ContinuousOn (fun t => γ.toFun.invFun (ψ t)) (Ioo (-δ) δ) :=
      hemb.isInducing.continuousOn_iff.2 (hψ.continuousOn.congr hinv)
    have hO : IsOpen ((fun t => (γ.toFun.invFun (ψ t) : ℝ)) '' Ioo (-δ) δ) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_Ioo
        (continuous_subtype_val.comp_continuousOn hc) fun t ht t' ht' h =>
          hi ht ht' (by rw [← hinv t ht, ← hinv t' ht', Subtype.ext h])
    refine Filter.mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds
      ⟨0, ⟨neg_lt_zero.2 hδ, hδ⟩, ?_⟩) ?_
    · refine congrArg Subtype.val (?_ : γ.toFun.invFun (ψ 0) = s)
      rw [hψ0, hz]
      exact Function.leftInverse_invFun hγ s
    · rintro r ⟨t, ht, h⟩
      rw [mem_preimage, ← Subtype.ext h, hinv t ht]
      exact (hψY t ht).2
  have hsub : Ioo (0 : unitInterval) 1 ⊆ interior (γ ⁻¹' range φ) :=
    isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
      ⟨s, ⟨h0, h1⟩, mem_interior_iff_mem_nhds.2 (hnhds s h0 h1 hs)⟩ fun r hr =>
        mem_interior_iff_mem_nhds.2 (hnhds r hr.2.1 hr.2.2
          (hcl.closure_subset_iff.2 interior_subset hr.1))
  rintro _ ⟨r, rfl⟩
  refine hcl.closure_subset_iff.2 (hsub.trans interior_subset) ?_
  rw [closure_Ioo zero_ne_one]
  exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩

/-- A vertex on the rim of a closed 2-cell lies on an edge. -/
theorem exists_mem_edge (hG : IsEmbedded G) (hF : F ∈ faces G) (hφ : IsEmbedding φ)
    (hφF : φ '' {z | (z : ℂ) ∈ ball 0 1} = F) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ e ∈ E(G), φ z ∈ e := by
  by_contra! hn
  have hK : IsClosed (V(G) \ {φ z} ∪ ⋃ f ∈ E(G), f) := hG.finite_vertexSet.sdiff.isClosed.union
    (hG.finite_edgeSet.isClosed_biUnion fun f hf => isClosed_of_mem_edgeSet hG hf)
  obtain ⟨ψ, -, -, δ, hδ, hi, hψY⟩ := exists_rim_curve hφ (Y := {φ z}) hK
    (fun w hw => (rim_mem_carrier hF hφ hφF hw).elim (fun h => by
      by_cases hwz : φ w = φ z
      · exact .inr hwz
      · exact .inl (.inl ⟨h, hwz⟩)) fun ⟨f, hf, h⟩ => .inl (.inr (mem_biUnion hf h))) hz (by
    rintro (h | h)
    · exact h.2 rfl
    · obtain ⟨f, hf, h⟩ := mem_iUnion₂.1 h
      exact hn f hf h)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have h1 : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, half_lt_self hδ⟩
  exact (half_pos hδ).ne (hi h0 h1 ((hψY _ h0).1.trans (hψY _ h1).1.symm))

omit [T2Space X] in
/-- An edge of an embedded graph that is not a loop is an arc. -/
theorem exists_arc (hG : IsEmbedded G) [G.Loopless] (e : E(G)) : ∃ γ : C(unitInterval, X),
    Function.Injective γ ∧ range γ = e ∧ G.IsLink (range γ) (γ 0) (γ 1) := by
  obtain ⟨x, y, h⟩ := (G.edge_mem_iff_exists_isLink e).1 e.2
  obtain ⟨γ, hγ, h0, h1⟩ := hG.exists_path h
  refine ⟨γ, fun s t hst => ?_, hγ, ?_⟩
  · have hne : γ 0 ≠ γ 1 := by simpa using h.ne
    rcases eq_or_ne s 1 with rfl | hs
    · refine (eq_or_ne t 0).elim (fun ht => absurd (ht ▸ hst).symm hne) fun ht => ?_
      exact h1 ⟨zero_lt_one, le_rfl⟩ ⟨unitInterval.pos_iff_ne_zero.2 ht, unitInterval.le_one'⟩ hst
    · rcases eq_or_ne t 1 with rfl | ht
      · refine (eq_or_ne s 0).elim (fun hs => absurd (hs ▸ hst) hne) fun hs => ?_
        exact h1 ⟨unitInterval.pos_iff_ne_zero.2 hs, unitInterval.le_one'⟩ ⟨zero_lt_one, le_rfl⟩ hst
      · exact h0 ⟨unitInterval.nonneg', unitInterval.lt_one_iff_ne_one.2 hs⟩
          ⟨unitInterval.nonneg', unitInterval.lt_one_iff_ne_one.2 ht⟩ hst
  · simpa [hγ] using h

/-- **Cell systems are graphs with closed 2-cells as faces.** A graph `G` in the space `X` is the
graph of a finite cell system exactly when it is embedded, has no loops, is nowhere dense, and has
finitely many faces, all of them closed 2-cells in the official sense. -/
theorem exists_graph_eq_iff : (∃ (ι κ : Type u) (_ : Finite ι) (_ : Finite κ)
    (C : CellSystem X ι κ), graph C = G) ↔ IsEmbedded G ∧ G.Loopless ∧ Dense (carrier G)ᶜ ∧
      (faces G).Finite ∧ ∀ F ∈ faces G, IsClosedTwoCell G F := by
  constructor
  · rintro ⟨ι, κ, _, _, C, rfl⟩
    exact ⟨isEmbedded_graph C, inferInstance, dense_compl_carrier C,
      (finite_range (openCell C)).subset fun F hF => let ⟨i, h⟩ := (mem_faces C).1 hF; ⟨i, h.symm⟩,
      fun F => isClosedTwoCell C⟩
  · rintro ⟨hG, _, hd, hf, h2⟩
    choose φ hφ hφF using fun F : faces G => (h2 F F.2).2
    choose γ hγ hγe hl using exists_arc hG
    have := hf.to_subtype
    have := hG.finite_edgeSet.to_subtype
    have hoff {F : faces G} {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
        φ F z ∈ (F : Set X) ∧ φ F z ∉ carrier G := by
      have h : φ F z ∈ (F : Set X) := hφF F ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hz)
      obtain ⟨x, -, hx⟩ := F.2
      exact ⟨h, connectedComponentIn_subset _ _ (hx ▸ h)⟩
    have hon (e : E(G)) (s : unitInterval) : γ e s ∈ carrier G :=
      .inr ⟨_, (hl e).edge_mem, mem_range_self s⟩
    have hrim (F : faces G) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
        ∃ e, φ F z ∈ range (γ e) := by
      obtain ⟨e, he, hz⟩ := exists_mem_edge hG F.2 (hφ F) (hφF F) hz
      exact ⟨⟨e, he⟩, hγe ⟨e, he⟩ ▸ hz⟩
    let C : CellSystem X (faces G) E(G) :=
      { cell := fun F => ⟨φ F, (hφ F).continuous⟩
        arc := γ
        injective_cell := fun F => (hφ F).injective
        injective_arc := hγ
        cover := fun x => by
          have hcl : IsClosed (⋃ F, range (φ F)) :=
            isClosed_iUnion_of_finite fun F => (isCompact_range (hφ F).continuous).isClosed
          refine mem_iUnion.1 (hcl.closure_subset_iff.2 (fun y hy => ?_) (hd x))
          have hF : connectedComponentIn (carrier G)ᶜ y ∈ faces G := ⟨y, hy, rfl⟩
          obtain ⟨z, -, hz⟩ := (hφF ⟨_, hF⟩).superset (mem_connectedComponentIn hy)
          exact mem_iUnion.2 ⟨_, z, hz⟩
        rim_subset := hrim
        eq_of_cell_eq := fun F F' z w hz h => by
          rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with hw | hw
          · obtain ⟨x, -, hx⟩ := F.2
            obtain ⟨y, -, hy⟩ := F'.2
            have h1 := (hoff (F := F) hz).1
            have h2 := (hoff (F := F') hw).1
            rw [← hx] at h1
            rw [← hy, ← show φ F z = φ F' w from h] at h2
            exact Subtype.ext (hx ▸ hy ▸ (connectedComponentIn_eq h1).trans
              (connectedComponentIn_eq h2).symm)
          · obtain ⟨e, s, hs⟩ := hrim F' w hw
            exact absurd (hs.trans h.symm ▸ hon e s) (hoff hz).2
        notMem_arc := fun F z e hz ⟨s, hs⟩ => (hoff hz).2 (hs ▸ hon e s)
        eq_zero_or_one := fun e f s t hef h => by
          have hV : γ e s ∈ V(G) := hG.inter_subset (hl e).edge_mem (hl f).edge_mem
            (fun he => hef (Subtype.ext (hγe e ▸ hγe f ▸ he)))
            ⟨mem_range_self s, h ▸ mem_range_self t⟩
          exact (hG.eq_or_eq_of_mem (hl e) hV (mem_range_self s)).imp (hγ e ·) (hγ e ·)
        arc_subset := fun F e s h0 h1 hs => range_subset_range hG F.2 (hφ F) (hφF F) (hγ e) (hl e)
          (unitInterval.pos_iff_ne_zero.2 h0) (unitInterval.lt_one_iff_ne_one.2 h1) hs }
    refine ⟨faces G, E(G), inferInstance, inferInstance, C, Graph.ext ?_ fun e x y => ?_⟩
    · ext v
      refine ⟨?_, fun hv => ?_⟩
      · rintro ⟨e, rfl | rfl⟩
        exacts [(hl e).left_mem, (hl e).right_mem]
      · obtain ⟨F, z, rfl⟩ := C.cover v
        obtain ⟨e, s, hs⟩ := hrim F z ((mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun h =>
          (hoff h).2 (.inl hv))
        exact ⟨e, hG.eq_or_eq_of_mem (hl e) hv ⟨s, hs⟩⟩
    · constructor
      · rintro ⟨f, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [hl f, (hl f).symm]
      · intro h
        have hle := hl ⟨e, h.edge_mem⟩
        rw [hγe] at hle
        exact ⟨⟨e, h.edge_mem⟩, (hγe ⟨e, h.edge_mem⟩).symm, h.eq_and_eq_or_eq_and_eq hle⟩

end Published2.Links.CellSystem
