/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Push
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Through
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Way

/-!
# The labels of the faces of a plexus

Every face of a plexus has one label.  Paths through a tetrahedron, off the graph, between two of
its vertices are homotopic off the graph.  Across a triangle that is in no strip they are carried
from one tetrahedron to the other.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.homotopic_of_through`: paths through a tetrahedron.
* `FurtherTheory.GraphHQFT.StateSumPresentation.existsUnique_isLabel`: every face has one label.
* `FurtherTheory.GraphHQFT.StateSumPresentation.IsLabel.mul`: the labels of the faces at a triangle.
-/

open Set Topology Module RibbonGraphB
open scoped unitInterval
open FurtherTheorems.GraphHQFT FurtherTheorems.GraphHQFT.Slide

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : StateSumPresentation P)

/-- The tetrahedra are the top simplices. -/
theorem card_le {f : Finset (Fin Q.T.numVertices)} (hf : f ∈ Q.T.faces) : f.card ≤ 4 := by
  obtain ⟨t, -, ht, h⟩ := Q.isOfClass.exists_top_containing hf
  rw [finrank_euclideanSpace_fin] at ht
  exact (Finset.card_le_card h).trans ht.le

variable {Q} in
/-- An inner point of a simplex is in another closed simplex only if this is larger. -/
theorem subset_of_toSingular_mem {d : ℕ} {s : Q.T.Simplex d} {y : stdSimplex ℝ (Fin (d + 1))}
    (hy : ∀ i, 0 < y i) {f : Finset (Fin Q.T.numVertices)} (h : s.toSingular y ∈ Q.T.simplex f) :
    s.1 ⊆ f := by
  obtain ⟨z, hz, e⟩ := h
  intro v hv
  obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hv
  by_contra hn
  have := s.symm_toSingular y i
  rw [← e, Q.T.toHomeomorph.symm_apply_apply, hz.2 _ hn] at this
  exact (hy i).ne this

include Q in
/-- Every end of an arc is at a coupon. -/
theorem exists_tip_eq (r : Fin P.graph.arcs) (e : Bool) : ∃ l : P.graph.Leg, l.tip = (r, e) := by
  have : ∃ c top, (r, e) ∈ P.graph.legs c top := by
    by_contra! hn
    obtain ⟨U, -, hU, -, -, h⟩ := P.graph.isThick_arc r
    have hp : ((1 / 2 : ℝ), level e, (0 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box :=
      ⟨by norm_num, RibbonGraph.level_mem e, by norm_num⟩
    have := ((h _ ⟨hU hp, box_subset_within _ hp⟩).2.1).2 ⟨e, hn, rfl⟩
    rw [Q.boundary_eq] at this
    exact this
  obtain ⟨c, top, h⟩ := this
  obtain ⟨i, hi⟩ := List.get_of_mem h
  exact ⟨⟨c, top, i⟩, hi⟩

include Q in
/-- The arcs are in the strips. -/
theorem middles_subset : P.graph.middles ⊆ ⋃ l : P.graph.Leg, l.strip := by
  refine iUnion_subset fun r => ?_
  rintro _ ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩
  have key : ∀ e, t ∈ uIcc (level e) (1 / 2) → P.graph.arc r (1 / 2, t, 0) ∈
      ⋃ l : P.graph.Leg, l.strip := fun e h => by
    obtain ⟨l, hl⟩ := Q.exists_tip_eq r e
    refine mem_iUnion.2 ⟨l, Or.inr ⟨(1 / 2, t, 0), ⟨rfl, ?_, by norm_num⟩, ?_⟩⟩
    · rwa [hl]
    · rw [hl]
  rcases le_total t (1 / 2) with h | h
  · exact key false (Icc_subset_uIcc ⟨by simpa [level] using ht.1, h⟩)
  · exact key true (Icc_subset_uIcc' ⟨h, by simpa [level] using ht.2⟩)

include Q in
/-- The spine is in the strips, but for the middles of coupons. -/
theorem spine_subset : P.graph.spine ⊆
    (⋃ l : P.graph.Leg, l.strip) ∪ range fun c => P.graph.coupon' c (mid, 0) := by
  refine union_subset (iUnion_subset fun c => ?_) (Q.middles_subset.trans subset_union_left)
  rintro _ ⟨⟨_, z⟩, ⟨⟨q, hq, rfl⟩, rfl : z = 0⟩, rfl⟩
  rcases hq with rfl | hq
  · exact Or.inr ⟨c, by rw [bend_mid]⟩
  · obtain ⟨⟨top, i⟩, hi⟩ := mem_iUnion.1 hq
    have h : bend q ∈ RibbonGraph.Leg.way (Γ := P.graph) ⟨c, top, i⟩ := by
      rw [RibbonGraph.Leg.way_eq]
      exact mem_image_of_mem _ hi
    exact Or.inl (mem_iUnion.2 ⟨⟨c, top, i⟩, Or.inl ⟨(_, _, 0), ⟨h, by norm_num⟩, rfl⟩⟩)

/-- An inner point of a simplex is in a strip only if the simplex is in one. -/
theorem notMem_strip {d : ℕ} {s : Q.T.Simplex d} {y : stdSimplex ℝ (Fin (d + 1))}
    (hy : ∀ i, 0 < y i) (hs : ∀ l, ¬ s.1 ⊆ (Q.near l).1 ∧ ¬ s.1 ⊆ (Q.far l).1) :
    s.toSingular y ∉ ⋃ l : P.graph.Leg, l.strip := by
  rintro h
  obtain ⟨l, h⟩ := mem_iUnion.1 h
  rw [Q.strip_eq] at h
  exact h.elim (fun h => (hs l).1 (subset_of_toSingular_mem hy h))
    fun h => (hs l).2 (subset_of_toSingular_mem hy h)

/-- The path runs through the inside of the tetrahedron. -/
def IsThrough (s : Q.T.Simplex 3) {u v : ↥P.graph.supportᶜ} (δ : Path u v) : Prop :=
  ∀ t ∈ Ioo (0 : I) 1, ∀ v ∈ s.1, 0 < (Q.T.toHomeomorph.symm (δ t)).1 v

/-- A vertex, off the graph. -/
abbrev offVertex (v : Fin Q.T.numVertices) : ↥P.graph.supportᶜ :=
  ⟨Q.T.vertex v, Q.vertex_mem v⟩

variable {Q} in
/-- Paths through a tetrahedron are images of paths in the standard simplex. -/
theorem exists_lift {s : Q.T.Simplex 3} {i j : Fin 4}
    {δ : Path (Q.offVertex (s.vertex i)) (Q.offVertex (s.vertex j))} (h : Q.IsThrough s δ) :
    ∃ p : Path (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) (stdSimplex.vertex j),
      (∀ t, s.toSingular (p t) = δ t) ∧ ∀ t ∈ Ioo (0 : I) 1, ∀ i, 0 < p t i :=
  s.exists_path_toSingular (fun _ hf => Q.card_le hf)
    ((δ.map continuous_subtype_val).cast (s.toSingular_vertex i) (s.toSingular_vertex j)) h

variable {Q} in
/-- **Paths through a tetrahedron** with the same ends are homotopic off the graph. -/
theorem homotopic_of_through {s : Q.T.Simplex 3} {u v : Fin Q.T.numVertices} (hu : u ∈ s.1)
    (hv : v ∈ s.1) {δ δ' : Path (Q.offVertex u) (Q.offVertex v)} (hδ : Q.IsThrough s δ)
    (hδ' : Q.IsThrough s δ') : δ.Homotopic δ' := by
  obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hu
  obtain ⟨j, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hv
  obtain ⟨p, hp, hp'⟩ := exists_lift hδ
  obtain ⟨q, hq, hq'⟩ := exists_lift hδ'
  let Z : Set (stdSimplex ℝ (Fin 4)) := {y | (∀ i, 0 < y i) ∧ s.toSingular y ∈ P.graph.spine}
  have hZ : Z.Finite := by
    refine ((finite_range fun c => P.graph.coupon' c (mid, 0)).preimage
      s.isEmbedding_toSingular.injective.injOn).subset fun y hy => ?_
    refine (Q.spine_subset hy.2).resolve_left
      (Q.notMem_strip hy.1 fun l => ⟨fun h => ?_, fun h => ?_⟩)
    · have := Finset.card_le_card h
      rw [s.2.2, (Q.near l).2.2] at this
      omega
    · have := Finset.card_le_card h
      rw [s.2.2, (Q.far l).2.2] at this
      omega
  have hoff : ∀ {δ : Path (Q.offVertex (s.vertex i)) (Q.offVertex (s.vertex j))}
      {p : Path (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) (stdSimplex.vertex j)},
      (∀ t, s.toSingular (p t) = δ t) → ∀ t, p t ∉ Z := fun {δ p} h t ht =>
    (δ t).2 (h t ▸ RibbonGraph.spine_subset_support ht.2)
  obtain ⟨H, hH⟩ := exists_homotopy_tetrahedron hZ (fun z hz => hz.1) (hoff hp) (hoff hq) hp' hq'
  have hK : ∃ K : (δ.map continuous_subtype_val).Homotopy (δ'.map continuous_subtype_val),
      ∀ z, K z ∉ P.graph.spine := by
    refine ⟨{ toFun := fun z => s.toSingular (H z)
              continuous_toFun := s.toSingular.continuous.comp H.continuous
              map_zero_left := fun t => (congrArg s.toSingular (H.apply_zero t)).trans (hp t)
              map_one_left := fun t => (congrArg s.toSingular (H.apply_one t)).trans (hq t)
              prop' := fun a t ht => (congrArg s.toSingular (H.eq_fst a ht)).trans (hp t) },
      fun z hz => ?_⟩
    change s.toSingular (H z) ∈ _ at hz
    by_cases ht : z.2 ∈ Ioo (0 : I) 1
    · exact (hH z).1 ⟨(hH z).2 ht, hz⟩
    · have h : z.2 ∈ ({0, 1} : Set I) := by
        rcases z.2.2.1.eq_or_lt with h | h
        · exact Or.inl (Subtype.ext h.symm)
        · exact Or.inr (Subtype.ext (z.2.2.2.eq_of_not_lt fun h' => ht ⟨h, h'⟩))
      have := H.eq_fst z.1 h
      change H z = p z.2 at this
      rw [this, hp] at hz
      exact (δ z.2).2 (RibbonGraph.spine_subset_support hz)
  obtain ⟨K, hK⟩ := RibbonGraph.exists_homotopy_of_spine (Γ := P.graph)
    (p := δ.map continuous_subtype_val) (q := δ'.map continuous_subtype_val)
    (fun t => (δ t).2) (fun t => (δ' t).2) hK
  exact ⟨{ toFun := fun z => ⟨K z, hK z⟩
           continuous_toFun := K.continuous.subtype_mk _
           map_zero_left := fun t => Subtype.ext (K.apply_zero t)
           map_one_left := fun t => Subtype.ext (K.apply_one t)
           prop' := fun a t ht => Subtype.ext (K.eq_fst a ht) }⟩

variable (P) in
/-- The coupons, without the arcs. -/
def squares : Set P.space.W :=
  ⋃ c, P.graph.coupon' c '' ({q | size q ≤ 1} ×ˢ {0})

theorem support_eq : P.graph.support = squares P ∪ P.graph.middles :=
  RibbonGraph.support_eq_drawn

theorem isClosed_squares : IsClosed (squares P) :=
  isClosed_iUnion_of_finite fun c => by
    rw [P.graph.image_square c]
    exact isClosed_image_of_isThick (P.graph.isThick_coupon c)
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_singleton))
      (prod_mono_right (prod_mono_right (by norm_num)))

/-- The vertices behind and in front of a coupon. -/
def IsAt (v : Fin Q.T.numVertices) (c : Fin P.graph.coupons) : Prop :=
  v = Q.back (.inr c) ∨ v = Q.front (.inr c)

variable {Q}

theorem back_ne_front (c : Fin P.graph.coupons) : Q.back (.inr c) ≠ Q.front (.inr c) := fun h => by
  have h' := (Q.vertex_back (.inr c)).symm.trans ((congrArg Q.T.vertex h).trans (Q.vertex_front _))
  have := P.graph.injOn_thick (.inr c) (x₂ := (1 / 2, 1 / 2, 1))
    (by norm_num [FieldTheoryResults.SurgeryHQFT.box]) (by norm_num [FieldTheoryResults.SurgeryHQFT.box]) h'
  norm_num at this

theorem IsAt.unique {v : Fin Q.T.numVertices} {c c' : Fin P.graph.coupons} (h : Q.IsAt v c)
    (h' : Q.IsAt v c') : c = c' := by
  have key : ∀ {c}, Q.IsAt v c → Q.T.vertex v ∈ P.graph.coupon c '' FieldTheoryResults.SurgeryHQFT.box := by
    rintro c (rfl | rfl)
    · exact ⟨_, by norm_num [FieldTheoryResults.SurgeryHQFT.box], (Q.vertex_back (.inr c)).symm⟩
    · exact ⟨(1 / 2, 1 / 2, 1), by norm_num [FieldTheoryResults.SurgeryHQFT.box],
        (Q.vertex_front (.inr c)).symm⟩
  by_contra hne
  exact (P.graph.coupon_disjoint c c' hne).ne_of_mem (key h) (key h') rfl

/-- A point of a simplex on a coupon has positive coordinates at the two vertices there. -/
theorem exists_isAt {d : ℕ} {s : Q.T.Simplex d} {y : stdSimplex ℝ (Fin (d + 1))}
    (h : s.toSingular y ∈ squares P) : ∃ c i j, i ≠ j ∧ 0 < y i ∧ 0 < y j ∧
      Q.IsAt (s.vertex i) c ∧ Q.IsAt (s.vertex j) c := by
  obtain ⟨c, ⟨⟨q, z⟩, ⟨hq, rfl : z = 0⟩, h⟩⟩ := mem_iUnion.1 h
  have hb := RibbonGraph.mem_box_of_size_le hq
  obtain ⟨h₁, h₂⟩ := Q.coupon_pos c q ⟨hb.1, hb.2.1⟩
  change 0 < (Q.T.toHomeomorph.symm (P.graph.coupon' c (q, 0))).1 _ at h₁ h₂
  rw [h] at h₁ h₂
  obtain ⟨i, hi, hi'⟩ := TriangulationB.Simplex.exists_vertex_eq_of_pos h₁
  obtain ⟨j, hj, hj'⟩ := TriangulationB.Simplex.exists_vertex_eq_of_pos h₂
  exact ⟨c, i, j, fun e => back_ne_front c (hi.symm.trans ((congrArg _ e).trans hj)), hi', hj',
    Or.inl hi, Or.inr hj⟩

/-- **The vertices of a triangle** are joined in it off the coupons. -/
theorem exists_path_triangle (t : Q.T.Simplex 2) (i j : Fin 3) :
    ∃ γ : Path (stdSimplex.vertex i : stdSimplex ℝ (Fin 3)) (stdSimplex.vertex j),
      ∀ τ, t.toSingular (γ τ) ∉ squares P := by
  have key : ∀ i j : Fin 3, (∀ c, Q.IsAt (t.vertex i) c → Q.IsAt (t.vertex j) c → i = j) →
      ∀ τ, t.toSingular (seg (stdSimplex.vertex i) (stdSimplex.vertex j) τ) ∉ squares P :=
    fun i j h τ hτ => by
      obtain ⟨c, a, b, hab, ha, hb, hac, hbc⟩ := exists_isAt hτ
      have hv : ∀ a, 0 < seg (stdSimplex.vertex i) (stdSimplex.vertex j) τ a → a = i ∨ a = j :=
        fun a ha => by
          by_contra! hn
          rw [seg_apply] at ha
          simp [stdSimplex.vertex, hn.1, hn.2] at ha
      rcases hv a ha with rfl | rfl <;> rcases hv b hb with rfl | rfl
      exacts [hab rfl, hab (h c hac hbc), hab (h c hbc hac).symm, hab rfl]
  by_cases h : ∀ c, Q.IsAt (t.vertex i) c → Q.IsAt (t.vertex j) c → i = j
  · exact ⟨_, key i j h⟩
  push Not at h
  obtain ⟨c, hi, hj, hij⟩ := h
  obtain ⟨m, hmi, hmj⟩ := (by decide : ∀ i j : Fin 3, ∃ m, m ≠ i ∧ m ≠ j) i j
  have hm : ¬ Q.IsAt (t.vertex m) c := by
    have hinj := t.vertex.injective
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rintro (h | h)
    exacts [hij (hinj (hi.trans hj.symm)), hij (hinj (hi.trans hj.symm)),
      hmi (hinj (h.trans hi.symm)), hmj (hinj (h.trans hj.symm)), hmj (hinj (h.trans hj.symm)),
      hmi (hinj (h.trans hi.symm)), hij (hinj (hi.trans hj.symm)), hij (hinj (hi.trans hj.symm))]
  have h₁ := key i m fun c' h h' => (hm (h.unique hi ▸ h')).elim
  have h₂ := key m j fun c' h h' => (hm (h'.unique hj ▸ h)).elim
  refine ⟨(seg _ (stdSimplex.vertex m)).trans (seg _ _), fun τ => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [h₁ _, h₂ _]

/-- The inside of a tetrahedron meets the graph in coupons only. -/
theorem toSingular_notMem {s : Q.T.Simplex 3} {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i)
    (h : s.toSingular y ∉ squares P) : s.toSingular y ∈ P.graph.supportᶜ := by
  rw [support_eq]
  refine fun hs => hs.elim h fun hm => ?_
  refine Q.notMem_strip hy (fun l => ⟨fun h => ?_, fun h => ?_⟩) (Q.middles_subset hm)
  · have := Finset.card_le_card h
    rw [s.2.2, (Q.near l).2.2] at this
    omega
  · have := Finset.card_le_card h
    rw [s.2.2, (Q.far l).2.2] at this
    omega

/-- **A path in a tetrahedron** off the coupons is pulled inside. -/
theorem exists_through_of_map {s : Q.T.Simplex 3} {u v : Fin Q.T.numVertices}
    (f : C(I, stdSimplex ℝ (Fin 4))) (h₀ : s.toSingular (f 0) = Q.T.vertex u)
    (h₁ : s.toSingular (f 1) = Q.T.vertex v) (hf : ∀ τ, s.toSingular (f τ) ∉ squares P) :
    ∃ δ : Path (Q.offVertex u) (Q.offVertex v), Q.IsThrough s δ ∧
      ∀ ε : Path (Q.offVertex u) (Q.offVertex v),
        (∀ τ, ε τ = s.toSingular (f τ)) → ε.Homotopic δ := by
  obtain ⟨μ, hμ, hoff⟩ := exists_pull_mem f hump
    ((isClosed_squares (P := P)).isOpen_compl.preimage s.toSingular.continuous) hf
  let F (a τ : I) : P.space.W := s.toSingular (pull (a * μ * hump τ) (f τ))
  have hF : Continuous fun z : I × I => F z.1 z.2 := s.toSingular.continuous.comp
    (continuous_pull.comp (f := fun z : I × I => (z.1 * μ * hump z.2, f z.2)) (by fun_prop))
  have hF₀ : ∀ τ, F 0 τ = s.toSingular (f τ) := fun τ => by
    simp only [F, zero_mul, pull_zero]
  have hend : ∀ a, F a 0 = Q.T.vertex u ∧ F a 1 = Q.T.vertex v := fun a => by
    simp only [F, hump_zero, hump_one, mul_zero, pull_zero]
    exact ⟨h₀, h₁⟩
  have hmem : ∀ a, 0 < a → ∀ τ, F a τ ∈ P.graph.supportᶜ := fun a ha τ => by
    rcases eq_or_ne τ 0 with rfl | h₀
    · exact (hend a).1 ▸ Q.vertex_mem _
    rcases eq_or_ne τ 1 with rfl | h₁
    · exact (hend a).2 ▸ Q.vertex_mem _
    refine toSingular_notMem (pull_pos (Or.inl ?_)) (hoff (a * μ) ?_ τ)
    · exact mul_pos (α := ℝ) (mul_pos (α := ℝ) ha hμ)
        (hump_pos ⟨bot_lt_iff_ne_bot.2 h₀, lt_top_iff_ne_top.2 h₁⟩)
    · exact unitInterval.mul_le_right
  have hc : Continuous (F 1) := hF.comp (f := fun τ => (1, τ)) (by fun_prop)
  refine ⟨⟨⟨fun τ => ⟨F 1 τ, hmem 1 zero_lt_one τ⟩, hc.subtype_mk _⟩, Subtype.ext (hend 1).1,
    Subtype.ext (hend 1).2⟩, fun τ hτ v hv => ?_, fun ε hε => ?_⟩
  · obtain ⟨m, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hv
    change 0 < (Q.T.toHomeomorph.symm (F 1 τ)).1 _
    rw [s.symm_toSingular]
    exact pull_pos (Or.inl (mul_pos (α := ℝ) (mul_pos (α := ℝ) zero_lt_one hμ) (hump_pos hτ))) m
  · have hm : ∀ z : I × I, F z.1 z.2 ∈ P.graph.supportᶜ := fun z => by
      rcases eq_or_ne z.1 0 with h | h
      · rw [h, hF₀, ← hε]
        exact (ε z.2).2
      · exact hmem _ (bot_lt_iff_ne_bot.2 h) _
    exact ⟨{ toFun := fun z => ⟨F z.1 z.2, hm z⟩
             continuous_toFun := hF.subtype_mk _
             map_zero_left := fun τ => Subtype.ext ((hF₀ τ).trans (hε τ).symm)
             map_one_left := fun τ => rfl
             prop' := fun a τ hτ => by
               rcases hτ with rfl | rfl
               · exact Subtype.ext ((hend a).1.trans (congrArg Subtype.val ε.source).symm)
               · exact Subtype.ext ((hend a).2.trans (congrArg Subtype.val ε.target).symm) }⟩

/-- A path in a triangle off the coupons is pulled into a tetrahedron on it. -/
theorem exists_through_of_face {t : Q.T.Simplex 2} {s : Q.T.Simplex 3} {k : Fin 4}
    (h : s.face k = t) {i j : Fin 3}
    (γ : Path (stdSimplex.vertex i : stdSimplex ℝ (Fin 3)) (stdSimplex.vertex j))
    (hγ : ∀ τ, t.toSingular (γ τ) ∉ squares P) :
    ∃ δ : Path (Q.offVertex (t.vertex i)) (Q.offVertex (t.vertex j)), Q.IsThrough s δ ∧
      ∀ ε : Path (Q.offVertex (t.vertex i)) (Q.offVertex (t.vertex j)),
        (∀ τ, ε τ = t.toSingular (γ τ)) → ε.Homotopic δ := by
  let f : C(I, stdSimplex ℝ (Fin 4)) :=
    ⟨fun τ => stdSimplex.map (Fin.succAbove k) (γ τ),
      (stdSimplex.continuous_map _).comp γ.continuous⟩
  have hf : ∀ τ, s.toSingular (f τ) = t.toSingular (γ τ) := fun τ => by
    rw [← h]
    exact s.toSingular_map_succAbove k (γ τ)
  simp only [← hf] at hγ ⊢
  refine exists_through_of_map f ?_ ?_ hγ
  · rw [hf, γ.source, t.toSingular_vertex]
  · rw [hf, γ.target, t.toSingular_vertex]

/-- **The vertices of a tetrahedron** are joined through it off the graph. -/
theorem exists_through (s : Q.T.Simplex 3) {u v : Fin Q.T.numVertices} (hu : u ∈ s.1)
    (hv : v ∈ s.1) : ∃ δ : Path (Q.offVertex u) (Q.offVertex v), Q.IsThrough s δ := by
  obtain ⟨k, hk, hk'⟩ : ∃ k, u ∈ (s.face k).1 ∧ v ∈ (s.face k).1 := by
    obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hu
    obtain ⟨j, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hv
    obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j) i j
    exact ⟨k, Finset.mem_erase.2 ⟨fun h => hki (s.vertex.injective h).symm, hu⟩,
      Finset.mem_erase.2 ⟨fun h => hkj (s.vertex.injective h).symm, hv⟩⟩
  obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hk
  obtain ⟨j, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hk'
  obtain ⟨γ, hγ⟩ := exists_path_triangle (s.face k) i j
  obtain ⟨δ, hδ, -⟩ := exists_through_of_face rfl γ hγ
  exact ⟨δ, hδ⟩

/-- **Across a triangle** that is in no strip a path is carried from one tetrahedron to the
other. -/
theorem exists_through_pair {t : Q.T.Simplex 2} (ht : t ∉ range Q.near ∪ range Q.far)
    {s s' : Q.T.Simplex 3} {k k' : Fin 4} (h : s.face k = t) (h' : s'.face k' = t)
    {u v : Fin Q.T.numVertices} (hu : u ∈ t.1) (hv : v ∈ t.1) :
    ∃ δ δ' : Path (Q.offVertex u) (Q.offVertex v), Q.IsThrough s δ ∧ Q.IsThrough s' δ' ∧
      δ.Homotopic δ' := by
  obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hu
  obtain ⟨j, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hv
  obtain ⟨γ, hγ⟩ := exists_path_triangle t i j
  obtain ⟨μ, hμ, hoff⟩ := exists_pull_mem ⟨γ, γ.continuous⟩ hump
    ((isClosed_squares (P := P)).isOpen_compl.preimage t.toSingular.continuous) hγ
  let γ' : Path (stdSimplex.vertex i : stdSimplex ℝ (Fin 3)) (stdSimplex.vertex j) :=
    ⟨⟨fun τ => pull (μ * hump τ) (γ τ),
      continuous_pull.comp (f := fun τ => (μ * hump τ, γ τ)) (by fun_prop)⟩, by simp, by simp⟩
  have hstrip : ∀ t' : Q.T.Simplex 2, t.1 ⊆ t'.1 → t = t' := fun t' h =>
    Subtype.ext (Finset.eq_of_subset_of_card_le h (t'.2.2.trans t.2.2.symm).le)
  have hγ' : ∀ τ, t.toSingular (γ' τ) ∈ P.graph.supportᶜ := fun τ => by
    rcases eq_or_ne τ 0 with rfl | h₀
    · rw [γ'.source, t.toSingular_vertex]
      exact Q.vertex_mem _
    rcases eq_or_ne τ 1 with rfl | h₁
    · rw [γ'.target, t.toSingular_vertex]
      exact Q.vertex_mem _
    rw [support_eq]
    refine fun hs => hs.elim (hoff μ le_rfl τ) fun hm => Q.notMem_strip (pull_pos (Or.inl ?_))
      (fun l => ⟨fun h => ht (Or.inl ⟨l, (hstrip _ h).symm⟩), fun h =>
        ht (Or.inr ⟨l, (hstrip _ h).symm⟩)⟩) (Q.middles_subset hm)
    exact mul_pos (α := ℝ) hμ (hump_pos ⟨bot_lt_iff_ne_bot.2 h₀, lt_top_iff_ne_top.2 h₁⟩)
  let ε : Path (Q.offVertex (t.vertex i)) (Q.offVertex (t.vertex j)) :=
    ⟨⟨fun τ => ⟨t.toSingular (γ' τ), hγ' τ⟩, (t.toSingular.continuous.comp
      γ'.continuous).subtype_mk _⟩, Subtype.ext (by simp [t.toSingular_vertex]),
      Subtype.ext (by simp [t.toSingular_vertex])⟩
  obtain ⟨δ, hδ, hδ'⟩ := exists_through_of_face h γ' (hoff μ le_rfl)
  obtain ⟨ζ, hζ, hζ'⟩ := exists_through_of_face h' γ' (hoff μ le_rfl)
  exact ⟨δ, ζ, hδ, hζ, (hδ' ε fun _ => rfl).symm.trans (hζ' ε fun _ => rfl)⟩

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

variable (Q) in
/-- The element of the group given by a path through a tetrahedron between two vertices. -/
def IsValue (s : Q.T.Simplex 3) (u v : Fin Q.T.numVertices) (a : G) : Prop :=
  ∃ δ : Path (Q.offVertex u) (Q.offVertex v), Q.IsThrough s δ ∧
    ∃ p : Path x x, (∀ t, p t = Q.map.1.1 (δ t)) ∧ φ (.mk p) = a

/-- Paths off the graph that are homotopic give homotopic loops. -/
theorem mk_eq_of_homotopic {u v : Fin Q.T.numVertices} {δ δ' : Path (Q.offVertex u) (Q.offVertex v)}
    (h : δ.Homotopic δ') {p p' : Path x x} (hp : ∀ t, p t = Q.map.1.1 (δ t))
    (hp' : ∀ t, p' t = Q.map.1.1 (δ' t)) :
    FundamentalGroup.Concat.mk p = FundamentalGroup.Concat.mk p' := by
  obtain ⟨H⟩ := h
  have h' : p.Homotopic p' :=
    ⟨{ toFun := fun z => Q.map.1.1 (H z)
       continuous_toFun := Q.map.1.1.continuous.comp H.continuous
       map_zero_left := fun t => (congrArg Q.map.1.1 (H.apply_zero t)).trans (hp t).symm
       map_one_left := fun t => (congrArg Q.map.1.1 (H.apply_one t)).trans (hp' t).symm
       prop' := fun a t ht => (congrArg Q.map.1.1 (H.eq_fst a ht)).trans (hp t).symm }⟩
  exact congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
    (Path.Homotopic.Quotient.eq.2 h')

theorem exists_loop {u v : Fin Q.T.numVertices} (δ : Path (Q.offVertex u) (Q.offVertex v)) :
    ∃ p : Path x x, ∀ t, p t = Q.map.1.1 (δ t) :=
  ⟨⟨⟨fun t => Q.map.1.1 (δ t), Q.map.1.1.continuous.comp δ.continuous⟩,
    (congrArg _ δ.source).trans (Q.map_vertex u), (congrArg _ δ.target).trans (Q.map_vertex v)⟩,
    fun _ => rfl⟩

theorem existsUnique_isValue (s : Q.T.Simplex 3) {u v : Fin Q.T.numVertices} (hu : u ∈ s.1)
    (hv : v ∈ s.1) : ∃! a, Q.IsValue φ s u v a := by
  obtain ⟨δ, hδ⟩ := exists_through s hu hv
  obtain ⟨p, hp⟩ := exists_loop δ
  refine ⟨_, ⟨δ, hδ, p, hp, rfl⟩, ?_⟩
  rintro _ ⟨δ', hδ', p', hp', rfl⟩
  exact congrArg φ (mk_eq_of_homotopic (homotopic_of_through hu hv hδ' hδ) hp' hp)

/-- **The elements multiply** along the edges of a triangle. -/
theorem IsValue.mul {s : Q.T.Simplex 3} {u v w : Fin Q.T.numVertices} (hu : u ∈ s.1) (hv : v ∈ s.1)
    (hw : w ∈ s.1) {a b : G} (ha : Q.IsValue φ s u v a) (hb : Q.IsValue φ s v w b) :
    Q.IsValue φ s u w (a * b) := by
  obtain ⟨δ, hδ, p, hp, rfl⟩ := ha
  obtain ⟨δ', hδ', p', hp', rfl⟩ := hb
  obtain ⟨i, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hu
  obtain ⟨j, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hv
  obtain ⟨k, rfl⟩ := TriangulationB.Simplex.exists_vertex_eq hw
  obtain ⟨f, hf, -⟩ := exists_lift hδ
  obtain ⟨f', hf', -⟩ := exists_lift hδ'
  have h : ∀ τ, (δ.trans δ' τ : P.space.W) = s.toSingular (f.trans f' τ) := fun τ => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [(hf _).symm, (hf' _).symm]
  obtain ⟨ε, hε, hh⟩ := exists_through_of_map (s := s) (f.trans f').toContinuousMap
    ((congrArg s.toSingular (f.trans f').source).trans (s.toSingular_vertex i))
    ((congrArg s.toSingular (f.trans f').target).trans (s.toSingular_vertex k)) fun τ hτ =>
      (δ.trans δ' τ).2 ((h τ).symm ▸ support_eq (P := P) ▸ Or.inl hτ)
  obtain ⟨q, hq⟩ := exists_loop ε
  refine ⟨ε, hε, q, hq, ?_⟩
  rw [← map_mul, FundamentalGroup.Concat.mk_mul_mk]
  refine congrArg φ (mk_eq_of_homotopic (hh (δ.trans δ') h) (fun τ => ?_) hq).symm
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hp' _]

/-- **A side of a triangle** belongs to one tetrahedron. -/
theorem existsUnique_side_eq (b : Q.Side) :
    ∃! a : Q.T.Simplex 3 × Fin 4, Q.side a.1 a.2 = b := by
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty Q.boundary_eq
  obtain ⟨t, o⟩ := b
  have h := Q.isOfClass.existsUnique_face_eq Q.isFundamentalCycle t (if o then -1 else 1)
  refine (existsUnique_congr fun a => ?_).1 h
  rw [side, Prod.ext_iff]
  refine and_congr_right fun _ => ?_
  rcases Int.units_eq_one_or ((-1) ^ (a.2 : ℕ) * Q.sign a.1) with h | h <;> rw [h] <;> cases o <;>
    dsimp only <;> decide

/-- The element of the group given by a side of a triangle and one of its edges. -/
def IsSideValue (a : Q.Side × Fin 3) (g : G) : Prop :=
  ∃ s i, Q.side s i = a.1 ∧
    Q.IsValue φ s ((a.1.1.face a.2).vertex 1) ((a.1.1.face a.2).vertex 0) g

theorem vertex_mem_face {s : Q.T.Simplex 3} {i : Fin 4} {a : Q.Side × Fin 3} (h : Q.side s i = a.1)
    (j : Fin 2) : (a.1.1.face a.2).vertex j ∈ a.1.1.1 ∧ (a.1.1.face a.2).vertex j ∈ s.1 := by
  have h₁ : (a.1.1.face a.2).vertex j ∈ a.1.1.1 :=
    Finset.erase_subset _ _ (Finset.orderEmbOfFin_mem _ (a.1.1.face a.2).2.2 j)
  have h₂ : a.1.1.1 ⊆ s.1 := by
    rw [← h]
    exact Finset.erase_subset _ _
  exact ⟨h₁, h₂ h₁⟩

theorem existsUnique_isSideValue (a : Q.Side × Fin 3) : ∃! g, IsSideValue φ a g := by
  obtain ⟨⟨s, i⟩, h, huniq⟩ := existsUnique_side_eq a.1
  obtain ⟨g, hg, hg'⟩ := existsUnique_isValue φ s (vertex_mem_face h 1).2 (vertex_mem_face h 0).2
  refine ⟨g, ⟨s, i, h, hg⟩, ?_⟩
  rintro g' ⟨s', i', h', hs'⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (huniq (s', i') h')
  exact hg' g' hs'

/-- **The element is the same** at sides that meet. -/
theorem eq_of_meets {a b : Q.Side × Fin 3} (h : Q.Meets a b) {g g' : G} (hg : IsSideValue φ a g)
    (hg' : IsSideValue φ b g') : g = g' := by
  obtain ⟨he, h⟩ := h
  obtain ⟨s, i, hs, hg⟩ := hg
  obtain ⟨s', i', hs', hg'⟩ := hg'
  have h₁ := vertex_mem_face hs 1
  have h₀ := vertex_mem_face hs 0
  have h₁' := vertex_mem_face hs' 1
  have h₀' := vertex_mem_face hs' 0
  rw [← he] at hg' h₁' h₀'
  rcases h with ⟨ht, hns⟩ | ⟨s₀, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩
  · obtain ⟨δ, δ', hδ, hδ', hh⟩ := exists_through_pair hns (s := s) (s' := s') (k := i) (k' := i')
      (congrArg Prod.fst hs) ((congrArg Prod.fst hs').trans ht.symm) h₁.1 h₀.1
    obtain ⟨p, hp⟩ := exists_loop δ
    obtain ⟨p', hp'⟩ := exists_loop δ'
    rw [(existsUnique_isValue φ s h₁.2 h₀.2).unique hg ⟨δ, hδ, p, hp, rfl⟩,
      (existsUnique_isValue φ s' h₁'.2 h₀'.2).unique hg' ⟨δ', hδ', p', hp', rfl⟩,
      mk_eq_of_homotopic hh hp hp']
  · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 ((existsUnique_side_eq a.1).unique (y₁ := (s, i))
      (y₂ := (s₀, i₀)) hs hi₀)
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 ((existsUnique_side_eq b.1).unique (y₁ := (s', i'))
      (y₂ := (_, j₀)) hs' hj₀)
    exact (existsUnique_isValue φ _ h₁.2 h₀.2).unique hg hg'

/-- **Every face of a plexus has one label.** -/
theorem existsUnique_isLabel (r : Q.Face) : ∃! a, Q.IsLabel φ r a := by
  choose f hf hf' using existsUnique_isSideValue φ (Q := Q)
  let F : Q.Face → G := Quot.lift f fun a b h => eq_of_meets φ h (hf a) (hf b)
  refine ⟨F r, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep r
    obtain ⟨s, i, hs, h⟩ := hf a
    obtain ⟨b, j⟩ := a
    obtain rfl : Q.side s i = b := hs
    exact ⟨s, i, j, rfl, h⟩
  · rintro g ⟨s, i, j, rfl, h⟩
    exact hf' (Q.side s i, j) g ⟨s, i, rfl, h⟩

/-- **The labels of the three faces** at a side of a triangle: a path from its last vertex to its
first one crosses the face in between or the two others. -/
theorem IsLabel.mul {t : Q.Side} {a b c : G} (ha : Q.IsLabel φ (Quot.mk _ (t, 0)) a)
    (hb : Q.IsLabel φ (Quot.mk _ (t, 2)) b) (hc : Q.IsLabel φ (Quot.mk _ (t, 1)) c) :
    a * b = c := by
  obtain ⟨⟨s, i⟩, rfl, -⟩ := existsUnique_side_eq t
  have hv : ∀ j, (s.face i).vertex j ∈ s.1 := fun j =>
    Finset.erase_subset _ _ (Finset.orderEmbOfFin_mem _ (s.face i).2.2 j)
  obtain ⟨a', ha', -⟩ := existsUnique_isValue φ s (hv 2) (hv 1)
  obtain ⟨b', hb', -⟩ := existsUnique_isValue φ s (hv 1) (hv 0)
  have h : ∀ j k l g, (s.face i).vertex (j.succAbove 1) = (s.face i).vertex k →
      (s.face i).vertex (j.succAbove 0) = (s.face i).vertex l →
      Q.IsValue φ s ((s.face i).vertex k) ((s.face i).vertex l) g →
      Q.IsLabel φ (Quot.mk _ (Q.side s i, j)) g := fun j k l g hk hl hg => by
    rw [← hk, ← hl, ← TriangulationB.Simplex.face_vertex,
      ← TriangulationB.Simplex.face_vertex] at hg
    exact ⟨s, i, j, rfl, hg⟩
  rw [(existsUnique_isLabel φ _).unique ha (h 0 2 1 _ rfl rfl ha'),
    (existsUnique_isLabel φ _).unique hb (h 2 1 0 _ rfl rfl hb'),
    (existsUnique_isLabel φ _).unique hc (h 1 2 0 _ rfl rfl (ha'.mul φ (hv 2) (hv 1) (hv 0) hb'))]

end FurtherTheory.GraphHQFT.StateSumPresentation
