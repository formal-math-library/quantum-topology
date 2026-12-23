/-
The two sides of an edge of an ideal triangulation, seen from a function that vanishes on the edge.
-/
import Canon.Lemmas.Links2.IdealTriangulation.Flaps

/-!
# The two sides of an edge

Near a point of an edge the surface consists of the one or two triangles that lie along the edge.  A
continuous function that vanishes exactly on the edge has a sign in each of them.  When both signs
occur, there are two triangles, and they are told apart by the sign.

* `eventually_pos_or_neg`: a continuous function that does not vanish has a sign along a filter of
  connected sets.
* `isOpen_openFace`: the open faces are open.
* `exists_sides`: points at which the function is negative, tending to a point of the edge, come
  inside one triangle, and those at which it is positive inside the other one.
-/

open Filter Set Surface Topology

namespace Published2.IdealTriangulation

/-- A continuous function that vanishes nowhere has a sign along a filter of connected sets. -/
theorem eventually_pos_or_neg {X : Type*} [TopologicalSpace X] {h : X → ℝ} {l : Filter X}
    (hl : ∀ s ∈ l, ∃ c ∈ l, c ⊆ s ∧ IsPreconnected c) {u : Set X} (hu : u ∈ l)
    (hc : ContinuousOn h u) (hne : ∀ᶠ x in l, h x ≠ 0) :
    (∀ᶠ x in l, 0 < h x) ∨ ∀ᶠ x in l, h x < 0 := by
  obtain ⟨c, hcl, hcs, hpre⟩ := hl _ (inter_mem hu hne)
  by_cases hpos : ∀ s ∈ c, 0 < h s
  · exact Or.inl (mem_of_superset hcl hpos)
  push Not at hpos
  obtain ⟨a, ha, ha0⟩ := hpos
  refine Or.inr (mem_of_superset hcl fun b hb => ?_)
  by_contra hb0
  obtain ⟨x, hx, hx0⟩ := hpre.intermediate_value₂ ha hb (hc.mono fun y hy => (hcs hy).1)
    continuousOn_const ha0 (not_lt.1 hb0)
  exact (hcs hx).2 hx0

/-- The interior of a triangle is connected near each of its points. -/
theorem exists_isPreconnected {x : stdSimplex ℝ (Fin 3)} {s : Set (stdSimplex ℝ (Fin 3))}
    (hs : s ∈ 𝓝[{x | ∀ i, 0 < x i}] x) :
    ∃ c ∈ 𝓝[{x | ∀ i, 0 < x i}] x, c ⊆ s ∧ IsPreconnected c := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 hs
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)) self_mem_nhdsWithin,
    h, ?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have : Subtype.val '' (Metric.ball x ε ∩ {x | ∀ i, 0 < x i}) =
      Metric.ball (x : Fin 3 → ℝ) ε ∩ stdSimplex ℝ (Fin 3) ∩ {y | ∀ i, 0 < y i} := by
    ext y
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h1, z.2⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨y, h2⟩, ⟨h1, h3⟩, rfl⟩
  rw [this]
  refine (((convex_ball _ _).inter (convex_stdSimplex ℝ _)).inter ?_).isPreconnected
  rw [show {y : Fin 3 → ℝ | ∀ i, 0 < y i} = ⋂ i, {y | 0 < y i} by ext; simp]
  exact convex_iInter fun i => convex_halfSpace_gt (LinearMap.proj i).isLinear 0

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S P F E}

/-- A point of a triangle that goes to an open edge is an interior point of a side on this edge. -/
theorem exists_side {f : F} {x : stdSimplex ℝ (Fin 3)} {e : E} (h : T.faceMap f x ∈ openEdge T e) :
    ∃ k : Fin 3, T.side f k = e ∧ ∀ i, x i = 0 ↔ i = k + 2 := by
  obtain ⟨g, k, he, y, hy, h⟩ := h
  rcases (faceMap_eq_iff (not_exists_eq_one_of_side hy)).1 h with
    ⟨rfl, rfl⟩ | ⟨l, m, -, hs, hl, hm, h1, h2⟩
  · exact ⟨k, he, hy⟩
  · obtain rfl : l = k := add_right_cancel ((hy _).1 hl)
    refine ⟨m, hs ▸ he, fun i => ⟨fun hi => ?_, fun h => h ▸ hm⟩⟩
    have cases3 : ∀ m i : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    have ne1 : ∀ m : Fin 3, m + 1 ≠ m + 2 := by decide
    have ne2 : ∀ m : Fin 3, m ≠ m + 2 := by decide
    rcases cases3 m i with rfl | rfl | rfl
    · exact absurd ((hy _).1 (h1.symm.trans hi)) (ne1 l)
    · exact absurd ((hy _).1 (h2.symm.trans hi)) (ne2 l)
    · rfl

/-- The open edges are the edges of the ideal triangulation of the surface without its marked
points. -/
theorem coe_mem_openEdge_iff {s : (Pᶜ : Set S)} {e : E} :
    (s : S) ∈ openEdge T e ↔ s ∈ T.toIdealTriangulation.edgeSet e := by
  constructor
  · rintro ⟨f, k, he, x, hx, hxs⟩
    exact ⟨f, k, ofSimplex x (not_exists_eq_one_of_side hx), he, (hx _).2 rfl, Subtype.ext hxs⟩
  · rintro ⟨f, k, x, he, hx, rfl⟩
    refine ⟨f, k, he, toSimplex x, fun i => ⟨fun hi => ?_, fun h => h ▸ hx⟩, rfl⟩
    have h : i + 1 = k := side_unique x.2 (by rwa [show i + 1 + 2 = i by fin_cases i <;> rfl]) hx
    rw [← h]
    fin_cases i <;> rfl

/-- The open faces are open. -/
theorem isOpen_openFace (T : PuncturedIdealTriangulation S P F E) (f : F) :
    IsOpen (openFace T f) := by
  refine (isOpen_iff T).2 fun g => ?_
  have h : T.faceMap g ⁻¹' openFace T f = {x | g = f} ∩ ⋂ i : Fin 3, {x | 0 < x i} := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨rfl, rfl⟩ := eq_of_faceMap_eq hy h
      exact ⟨rfl, hy⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨x, hx, rfl⟩
  rw [h]
  refine (isOpen_const).inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_)
  exact (continuous_apply i).comp continuous_subtype_val

/-- At most two points of the triangles go to a point of an edge. -/
theorem eq_or_eq_of_faceMap_eq {p q r : F × stdSimplex ℝ (Fin 3)} {e : E}
    (he : T.faceMap p.1 p.2 ∈ openEdge T e) (hpq : p ≠ q)
    (hq : T.faceMap q.1 q.2 = T.faceMap p.1 p.2) (hr : T.faceMap r.1 r.2 = T.faceMap p.1 p.2) :
    r = p ∨ r = q := by
  obtain ⟨k, hk, hp⟩ := exists_side he
  have hc := not_exists_eq_one_of_side hp
  rcases (faceMap_eq_iff hc).1 hr.symm with ⟨h1, h2⟩ | ⟨k1, m, n1, s1, a1, b1, c1, d1⟩
  · exact Or.inl (Prod.ext h1.symm h2.symm)
  rcases (faceMap_eq_iff hc).1 hq.symm with ⟨h1, h2⟩ | ⟨k2, l, n2, s2, a2, b2, c2, d2⟩
  · exact absurd (Prod.ext h1 h2) hpq
  obtain rfl : k1 = k := add_right_cancel ((hp _).1 a1)
  obtain rfl : k2 = k1 := add_right_cancel ((hp _).1 a2)
  have h3 : (q.1, l) = (r.1, m) := by
    rcases T.side_le_two (p.1, k2) (q.1, l) (r.1, m) s2 (s2.symm.trans s1) with h | h | h
    exacts [absurd h n2, h, absurd h n1]
  obtain ⟨h4, rfl⟩ := Prod.mk.inj h3
  refine Or.inr (Prod.ext h4.symm (DFunLike.ext _ _ fun i => ?_))
  have cases3 : ∀ m i : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
  rcases cases3 l i with rfl | rfl | rfl
  exacts [c1.trans c2.symm, d1.trans d2.symm, b1.trans b2.symm]

/-- A subset of the surface is a neighbourhood of a point when its trace on the triangles is a
neighbourhood of all points that go to this point. -/
theorem mem_nhds_of_forall [T2Space S] {s : S} {W : Set S}
    (h : ∀ f x, T.faceMap f x = s → T.faceMap f ⁻¹' W ∈ 𝓝 x) : W ∈ 𝓝 s := by
  have := T.finite_faces
  let π : (_ : F) × stdSimplex ℝ (Fin 3) → S := fun p => T.faceMap p.1 p.2
  have hπ : Continuous π := continuous_sigma fun f => T.continuous_faceMap f
  have hW : π ⁻¹' W ∈ comap π (𝓝 s) := by
    rw [hπ.isClosedMap.comap_nhds_eq hπ, mem_nhdsSet_iff_forall]
    rintro ⟨f, x⟩ hx
    rw [Sigma.nhds_mk]
    exact h f x hx
  obtain ⟨t, ht, htW⟩ := hW
  refine mem_of_superset ht fun z hz => ?_
  obtain ⟨f, x, rfl⟩ := exists_faceMap_eq T z
  exact @htW ⟨f, x⟩ hz

section Sides

variable [T2Space S] {s : S} {e : E} {φ : S → ℝ} {U : Set S}

omit [T2Space S] in
/-- A function that vanishes on the edge has a sign on each side of it. -/
theorem sign_faceMap (hU : U ∈ 𝓝 s) (hc : ContinuousOn φ U)
    (h0 : ∀ z ∈ U, φ z = 0 ↔ z ∈ openEdge T e) {f : F} {x : stdSimplex ℝ (Fin 3)}
    (hx : T.faceMap f x = s) :
    (∀ᶠ z in 𝓝[{x | ∀ i, 0 < x i}] x, 0 < φ (T.faceMap f z)) ∨
      ∀ᶠ z in 𝓝[{x | ∀ i, 0 < x i}] x, φ (T.faceMap f z) < 0 := by
  have hV : T.faceMap f ⁻¹' U ∈ 𝓝[{x | ∀ i, 0 < x i}] x :=
    mem_nhdsWithin_of_mem_nhds ((T.continuous_faceMap f).continuousAt.preimage_mem_nhds (hx ▸ hU))
  refine eventually_pos_or_neg (fun _ => exists_isPreconnected) hV
    (hc.comp (T.continuous_faceMap f).continuousOn fun z hz => hz) ?_
  filter_upwards [hV, self_mem_nhdsWithin] with z h1 h2 h3
  exact notMem_openEdge h2 e ((h0 _ h1).1 h3)

/-- Near a point of the edge, a point off the edge lies inside one of the triangles at the edge. -/
theorem mem_of_forall (hs : s ∈ openEdge T e) (hU : U ∈ 𝓝 s)
    (h0 : ∀ z ∈ U, φ z = 0 ↔ z ∈ openEdge T e) {l : Filter S} (hl : l ≤ 𝓝 s)
    (hne : ∀ᶠ z in l, φ z ≠ 0) {V : Set S}
    (h : ∀ f x, T.faceMap f x = s → V ∈ map (T.faceMap f) (𝓝[{x | ∀ i, 0 < x i}] x)) : V ∈ l := by
  have hW : V ∪ {z | φ z = 0} ∈ 𝓝 s := mem_nhds_of_forall (T := T) fun f x hx => by
    obtain ⟨k, hk, hxk⟩ := exists_side (T := T) (hx ▸ hs)
    have hpos : ∀ᶠ z : stdSimplex ℝ (Fin 3) in 𝓝 x, ∀ i, i ≠ k + 2 → 0 < z i := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i = k + 2
      · simp [hi]
      · have hxi : 0 < x i := lt_of_le_of_ne (x.2.1 i) fun h => hi ((hxk i).1 h.symm)
        have hci : Continuous fun z : stdSimplex ℝ (Fin 3) => z i :=
          (continuous_apply i).comp continuous_subtype_val
        exact ((hci.tendsto x).eventually_const_lt hxi).mono fun z hz _ => hz
    filter_upwards [hpos, mem_nhdsWithin_iff_eventually.1 (h f x hx),
      (T.continuous_faceMap f).continuousAt.preimage_mem_nhds (hx ▸ hU)] with z h1 h2 h3
    rcases (z.2.1 (k + 2)).lt_or_eq with h4 | h4
    · refine Or.inl (h2 fun i => ?_)
      by_cases hi : i = k + 2
      exacts [hi ▸ h4, h1 i hi]
    · refine Or.inr ((h0 _ h3).2 ⟨f, k, hk, z, fun i => ⟨fun hi => by_contra fun hne => ?_,
        fun hi => hi ▸ h4.symm⟩, rfl⟩)
      exact (h1 i hne).ne' hi
  filter_upwards [hl hW, hne] with z h1 h2
  exact h1.resolve_right h2

/-- **The sides of an edge.**  Let the function `φ` vanish exactly on the edge, near the point `s`
of the edge.  If it takes negative values along one filter and positive ones along another, both
tending to `s`, then the points of the first filter come to `s` inside a triangle, and those of the
second one do so inside another triangle, or elsewhere inside the same one. -/
theorem exists_sides (hs : s ∈ openEdge T e) (hU : U ∈ 𝓝 s) (hc : ContinuousOn φ U)
    (h0 : ∀ z ∈ U, φ z = 0 ↔ z ∈ openEdge T e) {l₁ l₂ : Filter S} [l₁.NeBot] [l₂.NeBot]
    (h₁ : l₁ ≤ 𝓝 s) (h₂ : l₂ ≤ 𝓝 s) (n₁ : ∀ᶠ z in l₁, φ z < 0) (n₂ : ∀ᶠ z in l₂, 0 < φ z) :
    ∃ p q : F × stdSimplex ℝ (Fin 3), p ≠ q ∧
      l₁ ≤ map (T.faceMap p.1) (𝓝[{x | ∀ i, 0 < x i}] p.2) ∧
      l₂ ≤ map (T.faceMap q.1) (𝓝[{x | ∀ i, 0 < x i}] q.2) := by
  have key : ∀ {l : Filter S}, l ≤ 𝓝 s → (∀ᶠ z in l, φ z ≠ 0) → ∀ {V : Set S}, (∀ f x,
      T.faceMap f x = s → V ∈ map (T.faceMap f) (𝓝[{x | ∀ i, 0 < x i}] x)) → V ∈ l :=
    fun hl hne _ => mem_of_forall hs hU h0 hl hne
  obtain ⟨f, x, hx, hfx⟩ : ∃ f x, T.faceMap f x = s ∧
      ¬ ∀ᶠ z in 𝓝[{x | ∀ i, 0 < x i}] x, 0 < φ (T.faceMap f z) := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    obtain ⟨z, h1, h2⟩ := (n₁.and (key h₁ (n₁.mono fun z hz => hz.ne)
      (V := {z | 0 < φ z}) hcon)).exists
    exact lt_asymm h1 h2
  obtain ⟨g, y, hy, hgy⟩ : ∃ f x, T.faceMap f x = s ∧
      ¬ ∀ᶠ z in 𝓝[{x | ∀ i, 0 < x i}] x, φ (T.faceMap f z) < 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    obtain ⟨z, h1, h2⟩ := (n₂.and (key h₂ (n₂.mono fun z hz => hz.ne')
      (V := {z | φ z < 0}) hcon)).exists
    exact lt_asymm h1 h2
  have hfx' := (sign_faceMap hU hc h0 hx).resolve_left hfx
  have hgy' := (sign_faceMap hU hc h0 hy).resolve_right hgy
  have hne : (f, x) ≠ (g, y) := fun h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hfx hgy'
  have hfib : ∀ f' x', T.faceMap f' x' = s → (f', x') = (f, x) ∨ (f', x') = (g, y) := fun f' x' h =>
    eq_or_eq_of_faceMap_eq (T := T) (p := (f, x)) (q := (g, y)) (r := (f', x')) (hx ▸ hs) hne
      (hy.trans hx.symm) (h.trans hx.symm)
  refine ⟨(f, x), (g, y), hne, fun V hV => ?_, fun V hV => ?_⟩
  · have := key h₁ (n₁.mono fun z hz => hz.ne) (V := V ∪ {z | 0 < φ z}) fun f' x' h => by
      rcases hfib f' x' h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact mem_of_superset hV subset_union_left
      · exact mem_map.2 (hgy'.mono fun z hz => Or.inr hz)
    filter_upwards [this, n₁] with z h1 h2
    exact h1.resolve_right (lt_asymm h2)
  · have := key h₂ (n₂.mono fun z hz => hz.ne') (V := V ∪ {z | φ z < 0}) fun f' x' h => by
      rcases hfib f' x' h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact mem_map.2 (hfx'.mono fun z hz => Or.inr hz)
      · exact mem_of_superset hV subset_union_left
    filter_upwards [this, n₂] with z h1 h2
    exact h1.resolve_right (lt_asymm h2)

end Sides

end Published2.IdealTriangulation
