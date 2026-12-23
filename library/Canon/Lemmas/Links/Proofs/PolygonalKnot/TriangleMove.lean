import Canon.Knot.Polygonal
import Canon.Lemmas.Knot.ClosedPolygon
import Canon.Lemmas.Knot.Filling.Push
import Canon.Published.PolygonalKnot.TriangleMove

/-!
# Triangle moves on the edges of a polygonal knot

Let a triangle with the corners `A`, `B`, `C` meet a polygonal knot exactly in its side from `A` to
`B`. The triangle move replaces this side by the two others. In the library it is written twice: for
the knot as a subset of space (`Published.PolygonalKnot.IsTriangleMove`), and for its set of edges,
which are pairs of points (`Knot.Filling.pushEdges`). The two agree.

## Main results

* `Published.Links.PolygonalKnot.carrier_pushEdges_eq_iff`: for any set of edges one of which leads
  from `A` to `B`, the two replacements give the same subset exactly when the other edges meet this
  edge only in points of the two new edges.
* `Published.Links.PolygonalKnot.isTriangleMove_iff_exists_pushEdges`: the triangle moves of a
  polygonal knot are the replacements in its sets of edges.
-/

namespace Published.Links.PolygonalKnot

open Set Filter Topology AffineMap PolyLink Knot.Filling Published.PolygonalKnot

/-- The union of the edges after the edge from `A` to `B` is replaced. -/
theorem carrier_pushEdges (E : Set (R3 × R3)) (A B C : R3) :
    carrier (pushEdges E A B C) =
      segment ℝ A C ∪ segment ℝ C B ∪ carrier (E \ {(A, B)}) := by
  ext X
  simp only [mem_carrier, pushEdges, mem_insert_iff, exists_eq_or_imp, mem_union, or_assoc]

/-- The union of the edges, with one of them taken apart. -/
theorem carrier_eq_union {E : Set (R3 × R3)} {A B : R3} (h : (A, B) ∈ E) :
    carrier E = segment ℝ A B ∪ carrier (E \ {(A, B)}) := by
  ext X
  simp only [mem_carrier, mem_union, Set.mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨e, he, hX⟩
    by_cases heq : e = (A, B)
    · subst heq
      exact Or.inl hX
    · exact Or.inr ⟨e, ⟨he, heq⟩, hX⟩
  · rintro (hX | ⟨e, ⟨he, -⟩, hX⟩)
    exacts [⟨_, h, hX⟩, ⟨e, he, hX⟩]

/-- **Replacing an edge.** Let `E` be a set of edges that contains the edge from `A` to `B`. The
union of the edges `Knot.Filling.pushEdges E A B C` is the set `Published.PolygonalKnot.pushEdge`
made from the union of `E` exactly when the other edges meet the edge from `A` to `B` only in points
of the two new edges, for instance only in `A` and `B`. -/
theorem carrier_pushEdges_eq_iff {E : Set (R3 × R3)} {A B : R3} (h : (A, B) ∈ E) (C : R3) :
    carrier (pushEdges E A B C) = pushEdge (carrier E) A B C ↔
      ∀ e ∈ E, e ≠ (A, B) →
        segment ℝ e.1 e.2 ∩ segment ℝ A B ⊆ segment ℝ A C ∪ segment ℝ C B := by
  rw [carrier_pushEdges, carrier_eq_union h, pushEdge]
  constructor
  · intro heq e he hne X hX
    have hX' : X ∈ segment ℝ A C ∪ segment ℝ C B ∪ carrier (E \ {(A, B)}) :=
      Or.inr (mem_carrier.2 ⟨e, ⟨he, hne⟩, hX.1⟩)
    rw [heq] at hX'
    exact hX'.resolve_left fun h => h.2 hX.2
  · intro hE
    ext X
    constructor
    · rintro (hX | hX)
      · exact Or.inr hX
      · by_cases hAB : X ∈ segment ℝ A B
        · obtain ⟨e, he, hXe⟩ := mem_carrier.1 hX
          exact Or.inr (hE e he.1 he.2 ⟨hXe, hAB⟩)
        · exact Or.inl ⟨Or.inr hX, hAB⟩
    · rintro (⟨hX | hX, hAB⟩ | hX)
      · exact absurd hX hAB
      · exact Or.inr hX
      · exact Or.inl hX

/-! ### The edges at a point of a polygon -/

section Germ

variable {n : ℕ} {v : Fin (n + 1) → R3}

/-- A segment in a polygon runs along one edge at first. -/
theorem exists_edge_of_germ {x d : R3}
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, x + r • d ∈ ⋃ i, segment ℝ (v i) (v (i + 1))) :
    ∃ i, x ∈ segment ℝ (v i) (v (i + 1)) ∧
      ∃ δ > (0 : ℝ), x + δ • d ∈ segment ℝ (v i) (v (i + 1)) := by
  have hr (k : ℕ) : 1 / ((k : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Nat.one_div_pos_of_nat, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
  choose f hf using fun k : ℕ => mem_iUnion.1 (h _ (hr k))
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber f
  have hfreq : ∃ᶠ k : ℕ in atTop, x + (1 / ((k : ℝ) + 1)) • d ∈ segment ℝ (v i) (v (i + 1)) := by
    refine (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hi)).mono fun k hk => ?_
    have : f k = i := hk
    exact this ▸ hf k
  have hclosed : IsClosed (segment ℝ (v i) (v (i + 1))) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hlim : Tendsto (fun k : ℕ => x + (1 / ((k : ℝ) + 1)) • d) atTop (𝓝 x) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const d
    simpa using this.const_add x
  refine ⟨i, hclosed.mem_of_frequently_of_tendsto hfreq hlim, ?_⟩
  obtain ⟨k, hk⟩ := hfreq.exists
  exact ⟨1 / ((k : ℝ) + 1), (hr k).1, hk⟩

/-- At most two directions lead from a point of a simple closed polygon into the polygon. -/
theorem exists_directions (hv : InjOn (Knot.polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) (x : R3) :
    ∃ d : Bool → R3, ∀ i, x ∈ segment ℝ (v i) (v (i + 1)) → ∀ y ∈ segment ℝ (v i) (v (i + 1)),
      y ≠ x → ∃ b, ∃ c > (0 : ℝ), y - x = c • d b := by
  classical
  by_cases hx : ∃ k, ∃ s ∈ Ico (0 : ℝ) 1, Knot.polygonPath v (k, s) = x
  · obtain ⟨k, s₀, hs₀, rfl⟩ := hx
    have huniq (i : Fin (n + 1)) (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1)
        (h : Knot.polygonPath v (i, s) = Knot.polygonPath v (k, s₀)) : i = k ∧ s = s₀ :=
      Prod.mk.inj (hv ⟨mem_univ _, hs⟩ ⟨mem_univ _, hs₀⟩ h)
    refine ⟨fun b => if b then v (k + 1) - v k else
      if s₀ = 0 then v (k - 1) - v k else v k - v (k + 1), fun i hxi y hy hne => ?_⟩
    rw [segment_eq_image_lineMap] at hxi hy
    obtain ⟨s, hs, hsx⟩ := hxi
    obtain ⟨s', hs', rfl⟩ := hy
    have hdiff : lineMap (v i) (v (i + 1)) s' - Knot.polygonPath v (k, s₀) =
        (s' - s) • (v (i + 1) - v i) := by
      rw [← hsx, lineMap_apply_module', lineMap_apply_module']
      module
    rcases lt_trichotomy s s' with hlt | rfl | hlt
    · obtain ⟨rfl, rfl⟩ := huniq i s ⟨hs.1, hlt.trans_le hs'.2⟩ hsx
      exact ⟨true, s' - s, sub_pos.2 hlt, by simpa using hdiff⟩
    · exact absurd hsx hne
    · refine ⟨false, s - s', sub_pos.2 hlt, hdiff.trans ?_⟩
      rcases hs.2.lt_or_eq with h1 | rfl
      · obtain ⟨rfl, rfl⟩ := huniq i s ⟨hs.1, h1⟩ hsx
        have hs0 : s ≠ 0 := (hs'.1.trans_lt hlt).ne'
        simp only [Bool.false_eq_true, if_false, hs0]
        module
      · obtain ⟨rfl, rfl⟩ := huniq (i + 1) 0 ⟨le_rfl, one_pos⟩
          ((by simp [Knot.polygonPath] : Knot.polygonPath v (i + 1, 0) = _).trans hsx)
        simp only [Bool.false_eq_true, if_false, if_true, add_sub_cancel_right]
        module
  · refine ⟨0, fun i hxi => absurd ?_ hx⟩
    rw [segment_eq_image_lineMap] at hxi
    obtain ⟨s, hs, hsx⟩ := hxi
    rcases hs.2.lt_or_eq with h1 | rfl
    · exact ⟨i, s, ⟨hs.1, h1⟩, hsx⟩
    · exact ⟨i + 1, 0, ⟨le_rfl, one_pos⟩, by simpa [Knot.polygonPath] using hsx⟩

/-- Three segments in a simple closed polygon that start at one point do not all run in different
directions. -/
theorem exists_common_direction (hv : InjOn (Knot.polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) {x : R3}
    (d : Fin 3 → R3) (hd : ∀ j, d j ≠ 0)
    (h : ∀ j, ∀ r ∈ Ioc (0 : ℝ) 1, x + r • d j ∈ ⋃ i, segment ℝ (v i) (v (i + 1))) :
    ∃ j k, j ≠ k ∧ ∃ c > (0 : ℝ), d j = c • d k := by
  obtain ⟨D, hD⟩ := exists_directions hv x
  have key (j : Fin 3) : ∃ b, ∃ c > (0 : ℝ), d j = c • D b := by
    obtain ⟨i, hi, δ, hδ, hy⟩ := exists_edge_of_germ (h j)
    obtain ⟨b, c, hc, hb⟩ := hD i hi _ hy (by simp [hδ.ne', hd j])
    refine ⟨b, δ⁻¹ * c, by positivity, ?_⟩
    rw [add_sub_cancel_left] at hb
    rw [mul_smul, ← hb, inv_smul_smul₀ hδ.ne']
  choose b c hc hb using key
  obtain ⟨j, k, hjk, hbjk⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
  refine ⟨j, k, hjk, c j * (c k)⁻¹, mul_pos (hc j) (inv_pos.2 (hc k)), ?_⟩
  rw [hb j, hb k, hbjk, mul_smul, inv_smul_smul₀ (hc k).ne']

end Germ

/-! ### Cutting the edges -/

/-- A segment is the union of its points in a closed convex set `T` and at most two segments that
meet `T` at most in their second end. -/
theorem exists_pieces {p q : R3} (hpq : p ≠ q) {T : Set R3} (hT : IsClosed T) (hT' : Convex ℝ T) :
    ∃ F : Set (R3 × R3), F.Finite ∧ segment ℝ p q ⊆ T ∪ carrier F ∧ ∀ e ∈ F, e.1 ≠ e.2 ∧
      segment ℝ e.1 e.2 ⊆ segment ℝ p q ∧ ∀ r ∈ Ico (0 : ℝ) 1, lineMap e.1 e.2 r ∉ T := by
  set S : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | lineMap p q r ∈ T} with hS
  by_cases hne : S.Nonempty
  · have hc : IsCompact S := isCompact_Icc.inter_right
      (hT.preimage (f := fun r : ℝ => lineMap p q r) (by fun_prop))
    obtain ⟨r₀, hr₀, hmin⟩ := hc.exists_isLeast hne
    obtain ⟨r₁, hr₁, hmax⟩ := hc.exists_isGreatest hne
    refine ⟨{e | 0 < r₀ ∧ e = (p, lineMap p q r₀)} ∪ {e | r₁ < 1 ∧ e = (q, lineMap p q r₁)},
      (Set.Finite.subset (finite_singleton _) fun e he => he.2).union
        (Set.Finite.subset (finite_singleton _) fun e he => he.2), ?_, ?_⟩
    · intro x hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hord := (hT'.affine_preimage (lineMap p q : ℝ →ᵃ[ℝ] R3)).ordConnected
      have hseg (a b : ℝ) (hab : a ≤ b) (hra : r ∈ Icc a b) :
          lineMap p q r ∈ segment ℝ (lineMap p q a) (lineMap p q b) := by
        rw [← image_segment, segment_eq_Icc hab]
        exact mem_image_of_mem _ hra
      rcases lt_or_ge r r₀ with h₀ | h₀
      · refine Or.inr (mem_carrier.2 ⟨_, Or.inl ⟨hr.1.trans_lt h₀, rfl⟩, ?_⟩)
        simpa using hseg 0 r₀ hr₀.1.1 ⟨hr.1, h₀.le⟩
      rcases lt_or_ge r₁ r with h₁ | h₁
      · refine Or.inr (mem_carrier.2 ⟨_, Or.inr ⟨h₁.trans_le hr.2, rfl⟩, ?_⟩)
        rw [segment_symm]
        simpa using hseg r₁ 1 hr₁.1.2 ⟨h₁.le, hr.2⟩
      · exact Or.inl (hord.out hr₀.2 hr₁.2 ⟨h₀, h₁⟩)
    · have hP (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : lineMap p q r ∈ segment ℝ p q := by
        rw [segment_eq_image_lineMap]
        exact mem_image_of_mem _ hr
      rintro _ (⟨h₀, rfl⟩ | ⟨h₁, rfl⟩)
      · refine ⟨fun h => ?_, (convex_segment p q).segment_subset (left_mem_segment ℝ p q)
          (hP _ hr₀.1), fun r hr hrT => ?_⟩
        · have : lineMap p q (0 : ℝ) = lineMap p q r₀ := by simpa using h
          exact h₀.ne ((lineMap_injective ℝ hpq) this)
        · have e : lineMap p (lineMap p q r₀) r = lineMap p q (r * r₀) := by
            simp only [lineMap_apply_module']
            module
          have hlt : r * r₀ < r₀ := by nlinarith [hr.2]
          rw [e] at hrT
          exact absurd (hmin ⟨⟨mul_nonneg hr.1 h₀.le, hlt.le.trans hr₀.1.2⟩, hrT⟩) (not_le.2 hlt)
      · refine ⟨fun h => ?_, (convex_segment p q).segment_subset (right_mem_segment ℝ p q)
          (hP _ hr₁.1), fun r hr hrT => ?_⟩
        · have : lineMap p q (1 : ℝ) = lineMap p q r₁ := by simpa using h
          exact h₁.ne' ((lineMap_injective ℝ hpq) this)
        · have e : lineMap q (lineMap p q r₁) r = lineMap p q (1 - r * (1 - r₁)) := by
            simp only [lineMap_apply_module']
            module
          have hlt : r₁ < 1 - r * (1 - r₁) := by nlinarith [hr.2]
          rw [e] at hrT
          exact absurd (hmax ⟨⟨hr₁.1.1.trans hlt.le, by nlinarith [hr.1]⟩, hrT⟩) (not_le.2 hlt)
  · refine ⟨{(p, q)}, finite_singleton _, fun x hx => Or.inr ?_, ?_⟩
    · exact mem_carrier.2 ⟨_, rfl, hx⟩
    · rintro _ rfl
      exact ⟨hpq, subset_rfl, fun r hr hrT => hne ⟨r, ⟨hr.1, hr.2.le⟩, hrT⟩⟩

/-- The edges of a simple closed polygon can be chosen so that a given segment in the polygon is an
edge, and meets the other edges only in its ends. -/
theorem exists_edges {K : Set R3} (hK : Knot.IsPolygonal K) {A B : R3} (hAB : A ≠ B)
    (h : segment ℝ A B ⊆ K) :
    ∃ E : Set (R3 × R3), E.Finite ∧ carrier E = K ∧ (A, B) ∈ E ∧
      ∀ e ∈ E, e.1 ≠ e.2 ∧ (e ≠ (A, B) → segment ℝ e.1 e.2 ∩ segment ℝ A B ⊆ {A, B}) := by
  obtain ⟨n, v, hv, rfl⟩ := hK
  rw [Knot.closedPolygon_image v _ fun _ _ => rfl] at h ⊢
  have hclosed : IsClosed (segment ℝ A B) := by
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  choose F hF hcov hpiece using fun i => exists_pieces
    (Knot.closedPolygon_vertex_ne v _ (fun _ _ => rfl) hv i) hclosed (convex_segment A B)
  have hpieces (i) (e) (he : e ∈ F i) : segment ℝ e.1 e.2 ⊆ ⋃ i, segment ℝ (v i) (v (i + 1)) :=
    (hpiece i e he).2.1.trans (subset_iUnion (fun i => segment ℝ (v i) (v (i + 1))) i)
  refine ⟨insert (A, B) (⋃ i, F i), (finite_iUnion hF).insert _, ?_, mem_insert _ _, ?_⟩
  · apply subset_antisymm
    · intro x hx
      obtain ⟨e, rfl | he, hxe⟩ := mem_carrier.1 hx
      · exact h hxe
      · obtain ⟨i, hi⟩ := mem_iUnion.1 he
        exact hpieces i e hi hxe
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rcases hcov i hi with hxT | hxF
      · exact mem_carrier.2 ⟨_, mem_insert _ _, hxT⟩
      · obtain ⟨e, he, hxe⟩ := mem_carrier.1 hxF
        exact mem_carrier.2 ⟨e, Or.inr (mem_iUnion.2 ⟨i, he⟩), hxe⟩
  · rintro e (rfl | he)
    · exact ⟨hAB, fun hne => absurd rfl hne⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 he
    obtain ⟨hne, -, hdisj⟩ := hpiece i e hi
    refine ⟨hne, ?_⟩
    rintro - x ⟨hxe, hxAB⟩
    obtain rfl : x = e.2 := by
      rw [segment_eq_image_lineMap] at hxe
      obtain ⟨r, hr, rfl⟩ := hxe
      rcases hr.2.lt_or_eq with h1 | rfl
      · exact absurd hxAB (hdisj r ⟨hr.1, h1⟩)
      · exact lineMap_apply_one _ _
    by_contra hx
    obtain ⟨hxA, hxB⟩ : e.2 ≠ A ∧ e.2 ≠ B := by simpa using hx
    -- the edge cannot leave the segment in one of its two directions
    have hdir (Z : R3) (hZ : Z ∈ segment ℝ A B) (c : ℝ) (hc : 0 < c) :
        e.1 - e.2 ≠ c • (Z - e.2) := by
      intro h1
      refine hdisj (1 - min 1 c⁻¹) ⟨by simp, by simp [hc]⟩ ?_
      have e1 : lineMap e.1 e.2 (1 - min 1 c⁻¹) = lineMap e.2 Z (min 1 c⁻¹ * c) := by
        have h2 : e.1 = c • (Z - e.2) + e.2 := sub_eq_iff_eq_add.1 h1
        rw [lineMap_apply_module', lineMap_apply_module', h2]
        module
      rw [e1]
      refine (convex_segment A B).segment_subset hxAB hZ ?_
      rw [segment_eq_image_lineMap]
      refine mem_image_of_mem _ ⟨by positivity, ?_⟩
      calc min 1 c⁻¹ * c ≤ c⁻¹ * c := by gcongr; exact min_le_right _ _
        _ = 1 := inv_mul_cancel₀ hc.ne'
    have hopp (c : ℝ) (hc : 0 < c) : A - e.2 ≠ c • (B - e.2) := by
      intro h1
      obtain ⟨s, hs, hsx⟩ := (segment_eq_image_lineMap ℝ A B).subset hxAB
      have h2 : (s + c * (1 - s)) • (B - A) = 0 := by
        rw [← hsx, lineMap_apply_module'] at h1
        have h2 : (s + c * (1 - s)) • (B - A) =
            c • (B - (s • (B - A) + A)) - (A - (s • (B - A) + A)) := by module
        rw [h2, h1, sub_self]
      have h3 := (smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hAB.symm)
      nlinarith [hs.1, hs.2, mul_nonneg hc.le (sub_nonneg.2 hs.2)]
    have hgerm (Z : R3) {S : Set R3} (hS : Convex ℝ S) (hx : e.2 ∈ S) (hZ : Z ∈ S) (r : ℝ)
        (hr : r ∈ Ioc (0 : ℝ) 1) : e.2 + r • (Z - e.2) ∈ S := by
      have := hS.lineMap_mem hx hZ ⟨hr.1.le, hr.2⟩
      rwa [lineMap_apply_module', add_comm] at this
    obtain ⟨j, k, hjk, c, hc, hcjk⟩ := exists_common_direction hv (x := e.2)
      ![A - e.2, B - e.2, e.1 - e.2] (by
        intro j
        fin_cases j
        · exact sub_ne_zero.2 hxA.symm
        · exact sub_ne_zero.2 hxB.symm
        · exact sub_ne_zero.2 hne) (by
        intro j r hr
        fin_cases j
        · exact h (hgerm A (convex_segment A B) hxAB (left_mem_segment ℝ A B) r hr)
        · exact h (hgerm B (convex_segment A B) hxAB (right_mem_segment ℝ A B) r hr)
        · exact hpieces i e hi (hgerm e.1 (convex_segment e.1 e.2) (right_mem_segment ℝ _ _)
            (left_mem_segment ℝ _ _) r hr))
    have hcjk' {a b : R3} (h1 : a = c • b) : b = c⁻¹ • a := by rw [h1, inv_smul_smul₀ hc.ne']
    fin_cases j <;> fin_cases k
    · exact hjk rfl
    · exact hopp c hc hcjk
    · exact hdir A (left_mem_segment ℝ A B) c⁻¹ (inv_pos.2 hc) (hcjk' hcjk)
    · exact hopp c⁻¹ (inv_pos.2 hc) (hcjk' hcjk)
    · exact hjk rfl
    · exact hdir B (right_mem_segment ℝ A B) c⁻¹ (inv_pos.2 hc) (hcjk' hcjk)
    · exact hdir A (left_mem_segment ℝ A B) c hc hcjk
    · exact hdir B (right_mem_segment ℝ A B) c hc hcjk
    · exact hjk rfl

/-! ### Triangle moves -/

/-- **Triangle moves of polygonal knots.** The set `K'` comes from the polygonal knot `K` by a
triangle move `Published.PolygonalKnot.IsTriangleMove` exactly when `K` is the union of a finite set
`E` of edges, one of which leads from `A` to `B` and meets the others at most in its ends, a triangle
with the corners `A`, `B`, `C` is free on this edge of `K`, and `K'` is the union of the edges
`Knot.Filling.pushEdges E A B C`. -/
theorem isTriangleMove_iff_exists_pushEdges {K K' : Set R3} (hK : Knot.IsPolygonal K) :
    IsTriangleMove K K' ↔ ∃ (E : Set (R3 × R3)) (A B C : R3), E.Finite ∧ carrier E = K ∧
      (A, B) ∈ E ∧
      (∀ e ∈ E, e.1 ≠ e.2 ∧ (e ≠ (A, B) → segment ℝ e.1 e.2 ∩ segment ℝ A B ⊆ {A, B})) ∧
      IsFreeTriangle K A B C ∧ K' = carrier (pushEdges E A B C) := by
  have hends (A B C : R3) : ({A, B} : Set R3) ⊆ segment ℝ A C ∪ segment ℝ C B := by
    rintro X (rfl | rfl)
    exacts [Or.inl (left_mem_segment ℝ _ _), Or.inr (right_mem_segment ℝ _ _)]
  constructor
  · rintro ⟨A, B, C, h, rfl⟩
    have hAB : A ≠ B := by
      rintro rfl
      exact h.1 (by simpa using collinear_pair ℝ A C)
    obtain ⟨E, hfin, rfl, hE, hE'⟩ := exists_edges hK hAB (h.2 ▸ inter_subset_right)
    exact ⟨E, A, B, C, hfin, rfl, hE, hE', h, ((carrier_pushEdges_eq_iff hE C).2
      fun e he hne => ((hE' e he).2 hne).trans (hends A B C)).symm⟩
  · rintro ⟨E, A, B, C, -, rfl, hE, hE', h, rfl⟩
    exact ⟨A, B, C, h, (carrier_pushEdges_eq_iff hE C).2
      fun e he hne => ((hE' e he).2 hne).trans (hends A B C)⟩

end Published.Links.PolygonalKnot
