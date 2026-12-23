/-
Foams in space that are one up to triangulation have one evaluation.
-/
import Canon.Lemmas.FloerLinks.TraceSurfaces

/-!
# The evaluation depends on the points

The points of a circle of a colouring form a connected set, and the circles of a colouring are
pairwise apart.  In foams that are one up to triangulation the bindings cover the same points, so
corresponding colourings have circles with the same points, the same of them positive.  With the
surfaces this gives equal values on corresponding colourings.

## Main definitions

* `FloerLinks.Trace.circlePoints`: the points of the edges on one circle.

## Main results

* `FloerLinks.Trace.SameFoam.circlePoints_eq`: corresponding circles have the same points.
* `FloerLinks.Trace.SameFoam.positiveCircleCount_eq`: the numbers of positive circles agree.
* `FloerLinks.Trace.SameFoam.evaluation_eq`: the evaluations agree.
-/

open GlFoam GlFoam.Triangulation Set Filter Topology

namespace FloerLinks.Trace

variable {T : ℕ} {V : Fin T → Fin 3 → Space}

/-- The points of a segment by their parameters. -/
theorem param_mem_segment {p q : Space} {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    p + θ • (q - p) ∈ segment ℝ p q := by
  rw [segment_eq_image']
  exact ⟨θ, Ioo_subset_Icc_self hθ, rfl⟩

/-- A segment in space is closed. -/
theorem isClosed_segment_space (p q : Space) : IsClosed (segment ℝ p q) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- A point on two edges is inside one edge or a common end. -/
theorem segment_inter_cases (h : IsSpatial V) {s s' : Fin T × Fin 3} {x : Space}
    (hx : x ∈ segment ℝ (tail V s) (head V s)) (hx' : x ∈ segment ℝ (tail V s') (head V s')) :
    edge V s = edge V s' ∨ (x ∈ edge V s ∧ x ∈ edge V s') := by
  have cases : ∀ u : Fin T × Fin 3, x ∈ segment ℝ (tail V u) (head V u) →
      x ∈ edge V u ∨ ∃ θ ∈ Ioo (0 : ℝ) 1, tail V u + θ • (head V u - tail V u) = x := by
    intro u hu
    rw [segment_eq_image'] at hu
    obtain ⟨θ, hθ, rfl⟩ := hu
    rcases hθ.1.lt_or_eq with h0 | rfl
    · rcases hθ.2.lt_or_eq with h1 | rfl
      · exact Or.inr ⟨θ, ⟨h0, h1⟩, rfl⟩
      · simp [edge]
    · simp [edge]
  have vertex : ∀ u : Fin T × Fin 3, x ∈ edge V u → x ∈ points V := by
    intro u hu
    rcases Sym2.mem_iff.1 hu with e | e <;> rw [e]
    · exact Finset.mem_image.2 ⟨(u.1, u.2), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(u.1, u.2 + 1), Finset.mem_univ _, rfl⟩
  rcases cases s hx with he | ⟨θ, hθ, he⟩ <;> rcases cases s' hx' with he' | ⟨θ', hθ', he'⟩
  · exact Or.inr ⟨he, he'⟩
  · exact absurd (vertex s he) (he' ▸ param_not_mem_points h s' hθ')
  · exact absurd (vertex s' he') (he ▸ param_not_mem_points h s hθ)
  · exact Or.inl (edge_eq_of_param_eq h hθ hθ' (he.trans he'.symm))

variable {N : ℕ} {F : DecoratedFoam Space} (c : Colouring N F.toFoam) (i j : Fin N)

/-- The circle of the pair on which a side lies. -/
noncomputable def circleOf (s : Fin F.numTriangles × Fin 3) :
    (c.circleGraph i j).ConnectedComponent :=
  (c.circleGraph i j).connectedComponentMk (tail F.vertex s)

/-- The points of the edges on one circle. -/
def circlePoints (C : (c.circleGraph i j).ConnectedComponent) : Set Space :=
  ⋃ s ∈ {s | c.IsCircleSide i j s ∧ circleOf c i j s = C},
    segment ℝ (tail F.vertex s) (head F.vertex s)

theorem mem_circlePoints {C : (c.circleGraph i j).ConnectedComponent} {x : Space} :
    x ∈ circlePoints c i j C ↔ ∃ s, (c.IsCircleSide i j s ∧ circleOf c i j s = C) ∧
      x ∈ segment ℝ (tail F.vertex s) (head F.vertex s) := by
  simp only [circlePoints, mem_iUnion, mem_ofPred_eq, exists_prop]

/-- A point lies on one circle at most. -/
theorem circleOf_eq_of_mem (h : IsSpatial F.vertex) {s s' : Fin F.numTriangles × Fin 3}
    (hs : c.IsCircleSide i j s) (hs' : c.IsCircleSide i j s') {x : Space}
    (hx : x ∈ segment ℝ (tail F.vertex s) (head F.vertex s))
    (hx' : x ∈ segment ℝ (tail F.vertex s') (head F.vertex s')) :
    circleOf c i j s = circleOf c i j s' := by
  have adj : ∀ u, c.IsCircleSide i j u → ∀ y ∈ edge F.vertex u,
      (c.circleGraph i j).connectedComponentMk y = circleOf c i j u := by
    intro u hu y hy
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.eq.2 <| SimpleGraph.Adj.reachable <|
        (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨u, hu, Sym2.eq_swap⟩,
          fun e => h.edge_ne_zero u (sub_eq_zero.2 e)⟩
  rcases segment_inter_cases h hx hx' with e | ⟨he, he'⟩
  · exact adj s' hs' _ (e ▸ Sym2.mem_mk_left _ _)
  · exact (adj s hs x he).symm.trans (adj s' hs' x he')

theorem isClosed_circlePoints (C : (c.circleGraph i j).ConnectedComponent) :
    IsClosed (circlePoints c i j C) :=
  (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_segment_space _ _

namespace SameFoam

variable {F' : DecoratedFoam Space} (h : SameFoam F F')

/-- An inner point of a circle edge of the first foam is one of an edge of the second, on a circle
side of the corresponding colouring, positive if the first is. -/
theorem exists_circle_partner {s : Fin F.numTriangles × Fin 3} (hs : c.IsCircleSide i j s) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hv : tail F.vertex s + θ • (head F.vertex s - tail F.vertex s) ∉ points F'.vertex) :
    ∃ s', (h.colouringEquiv N c).IsCircleSide i j s' ∧
      (c.IsPositiveSide i j s ↔ (h.colouringEquiv N c).IsPositiveSide i j s') ∧
      ∃ θ' ∈ Ioo (0 : ℝ) 1, tail F'.vertex s' + θ' • (head F'.vertex s' - tail F'.vertex s') =
        tail F.vertex s + θ • (head F.vertex s - tail F.vertex s) := by
  obtain ⟨s', hs', hx, -, m₂, m₃⟩ := h.exists_thick_match hs.1 hθ hv
  refine ⟨s', ⟨hs', ?_⟩, ?_, hx⟩
  · rw [h.pigments_colouringEquiv c m₂, h.pigments_colouringEquiv c m₃]
    exact hs.2
  · rw [Colouring.IsPositiveSide, Colouring.IsPositiveSide, h.pigments_colouringEquiv c m₂,
      h.pigments_colouringEquiv c m₃]

/-- The points of an edge on a circle lie on circles of the corresponding colouring. -/
theorem segment_subset_iUnion {s : Fin F.numTriangles × Fin 3} (hs : c.IsCircleSide i j s) :
    segment ℝ (tail F.vertex s) (head F.vertex s) ⊆
      ⋃ C, circlePoints (h.colouringEquiv N c) i j C := by
  have hE : IsClosed (⋃ C, circlePoints (h.colouringEquiv N c) i j C) := by
    have : (⋃ C, circlePoints (h.colouringEquiv N c) i j C) =
        ⋃ u ∈ {u | (h.colouringEquiv N c).IsCircleSide i j u},
          segment ℝ (tail F'.vertex u) (head F'.vertex u) := by
      ext x
      simp only [mem_iUnion, mem_circlePoints, mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨_, u, hu, hx⟩ => ⟨u, hu.1, hx⟩, fun ⟨u, hu, hx⟩ => ⟨_, u, ⟨hu, rfl⟩, hx⟩⟩
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_segment_space _ _
  have hmap : Continuous fun θ : ℝ =>
      tail F.vertex s + θ • (head F.vertex s - tail F.vertex s) := by fun_prop
  have hbad : {θ : ℝ | tail F.vertex s + θ • (head F.vertex s - tail F.vertex s) ∈
      points F'.vertex}.Finite :=
    (points F'.vertex).finite_toSet.preimage ((add_right_injective _).comp
      (smul_left_injective ℝ (h.samePolyhedron.left.edge_ne_zero s))).injOn
  rw [segment_eq_image', ← closure_Ioo (zero_ne_one (α := ℝ))]
  refine (image_mono ((closure_mono ((hbad.countable.dense_compl ℝ).open_subset_closure_inter
    isOpen_Ioo)).trans_eq closure_closure)).trans
      ((image_closure_subset_closure_image hmap).trans (closure_minimal ?_ hE))
  rintro _ ⟨θ, ⟨hθ, hP⟩, rfl⟩
  obtain ⟨s', hs', -, θ', hθ', hx⟩ := h.exists_circle_partner c i j hs hθ hP
  have hm := param_mem_segment (p := tail F'.vertex s') (q := head F'.vertex s') hθ'
  rw [hx] at hm
  exact mem_iUnion.2 ⟨_, (mem_circlePoints ..).2 ⟨s', ⟨hs', rfl⟩, hm⟩⟩

/-- The points of an edge on a circle lie on the one circle of the corresponding colouring that
they meet. -/
theorem segment_subset_circlePoints {s : Fin F.numTriangles × Fin 3} (hs : c.IsCircleSide i j s)
    {x : Space} (hx : x ∈ segment ℝ (tail F.vertex s) (head F.vertex s))
    {C : ((h.colouringEquiv N c).circleGraph i j).ConnectedComponent}
    (hC : x ∈ circlePoints (h.colouringEquiv N c) i j C) :
    segment ℝ (tail F.vertex s) (head F.vertex s) ⊆
      circlePoints (h.colouringEquiv N c) i j C := by
  -- the other circles form a closed set apart from this one
  let R : Set Space := ⋃ D ∈ {D | D ≠ C}, circlePoints (h.colouringEquiv N c) i j D
  have hR : IsClosed R := by
    have : R = ⋃ u ∈ {u | (h.colouringEquiv N c).IsCircleSide i j u ∧
        circleOf (h.colouringEquiv N c) i j u ≠ C},
          segment ℝ (tail F'.vertex u) (head F'.vertex u) := by
      ext y
      simp only [R, mem_iUnion, mem_circlePoints, mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨D, hD, u, hu, hy⟩ => ⟨u, ⟨hu.1, hu.2 ▸ hD⟩, hy⟩,
        fun ⟨u, hu, hy⟩ => ⟨_, hu.2, u, ⟨hu.1, rfl⟩, hy⟩⟩
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_segment_space _ _
  have split : ∀ y ∈ segment ℝ (tail F.vertex s) (head F.vertex s),
      y ∈ circlePoints (h.colouringEquiv N c) i j C ∨ y ∈ R := fun y hy => by
    obtain ⟨D, hD⟩ := mem_iUnion.1 (h.segment_subset_iUnion c i j hs hy)
    by_cases e : D = C
    · exact Or.inl (e ▸ hD)
    · exact Or.inr (mem_iUnion₂.2 ⟨D, e, hD⟩)
  by_contra hno
  obtain ⟨y, hy, hyC⟩ := not_subset.1 hno
  obtain ⟨z, -, hz, hzR⟩ := isPreconnected_closed_iff.1
    (convex_segment (tail F.vertex s) (head F.vertex s)).isPreconnected _ R
    (isClosed_circlePoints _ _ _ C) hR (fun y hy => split y hy) ⟨x, hx, hC⟩
    ⟨y, hy, (split y hy).resolve_left hyC⟩
  obtain ⟨D, hD, hzD⟩ := mem_iUnion₂.1 hzR
  obtain ⟨u, ⟨hu, rfl⟩, hzu⟩ := (mem_circlePoints ..).1 hzD
  obtain ⟨v, ⟨hv, rfl⟩, hzv⟩ := (mem_circlePoints ..).1 hz
  exact hD (circleOf_eq_of_mem _ i j h.samePolyhedron.right hu hv hzu hzv)

/-- A circle lies on the circle of the corresponding colouring that it meets. -/
theorem circlePoints_subset {C : (c.circleGraph i j).ConnectedComponent}
    {C' : ((h.colouringEquiv N c).circleGraph i j).ConnectedComponent} {x : Space}
    (hx : x ∈ circlePoints c i j C) (hx' : x ∈ circlePoints (h.colouringEquiv N c) i j C') :
    circlePoints c i j C ⊆ circlePoints (h.colouringEquiv N c) i j C' := by
  obtain ⟨s, ⟨hs, rfl⟩, hxs⟩ := (mem_circlePoints ..).1 hx
  have seg : ∀ {w : Fin F.numTriangles × Fin 3} {y}, y ∈ edge F.vertex w →
      y ∈ segment ℝ (tail F.vertex w) (head F.vertex w) := fun {w y} hw => by
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  -- edges that share an end go into one circle, and so along a walk
  have walk : ∀ {a b : Space}, (c.circleGraph i j).Walk a b →
      a ∈ circlePoints (h.colouringEquiv N c) i j C' →
        b ∈ circlePoints (h.colouringEquiv N c) i j C' := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a m b hadj p ih =>
      intro ha
      obtain ⟨⟨w, hw, hwe⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
      exact ih (h.segment_subset_circlePoints c i j hw (seg (hwe ▸ Sym2.mem_mk_left _ _)) ha
        (seg (hwe ▸ Sym2.mem_mk_right _ _)))
  have base := h.segment_subset_circlePoints c i j hs hxs hx' (left_mem_segment ℝ _ _)
  intro y hy
  obtain ⟨t, ⟨ht, hte⟩, hyt⟩ := (mem_circlePoints ..).1 hy
  exact h.segment_subset_circlePoints c i j ht (left_mem_segment ℝ _ _)
    (walk (SimpleGraph.ConnectedComponent.eq.1 hte).symm.some base) hyt

/-- **Corresponding circles.**  A circle and the circle of the corresponding colouring that it
meets have the same points. -/
theorem circlePoints_eq {C : (c.circleGraph i j).ConnectedComponent}
    {C' : ((h.colouringEquiv N c).circleGraph i j).ConnectedComponent} {x : Space}
    (hx : x ∈ circlePoints c i j C) (hx' : x ∈ circlePoints (h.colouringEquiv N c) i j C') :
    circlePoints c i j C = circlePoints (h.colouringEquiv N c) i j C' := by
  refine (h.circlePoints_subset c i j hx hx').antisymm ?_
  have hc : h.symm.colouringEquiv N (h.colouringEquiv N c) = c := by
    rw [← h.colouringEquiv_symm, Equiv.symm_apply_apply]
  have key : ∀ (d : Colouring N F.toFoam), d = c → ∀ D : (d.circleGraph i j).ConnectedComponent,
      x ∈ circlePoints d i j D → circlePoints d i j D = circlePoints c i j C := by
    rintro d rfl D hD
    obtain ⟨u, ⟨hu, rfl⟩, hxu⟩ := (mem_circlePoints ..).1 hD
    obtain ⟨v, ⟨hv, rfl⟩, hxv⟩ := (mem_circlePoints ..).1 hx
    rw [circleOf_eq_of_mem d i j h.samePolyhedron.left hu hv hxu hxv]
  obtain ⟨u, ⟨hu, rfl⟩, hxu⟩ := (mem_circlePoints ..).1 hx'
  obtain ⟨D, hD⟩ := mem_iUnion.1 (h.symm.segment_subset_iUnion _ i j hu hxu)
  exact (h.symm.circlePoints_subset _ i j hx' hD).trans (key _ hc D hD).le

/-- A circle of the corresponding colouring with the points of a positive circle is positive. -/
theorem isPositiveSide_of_circlePoints_eq {C : (c.circleGraph i j).ConnectedComponent}
    (hpos : ∀ s, c.IsCircleSide i j s → circleOf c i j s = C → c.IsPositiveSide i j s)
    {s' : Fin F'.numTriangles × Fin 3} (hs' : (h.colouringEquiv N c).IsCircleSide i j s')
    (he : circlePoints c i j C = circlePoints (h.colouringEquiv N c) i j
      (circleOf (h.colouringEquiv N c) i j s')) :
    (h.colouringEquiv N c).IsPositiveSide i j s' := by
  obtain ⟨θ, hθ, hP⟩ := exists_param_not_mem h.samePolyhedron.right s' (points F.vertex)
  obtain ⟨t, ht, hiff, φ, hφ, hx⟩ := h.symm.exists_circle_partner _ i j hs' hθ hP
  rw [← h.colouringEquiv_symm, Equiv.symm_apply_apply] at ht hiff
  refine hiff.2 (hpos t ht ?_)
  obtain ⟨v, ⟨hv, rfl⟩, hxv⟩ :=
    (mem_circlePoints ..).1 (he ▸ (mem_circlePoints ..).2
      ⟨s', ⟨hs', rfl⟩, param_mem_segment hθ⟩ : _ ∈ circlePoints c i j C)
  exact circleOf_eq_of_mem c i j h.samePolyhedron.left ht hv (hx ▸ param_mem_segment hφ) hxv

/-- The corresponding colouring has at least as many positive circles. -/
theorem positiveCircleCount_le :
    c.positiveCircleCount i j ≤ (h.colouringEquiv N c).positiveCircleCount i j := by
  classical
  let P : (c.circleGraph i j).ConnectedComponent →
      ((h.colouringEquiv N c).circleGraph i j).ConnectedComponent → Prop := fun C C' =>
    (∃ s', (h.colouringEquiv N c).IsCircleSide i j s' ∧
      circleOf (h.colouringEquiv N c) i j s' = C') ∧
      circlePoints c i j C = circlePoints (h.colouringEquiv N c) i j C'
  have ex : ∀ C, (∃ s, c.IsCircleSide i j s ∧ circleOf c i j s = C) → ∃ C', P C C' := by
    rintro C ⟨s, hs, rfl⟩
    have hx : tail F.vertex s ∈ circlePoints c i j (circleOf c i j s) :=
      (mem_circlePoints ..).2 ⟨s, ⟨hs, rfl⟩, left_mem_segment ℝ _ _⟩
    obtain ⟨C', hC'⟩ := mem_iUnion.1 (h.segment_subset_iUnion c i j hs (left_mem_segment ℝ _ _))
    obtain ⟨u, hu, -⟩ := (mem_circlePoints ..).1 hC'
    exact ⟨C', ⟨u, hu⟩, h.circlePoints_eq c i j hx hC'⟩
  let g := fun C => if hC : ∃ C', P C C' then hC.choose else
    ((h.colouringEquiv N c).circleGraph i j).connectedComponentMk 0
  have hg : ∀ C, (∃ s, c.IsCircleSide i j s ∧ circleOf c i j s = C) → P C (g C) := fun C hC => by
    simp only [g, dif_pos (ex C hC)]
    exact (ex C hC).choose_spec
  refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (Set.Finite.subset (Set.finite_range fun u :
    {u // (h.colouringEquiv N c).IsCircleSide i j u} => circleOf (h.colouringEquiv N c) i j u.1)
      fun C ⟨⟨u, hu, e⟩, _⟩ => ⟨⟨u, hu⟩, e⟩)
  · rintro C ⟨hC, hpos⟩
    refine ⟨(hg C hC).1, fun s' hs' he => h.isPositiveSide_of_circlePoints_eq c i j hpos hs' ?_⟩
    change circleOf (h.colouringEquiv N c) i j s' = g C at he
    rw [he]
    exact (hg C hC).2
  · rintro C ⟨⟨s, hs, rfl⟩, -⟩ D ⟨⟨t, ht, rfl⟩, -⟩ hCD
    change g (circleOf c i j s) = g (circleOf c i j t) at hCD
    have e := (hg _ ⟨t, ht, rfl⟩).2
    rw [← hCD, ← (hg _ ⟨s, hs, rfl⟩).2] at e
    obtain ⟨u, ⟨hu, hue⟩, hxu⟩ := (mem_circlePoints ..).1
      (e ▸ (mem_circlePoints ..).2 ⟨t, ⟨ht, rfl⟩, left_mem_segment ℝ _ _⟩ :
        tail F.vertex t ∈ circlePoints c i j (circleOf c i j s))
    exact hue.symm.trans
      (circleOf_eq_of_mem c i j h.samePolyhedron.left hu ht hxu (left_mem_segment ℝ _ _))

/-- **Circles.**  Corresponding colourings have equally many positive circles. -/
theorem positiveCircleCount_eq :
    (h.colouringEquiv N c).positiveCircleCount i j = c.positiveCircleCount i j := by
  refine le_antisymm ?_ (h.positiveCircleCount_le c i j)
  have := h.symm.positiveCircleCount_le (h.colouringEquiv N c) i j
  rwa [← h.colouringEquiv_symm, Equiv.symm_apply_apply] at this

/-- Corresponding colourings have one numerator. -/
theorem numerator_eq : F'.numerator (h.colouringEquiv N c) = F.numerator c := by
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let _ : Fintype (Facet F'.vertex) := Fintype.ofFinite _
  have key : ∀ (P : Finset (Fin N)) {l l' : ℕ} (hl : P.card = l) (hl' : P.card = l')
      (e : l = l') (p : MvPolynomial (Fin l) ℤ),
      MvPolynomial.rename (P.orderEmbOfFin hl') (MvPolynomial.rename (Fin.cast e) p) =
        MvPolynomial.rename (P.orderEmbOfFin hl) p := by
    intro P l l' hl hl' e p
    subst e
    simp
  have pick : ∀ f : Facet F.vertex, ∃ e : F.thickness f = F'.thickness (h.facetEquiv f),
      (F'.decoration (h.facetEquiv f) : MvPolynomial (Fin (F'.thickness _)) ℤ) =
        MvPolynomial.rename (Fin.cast e) (F.decoration f).1 := by
    intro f
    induction f using Quot.ind with
    | _ t =>
      obtain ⟨t', m⟩ := h.samePolyhedron.exists_meets t
      have gen : ∀ g, g = F'.toFoam.facet t' →
          ∃ e : F.thickness (F.toFoam.facet t) = F'.thickness g,
          (F'.decoration g : MvPolynomial (Fin (F'.thickness g)) ℤ) =
            MvPolynomial.rename (Fin.cast e) (F.decoration (F.toFoam.facet t)).1 := by
        rintro g rfl
        exact h.facet m
      exact gen _ (h.facetEquiv_facet m)
  unfold DecoratedFoam.numerator
  refine (Fintype.prod_equiv h.facetEquiv _ _ fun f => ?_).symm
  obtain ⟨e, he⟩ := pick f
  rw [he]
  have hc : (h.colouringEquiv N c).1 (h.facetEquiv f) = c.1 f :=
    congrArg c.1 (h.facetEquiv.symm_apply_apply f)
  have : ∀ (P Q : Finset (Fin N)) (hP : P.card = F.thickness f)
      (hQ : Q.card = F'.thickness (h.facetEquiv f)), Q = P →
      MvPolynomial.rename (P.orderEmbOfFin hP) (F.decoration f).1 =
        MvPolynomial.rename (Q.orderEmbOfFin hQ)
          (MvPolynomial.rename (Fin.cast e) (F.decoration f).1) := by
    rintro P _ hP hQ rfl
    exact (key _ hP hQ e _).symm
  exact this _ _ (c.2.1 f) _ hc

include h in
/-- **The evaluation depends on the points.**  Foams in space that are one up to triangulation
have one evaluation. -/
theorem evaluation_eq (N : ℕ) : F.evaluation N = F'.evaluation N := by
  refine Fintype.sum_equiv (h.colouringEquiv N) _ _ fun c => ?_
  rw [DecoratedFoam.colourValue, DecoratedFoam.colourValue, h.numerator_eq]
  congr 2
  · simp only [Colouring.sign, h.positiveCircleCount_eq, ← h.eulerChar_monochrome]
  · simp only [Colouring.denominator, ← h.eulerChar_bichrome]

end SameFoam

end FloerLinks.Trace
