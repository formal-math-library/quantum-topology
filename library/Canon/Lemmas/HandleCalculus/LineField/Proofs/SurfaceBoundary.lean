/-
A combinatorial surface next to its boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LinkCone
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryCircle
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A surface next to a boundary point

At a boundary point of a combinatorial surface with boundary the interior comes arbitrarily close
and is connected in arbitrarily small neighbourhoods: the faces around a vertex are chained
through faces off the boundary, since the link is connected.

## Main results

* `HandleCalculus.LineField.exists_nhds_isPreconnected_interior`: small connected interiors.
* `HandleCalculus.LineField.mem_closure_interior`: the interior is dense at the boundary.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex Canon Relation

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : SimplicialComplex ℝ E} {σ e u t : Finset E} {y z : E}

/-- The open segment from a point of a closed face to a point of the open face stays in the open
face. -/
theorem add_smul_sub_mem_openFace (hz : z ∈ convexHull ℝ (t : Set E)) {c : E}
    (hc : c ∈ openFace t) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) : z + a • (c - z) ∈ openFace t := by
  obtain ⟨v, hv, hv1, rfl⟩ := Finset.mem_convexHull'.1 hz
  obtain ⟨w, hw, hw1, rfl⟩ := hc
  refine ⟨fun p => (1 - a) * v p + a * w p, fun p hp => add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith [ha.2]) (hv p hp)) (mul_pos ha.1 (hw p hp)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv1, hw1]
    ring
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    module

/-- Inside an open set a point of a closed face is a limit of points of the open face. -/
theorem mem_closure_inter_openFace (ht : t.Nonempty) (hz : z ∈ convexHull ℝ (t : Set E))
    {U : Set E} (hU : IsOpen U) (hzU : z ∈ U) : z ∈ closure (U ∩ openFace t) := by
  obtain ⟨c, hc⟩ := openFace_nonempty ht
  have h : Filter.Tendsto (fun a : ℝ => z + a • (c - z)) (𝓝[Ioc 0 1] 0) (𝓝 z) :=
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp))).mono_left nhdsWithin_le_nhds
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
  refine mem_closure_of_tendsto h ?_
  filter_upwards [h (hU.mem_nhds hzU), self_mem_nhdsWithin] with a haU ha
  exact ⟨haU, add_smul_sub_mem_openFace hz hc ha⟩

/-- The point lies in the boundary exactly when its face is a boundary face. -/
theorem mem_space_boundary_iff_of_mem_openFace (hu : u ∈ C.faces) (hy : y ∈ openFace u) :
    y ∈ (C.boundary 2).space ↔ u ∈ (C.boundary 2).faces := by
  refine ⟨fun h => ?_, fun h => mem_space_iff.2 ⟨u, h, openFace_subset_convexHull u hy⟩⟩
  obtain ⟨r, hr, hyr⟩ := mem_space_iff.1 h
  exact (C.boundary 2).down_closed hr (face_subset_of_mem hu hr.1 hy hyr)
    (C.nonempty_of_mem_faces hu)

/-- A face with three vertices or more is off the boundary. -/
theorem not_mem_boundary_of_three_le (hu : 3 ≤ u.card) : u ∉ (C.boundary 2).faces :=
  fun ⟨_, _, _, huw, hw, _⟩ => absurd (Finset.card_le_card huw) (by omega)

/-- The relation of nesting between faces around `σ` that are off the boundary. -/
def Nested (C : SimplicialComplex ℝ E) (σ u t : Finset E) : Prop :=
  (u ∈ C.faces ∧ σ ⊆ u ∧ u ∉ (C.boundary 2).faces) ∧
    (t ∈ C.faces ∧ σ ⊆ t ∧ t ∉ (C.boundary 2).faces) ∧ (u ⊆ t ∨ t ⊆ u)

/-- Nesting is symmetric. -/
theorem Nested.symm (h : Nested C σ u t) : Nested C σ t u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Chains of nested faces may be read backwards. -/
theorem reflTransGen_nested_symm (h : ReflTransGen (Nested C σ) u t) :
    ReflTransGen (Nested C σ) t u :=
  ReflTransGen.mono (fun _ _ => Nested.symm) _ _ h.swap

/-- Above a face with two or more vertices there is one face off the boundary, through which all
faces off the boundary above it are chained. -/
theorem exists_base (he : e ∈ C.faces) (hσ : σ ⊆ e) (hc : 2 ≤ e.card) :
    ∃ b, (b ∈ C.faces ∧ σ ⊆ b ∧ b ∉ (C.boundary 2).faces) ∧ e ⊆ b ∧
      ∀ t ∈ C.faces, t ∉ (C.boundary 2).faces → e ⊆ t → ReflTransGen (Nested C σ) b t := by
  classical
  by_cases heb : e ∈ (C.boundary 2).faces
  swap
  · exact ⟨e, ⟨he, hσ, heb⟩, subset_rfl, fun t ht htb het =>
      .single ⟨⟨he, hσ, heb⟩, ⟨ht, hσ.trans het, htb⟩, .inl het⟩⟩
  obtain ⟨-, r, hr, her, hr2, w, ⟨hwf, hrw, hw3⟩, huniq⟩ := heb
  obtain rfl : e = r := Finset.eq_of_subset_of_card_le her (by omega)
  have hwb := not_mem_boundary_of_three_le (C := C) hw3.ge
  refine ⟨w, ⟨hwf, hσ.trans hrw, hwb⟩, hrw, fun t ht htb het => ?_⟩
  have h3 : 3 ≤ t.card := by
    by_contra h
    obtain rfl := Finset.eq_of_subset_of_card_le het (by omega)
    exact htb ⟨he, e, he, subset_rfl, hr2, w, ⟨hwf, hrw, hw3⟩, huniq⟩
  obtain ⟨w', hew', hw't, hw'c⟩ := Finset.exists_subsuperset_card_eq het (n := 3) (by omega) h3
  obtain rfl := huniq w'
    ⟨C.down_closed ht hw't (Finset.card_pos.1 (by omega)), hew', hw'c⟩
  exact .single ⟨⟨hwf, hσ.trans hrw, hwb⟩, ⟨ht, hσ.trans het, htb⟩, .inl hw't⟩

/-- The link of a vertex of a surface with boundary is connected. -/
theorem isPreconnected_space_link [DecidableEq E] (hC : C.IsCombinatorialManifoldWithBoundary 2)
    {v : E} (hv : {v} ∈ C.faces) : IsPreconnected (C.link {v}).space := by
  set L := C.link {v}
  have hcpt : IsCompact L.space := (hC.1.subset fun _ h => h.1).isCompact_biUnion
    fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have key : ∀ {n : ℕ} {S : SimplicialComplex ℝ (Fin n →₀ ℝ)}, PLEquiv L S →
      IsPreconnected ((fun (x : Fin n →₀ ℝ) i => x i) '' S.space) → IsPreconnected L.space := by
    intro n S φ hS
    obtain ⟨f, hfc, hfi, hfr⟩ := Canon.GluingSpines.exists_coordinates_of_plEquiv φ
    have := isCompact_iff_compactSpace.1 hcpt
    have hemb : IsEmbedding (L.space.domRestrict f) :=
      (hfc.domRestrict.isClosedEmbedding hfi.injective).isEmbedding
    rw [← hfr, ← range_domRestrict, ← image_univ, hemb.isInducing.isPreconnected_image] at hS
    exact isPreconnected_iff_preconnectedSpace.2 ⟨hS⟩
  rcases hC.2 v (mem_vertices.2 hv) with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
  · refine key φ ?_
    have h : ((fun (x : Fin (2 + 1) →₀ ℝ) i => x i) '' (stdSimplexBoundary 2).space) =
        triangleBoundaryCoords := by
      rw [← range_coe_space_stdSimplexBoundary_two, image_eq_range]
    have : PreconnectedSpace Circle :=
      DenseRange.preconnectedSpace (Function.Surjective.denseRange Circle.exp_surjective)
        Circle.exp.continuous
    refine h ▸ isPreconnected_iff_preconnectedSpace.2 ?_
    exact TriangleBoundary.homeomorphCircle.symm.surjective.denseRange.preconnectedSpace
      TriangleBoundary.homeomorphCircle.symm.continuous
  · refine key φ ?_
    have h : ((fun (x : Fin (1 + 1) →₀ ℝ) i => x i) '' (stdSimplex 1).space) =
        _root_.stdSimplex ℝ (Fin (1 + 1)) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨_, -, h1, -, h3⟩ := (Canon.GluingSpines.mem_space_onFinsupp_iff _).1 hx
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨Finsupp.equivFunOnFinite.symm z, (Canon.GluingSpines.mem_space_onFinsupp_iff _).2
          ⟨Finset.univ, Finset.univ_nonempty, by simpa using h1, by simp, by simpa using h3⟩,
          by simp⟩
    exact h ▸ (convex_stdSimplex ℝ _).isPreconnected

/-- At a boundary point the faces around it that are off the boundary are chained by nesting. -/
theorem exists_center_nested [DecidableEq E] (hC : C.IsCombinatorialManifoldWithBoundary 2)
    (hσ : σ ∈ (C.boundary 2).faces) :
    ∃ b, (b ∈ C.faces ∧ σ ⊆ b ∧ b ∉ (C.boundary 2).faces) ∧
      ∀ t ∈ C.faces, t ∉ (C.boundary 2).faces → σ ⊆ t → ReflTransGen (Nested C σ) b t := by
  obtain ⟨hσC, w, hw, hσw, hw2, -⟩ := id hσ
  by_cases hc : 2 ≤ σ.card
  · obtain ⟨b, hb, -, hbase⟩ := exists_base hσC subset_rfl hc
    exact ⟨b, hb, hbase⟩
  obtain ⟨v, rfl⟩ : ∃ v, σ = {v} := Finset.card_eq_one.1 (by
    have := (C.nonempty_of_mem_faces hσC).card_pos
    omega)
  set L := C.link {v}
  have hsub : ∀ r ∈ L.faces, insert v r ∈ C.faces ∧ 2 ≤ (insert v r).card := fun r hr => by
    refine ⟨by rw [Finset.insert_eq]; exact hr.2.2, ?_⟩
    rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.1 hr.2.1)]
    have := (C.nonempty_of_mem_faces hr.1).card_pos
    omega
  choose! rep hrep hrepsub hrepall using fun r (hr : r ∈ L.faces) =>
    exists_base (σ := {v}) (hsub r hr).1 (by simp) (hsub r hr).2
  have hvertex : ∀ r ∈ L.faces, ∀ p ∈ r, ({p} : Finset E) ∈ L.faces ∧
      ReflTransGen (Nested C {v}) (rep {p}) (rep r) := fun r hr p hp => by
    have hpL := L.down_closed hr (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)
    exact ⟨hpL, hrepall _ hpL _ (hrep r hr).1 (hrep r hr).2.2 ((Finset.insert_subset_insert _
      (Finset.singleton_subset_iff.2 hp)).trans (hrepsub r hr))⟩
  -- a link edge
  obtain ⟨p, hp, hpv⟩ := Finset.exists_mem_ne (show 1 < w.card by omega) v
  have hpL : ({p} : Finset E) ∈ L.faces := by
    refine ⟨C.down_closed hw (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p),
      Finset.disjoint_singleton.2 hpv.symm, C.down_closed hw ?_ (by simp)⟩
    exact Finset.union_subset hσw (Finset.singleton_subset_iff.2 hp)
  refine ⟨rep {p}, hrep _ hpL, fun t ht htb hvt => ?_⟩
  -- all link faces have chained representatives
  have hall : ∀ r ∈ L.faces, ReflTransGen (Nested C {v}) (rep {p}) (rep r) := by
    by_contra! h
    obtain ⟨r, hr, hrn⟩ := h
    let part : Set (Finset E) → Set E := fun S => ⋃ q ∈ S, convexHull ℝ (q : Set E)
    let S₁ := {q ∈ L.faces | ReflTransGen (Nested C {v}) (rep {p}) (rep q)}
    let S₂ := {q ∈ L.faces | ¬ ReflTransGen (Nested C {v}) (rep {p}) (rep q)}
    have hclosed : ∀ S ⊆ L.faces, IsClosed (part S) := fun S hS =>
      ((hC.1.subset fun _ h => h.1).subset hS).isClosed_biUnion fun q _ =>
        (q.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hmem : ∀ {S : Set (Finset E)} {q : Finset E}, q ∈ S → q ∈ L.faces → ∀ z ∈ q,
        z ∈ L.space ∩ part S := fun hqS hq z hz =>
      ⟨L.convexHull_subset_space hq (subset_convexHull ℝ _ hz),
        mem_biUnion hqS (subset_convexHull ℝ _ hz)⟩
    obtain ⟨r0, hr0⟩ := L.nonempty_of_mem_faces hr
    obtain ⟨z, hzL, hz1, hz2⟩ := isPreconnected_closed_iff.1 (isPreconnected_space_link hC hσC)
      (part S₁) (part S₂) (hclosed _ fun _ h => h.1) (hclosed _ fun _ h => h.1)
      (fun z hz => by
        obtain ⟨q, hq, hzq⟩ := mem_space_iff.1 hz
        by_cases h : ReflTransGen (Nested C {v}) (rep {p}) (rep q)
        exacts [.inl (mem_biUnion (show q ∈ S₁ from ⟨hq, h⟩) hzq),
          .inr (mem_biUnion (show q ∈ S₂ from ⟨hq, h⟩) hzq)])
      ⟨p, hmem (show ({p} : Finset E) ∈ S₁ from ⟨hpL, .refl⟩) hpL p (by simp)⟩
      ⟨r0, hmem (show r ∈ S₂ from ⟨hr, hrn⟩) hr r0 hr0⟩
    obtain ⟨q₁, hq₁, hzq₁⟩ := mem_iUnion₂.1 hz1
    obtain ⟨q₂, hq₂, hzq₂⟩ := mem_iUnion₂.1 hz2
    obtain ⟨q, hq, hzq⟩ := exists_face_mem_openFace L hzL
    obtain ⟨p', hp'⟩ := L.nonempty_of_mem_faces hq
    refine hq₂.2 ((hq₁.2.trans (reflTransGen_nested_symm
      (hvertex q₁ hq₁.1 p' (face_subset_of_mem hq hq₁.1 hzq hzq₁ hp')).2)).trans ?_)
    exact (hvertex q₂ hq₂.1 p' (face_subset_of_mem hq hq₂.1 hzq hzq₂ hp')).2
  rw [Finset.singleton_subset_iff] at hvt
  have hne : t ≠ {v} := fun h => htb (h ▸ hσ)
  have ht' : t.erase v ∈ L.faces := by
    have hne' : (t.erase v).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at h
      exact h.elim (fun h => by simp [h] at hvt) hne
    refine ⟨C.down_closed ht (Finset.erase_subset _ _) hne',
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase v t), ?_⟩
    rwa [← Finset.insert_eq, Finset.insert_erase hvt]
  exact (hall _ ht').trans (hrepall _ ht' t ht htb (by rw [Finset.insert_erase hvt]))

/-- A boundary point is a limit of interior points. -/
theorem mem_closure_interior [DecidableEq E] (hC : C.IsCombinatorialManifoldWithBoundary 2)
    (hy : y ∈ (C.boundary 2).space) : y ∈ closure (C.space \ (C.boundary 2).space) := by
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
  obtain ⟨b, ⟨hb, htb, hbd⟩, -⟩ := exists_center_nested hC ht
  refine closure_mono ?_ (mem_closure_inter_openFace (C.nonempty_of_mem_faces hb)
    (convexHull_mono (Finset.coe_subset.2 htb) hyt) isOpen_univ (mem_univ y))
  exact fun z hz => ⟨openFace_subset_space hb hz.2,
    fun h => hbd ((mem_space_boundary_iff_of_mem_openFace hb hz.2).1 h)⟩

/-- A boundary point has arbitrarily small open neighbourhoods whose interior parts are
connected. -/
theorem exists_nhds_isPreconnected_interior [DecidableEq E]
    (hC : C.IsCombinatorialManifoldWithBoundary 2) (hy : y ∈ (C.boundary 2).space) {O : Set E}
    (hO : O ∈ 𝓝 y) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ O ∧
      IsPreconnected ((C.space \ (C.boundary 2).space) ∩ U) := by
  obtain ⟨σ, hσ, hyσ⟩ := exists_face_mem_openFace C (show y ∈ C.space by
    obtain ⟨r, hr, hyr⟩ := mem_space_iff.1 hy
    exact mem_space_iff.2 ⟨r, hr.1, hyr⟩)
  have hσb := (mem_space_boundary_iff_of_mem_openFace hσ hyσ).1 hy
  obtain ⟨b, hb, hchain⟩ := exists_center_nested hC hσb
  obtain ⟨V, hV, hyV, hVs⟩ := exists_star_nhds hC.1 hσ hyσ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hO (hV.mem_nhds hyV))
  set U := Metric.ball y ε
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self hε, hball.trans inter_subset_left, ?_⟩
  let F := {t | t ∈ C.faces ∧ σ ⊆ t ∧ t ∉ (C.boundary 2).faces}
  let P : Finset E → Set E := fun t =>
    ⋃ s ∈ {s ∈ F | t ⊆ s}, U ∩ (openFace t ∪ openFace s)
  have hne : ∀ t ∈ F, (U ∩ openFace t).Nonempty := fun t ht =>
    closure_nonempty_iff.1 ⟨y, mem_closure_inter_openFace (C.nonempty_of_mem_faces ht.1)
      (convexHull_mono (Finset.coe_subset.2 ht.2.1) (openFace_subset_convexHull σ hyσ))
      Metric.isOpen_ball (Metric.mem_ball_self hε)⟩
  have hpiece : ∀ t ∈ F, IsPreconnected (P t) := by
    intro t ht
    obtain ⟨z, hzU, hz⟩ := hne t ht
    refine isPreconnected_sUnion z ((fun s => U ∩ (openFace t ∪ openFace s)) ''
      {s ∈ F | t ⊆ s}) (forall_mem_image.2 fun s _ => ⟨hzU, .inl hz⟩)
      (forall_mem_image.2 fun s hs => ?_) |> fun h => by simpa [P, sUnion_image] using h
    refine ((convex_ball y ε).inter (convex_openFace s)).isPreconnected.subset_closure
      (fun x hx => ⟨hx.1, .inr hx.2⟩) ?_
    rintro x ⟨hxU, hx | hx⟩
    · exact mem_closure_inter_openFace (C.nonempty_of_mem_faces hs.1.1)
        (convexHull_mono (Finset.coe_subset.2 hs.2) (openFace_subset_convexHull t hx))
        Metric.isOpen_ball hxU
    · exact subset_closure ⟨hxU, hx⟩
  have heq : (C.space \ (C.boundary 2).space) ∩ U = ⋃ t ∈ F, P t := by
    ext x
    constructor
    · rintro ⟨⟨hx, hxb⟩, hxU⟩
      obtain ⟨t, ht, hσt, hxt⟩ := hVs x ⟨hx, (hball hxU).2⟩
      have htF : t ∈ F :=
        ⟨ht, hσt, fun h => hxb ((mem_space_boundary_iff_of_mem_openFace ht hxt).2 h)⟩
      exact mem_biUnion htF (mem_biUnion (show t ∈ {s ∈ F | t ⊆ s} from ⟨htF, subset_rfl⟩)
        ⟨hxU, .inl hxt⟩)
    · intro hx
      obtain ⟨t, ht, hxP⟩ := mem_iUnion₂.1 hx
      obtain ⟨s, hs, hxU, hxs⟩ := mem_iUnion₂.1 hxP
      have : ∀ r ∈ F, x ∈ openFace r → x ∈ C.space \ (C.boundary 2).space := fun r hr h =>
        ⟨openFace_subset_space hr.1 h,
          fun hb' => hr.2.2 ((mem_space_boundary_iff_of_mem_openFace hr.1 h).1 hb')⟩
      exact ⟨hxs.elim (this t ht) (this s hs.1), hxU⟩
  have hstep : ∀ i j, Nested C σ i j → (P i ∩ P j).Nonempty ∧ i ∈ F := by
    rintro i j ⟨hi, hj, hij | hji⟩
    · obtain ⟨z, hzU, hz⟩ := hne j hj
      exact ⟨⟨z, mem_biUnion (show j ∈ {s ∈ F | i ⊆ s} from ⟨hj, hij⟩) ⟨hzU, .inr hz⟩,
        mem_biUnion (show j ∈ {s ∈ F | j ⊆ s} from ⟨hj, subset_rfl⟩) ⟨hzU, .inl hz⟩⟩, hi⟩
    · obtain ⟨z, hzU, hz⟩ := hne i hi
      exact ⟨⟨z, mem_biUnion (show i ∈ {s ∈ F | i ⊆ s} from ⟨hi, subset_rfl⟩) ⟨hzU, .inl hz⟩,
        mem_biUnion (show i ∈ {s ∈ F | j ⊆ s} from ⟨hi, hji⟩) ⟨hzU, .inr hz⟩⟩, hi⟩
  rw [heq]
  refine IsPreconnected.biUnion_of_reflTransGen hpiece fun i hi j hj => ?_
  exact ReflTransGen.mono (fun a c h => hstep a c h) _ _
    ((reflTransGen_nested_symm (hchain i hi.1 hi.2.2 hi.2.1)).trans
      (hchain j hj.1 hj.2.2 hj.2.1))

end HandleCalculus.LineField

end
