/-
The regions of the suspended tetrahedral graph.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Polyhedron
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Lemmas.Topology.PiecewiseLinear.SingularPointCriterion
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The regions of the suspended tetrahedral graph

The regions are the six open discs over the edges of the tetrahedron.  Each has two triangles and
the edge between them.

## Main definitions

* `FurtherTheory.SuspendedTetrahedron.regionsEquiv`: the six regions.

## Main results

* `FurtherTheory.SuspendedTetrahedron.mem_discPoints`: the points off the singular edges.
* `FurtherTheory.SuspendedTetrahedron.regionsEquiv_eq_edgeIndex`: the region of a triangle.
* `FurtherTheory.SuspendedTetrahedron.finsum_faces_region`: the faces of a region.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex SpineModel SpineModels
  Geometry.SimplicialComplex.ShadowModels

namespace FurtherTheory.SuspendedTetrahedron

/-- The ends of the six edges of the tetrahedron. -/
def ends : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 2), (0, 3), (0, 1), (1, 3), (1, 2), (2, 3)]

/-- The open disc over an edge of the tetrahedron. -/
def openDisc (e : Fin 6) : Set (Fin 6 → ℝ) :=
  {x | x ∈ suspendedGraph.space ∧ 0 < x (ring (ends e).1) ∧ 0 < x (ring (ends e).2)}

theorem ends_ne (e : Fin 6) : (ends e).1 ≠ (ends e).2 := by
  revert e
  decide

/-- **The disc points** are the points of the open discs. -/
theorem mem_discPoints {x : Fin 6 → ℝ} :
    x ∈ discPoints suspendedGraph.space ↔ ∃ e, x ∈ openDisc e := by
  constructor
  · rintro ⟨hx, hd⟩
    obtain ⟨h3, h4⟩ := not_kind_singular_of_kind_disc hx hd
    obtain ⟨t, i, j, a, b, hij, ha, hb, h1, rfl⟩ := mem_space.1 hx
    have ha : 0 < a := ha.lt_of_ne' fun h => by
      subst h
      rcases hb.eq_or_lt with rfl | hb
      · rw [add_zero, add_zero] at h1
        exact h4 (by simpa using kind_vertexCone (eq_or_eq_neg_of_abs_eq h1))
      · exact h3 (by simpa using kind_tripleLine j hb (by linarith))
    have hb : 0 < b := hb.lt_of_ne' fun h => by
      subst h
      exact h3 (by simpa using kind_tripleLine i ha (by linarith))
    obtain ⟨e, he⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ e, ends e = (i, j) ∨ ends e = (j, i))
      i j hij
    refine ⟨e, hx, ?_⟩
    rcases he with he | he <;> simp [he, pt_ring, hij, hij.symm, ha, hb]
  · rintro ⟨e, hx, hi, hj⟩
    obtain ⟨t, a, b, h1, rfl⟩ := exists_eq_pt hx (ends_ne e) hi hj
    have hij := ends_ne e
    exact ⟨hx, kind_disc hij (by simpa [pt_ring, hij] using hi)
      (by simpa [pt_ring, hij.symm] using hj) h1⟩

theorem combination_eq {r s t : ℝ} (hs : 0 ≤ s) (i j : Fin 4) (a b : ℝ) :
    r • pt 0 (Pi.single i 2⁻¹ + Pi.single j 2⁻¹) + s • pt t (Pi.single i a + Pi.single j b) =
      pt (s * t) (Pi.single i (r / 2 + s * a) + Pi.single j (r / 2 + s * b)) := by
  refine funext (forall_label.2 ⟨?_, ?_, fun l => ?_⟩)
  · simp [pt, abs_mul, abs_of_nonneg hs]
    ring
  · simp [pt, abs_mul, abs_of_nonneg hs]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, pt_ring, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring

/-- **An open disc** is the region at each of its points. -/
theorem regionAt_eq_openDisc {e : Fin 6} {x : Fin 6 → ℝ} (hx : x ∈ openDisc e) :
    regionAt suspendedGraph.space x = openDisc e := by
  have hij := ends_ne e
  have form : ∀ y ∈ openDisc e, ∃ t a b, 0 < a ∧ 0 < b ∧ |t| + a + b = 1 ∧
      pt t (Pi.single (ends e).1 a + Pi.single (ends e).2 b) = y := by
    rintro y ⟨hy, hi, hj⟩
    obtain ⟨t, a, b, h1, rfl⟩ := exists_eq_pt hy hij hi hj
    exact ⟨t, a, b, by simpa [pt_ring, hij] using hi, by simpa [pt_ring, hij.symm] using hj, h1,
      rfl⟩
  have mk : ∀ {t a b : ℝ}, 0 < a → 0 < b → |t| + a + b = 1 →
      pt t (Pi.single (ends e).1 a + Pi.single (ends e).2 b) ∈ openDisc e := fun ha hb h1 =>
    ⟨mem_space.2 ⟨_, _, _, _, _, hij, ha.le, hb.le, h1, rfl⟩,
      by simpa [pt_ring, hij] using ha, by simpa [pt_ring, hij.symm] using hb⟩
  have star : StarConvex ℝ (pt 0 (Pi.single (ends e).1 2⁻¹ + Pi.single (ends e).2 2⁻¹))
      (openDisc e) := by
    intro y hy r s hr hs hrs
    obtain ⟨t, a, b, ha, hb, h1, rfl⟩ := form y hy
    rw [combination_eq hs]
    have key : ∀ {a : ℝ}, 0 < a → 0 < r / 2 + s * a := fun {a} ha => by
      rcases hr.eq_or_lt with rfl | hr
      · obtain rfl : s = 1 := by linarith
        linarith
      · positivity
    refine mk (key ha) (key hb) ?_
    rw [abs_mul, abs_of_nonneg hs]
    linear_combination s * h1 + hrs
  have hU : IsOpen {x : Fin 6 → ℝ | 0 < x (ring (ends e).1) ∧ 0 < x (ring (ends e).2)} :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt continuous_const (continuous_apply _))
  have hF : IsClosed {x : Fin 6 → ℝ | ∀ l, l ≠ (ends e).1 → l ≠ (ends e).2 → x (ring l) = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  refine regionAt_eq (star.isPathConnected (mk (by norm_num) (by norm_num)
    (by norm_num))).isConnected.isPreconnected hx (fun y hy => mem_discPoints.2 ⟨e, hy⟩) hU hF
    (fun y hy => hy.2) (fun y hy l h1 h2 => ?_) (fun y hy => ⟨hy.1.1, hy.2⟩) fun y ⟨hy, hl⟩ => ?_
  · obtain ⟨t, a, b, -, -, -, rfl⟩ := form y hy
    simp [pt_ring, h1, h2]
  · obtain ⟨e', he'⟩ := mem_discPoints.1 hy
    have h1 : (ends e').1 = (ends e).1 ∨ (ends e').1 = (ends e).2 := by
      by_contra! h
      exact he'.2.1.ne' (hl _ h.1 h.2)
    have h2 : (ends e').2 = (ends e).1 ∨ (ends e').2 = (ends e).2 := by
      by_contra! h
      exact he'.2.2.ne' (hl _ h.1 h.2)
    obtain rfl := (by decide : ∀ e e', ((ends e').1 = (ends e).1 ∨ (ends e').1 = (ends e).2) →
      ((ends e').2 = (ends e).1 ∨ (ends e').2 = (ends e).2) → e' = e) e e' h1 h2
    exact he'

/-- The barycentre of a face, by its labels. -/
theorem centroid_apply {u : Finset (Fin 6)} (hu : u.Nonempty) (m : Fin 6) :
    (u.image corner).centroid ℝ id m = if m ∈ u then (u.card : ℝ)⁻¹ else 0 := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (hu.image _)), Finset.sum_apply,
    Finset.sum_image corner_injective.injOn]
  simp [corner, Pi.single_apply, Finset.card_image_of_injective _ corner_injective]

/-- The faces in an open disc are those with both ends of its edge. -/
theorem centroid_mem_openDisc {u : Finset (Fin 6)} (hu : u ∈ cells.faces) {e : Fin 6} :
    (u.image corner).centroid ℝ id ∈ openDisc e ↔ ring (ends e).1 ∈ u ∧ ring (ends e).2 ∈ u := by
  have hn := hu.1
  have hc : (0 : ℝ) < (u.card : ℝ)⁻¹ := by
    have := hn.card_pos
    positivity
  have pos : ∀ m, 0 < (u.image corner).centroid ℝ id m ↔ m ∈ u := fun m => by
    rw [centroid_apply hn]
    split_ifs with h <;> simp [h, hn]
  refine (and_iff_right (mem_space_realise_iff.2 ⟨fun m => ?_, ?_, ?_⟩)).trans
    (and_congr (pos _) (pos _))
  · rw [centroid_apply hn]
    split_ifs <;> positivity
  · simp only [centroid_apply hn]
    simp [hn.ne_empty]
  · convert hu using 1
    ext m
    simp only [centroid_apply hn, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [hn.ne_empty]

/-- A triangle lies in the open disc over its edge. -/
theorem centroid_mem_openDisc_iff {t : Finset (Fin 6)} (ht : t ∈ suspensionTriangles) {e : Fin 6} :
    (t.image corner).centroid ℝ id ∈ openDisc e ↔ edgeIndex t = e := by
  rw [centroid_mem_openDisc ⟨(by revert t; decide), t, ht, subset_rfl⟩]
  revert e t
  decide +kernel

/-- Every disc has a triangle. -/
theorem exists_centroid_mem_openDisc (e : Fin 6) : ∃ t ∈ suspensionTriangles, edgeIndex t = e ∧
    (t.image corner).centroid ℝ id ∈ openDisc e := by
  obtain ⟨t, ht, he⟩ := (by decide +kernel : ∀ e, ∃ t ∈ suspensionTriangles, edgeIndex t = e) e
  exact ⟨t, ht, he, (centroid_mem_openDisc_iff ht).2 he⟩

theorem openDisc_injective : Function.Injective openDisc := fun e e' h => by
  obtain ⟨t, ht, rfl, hc⟩ := exists_centroid_mem_openDisc e
  exact (centroid_mem_openDisc_iff ht).1 (h ▸ hc)

/-- An open disc is a region. -/
theorem exists_eq_regionAt (e : Fin 6) : ∃ x ∈ discPoints suspendedGraph.space,
    openDisc e = regionAt suspendedGraph.space x := by
  obtain ⟨t, -, -, h⟩ := exists_centroid_mem_openDisc e
  exact ⟨_, mem_discPoints.2 ⟨e, h⟩, (regionAt_eq_openDisc h).symm⟩

/-- **The regions** are the six open discs. -/
def regionsEquiv : Regions suspendedGraph.space ≃ Fin 6 :=
  (Equiv.ofBijective (fun e => (⟨openDisc e, exists_eq_regionAt e⟩ : Regions suspendedGraph.space))
    ⟨fun _ _ h => openDisc_injective (congrArg Subtype.val h), fun ⟨_, x, hx, h⟩ => by
      obtain ⟨e, he⟩ := mem_discPoints.1 hx
      exact ⟨e, Subtype.ext ((regionAt_eq_openDisc he).symm.trans h.symm)⟩⟩).symm

theorem regionsEquiv_symm_apply (e : Fin 6) : (regionsEquiv.symm e).1 = openDisc e :=
  rfl

theorem coe_eq_openDisc (Y : Regions suspendedGraph.space) : Y.1 = openDisc (regionsEquiv Y) := by
  rw [← regionsEquiv_symm_apply, Equiv.symm_apply_apply]

/-- The region of a triangle. -/
theorem regionsEquiv_eq_edgeIndex {Y : Regions suspendedGraph.space} {t : Finset (Fin 6)}
    (ht : t ∈ suspensionTriangles)
    (hY : Y.1 = regionAt suspendedGraph.space ((t.image corner).centroid ℝ id)) :
    regionsEquiv Y = edgeIndex t := by
  rw [← Equiv.eq_symm_apply]
  refine Subtype.ext (hY.trans (regionAt_eq_openDisc ?_))
  exact (centroid_mem_openDisc_iff ht).2 rfl

/-- **The faces of a region:** an edge and two triangles. -/
theorem finsum_faces_region {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (Y : Regions suspendedGraph.space) :
    ∑ᶠ t ∈ {t | t ∈ suspendedGraph.faces ∧ t.centroid ℝ id ∈ Y.1}, g t.card = g 2 + 2 • g 3 := by
  set e := regionsEquiv Y with he
  have hset : {t | t ∈ suspendedGraph.faces ∧ t.centroid ℝ id ∈ Y.1} =
      ↑((Finset.univ.filter fun u : Finset (Fin 6) => (∃ t ∈ suspensionTriangles, u ⊆ t) ∧
        ring (ends e).1 ∈ u ∧ ring (ends e).2 ∈ u).image fun u => u.image corner) := by
    ext t
    rw [coe_eq_openDisc]
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨u, hu, rfl⟩ := mem_faces_realise_iff.1 ht
      exact ⟨u, ⟨hu.2, (centroid_mem_openDisc hu).1 h⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      have hu' : u ∈ cells.faces := ⟨⟨_, h.1⟩, hu⟩
      exact ⟨mem_faces_realise_iff.2 ⟨u, hu', rfl⟩, (centroid_mem_openDisc hu').2 h⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_image (Finset.image_injective corner_injective).injOn]
  simp only [Finset.card_image_of_injective _ corner_injective]
  have key : ∀ e, (Finset.univ.filter fun u : Finset (Fin 6) =>
      (∃ t ∈ suspensionTriangles, u ⊆ t) ∧ ring (ends e).1 ∈ u ∧ ring (ends e).2 ∈ u).val.map
        Finset.card = {2, 3, 3} := by
    decide +kernel
  have h := congrArg (fun s => (s.map g).sum) (key e)
  rw [Multiset.map_map] at h
  exact h.trans (by simp [two_nsmul])

end FurtherTheory.SuspendedTetrahedron
