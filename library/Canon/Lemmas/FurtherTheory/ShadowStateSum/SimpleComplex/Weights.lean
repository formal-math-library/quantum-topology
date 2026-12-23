/-
The barycentric coordinates of the points of a finite complex.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Weights of the points of a complex

A point of a simplicial complex is a combination of the vertices of a face in one way only.  For a
finite complex in a normed space the weights depend continuously on the point, so that all points
near a point lie on the faces that hold it.

## Main definitions

* `FurtherTheory.SimpleComplex.weights`: the weights of a point, on all points of the space.

## Main results

* `FurtherTheory.SimpleComplex.weightedSum_mem`: weights on a face are those of their point.
* `FurtherTheory.SimpleComplex.mem_convexHull_iff`: the points of a face.
* `FurtherTheory.SimpleComplex.continuousOn_weights`: continuity.
* `FurtherTheory.SimpleComplex.eventually_support_subset`: the faces near a point.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.SimpleComplex

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {s : Finset E} {x z : E} {y : E →₀ ℝ}

/-- The barycentric coordinates of a point of a complex, as weights on all points. -/
def weights (T : SimplicialComplex ℝ E) (x : E) : E →₀ ℝ :=
  Function.invFunOn (weightedSum E) (onFinsupp (𝕜 := ℝ) T.toPreAbstractSimplicialComplex).space x

/-- The weights of a point lie on a face. -/
theorem weights_spec (hx : x ∈ T.space) : (∀ v, 0 ≤ weights T x v) ∧ coordSum E (weights T x) = 1 ∧
    (weights T x).support ∈ T.faces ∧ weightedSum E (weights T x) = x := by
  rw [← image_weightedSum_space] at hx
  have h := (mem_space_onFinsupp_iff_support _ _).1 (Function.invFunOn_mem hx)
  exact ⟨h.1, h.2.1, h.2.2, Function.invFunOn_eq hx⟩

/-- Weights on a face are those of their point. -/
theorem weightedSum_mem (hs : s ∈ T.faces) (h0 : ∀ v, 0 ≤ y v) (h1 : coordSum E y = 1)
    (hy : y.support ⊆ s) : weightedSum E y ∈ T.space ∧ weights T (weightedSum E y) = y := by
  have hz : ∀ v, v ∉ s → y v = 0 := fun v hv => Finsupp.notMem_support_iff.1 fun h => hv (hy h)
  have h := (mem_space_onFinsupp T.toPreAbstractSimplicialComplex y).2
    ⟨s, hs, h0, (coordSum_eq_sum hz).symm.trans h1, hz⟩
  exact ⟨image_weightedSum_space T ▸ mem_image_of_mem _ h,
    (injOn_weightedSum T).leftInvOn_invFunOn h⟩

/-- A face holds the points with weights on it. -/
theorem mem_convexHull_iff (hs : s ∈ T.faces) (hx : x ∈ T.space) :
    x ∈ convexHull ℝ (s : Set E) ↔ (weights T x).support ⊆ s := by
  obtain ⟨h0, h1, -, hw⟩ := weights_spec hx
  constructor
  · rw [← image_weightedSum_convexHull]
    rintro ⟨y, hy, rfl⟩
    obtain ⟨y0, y1, hz⟩ := (mem_convexHull_image_single s y).1 hy
    have hsub : y.support ⊆ s := fun v hv => by
      by_contra h
      exact Finsupp.mem_support_iff.1 hv (hz v h)
    rwa [(weightedSum_mem hs y0 ((coordSum_eq_sum hz).trans y1) hsub).2]
  · intro h
    have hz : ∀ v, v ∉ s → weights T x v = 0 := fun v hv =>
      Finsupp.notMem_support_iff.1 fun h' => hv (h h')
    rw [← hw, weightedSum_eq_sum hz]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) (coordSum_eq_sum hz ▸ h1)
      fun v hv => subset_convexHull ℝ _ hv

/-- A point with weight on one vertex is that vertex. -/
theorem eq_of_support_subset {v : E} (hx : x ∈ T.space) (h : (weights T x).support ⊆ {v}) :
    x = v := by
  have hf := (weights_spec hx).2.2.1
  have hs := (Finset.subset_singleton_iff.1 h).resolve_left (T.nonempty_of_mem_faces hf).ne_empty
  simpa using (mem_convexHull_iff (hs ▸ hf) hx).2 h

/-- The barycentre of a face has weight on all its vertices. -/
theorem support_weights_centroid (hs : s ∈ T.faces) :
    s.centroid ℝ id ∈ T.space ∧ (weights T (s.centroid ℝ id)).support = s := by
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.2 (T.nonempty_of_mem_faces hs)
  let y : E →₀ ℝ := ∑ v ∈ s, Finsupp.single v (s.card : ℝ)⁻¹
  have hy : ∀ v, y v = if v ∈ s then (s.card : ℝ)⁻¹ else 0 := fun v => by
    simp [y, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hsupp : y.support = s := by
    ext v
    simp [hy, hc]
  have h := weightedSum_mem (y := y) hs (fun v => by rw [hy]; positivity) (by simp [y, hc])
    hsupp.subset
  have he : weightedSum E y = s.centroid ℝ id := by
    rw [Finset.centroid_def, s.affineCombination_eq_linear_combination _ _
      (s.sum_centroidWeights_eq_one_of_card_ne_zero ℝ (by exact_mod_cast hc))]
    simp [y, Finset.centroidWeights]
  rw [← he]
  exact ⟨h.1, by rw [h.2, hsupp]⟩

/-- A point between two points of a face has weight where the first has. -/
theorem support_weights_combination (hs : s ∈ T.faces) (hx : x ∈ T.space) (hz : z ∈ T.space)
    (hxs : (weights T x).support ⊆ s) (hzs : (weights T z).support ⊆ s) {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a • x + b • z ∈ T.space ∧
      (weights T x).support ⊆ (weights T (a • x + b • z)).support ∧
        (weights T (a • x + b • z)).support ⊆ s := by
  obtain ⟨x0, x1, -, hxw⟩ := weights_spec hx
  obtain ⟨z0, z1, -, hzw⟩ := weights_spec hz
  have hsub : (a • weights T x + b • weights T z).support ⊆ s := fun v hv => by
    rcases Finset.mem_union.1 (Finsupp.support_add hv) with h | h
    exacts [hxs (Finsupp.support_smul h), hzs (Finsupp.support_smul h)]
  have h := weightedSum_mem hs (y := a • weights T x + b • weights T z)
    (fun v => add_nonneg (mul_nonneg ha.le (x0 v)) (mul_nonneg hb (z0 v)))
    (by simp [x1, z1, hab]) hsub
  rw [map_add, map_smul, map_smul, hxw, hzw] at h
  refine ⟨h.1, fun v hv => ?_, h.2 ▸ hsub⟩
  rw [h.2, Finsupp.mem_support_iff]
  exact (add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne (x0 v)
    (Finsupp.mem_support_iff.1 hv).symm)) (mul_nonneg hb (z0 v))).ne'

end Algebra

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {x : E}

/-- The weights of the points of a finite complex depend continuously on them. -/
theorem continuousOn_weights (hT : T.faces.Finite) (v : E) :
    ContinuousOn (fun x => weights T x v) T.space := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_forall_faces_exists_affineMap T hT rfl _ fun s hs => ?_
  obtain ⟨c, hc⟩ := exists_affineMap_weights T hs
  refine ⟨(Finsupp.lapply v).toAffineMap.comp c, fun x hx => ?_⟩
  obtain ⟨h0, h1, -, hw⟩ := weights_spec x.2
  have hz : ∀ v, v ∉ s → weights T x v = 0 := fun v hv =>
    Finsupp.notMem_support_iff.1 fun h => hv ((mem_convexHull_iff hs x.2).1 hx h)
  have h := hc (weights T x) ((mem_convexHull_image_single s _).2
    ⟨h0, (coordSum_eq_sum hz).symm.trans h1, hz⟩)
  rw [hw] at h
  simp [h]

/-- Near a point of a finite complex all points lie inside the faces that hold it. -/
theorem eventually_support_subset (hT : T.faces.Finite) (hx : x ∈ T.space) :
    ∀ᶠ z in 𝓝[T.space] x, (weights T x).support ⊆ (weights T z).support := by
  have : ∀ᶠ z in 𝓝[T.space] x, ∀ v ∈ (weights T x).support, weights T z v ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun v hv =>
      (continuousOn_weights hT v x hx).eventually_ne (Finsupp.mem_support_iff.1 hv)
  filter_upwards [this] with z hz v hv using Finsupp.mem_support_iff.2 (hz v hv)

end Topology

end FurtherTheory.SimpleComplex
