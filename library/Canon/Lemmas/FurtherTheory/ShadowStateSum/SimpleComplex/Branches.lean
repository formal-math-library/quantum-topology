/-
The number of singular edges at a vertex of a triangulated simple polyhedron.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Faces

/-!
# Singular edges at a vertex

At each end of a singular edge of a triangulated simple polyhedron there are two or four singular
edges, that edge included: near the end the polyhedron is a model, and a chart takes the rays of
the model to the singular edges.

## Main results

* `FurtherTheory.SimpleComplex.ncard_branches`: the number of singular edges at a vertex.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex SpineWitness

namespace FurtherTheory.SimpleComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {w x y : E}

/-- The inner points of an edge. -/
theorem support_weights_segment (hwx : w ≠ x) (h : {w, x} ∈ T.faces) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    w + t • (x - w) ∈ T.space ∧ (weights T (w + t • (x - w))).support = {w, x} := by
  let y : E →₀ ℝ := Finsupp.single w (1 - t) + Finsupp.single x t
  have hy : ∀ v, y v = (if w = v then 1 - t else 0) + if x = v then t else 0 := fun v => by
    simp only [y, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  obtain ⟨h0, h1⟩ := ht
  have hs : y.support = {w, x} := by
    ext v
    simp only [hy, Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    grind
  have := weightedSum_mem (y := y) h (fun v => by rw [hy]; grind) (by simp [y]) hs.subset
  rw [show weightedSum E y = w + t • (x - w) by simp [y]; module] at this
  exact ⟨this.1, by rw [this.2, hs]⟩

/-- A singular edge is a face. -/
theorem pair_mem_faces (h : T.IsSingularEdge w x) : {w, x} ∈ T.faces := by
  have h3 := (isSingularEdge_iff h.1).1 h
  obtain ⟨c, hc⟩ : (thirdVertices T w x).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    simp [he] at h3
  exact T.down_closed hc.2.2 (Finset.insert_subset_insert _ (by simp)) (by simp)

/-- Edges at a vertex in one direction are equal. -/
theorem eq_of_smul_eq (h : T.IsSingularEdge w x) (h' : T.IsSingularEdge w y) {c : ℝ} (hc : 0 < c)
    (he : x - w = c • (y - w)) : x = y := by
  obtain ⟨t, ht, htc⟩ : ∃ t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ t * c ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(1 + c)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩, by positivity, ?_⟩
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have h1 := (support_weights_segment h.1 (pair_mem_faces h) ht).2
  have h2 := (support_weights_segment h'.1 (pair_mem_faces h') htc).2
  rw [he, smul_smul, h2] at h1
  have : x ∈ ({w, y} : Finset E) := h1 ▸ by simp
  simpa [h.1.symm] using this

/-- **The singular edges at an end of a singular edge are two or four in number.** -/
theorem ncard_branches (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (h : T.IsSingularEdge w x) : (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4 := by
  have hw : {w} ∈ T.faces := T.down_closed (pair_mem_faces h) (by simp) (by simp)
  have hwT : w ∈ T.space := T.subset_space hw (by simp)
  have hsw : (weights T w).support = {w} := by
    have := (support_weights_centroid hw).2
    rwa [Finset.centroid_singleton] at this
  obtain ⟨m, f, hm, h0, hf, hf0, hmaps, hopen, hev⟩ := exists_chart hX hwT
  obtain ⟨k, r, -, hk, hr0, hr, hr1, hr2, -⟩ := exists_rays hm
  have hstar := eventually_support_subset hT hwT
  rw [hsw] at hstar
  have hf' : Tendsto f (𝓝[m] 0) (𝓝[T.space] w) :=
    hf0 ▸ (hf.continuousOn 0 h0).tendsto_nhdsWithin hmaps
  -- the points of the model that are near enough to `0`
  set G : Set (Fin 3 → ℝ) := {p | p ∈ m ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ m ∧ f (t • p) = AffineMap.lineMap (f 0) (f p) t) ∧
      (∀ h : p ∈ m, f p ∈ discPoints T.space ↔ IsPlanarAt (⟨p, h⟩ : m)) ∧
        {w} ⊆ (weights T (f p)).support}
  have hG : G ∈ 𝓝[m] 0 := by
    filter_upwards [self_mem_nhdsWithin, eventually_segment hf h0, hev, hf'.eventually hstar]
      with p h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hG' : ∀ p ∈ G, ∀ c ∈ Ioc (0 : ℝ) 1, f (c • p) - w = c • (f p - w) := fun p hp c hc => by
    rw [(hp.2.1 c ⟨hc.1.le, hc.2⟩).2, hf0, AffineMap.lineMap_apply]
    simp
  have hray : ∀ i, ∃ t ∈ Ioo (0 : ℝ) 1, t • r i ∈ G := fun i => by
    simpa using exists_segment_mem (v := r i) hG fun t ht => by simpa using (hr1 i t ht).1
  choose t ht htG using hray
  -- a ray of the model runs along a singular edge
  have h1 : ∀ i, ∃ x, T.IsSingularEdge w x ∧ ∃ c : ℝ, 0 < c ∧ f (t i • r i) - w = c • (x - w) := by
    intro i
    obtain ⟨him, -, hiff, hsub⟩ := htG i
    obtain ⟨hm', hn⟩ := hr1 i (t i) (ht i)
    have hyT := hmaps him
    set y := f (t i • r i) with hy
    have hnd : y ∉ discPoints T.space := fun h => hn ((hiff him).1 h)
    obtain ⟨y0, y1, yf, hyw⟩ := weights_spec hyT
    have hc := card_le_three hT hX yf
    have h3 : (weights T y).support.card ≠ 3 := fun h => hnd (mem_discPoints_of_card hT hX hyT h)
    have hwy : w ∈ (weights T y).support := hsub (by simp)
    obtain ⟨x, hxy, hxw⟩ : ∃ x ∈ (weights T y).support, x ≠ w := by
      by_contra! h
      have h2 := eq_of_support_subset hyT fun v hv => Finset.mem_singleton.2 (h v hv)
      exact smul_ne_zero (ht i).1.ne' (hr0 i) (hf.1 him h0 (h2.trans hf0.symm))
    have hS : (weights T y).support = {w, x} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hwy
        (Finset.singleton_subset_iff.2 hxy)) ?_).symm
      rw [Finset.card_pair hxw.symm]
      omega
    have hz : ∀ v, v ∉ ({w, x} : Finset E) → weights T y v = 0 := fun v hv =>
      Finsupp.notMem_support_iff.1 fun hv' => hv (hS ▸ hv')
    rw [coordSum_eq_sum hz, Finset.sum_pair hxw.symm] at y1
    rw [weightedSum_eq_sum hz, Finset.sum_pair hxw.symm] at hyw
    refine ⟨x, not_not.1 fun h => hnd ((mem_discPoints_iff_of_support hT hX hyT hxw.symm hS).2 h),
      weights T y x, lt_of_le_of_ne (y0 x) (Finsupp.mem_support_iff.1 hxy).symm, ?_⟩
    nth_rewrite 1 [← hyw]
    rw [show weights T y w = 1 - weights T y x by linarith]
    module
  -- a singular edge runs along a ray of the model
  have h2 : ∀ x, T.IsSingularEdge w x → ∃ i, ∃ c : ℝ, 0 < c ∧ f (t i • r i) - w = c • (x - w) := by
    intro x hx
    have hpair := pair_mem_faces hx
    obtain ⟨d, hd, p, hp, hpd⟩ := exists_segment_mem (hopen G hG) fun d hd =>
      (support_weights_segment hx.1 hpair hd).1
    obtain ⟨hdT, hds⟩ := support_weights_segment hx.1 hpair hd
    have hn : ¬IsPlanarAt (⟨p, hp.1⟩ : m) := fun h =>
      (mem_discPoints_iff_of_support hT hX hdT hx.1 hds).1 (hpd ▸ (hp.2.2.1 hp.1).2 h) hx
    have hfp : f p - w = d • (x - w) := by rw [hpd, add_sub_cancel_left]
    rcases hr2 _ hn with h | ⟨i, e, he, h⟩
    · have : d • (x - w) = 0 := by rw [← hfp, show p = 0 from h, hf0, sub_self]
      exact absurd this (smul_ne_zero hd.1.ne' (sub_ne_zero.2 hx.1.symm))
    · replace h : p = e • r i := h
      have hti := (ht i).1
      refine ⟨i, t i / e * d, mul_pos (div_pos hti he) hd.1, ?_⟩
      rw [mul_smul, ← hfp]
      rcases le_total e (t i) with h' | h'
      · have := hG' _ (htG i) (e / t i) ⟨div_pos he hti, (div_le_one hti).2 h'⟩
        rw [smul_smul, div_mul_cancel₀ _ hti.ne', ← h] at this
        rw [this, smul_smul, div_mul_div_cancel₀ he.ne', div_self hti.ne', one_smul]
      · have := hG' _ hp (t i / e) ⟨div_pos hti he, (div_le_one he).2 h'⟩
        rwa [h, smul_smul, div_mul_cancel₀ _ he.ne', ← h] at this
  -- the rays go in different directions
  have h3 : ∀ i j, ∀ c ∈ Ioc (0 : ℝ) 1, f (t i • r i) - w = c • (f (t j • r j) - w) → i = j := by
    intro i j c hc h
    rw [← hG' _ (htG j) c hc, sub_left_inj] at h
    have := hf.1 (htG i).1 ((htG j).2.1 c ⟨hc.1.le, hc.2⟩).1 h
    refine hr i j ((t i)⁻¹ * (c * t j)) (mul_pos (inv_pos.2 (ht i).1) (mul_pos hc.1 (ht j).1)) ?_
    rw [mul_smul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ (ht i).1.ne', one_smul]
  choose x hx c hc hxc using h1
  have hinj : Function.Injective x := fun i j hij => by
    have e : f (t i • r i) - w = (c i / c j) • (f (t j • r j) - w) := by
      rw [hxc, hxc, hij, smul_smul, div_mul_cancel₀ _ (hc j).ne']
    rcases le_total (c i) (c j) with h | h
    · exact h3 i j _ ⟨div_pos (hc i) (hc j), (div_le_one (hc j)).2 h⟩ e
    · refine (h3 j i (c j / c i) ⟨div_pos (hc j) (hc i), (div_le_one (hc i)).2 h⟩ ?_).symm
      rw [e, smul_smul, div_mul_div_cancel₀ (hc i).ne', div_self (hc j).ne', one_smul]
  have hB : T.branches w = range x := by
    refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 hx)
    obtain ⟨i, d, hd, hyd⟩ := h2 y hy
    refine ⟨i, eq_of_smul_eq (hx i) hy (div_pos hd (hc i)) ?_⟩
    rw [div_eq_inv_mul, mul_smul, ← hyd, hxc, smul_smul, inv_mul_cancel₀ (hc i).ne', one_smul]
  rw [hB, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rcases hk with rfl | hk
  exacts [(h2 _ h).choose.elim0, hk]

end FurtherTheory.SimpleComplex
