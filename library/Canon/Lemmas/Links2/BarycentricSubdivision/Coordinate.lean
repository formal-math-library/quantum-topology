/-
Barycentric coordinates with respect to the first barycentric subdivision.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published2.BarycentricSubdivision.Coordinate
import Canon.Topology.PiecewiseLinear.Triangulated
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Barycentric coordinates in the barycentric subdivision

Every point of the polyhedron of a simplicial complex has exactly one family of coordinates with
respect to the first barycentric subdivision, and no other point has one.

## Main statements

* `Published2.BarycentricSubdivision.IsCoordinates.unique`,
  `Published2.BarycentricSubdivision.exists_isCoordinates_iff`: uniqueness and existence.
* `Published2.BarycentricSubdivision.coordinate_eq_iInf_sub_iSup`: the coordinates in terms of the
  coordinates with respect to the complex.
-/

namespace Published2.BarycentricSubdivision

open DefectTQFT

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {x : V →₀ ℝ} {c : Finset V →₀ ℝ}

/-- The coordinates of the barycentre of a face: the inverse of the number of its vertices on the
face and zero off it. -/
theorem centroid_single_apply {s : Finset V} (hs : s.Nonempty) (v : V) [Decidable (v ∈ s)] :
    (s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)) v = if v ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  classical
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs), Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- The coordinates of a point from its coordinates in the subdivision. -/
theorem IsCoordinates.apply_eq [DecidableEq V] (h : IsCoordinates K x c) (v : V) :
    x v = ∑ s ∈ c.support with v ∈ s, c s / s.card := by
  conv_lhs => rw [← h.sum_smul_centroid]
  rw [Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finsupp.smul_apply, centroid_single_apply (K.isRelLowerSet_faces (h.support_mem.2.1 s hs)).1]
  split_ifs <;> simp [div_eq_mul_inv]

/-- Among the members of a nonempty finite chain with a property one contains all others. -/
private theorem exists_greatest {D : Finset (Finset V)} (hD : D.Nonempty)
    (hch : IsChain (· ⊆ ·) (D : Set (Finset V))) : ∃ r ∈ D, ∀ t ∈ D, t ⊆ r := by
  obtain ⟨r, hr, hmax⟩ := D.exists_max_image Finset.card hD
  refine ⟨r, hr, fun t ht => ?_⟩
  rcases hch.total ht hr with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmax t ht)).ge

/-- Among the members of a nonempty finite chain one lies in all others. -/
private theorem exists_least {D : Finset (Finset V)} (hD : D.Nonempty)
    (hch : IsChain (· ⊆ ·) (D : Set (Finset V))) : ∃ r ∈ D, ∀ t ∈ D, r ⊆ t := by
  obtain ⟨r, hr, hmin⟩ := D.exists_min_image Finset.card hD
  refine ⟨r, hr, fun t ht => ?_⟩
  rcases hch.total hr ht with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin t ht)).ge

/-- The coordinates of a point are nonnegative. -/
theorem IsCoordinates.apply_nonneg (h : IsCoordinates K x c) (v : V) : 0 ≤ x v := by
  classical
  rw [h.apply_eq v]
  exact Finset.sum_nonneg fun s _ => div_nonneg (h.nonneg s) (Nat.cast_nonneg _)

/-- The weight of a face is the number of its vertices times the amount by which the least
coordinate of the point on the face exceeds the greatest one off the face, or zero. -/
theorem IsCoordinates.weight_eq (h : IsCoordinates K x c) {s : Finset V} (hs : s.Nonempty) :
    c s = s.card * max 0 ((⨅ v : s, x v) - ⨆ w : {w // w ∉ s}, x w) := by
  classical
  have hC := h.support_mem.2.2
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have ha : ∀ t : Finset V, 0 ≤ c t / t.card := fun t => div_nonneg (h.nonneg t) (Nat.cast_nonneg _)
  -- the weights of the larger faces
  set B : ℝ := ∑ t ∈ c.support with s ⊂ t, c t / t.card with hB
  have hsup : ∑ t ∈ c.support with s ⊆ t, c t / t.card = c s / s.card + B := by
    by_cases hcs : s ∈ c.support
    · have : (c.support.filter fun t => s ⊆ t) = insert s (c.support.filter fun t => s ⊂ t) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ht, hst⟩
          rcases hst.eq_or_ssubset with h' | h'
          · exact Or.inl h'.symm
          · exact Or.inr ⟨ht, h'⟩
        · rintro (rfl | ⟨ht, hst⟩)
          · exact ⟨hcs, subset_rfl⟩
          · exact ⟨ht, hst.subset⟩
      rw [this, Finset.sum_insert (by simp), hB]
    · have : (c.support.filter fun t => s ⊆ t) = c.support.filter fun t => s ⊂ t := by
        refine Finset.filter_congr fun t ht => ⟨fun h' => h'.ssubset_of_ne ?_, fun h' => h'.subset⟩
        rintro rfl
        exact hcs ht
      rw [this, Finsupp.notMem_support_iff.1 hcs, zero_div, zero_add, hB]
  -- the least coordinate on the face
  have hle : ∀ v ∈ s, c s / s.card + B ≤ x v := fun v hv => by
    rw [← hsup, h.apply_eq v]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => ha t
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2 hv⟩
  have hex : ∃ v ∈ s, x v = c s / s.card + B := by
    obtain ⟨v, hv, hvt⟩ : ∃ v ∈ s, ∀ t ∈ c.support, v ∈ t → s ⊆ t := by
      by_cases hD : (c.support.filter fun t => ¬s ⊆ t).Nonempty
      · obtain ⟨r, hr, hmax⟩ := exists_greatest hD
          (hC.mono fun t ht => (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1)
        obtain ⟨v, hv, hvr⟩ := Finset.not_subset.1 (Finset.mem_filter.1 hr).2
        refine ⟨v, hv, fun t ht hvt => ?_⟩
        by_contra hst
        exact hvr (hmax t (Finset.mem_filter.2 ⟨ht, hst⟩) hvt)
      · obtain ⟨v, hv⟩ := hs
        refine ⟨v, hv, fun t ht _ => ?_⟩
        by_contra hst
        exact hD ⟨t, Finset.mem_filter.2 ⟨ht, hst⟩⟩
    refine ⟨v, hv, ?_⟩
    rw [← hsup, h.apply_eq v]
    exact Finset.sum_congr (Finset.filter_congr fun t ht => ⟨hvt t ht, fun h' => h' hv⟩)
      fun _ _ => rfl
  have : Nonempty s := hs.to_subtype
  have hinf : ⨅ v : s, x v = c s / s.card + B := by
    obtain ⟨v, hv, hxv⟩ := hex
    refine le_antisymm ?_ (le_ciInf fun v => hle v v.2)
    rw [← hxv]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact h.apply_nonneg w⟩ (⟨v, hv⟩ : s)
  -- the greatest coordinate off the face
  have hbdd : BddAbove (Set.range fun w : {w // w ∉ s} => x w) := by
    refine (Set.Finite.subset ((x.support.finite_toSet.image x).insert 0) ?_).bddAbove
    rintro _ ⟨w, rfl⟩
    by_cases hw : x w = 0
    · exact Or.inl hw
    · exact Or.inr ⟨w, Finsupp.mem_support_iff.2 hw, rfl⟩
  have hge : B ≤ ⨆ w : {w // w ∉ s}, x w := by
    by_cases hD : (c.support.filter fun t => s ⊂ t).Nonempty
    · obtain ⟨r, hr, hmin⟩ := exists_least hD
        (hC.mono fun t ht => (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1)
      obtain ⟨w, hw, hws⟩ := Finset.exists_of_ssubset (Finset.mem_filter.1 hr).2
      refine le_trans ?_ (le_ciSup hbdd ⟨w, hws⟩)
      rw [hB, h.apply_eq w]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => ha t
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, hmin t ht hw⟩
    · rw [hB, Finset.not_nonempty_iff_eq_empty.1 hD, Finset.sum_empty]
      exact Real.iSup_nonneg fun w => h.apply_nonneg w
  by_cases hcs : c s = 0
  · rw [hinf, hcs, zero_div, zero_add, max_eq_left (sub_nonpos.2 hge), mul_zero]
  · have hle' : ⨆ w : {w // w ∉ s}, x w ≤ B := by
      refine Real.iSup_le (fun w => ?_) (Finset.sum_nonneg fun t _ => ha t)
      rw [h.apply_eq w]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => ha t
      obtain ⟨ht, hwt⟩ := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨ht, ?_⟩
      rcases hC.total (Finsupp.mem_support_iff.2 hcs) ht with h' | h'
      · exact h'.ssubset_of_ne fun h'' => w.2 (h'' ▸ hwt)
      · exact absurd (h' hwt) w.2
    rw [hinf, le_antisymm hle' hge, add_sub_cancel_right, max_eq_right (ha s),
      mul_div_cancel₀ _ hcard.ne']

/-- The empty set is not a corner of a simplex of the subdivision. -/
theorem IsCoordinates.weight_empty (h : IsCoordinates K x c) : c ∅ = 0 := by
  by_contra h'
  exact Finset.not_nonempty_empty
    (K.isRelLowerSet_faces (h.support_mem.2.1 ∅ (Finsupp.mem_support_iff.2 h'))).1

/-- A point has at most one family of coordinates, which does not depend on the complex. -/
theorem IsCoordinates.unique {L : PreAbstractSimplicialComplex V} {c' : Finset V →₀ ℝ}
    (h : IsCoordinates K x c) (h' : IsCoordinates L x c') : c = c' := by
  ext s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [h.weight_empty, h'.weight_empty]
  · rw [h.weight_eq hs, h'.weight_eq hs]

/-- The barycentric coordinate at a face is the weight of the face in the family of coordinates. -/
theorem IsCoordinates.coordinate_eq (h : IsCoordinates K x c) (s : Finset V) :
    coordinate K x s = c s := by
  have h' : ∃ c, IsCoordinates K x c := ⟨c, h⟩
  rw [coordinate, dif_pos h', h'.choose_spec.unique h]

open Geometry.SimplicialComplex in
/-- The barycentre of a face has coordinates of sum one. -/
theorem coordSum_centroid {s : Finset V} (hs : s.Nonempty) :
    coordSum V (s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)) = 1 := by
  classical
  rw [coordSum_eq_sum (s := s) fun v hv => by rw [centroid_single_apply hs, if_neg hv]]
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [Finset.sum_congr rfl fun v hv => by rw [centroid_single_apply hs, if_pos hv]]
  simp [this]

/-- A vector with nonnegative coordinates is a combination, with nonnegative weights, of the
barycentres of a chain of sets in its support. -/
theorem exists_chain (n : ℕ) : ∀ x : V →₀ ℝ, x.support.card ≤ n → (∀ v, 0 ≤ x v) →
    ∃ c : Finset V →₀ ℝ, (∀ s, 0 ≤ c s) ∧ (∀ s ∈ c.support, s.Nonempty ∧ s ⊆ x.support) ∧
      IsChain (· ⊆ ·) (c.support : Set (Finset V)) ∧ Finsupp.linearCombination ℝ
        (fun s : Finset V => s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)) c = x := by
  classical
  induction n with
  | zero =>
    intro x hx _
    have : x = 0 := Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hx))
    exact ⟨0, by simp, by simp, by simp, by simp [this]⟩
  | succ n ih =>
    intro x hx h0
    by_cases hne : x.support.Nonempty
    · obtain ⟨v₀, hv₀, hmin⟩ := x.support.exists_min_image x hne
      have hm : 0 < x v₀ := lt_of_le_of_ne (h0 v₀) (Finsupp.mem_support_iff.1 hv₀).symm
      have hcard : (0 : ℝ) < x.support.card := by exact_mod_cast hne.card_pos
      set b : V →₀ ℝ := x.support.centroid ℝ fun v => Finsupp.single v (1 : ℝ) with hb
      set y : V →₀ ℝ := x - (x v₀ * x.support.card) • b with hy
      have hyv : ∀ v, y v = if v ∈ x.support then x v - x v₀ else 0 := fun v => by
        rw [hy, Finsupp.sub_apply, Finsupp.smul_apply, hb, centroid_single_apply hne]
        split_ifs with hv
        · rw [smul_eq_mul, mul_assoc, mul_inv_cancel₀ hcard.ne', mul_one]
        · rw [Finsupp.notMem_support_iff.1 hv, smul_zero, sub_zero]
      have hsub : y.support ⊂ x.support := by
        refine (Finset.ssubset_iff_of_subset fun v hv => ?_).2 ⟨v₀, hv₀, ?_⟩
        · by_contra hv'
          exact Finsupp.mem_support_iff.1 hv (by rw [hyv, if_neg hv'])
        · rw [Finsupp.notMem_support_iff, hyv, if_pos hv₀, sub_self]
      obtain ⟨c, hc0, hcs, hch, hcx⟩ := ih y
        (Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hx)) fun v => by
          rw [hyv]
          split_ifs with hv
          · exact sub_nonneg.2 (hmin v hv)
          · exact le_rfl
      have hsupp : ∀ s ∈ (c + Finsupp.single x.support (x v₀ * x.support.card)).support,
          s = x.support ∨ s ∈ c.support := fun s hs => by
        rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
        · exact Or.inr h
        · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
      refine ⟨c + Finsupp.single x.support (x v₀ * x.support.card), fun s => ?_, fun s hs => ?_,
        fun s hs t ht hst => ?_, ?_⟩
      · rw [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs
        · exact add_nonneg (hc0 s) (mul_nonneg hm.le hcard.le)
        · rw [add_zero]
          exact hc0 s
      · rcases hsupp s hs with rfl | h
        · exact ⟨hne, subset_rfl⟩
        · exact ⟨(hcs s h).1, (hcs s h).2.trans hsub.subset⟩
      · rcases hsupp s hs with rfl | h <;> rcases hsupp t ht with rfl | h'
        · exact absurd rfl hst
        · exact Or.inr ((hcs t h').2.trans hsub.subset)
        · exact Or.inl ((hcs s h).2.trans hsub.subset)
        · exact hch h h' hst
      · rw [map_add, hcx, Finsupp.linearCombination_single, hy, sub_add_cancel]
    · have : x = 0 := Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hne)
      exact ⟨0, by simp, by simp, by simp, by simp [this]⟩

open Geometry.SimplicialComplex in
/-- The points that have coordinates with respect to the subdivision of a complex are those of the
polyhedron of the complex. -/
theorem exists_isCoordinates_iff [DecidableEq V] :
    (∃ c, IsCoordinates K x c) ↔ x ∈ K.realization.space := by
  rw [mem_space_onFinsupp_iff_support]
  constructor
  · rintro ⟨c, h⟩
    have hne : ∀ s ∈ c.support, s.Nonempty := fun s hs =>
      (K.isRelLowerSet_faces (h.support_mem.2.1 s hs)).1
    refine ⟨h.apply_nonneg, ?_, ?_⟩
    · rw [← h.sum_smul_centroid, map_sum]
      refine (Finset.sum_congr rfl fun s hs => ?_).trans h.sum_eq_one
      rw [map_smul, coordSum_centroid (hne s hs), smul_eq_mul, mul_one]
    · obtain ⟨r, hr, hmax⟩ := exists_greatest h.support_mem.1 h.support_mem.2.2
      have : x.support = r := by
        ext v
        rw [Finsupp.mem_support_iff, h.apply_eq v]
        constructor
        · intro hv
          obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
          exact hmax t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
        · intro hv
          refine (Finset.sum_pos' (fun t _ => div_nonneg (h.nonneg t) (Nat.cast_nonneg _))
            ⟨r, Finset.mem_filter.2 ⟨hr, hv⟩, div_pos (lt_of_le_of_ne (h.nonneg r)
              (Finsupp.mem_support_iff.1 hr).symm) ?_⟩).ne'
          exact_mod_cast (hne r hr).card_pos
      rw [this]
      exact h.support_mem.2.1 r hr
  · rintro ⟨h0, h1, hx⟩
    obtain ⟨c, hc0, hcs, hch, hcx⟩ := exists_chain _ x le_rfl h0
    have hsum : ∑ s ∈ c.support, c s = 1 := by
      rw [← h1, ← hcx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [map_smul, coordSum_centroid (hcs s hs).1, smul_eq_mul, mul_one]
    refine ⟨c, ⟨?_, fun s hs => (K.isRelLowerSet_faces hx).2 (hcs s hs).2 (hcs s hs).1, hch⟩, hc0,
      hsum, hcx⟩
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum

/-- The barycentric coordinate at a face in terms of the coordinates of the point in `K`. -/
theorem coordinate_eq_iInf_sub_iSup [DecidableEq V] (hx : x ∈ K.realization.space) {s : Finset V}
    (hs : s.Nonempty) :
    coordinate K x s = s.card * max 0 ((⨅ v : s, x v) - ⨆ w : {w // w ∉ s}, x w) := by
  obtain ⟨c, h⟩ := exists_isCoordinates_iff.2 hx
  rw [h.coordinate_eq, h.weight_eq hs]

/-- Off the polyhedron the value is zero. -/
theorem coordinate_of_notMem [DecidableEq V] (hx : x ∉ K.realization.space) (s : Finset V) :
    coordinate K x s = 0 :=
  dif_neg fun h => hx (exists_isCoordinates_iff.1 h)

end Published2.BarycentricSubdivision
