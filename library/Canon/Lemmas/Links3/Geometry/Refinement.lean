import Canon.Lemmas.Geometry.RegularSubdivision
import Canon.Published3.Geometry.RegularFlip

/-!
# The two refinements of an almost-triangulation

An almost-triangulation of a finite set of points has exactly two refinements, one for either part
of its circuit.
-/

open Set

namespace Published3.RegularFlip

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {C D : Set E}

section Weights

/-- The points of the convex hull of a subset `C` of a finite set `A`, by weights on `A` that vanish
outside `C`. -/
theorem mem_convexHull_iff_weight (hC : C ⊆ A) {x : E} : x ∈ convexHull ℝ C ↔
    ∃ w : E → ℝ, (∀ y, 0 ≤ w y) ∧ (∀ y ∉ C, w y = 0) ∧ ∑ y ∈ A, w y = 1 ∧
      ∑ y ∈ A, w y • y = x := by
  classical
  have hs : ((A.filter (· ∈ C) : Finset E) : Set E) = C := by
    ext y
    simpa using fun hy => hC hy
  rw [← hs, Finset.mem_convexHull', hs]
  constructor
  · rintro ⟨w, h0, h1, h2⟩
    refine ⟨fun y => if y ∈ C then w y else 0, fun y => ?_, fun y hy => if_neg hy, ?_, ?_⟩
    · by_cases hy : y ∈ C
      · simpa [hy] using h0 y (by simpa [hy] using hC hy)
      · simp [hy]
    · rwa [← Finset.sum_filter]
    · simp only [ite_smul, zero_smul]
      rwa [← Finset.sum_filter]
  · rintro ⟨w, h0, h1, h2, h3⟩
    refine ⟨w, fun y _ => h0 y, ?_, ?_⟩
    · rwa [Finset.sum_filter_of_ne fun y _ hy => not_not.1 fun h => hy (h1 y h)]
    · rwa [Finset.sum_filter_of_ne fun y _ hy => not_not.1 fun h => hy (by rw [h1 y h, zero_smul])]

omit [AddCommGroup E] [Module ℝ E] in
/-- Weights that are positive on a non-empty subset of a finite set, and zero outside. -/
theorem exists_weight_pos (hC : C ⊆ A) (hne : C.Nonempty) : ∃ w : E → ℝ,
    (∀ y, 0 ≤ w y) ∧ (∀ y ∉ C, w y = 0) ∧ ∑ y ∈ A, w y = 1 ∧ ∀ y ∈ C, w y ≠ 0 := by
  classical
  have hpos : (0 : ℝ) < (A.filter (· ∈ C)).card := by
    obtain ⟨y, hy⟩ := hne
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hC hy, hy⟩⟩)
  refine ⟨fun y => if y ∈ C then ((A.filter (· ∈ C)).card : ℝ)⁻¹ else 0, fun y => ?_,
    fun y hy => if_neg hy, ?_, fun y hy => ?_⟩
  · dsimp only
    split_ifs
    exacts [(inv_pos.2 hpos).le, le_rfl]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · simpa only [if_pos hy] using (inv_pos.2 hpos).ne'

/-- An affine dependence of the points of `C`: coefficients that vanish outside `C`, with sum zero
and with the combination zero. -/
def IsDependence (A : Finset E) (C : Set E) (w : E → ℝ) : Prop :=
  (∀ y ∉ C, w y = 0) ∧ ∑ y ∈ A, w y = 0 ∧ ∑ y ∈ A, w y • y = 0

omit [AddCommGroup E] [Module ℝ E] in
theorem sum_eq_sum_subtype (hC : C ⊆ A) {M : Type*} [AddCommMonoid M] (s : Finset C) (f : E → M)
    (hf : ∀ y ∉ C, f y = 0) (hf' : ∀ e : C, e ∉ s → f e = 0) :
    ∑ y ∈ A, f y = ∑ e ∈ s, f e := by
  have h := Finset.sum_map s (Function.Embedding.subtype (· ∈ C)) f
  refine Eq.trans (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm h
  · obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 hy
    exact hC e.2
  · by_cases hyC : y ∈ C
    · exact hf' ⟨y, hyC⟩ fun he => hy (Finset.mem_map.2 ⟨_, he, rfl⟩)
    · exact hf y hyC

/-- A subset of a finite set is affinely independent if it has no affine dependence but zero. -/
theorem affineIndependent_iff_dependence (hC : C ⊆ A) :
    AffineIndependent ℝ ((↑) : C → E) ↔ ∀ w, IsDependence A C w → w = 0 := by
  classical
  have hs : ((A.filter (· ∈ C) : Finset E) : Set E) = C := by
    ext y
    simpa using fun hy => hC hy
  constructor
  · rintro h w ⟨h0, h1, h2⟩
    rw [← hs] at h
    have key := h.eq_zero_of_sum_eq_zero_subtype (w := w) (s := A.filter (· ∈ C)) ?_ ?_
    · funext y
      by_cases hy : y ∈ C
      · exact key y (by simpa [hy] using hC hy)
      · exact h0 y hy
    · rwa [Finset.sum_filter_of_ne fun y _ hy => not_not.1 fun h => hy (h0 y h)]
    · rwa [Finset.sum_filter_of_ne fun y _ hy => not_not.1 fun h => hy (by rw [h0 y h, zero_smul])]
  · intro h
    rw [affineIndependent_iff]
    intro s w h1 h2 e he
    let w' : E → ℝ := fun y => if hy : y ∈ C then if ⟨y, hy⟩ ∈ s then w ⟨y, hy⟩ else 0 else 0
    have hw' (e : C) : w' e = if e ∈ s then w e else 0 := by simp [w']
    have h0 : ∀ y ∉ C, w' y = 0 := fun y hy => by simp [w', hy]
    have key := congrFun (h w' ⟨h0, ?_, ?_⟩) e
    · rwa [hw', if_pos he] at key
    · rw [sum_eq_sum_subtype hC s w' h0 fun e he => by rw [hw', if_neg he]]
      exact (Finset.sum_congr rfl fun e he => by rw [hw', if_pos he]).trans h1
    · rw [sum_eq_sum_subtype hC s (fun y => w' y • y)
        (fun y hy => by simp only [h0 y hy, zero_smul]) fun e he => by
          simp only [hw', if_neg he, zero_smul]]
      exact (Finset.sum_congr rfl fun e he => by rw [hw', if_pos he]).trans h2

theorem IsDependence.neg {w : E → ℝ} (h : IsDependence A C w) : IsDependence A C (-w) :=
  ⟨fun y hy => by simp [h.1 y hy], by simp [h.2.1], by simp [h.2.2]⟩

theorem IsDependence.mono {w : E → ℝ} (h : IsDependence A C w) (hCD : C ⊆ D) :
    IsDependence A D w :=
  ⟨fun y hy => h.1 y fun hy' => hy (hCD hy'), h.2⟩

/-- The difference of two systems of weights of the same point is an affine dependence. -/
theorem isDependence_sub {v w : E → ℝ} (hv : ∀ y ∉ C, v y = 0) (hw : ∀ y ∉ C, w y = 0)
    (h1 : ∑ y ∈ A, v y = ∑ y ∈ A, w y) (h2 : ∑ y ∈ A, v y • y = ∑ y ∈ A, w y • y) :
    IsDependence A C (v - w) :=
  ⟨fun y hy => by simp [hv y hy, hw y hy], by simp [h1],
    by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h2, sub_self]⟩

/-- The value of an affine function at a weighted sum. -/
theorem sum_mul_apply (f : E →ᵃ[ℝ] ℝ) (w : E → ℝ) :
    ∑ y ∈ A, w y * f y = f.linear (∑ y ∈ A, w y • y) + (∑ y ∈ A, w y) * f 0 := by
  rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_add]
  congr 1
  simpa using f.map_vadd 0 y

/-- A point with a coefficient other than zero in an affine dependence lies in the affine span of
the other points. -/
theorem affineSpan_sdiff_singleton {w : E → ℝ} (hw : IsDependence A C w) {x : E} (hx : w x ≠ 0)
    (hC : C ⊆ A) : affineSpan ℝ (C \ {x}) = affineSpan ℝ C := by
  have hxC : x ∈ C := not_not.1 fun h => hx (hw.1 x h)
  by_contra h
  obtain ⟨g, hg, q, hq, hgq⟩ := Geometry.exists_affineMap_vanishing ⟨x, hxC⟩ sdiff_subset h
  obtain rfl : q = x := not_not.1 fun h => hgq (hg q ⟨hq, h⟩)
  have h1 : ∑ y ∈ A, w y * g y = 0 := by
    rw [sum_mul_apply, hw.2.1, hw.2.2, map_zero, zero_mul, add_zero]
  rw [Finset.sum_eq_single q (fun y _ hy => ?_) fun h => absurd (hC hxC) h] at h1
  · exact (mul_ne_zero hx hgq) h1
  · by_cases hyC : y ∈ C
    · rw [hg y ⟨hyC, hy⟩, mul_zero]
    · rw [hw.1 y hyC, zero_mul]

end Weights

/-- A point of the convex hull of affinely dependent points lies in the convex hull of all of them
but one, which has a positive coefficient in the dependence. -/
theorem IsDependence.exists_mem_convexHull_sdiff {l : E → ℝ} (hl : IsDependence A C l) (hC : C ⊆ A)
    {x y : E} (hy : 0 < l y) (hx : x ∈ convexHull ℝ C) :
    ∃ z, 0 < l z ∧ x ∈ convexHull ℝ (C \ {z}) := by
  obtain ⟨w, h0, h1, h2, h3⟩ := (mem_convexHull_iff_weight hC).1 hx
  have hlA (u : E) (hu : 0 < l u) : u ∈ A := hC (not_not.1 fun h => hu.ne' (hl.1 u h))
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image (A.filter fun y => 0 < l y)
    (fun y => w y / l y) ⟨y, Finset.mem_filter.2 ⟨hlA y hy, hy⟩⟩
  replace hz : 0 < l z := (Finset.mem_filter.1 hz).2
  refine ⟨z, hz, (mem_convexHull_iff_weight (sdiff_subset.trans hC)).2
    ⟨w - (w z / l z) • l, fun u => ?_, fun u hu => ?_, ?_, ?_⟩⟩
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    by_cases hu : 0 < l u
    · exact (le_div_iff₀ hu).1 (hmin u (Finset.mem_filter.2 ⟨hlA u hu, hu⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (h0 z) hz.le) (not_lt.1 hu)).trans (h0 u)
  · by_cases huz : u = z
    · rw [huz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hz.ne', sub_self]
    · have huC : u ∉ C := fun h => hu ⟨h, huz⟩
      simp [h1 u huC, hl.1 u huC]
  · simp [← Finset.mul_sum, hl.2.1, h2]
  · simp [sub_smul, mul_smul, ← Finset.smul_sum, hl.2.2, h3]

/-- An affine function with given values at affinely independent points. -/
theorem exists_affineMap_eq {F : Set E} (hF : AffineIndependent ℝ ((↑) : F → E)) (k : E → ℝ) :
    ∃ g : E →ᵃ[ℝ] ℝ, ∀ x ∈ F, g x = k x := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨x₀, hx₀⟩ : F)).1 hF
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
    ((Module.Basis.span h).constr ℝ fun i => k i - k x₀)
  refine ⟨φ.toAffineMap + AffineMap.const ℝ E (k x₀ - φ x₀), fun x hx => ?_⟩
  by_cases hxx : x = x₀
  · simp [hxx]
  · have := LinearMap.congr_fun hφ (Module.Basis.span h ⟨⟨x, hx⟩, by simpa using hxx⟩)
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at this
    simp at this ⊢
    linarith

/-- A triangulation consists of simplices of the right dimension that cover the convex hull and meet
in the convex hulls of their common vertices: these always form a face. -/
theorem isTriangulation_iff {A : Set E} {T : Set (Set E)} : IsTriangulation A T ↔
    (∀ C ∈ T, C ⊆ A ∧ AffineIndependent ℝ ((↑) : C → E) ∧ affineSpan ℝ C = affineSpan ℝ A) ∧
      convexHull ℝ A ⊆ ⋃ C ∈ T, convexHull ℝ C ∧
      ∀ C ∈ T, ∀ D ∈ T, convexHull ℝ C ∩ convexHull ℝ D ⊆ convexHull ℝ (C ∩ D) := by
  classical
  refine ⟨fun h => ⟨fun C hC => ⟨(h.1.1 C hC).1, h.2 C hC, (h.1.1 C hC).2⟩, h.1.2.1,
    fun C hC D hD => (h.1.2.2 C hC D hD).1⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨fun C hC => ⟨(h1 C hC).1,
    (h1 C hC).2.2⟩, h2, fun C hC D hD => ⟨h3 C hC D hD, ?_⟩⟩, fun C hC => (h1 C hC).2.1⟩⟩
  obtain ⟨f, hf⟩ := exists_affineMap_eq (h1 C hC).2.1 fun x => if x ∈ D then 0 else -1
  refine ⟨f, fun x hx => ?_⟩
  rw [hf x hx]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The weights of a point of two cells vanish outside the second. -/
theorem IsSubdivision.mem_of_weight_ne_zero {S : Set (Set E)} (H : IsSubdivision (A : Set E) S)
    (hC : C ∈ S) (hD : D ∈ S) {w : E → ℝ} (h0 : ∀ y, 0 ≤ w y) (h1 : ∀ y ∉ C, w y = 0)
    (h2 : ∑ y ∈ A, w y = 1) (h3 : ∑ y ∈ A, w y • y ∈ convexHull ℝ D) {y : E} (hy : w y ≠ 0) :
    y ∈ D := by
  have hCA := (H.1 C hC).1
  obtain ⟨hCD, f, hf⟩ := H.2.2 C hC D hD
  obtain ⟨v, -, hv1, hv2, hv3⟩ := (mem_convexHull_iff_weight (inter_subset_left.trans hCA)).1
    (hCD ⟨(mem_convexHull_iff_weight hCA).2 ⟨w, h0, h1, h2, rfl⟩, h3⟩)
  have hyC : y ∈ C := not_not.1 fun h => hy (h1 y h)
  have key : ∑ y ∈ A, w y * f y = 0 := by
    rw [sum_mul_apply, h2, ← hv2, ← hv3, ← sum_mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ C ∩ D
    · rw [((hf y hy.1).2).2 hy.2, mul_zero]
    · rw [hv1 y hy, zero_mul]
  refine (hf y hyC).2.1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun y _ => ?_).1 key y
    (hCA hyC))).resolve_left hy)
  by_cases hy : y ∈ C
  · exact mul_nonpos_of_nonneg_of_nonpos (h0 y) (hf y hy).1
  · rw [h1 y hy, zero_mul]

/-- No cell of a subdivision lies in another one. -/
theorem IsSubdivision.eq_of_convexHull_subset {A : Set E} (hA : A.Finite) (hne : A.Nonempty)
    {S : Set (Set E)} (H : IsSubdivision A S) (hC : C ∈ S) (hD : D ∈ S)
    (h : convexHull ℝ D ⊆ convexHull ℝ C) : D = C := by
  lift A to Finset E using hA
  obtain ⟨hDA, hDs⟩ := H.1 D hD
  obtain ⟨w, h0, h1, h2, h3⟩ := exists_weight_pos hDA (by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [AffineSubspace.span_empty] at hDs
    exact hne.ne_empty ((affineSpan_eq_bot ℝ).1 hDs.symm))
  have hDC : D ⊆ C := fun y hy => H.mem_of_weight_ne_zero hD hC h0 h1 h2
    (h ((mem_convexHull_iff_weight hDA).2 ⟨w, h0, h1, h2, rfl⟩)) (h3 y hy)
  obtain ⟨-, f, hf⟩ := H.2.2 C hC D hD
  refine hDC.antisymm fun x hx => (hf x hx).2.1 ?_
  refine AffineMap.eqOn_affineSpan (f := f) (g := 0) (s := D)
    (fun y hy => (hf y (hDC hy)).2.2 hy) ?_
  rw [hDs, ← (H.1 C hC).2]
  exact subset_affineSpan ℝ C hx

/-- The cells `S` of a subdivision of `A` are simplices or have the one affine dependence `l`, up to
scaling. -/
structure IsWall (A : Finset E) (S : Set (Set E)) (l : E → ℝ) : Prop where
  isSubdivision : IsSubdivision (A : Set E) S
  cell : ∀ C ∈ S, AffineIndependent ℝ ((↑) : C → E) ∨
    IsDependence A C l ∧ ∀ w, IsDependence A C w → ∃ t : ℝ, w = t • l
  exists_cell : ∃ C ∈ S, ¬ AffineIndependent ℝ ((↑) : C → E)

namespace IsWall

variable {S : Set (Set E)} {l : E → ℝ} (W : IsWall A S l)
include W

theorem subset (C) (hC : C ∈ S) : C ⊆ A :=
  (W.isSubdivision.1 C hC).1

theorem span (C) (hC : C ∈ S) : affineSpan ℝ C = affineSpan ℝ (A : Set E) :=
  (W.isSubdivision.1 C hC).2

theorem neg : IsWall A S (-l) :=
  { W with
    cell := fun C hC => (W.cell C hC).imp_right fun h => ⟨h.1.neg, fun w hw => by
      obtain ⟨t, rfl⟩ := h.2 w hw
      exact ⟨-t, by simp⟩⟩ }

theorem isDependence (hC : C ∈ S) (h : ¬ AffineIndependent ℝ ((↑) : C → E)) : IsDependence A C l :=
  ((W.cell C hC).resolve_left h).1

theorem eq_smul (hC : C ∈ S) (h : ¬ AffineIndependent ℝ ((↑) : C → E)) {w : E → ℝ}
    (hw : IsDependence A C w) : ∃ t : ℝ, w = t • l :=
  ((W.cell C hC).resolve_left h).2 w hw

theorem ne_zero : l ≠ 0 := by
  obtain ⟨C, hC, h⟩ := W.exists_cell
  rintro rfl
  refine h ((affineIndependent_iff_dependence (W.subset C hC)).2 fun w hw => ?_)
  obtain ⟨t, rfl⟩ := W.eq_smul hC h hw
  simp

theorem exists_pos : ∃ y, 0 < l y := by
  by_contra! h
  obtain ⟨C, hC, h'⟩ := W.exists_cell
  have hl := W.isDependence hC h'
  refine W.ne_zero (funext fun y => ?_)
  by_cases hy : y ∈ A
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun y _ => h y).1 hl.2.1 y hy
  · exact hl.1 y fun hy' => hy (W.subset C hC hy')

omit W in
/-- The members of the refinement lie in cells and miss a point with positive coefficient. -/
theorem exists_cell_of_mem {F : Set E} (hF : F ∈ refineAlong S {y | 0 < l y}) :
    ∃ C ∈ S, F ⊆ C ∧ (AffineIndependent ℝ ((↑) : C → E) ∨ ∃ x, 0 < l x ∧ F = C \ {x}) := by
  obtain ⟨hF, h⟩ | ⟨C, hC, h, x, hx, rfl⟩ := hF
  · exact ⟨F, hF, subset_rfl, Or.inl h⟩
  · exact ⟨C, hC, sdiff_subset, Or.inr ⟨x, hx, rfl⟩⟩

theorem isTriangulation_refineAlong :
    IsTriangulation (A : Set E) (refineAlong S {y | 0 < l y}) := by
  refine isTriangulation_iff.2 ⟨?_, ?_, ?_⟩
  · rintro F (⟨hF, h⟩ | ⟨C, hC, h, x, hx, rfl⟩)
    · exact ⟨W.subset F hF, h, W.span F hF⟩
    · refine ⟨sdiff_subset.trans (W.subset C hC), ?_, ?_⟩
      · rw [affineIndependent_iff_dependence (sdiff_subset.trans (W.subset C hC))]
        intro w hw
        obtain ⟨t, rfl⟩ := W.eq_smul hC h (hw.mono sdiff_subset)
        have := hw.1 x fun h => h.2 rfl
        rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_left hx.ne'] at this
        rw [this, zero_smul]
      · rw [affineSpan_sdiff_singleton (W.isDependence hC h) hx.ne' (W.subset C hC)]
        exact W.span C hC
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 (W.isSubdivision.2.1 hx)
    by_cases h : AffineIndependent ℝ ((↑) : C → E)
    · exact mem_biUnion (Or.inl ⟨hC, h⟩) hxC
    obtain ⟨y, hy⟩ := W.exists_pos
    obtain ⟨z, hz, hxz⟩ :=
      (W.isDependence hC h).exists_mem_convexHull_sdiff (W.subset C hC) hy hxC
    exact mem_biUnion (Or.inr ⟨C, hC, h, z, hz, rfl⟩) hxz
  · rintro F hF G hG x ⟨hxF, hxG⟩
    obtain ⟨C, hC, hFC, hC'⟩ := exists_cell_of_mem hF
    obtain ⟨D, hD, hGD, hD'⟩ := exists_cell_of_mem hG
    have hFA := hFC.trans (W.subset C hC)
    have hGA := hGD.trans (W.subset D hD)
    obtain ⟨a, ha0, ha1, ha2, ha3⟩ := (mem_convexHull_iff_weight hFA).1 hxF
    obtain ⟨b, hb0, hb1, hb2, hb3⟩ := (mem_convexHull_iff_weight hGA).1 hxG
    have haD : ∀ y ∉ D, a y = 0 := fun y hy => not_not.1 fun h => hy
      (W.isSubdivision.mem_of_weight_ne_zero hC hD ha0 (fun y hy => ha1 y fun h => hy (hFC h)) ha2
        (ha3 ▸ convexHull_mono hGD hxG) h)
    have hbC : ∀ y ∉ C, b y = 0 := fun y hy => not_not.1 fun h => hy
      (W.isSubdivision.mem_of_weight_ne_zero hD hC hb0 (fun y hy => hb1 y fun h => hy (hGD h)) hb2
        (hb3 ▸ convexHull_mono hFC hxF) h)
    have hdC : IsDependence A C (a - b) :=
      isDependence_sub (fun y hy => ha1 y fun h => hy (hFC h)) hbC (ha2.trans hb2.symm)
        (ha3.trans hb3.symm)
    have hdD : IsDependence A D (a - b) :=
      isDependence_sub haD (fun y hy => hb1 y fun h => hy (hGD h)) (ha2.trans hb2.symm)
        (ha3.trans hb3.symm)
    have hab : a - b = 0 := by
      by_cases hiC : AffineIndependent ℝ ((↑) : C → E)
      · exact (affineIndependent_iff_dependence (W.subset C hC)).1 hiC _ hdC
      by_cases hiD : AffineIndependent ℝ ((↑) : D → E)
      · exact (affineIndependent_iff_dependence (W.subset D hD)).1 hiD _ hdD
      obtain ⟨y, hy, rfl⟩ := hC'.resolve_left hiC
      obtain ⟨z, hz, rfl⟩ := hD'.resolve_left hiD
      obtain ⟨t, ht⟩ := W.eq_smul hC hiC hdC
      have h1 := congrFun ht y
      have h2 := congrFun ht z
      rw [Pi.sub_apply, ha1 y fun h => h.2 rfl, Pi.smul_apply, smul_eq_mul, zero_sub] at h1
      rw [Pi.sub_apply, hb1 z fun h => h.2 rfl, Pi.smul_apply, smul_eq_mul, sub_zero] at h2
      have h3 : t ≤ 0 := not_lt.1 fun h => by nlinarith [hb0 y, mul_pos h hy]
      have h4 : 0 ≤ t := not_lt.1 fun h => by nlinarith [ha0 z, mul_neg_of_neg_of_pos h hz]
      rw [ht, le_antisymm h3 h4, zero_smul]
    rw [sub_eq_zero] at hab
    subst hab
    refine (mem_convexHull_iff_weight (inter_subset_left.trans hFA)).2
      ⟨a, ha0, fun y hy => ?_, ha2, ha3⟩
    by_cases hyF : y ∈ F
    · exact hb1 y fun h => hy ⟨hyF, h⟩
    · exact ha1 y hyF

end IsWall

/-- A subset of an affinely independent set with the same affine span is the whole set. -/
theorem eq_of_subset_of_affineSpan_eq {F G : Set E} (hG : AffineIndependent ℝ ((↑) : G → E))
    (h : F ⊆ G) (hs : affineSpan ℝ F = affineSpan ℝ G) : F = G := by
  refine h.antisymm fun y hy => by_contra fun hyF => ?_
  refine hG.notMem_affineSpan_sdiff ⟨y, hy⟩ univ ?_
  have h1 : y ∈ affineSpan ℝ F := hs ▸ subset_affineSpan ℝ G hy
  refine affineSpan_mono ℝ (fun z hz => ?_) h1
  refine ⟨⟨z, h hz⟩, ⟨mem_univ _, fun h => hyF ?_⟩, rfl⟩
  obtain rfl : z = y := congrArg Subtype.val h
  exact hz

/-- A triangulation is not a proper part of a subdivision. -/
theorem IsTriangulation.eq_of_subset (hA : A.Nonempty) {U V : Set (Set E)}
    (hU : IsTriangulation (A : Set E) U) (hV : IsSubdivision (A : Set E) V) (h : U ⊆ V) :
    U = V := by
  refine h.antisymm fun F hF => ?_
  obtain ⟨hFA, hFs⟩ := hV.1 F hF
  obtain ⟨w, h0, h1, h2, h3⟩ := exists_weight_pos hFA (by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [AffineSubspace.span_empty] at hFs
    exact hA.ne_empty (Finset.coe_eq_empty.1 ((affineSpan_eq_bot ℝ).1 hFs.symm)))
  obtain ⟨G, hG, hxG⟩ := mem_iUnion₂.1 (hU.1.2.1 (convexHull_mono hFA
    ((mem_convexHull_iff_weight hFA).2 ⟨w, h0, h1, h2, rfl⟩)))
  have hFG : F ⊆ G := fun y hy => hV.mem_of_weight_ne_zero hF (h hG) h0 h1 h2 hxG (h3 y hy)
  rwa [eq_of_subset_of_affineSpan_eq (hU.2 G hG) hFG (hFs.trans (hU.1.1 G hG).2.symm)]

namespace IsWall

variable {S : Set (Set E)} {l : E → ℝ} (W : IsWall A S l)
include W

/-- The members of a triangulation that refines the cells. -/
theorem mem_or_eq_sdiff {U : Set (Set E)} (hU : IsTriangulation (A : Set E) U)
    (hr : ∀ C ∈ U, ∃ D ∈ S, C ⊆ D) {F : Set E} (hF : F ∈ U) :
    F ∈ S ∧ AffineIndependent ℝ ((↑) : F → E) ∨
      ∃ C ∈ S, ¬ AffineIndependent ℝ ((↑) : C → E) ∧ ∃ x, l x ≠ 0 ∧ F = C \ {x} := by
  obtain ⟨hFA, hFi, hFs⟩ := (isTriangulation_iff.1 hU).1 F hF
  obtain ⟨C, hC, hFC⟩ := hr F hF
  by_cases hCi : AffineIndependent ℝ ((↑) : C → E)
  · obtain rfl := eq_of_subset_of_affineSpan_eq hCi hFC (hFs.trans (W.span C hC).symm)
    exact Or.inl ⟨hC, hFi⟩
  refine Or.inr ⟨C, hC, hCi, ?_⟩
  have key (x) (hx : x ∈ C) (hxF : x ∉ F) : l x ≠ 0 ∧ ∀ y ∉ (insert x F : Set E), l y = 0 := by
    have h1 : ¬ AffineIndependent ℝ ((↑) : ↥(insert x F : Set E) → E) := fun h => by
      have h2 := eq_of_subset_of_affineSpan_eq h (subset_insert x F)
        ((affineSpan_mono ℝ (subset_insert x F)).antisymm
          (hFs ▸ affineSpan_mono ℝ (insert_subset (W.subset C hC hx) hFA)))
      exact hxF (h2.symm.subset (mem_insert x F))
    rw [affineIndependent_iff_dependence (insert_subset (W.subset C hC hx) hFA)] at h1
    push Not at h1
    obtain ⟨w, hw, hw0⟩ := h1
    obtain ⟨t, rfl⟩ := W.eq_smul hC hCi (hw.mono (insert_subset hx hFC))
    have ht : t ≠ 0 := fun h => hw0 (by rw [h, zero_smul])
    refine ⟨fun h => hw0 ((affineIndependent_iff_dependence hFA).1 hFi _ ⟨fun y hy => ?_, hw.2⟩),
      fun y hy => (mul_eq_zero.1 (hw.1 y hy)).resolve_left ht⟩
    by_cases hyx : y = x
    · rw [hyx, Pi.smul_apply, h, smul_zero]
    · exact hw.1 y fun h => hy ((mem_insert_iff.1 h).resolve_left hyx)
  obtain ⟨x, hx, hxF⟩ : ∃ x ∈ C, x ∉ F := by
    by_contra! h
    exact hCi (Subset.antisymm h hFC ▸ hFi)
  refine ⟨x, (key x hx hxF).1, ?_⟩
  ext y
  refine ⟨fun hy => ⟨hFC hy, fun h => hxF (h ▸ hy)⟩, fun hy => by_contra fun hyF => ?_⟩
  exact (key y hy.1 hyF).1 ((key x hx hxF).2 y fun h => h.elim hy.2 hyF)

/-- Two members of a triangulation do not miss points of the circuit with different signs. -/
theorem false_of_sdiff_mem {U : Set (Set E)} (hU : IsTriangulation (A : Set E) U) {C D : Set E}
    (hC : C ∈ S) (hD : D ∈ S) (hCi : ¬ AffineIndependent ℝ ((↑) : C → E))
    (hDi : ¬ AffineIndependent ℝ ((↑) : D → E)) {x y : E} (hx : 0 < l x) (hy : l y < 0)
    (hF : C \ {x} ∈ U) (hG : D \ {y} ∈ U) : False := by
  rw [isTriangulation_iff] at hU
  have hlC := W.isDependence hC hCi
  have hlD := W.isDependence hD hDi
  have hxA : x ∈ A := W.subset C hC (not_not.1 fun h => hx.ne' (hlC.1 x h))
  have hpos : 0 < ∑ u ∈ A, max (l u) 0 :=
    Finset.sum_pos' (fun u _ => le_max_right _ _) ⟨x, hxA, lt_max_of_lt_left hx⟩
  set t := (∑ u ∈ A, max (l u) 0)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hpos
  have hl (u : E) : max (l u) 0 - max (-l u) 0 = l u := by
    rcases le_total 0 (l u) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hs1 : ∑ u ∈ A, max (-l u) 0 = ∑ u ∈ A, max (l u) 0 := by
    rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [hl] using hlC.2.1
  have hs2 : ∑ u ∈ A, max (-l u) 0 • u = ∑ u ∈ A, max (l u) 0 • u := by
    rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [← sub_smul, hl] using hlC.2.2
  have ha1 : ∀ u ∉ C \ {x}, t * max (-l u) 0 = 0 := fun u hu => by
    by_cases hux : u = x
    · rw [hux, max_eq_right (neg_nonpos.2 hx.le), mul_zero]
    · rw [hlC.1 u fun h => hu ⟨h, hux⟩, neg_zero, max_self, mul_zero]
  have hb1 : ∀ u ∉ D \ {y}, t * max (l u) 0 = 0 := fun u hu => by
    by_cases huy : u = y
    · rw [huy, max_eq_right hy.le, mul_zero]
    · rw [hlD.1 u fun h => hu ⟨h, huy⟩, max_self, mul_zero]
  have hb2 : ∑ u ∈ A, t * max (l u) 0 = 1 := by
    rw [← Finset.mul_sum, ht, inv_mul_cancel₀ hpos.ne']
  have ha2 : ∑ u ∈ A, t * max (-l u) 0 = 1 := by
    rw [← Finset.mul_sum, hs1, Finset.mul_sum, hb2]
  have hab : ∑ u ∈ A, (t * max (-l u) 0) • u = ∑ u ∈ A, (t * max (l u) 0) • u := by
    simp only [mul_smul, ← Finset.smul_sum, hs2]
  obtain ⟨hFA, hFi, -⟩ := hU.1 _ hF
  obtain ⟨hGA, hGi, -⟩ := hU.1 _ hG
  obtain ⟨c, -, hc1, hc2, hc3⟩ := (mem_convexHull_iff_weight (inter_subset_left.trans hFA)).1
    (hU.2.2 _ hF _ hG ⟨(mem_convexHull_iff_weight hFA).2 ⟨fun u => t * max (-l u) 0,
      fun u => mul_nonneg ht0.le (le_max_right _ _), ha1, ha2, rfl⟩,
      (mem_convexHull_iff_weight hGA).2 ⟨fun u => t * max (l u) 0,
      fun u => mul_nonneg ht0.le (le_max_right _ _), hb1, hb2, hab.symm⟩⟩)
  have h1 := congrFun ((affineIndependent_iff_dependence hFA).1 hFi _ (isDependence_sub ha1
    (fun y hy => hc1 y fun h => hy h.1) (ha2.trans hc2.symm) hc3.symm)) x
  have h2 := congrFun ((affineIndependent_iff_dependence hGA).1 hGi _ (isDependence_sub hb1
    (fun y hy => hc1 y fun h => hy h.2) (hb2.trans hc2.symm) (hab.symm.trans hc3.symm))) x
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1 h2
  have h3 := h2.trans h1.symm
  rw [max_eq_left hx.le, max_eq_right (neg_nonpos.2 hx.le), mul_zero] at h3
  exact (mul_pos ht0 hx).ne' h3

/-- The two refinements are the only triangulations that refine the cells. -/
theorem eq_refineAlong {U : Set (Set E)} (hU : IsTriangulation (A : Set E) U)
    (hr : ∀ C ∈ U, ∃ D ∈ S, C ⊆ D) :
    U = refineAlong S {y | 0 < l y} ∨ U = refineAlong S {y | l y < 0} := by
  obtain ⟨x₀, hx₀⟩ := W.exists_pos
  have hA : A.Nonempty := by
    obtain ⟨C, hC, hCi⟩ := W.exists_cell
    exact ⟨x₀, W.subset C hC (not_not.1 fun h => hx₀.ne' ((W.isDependence hC hCi).1 x₀ h))⟩
  by_cases H : ∃ C ∈ S, ¬ AffineIndependent ℝ ((↑) : C → E) ∧ ∃ x, 0 < l x ∧ C \ {x} ∈ U
  · obtain ⟨C, hC, hCi, x, hx, hF⟩ := H
    refine Or.inl (hU.eq_of_subset hA W.isTriangulation_refineAlong.1 fun G hG => ?_)
    obtain hG' | ⟨D, hD, hDi, y, hy, rfl⟩ := W.mem_or_eq_sdiff hU hr hG
    · exact Or.inl hG'
    · refine Or.inr ⟨D, hD, hDi, y, show 0 < l y from not_le.1 fun h => ?_, rfl⟩
      exact W.false_of_sdiff_mem hU hC hD hCi hDi hx (lt_of_le_of_ne h hy) hF hG
  · push Not at H
    have h := W.neg.isTriangulation_refineAlong
    simp only [Pi.neg_apply, neg_pos] at h
    refine Or.inr (hU.eq_of_subset hA h.1 fun G hG => ?_)
    obtain hG' | ⟨D, hD, hDi, y, hy, rfl⟩ := W.mem_or_eq_sdiff hU hr hG
    · exact Or.inl hG'
    · exact Or.inr ⟨D, hD, hDi, y, lt_of_le_of_ne (not_lt.1 fun h => H D hD hDi y h hG) hy, rfl⟩

end IsWall

theorem corank_eq_zero_iff {C : Set E} (hC : C.Finite) :
    corank C = 0 ↔ AffineIndependent ℝ ((↑) : C → E) := by
  have := hC.fintype
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [corank, affineIndependent_of_subsingleton]
  have : Nonempty C := hne.to_subtype
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := C))
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ hn, Subtype.range_coe, corank,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hn]
  omega

/-- A set of corank at most one has at most one affine dependence up to scaling. -/
theorem exists_eq_smul_of_corank_le_one (hC : C ⊆ A) (h : corank C ≤ 1) {l w : E → ℝ}
    (hl : IsDependence A C l) (hl0 : l ≠ 0) (hw : IsDependence A C w) : ∃ t : ℝ, w = t • l := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hl0
  have hxC : x ∈ C := not_not.1 fun h => hx (hl.1 x h)
  have hCf : C.Finite := A.finite_toSet.subset hC
  have h0 : corank (C \ {x}) = 0 := by
    have h1 : vectorSpan ℝ (C \ {x}) = vectorSpan ℝ C := by
      rw [← direction_affineSpan, affineSpan_sdiff_singleton hl hx hC, direction_affineSpan]
    have h2 := ncard_sdiff_singleton_add_one hxC hCf
    rw [corank] at h ⊢
    rw [h1]
    omega
  rw [corank_eq_zero_iff (hCf.subset sdiff_subset),
    affineIndependent_iff_dependence (sdiff_subset.trans hC)] at h0
  refine ⟨w x / l x, sub_eq_zero.1 (h0 _ ⟨fun y hy => ?_, ?_, ?_⟩)⟩
  · by_cases hyx : y = x
    · simp [hyx, div_mul_cancel₀ _ hx]
    · have hyC : y ∉ C := fun h => hy ⟨h, hyx⟩
      simp [hw.1 y hyC, hl.1 y hyC]
  · simp [← Finset.mul_sum, hw.2.1, hl.2.1]
  · simp [sub_smul, mul_smul, ← Finset.smul_sum, hw.2.2, hl.2.2]

theorem IsAlmostTriangulation.isWall {S : Set (Set E)} (H : IsAlmostTriangulation (A : Set E) S)
    (hC : C ∈ S) {l : E → ℝ} (hl : IsDependence A C l) (hl0 : l ≠ 0) : IsWall A S l := by
  obtain ⟨hS, -, h1, Z, hZ, hZS⟩ := H
  have hf (D) (hD : D ∈ S) : D.Finite := A.finite_toSet.subset (hS.1 D hD).1
  have hZ' (D) (hD : D ∈ S) (hi : ¬ AffineIndependent ℝ ((↑) : D → E)) : Z ⊆ D := by
    rw [← corank_eq_zero_iff (hf D hD)] at hi
    exact hZS D hD (by have := h1 D hD; omega)
  have hCi : ¬ AffineIndependent ℝ ((↑) : C → E) := fun h =>
    hl0 ((affineIndependent_iff_dependence (hS.1 C hC).1).1 h l hl)
  have hZC := hZ' C hC hCi
  have hZi := hZ.prop
  rw [affineIndependent_iff_dependence (hZC.trans (hS.1 C hC).1)] at hZi
  push Not at hZi
  obtain ⟨z, hz, hz0⟩ := hZi
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_corank_le_one (hS.1 C hC).1 (h1 C hC) hl hl0 (hz.mono hZC)
  have ht : t ≠ 0 := fun h => hz0 (by rw [h, zero_smul])
  have hlZ : IsDependence A Z l :=
    ⟨fun y hy => (mul_eq_zero.1 (hz.1 y hy)).resolve_left ht, hl.2⟩
  exact ⟨hS, fun D hD => or_iff_not_imp_left.2 fun hi => ⟨hlZ.mono (hZ' D hD hi), fun w hw =>
    exists_eq_smul_of_corank_le_one (hS.1 D hD).1 (h1 D hD) (hlZ.mono (hZ' D hD hi)) hl0 hw⟩,
    C, hC, hCi⟩

/-- An almost-triangulation has exactly two refinements: those along the two parts of its
circuit. -/
theorem IsAlmostTriangulation.isFlipOn {S : Set (Set E)} (H : IsAlmostTriangulation (A : Set E) S)
    (hC : C ∈ S) {l : E → ℝ} (hl : IsDependence A C l) (hl0 : l ≠ 0) :
    IsFlipOn (A : Set E) S (refineAlong S {x | 0 < l x}) (refineAlong S {x | l x < 0}) := by
  have W := H.isWall hC hl hl0
  have W' := W.neg.isTriangulation_refineAlong
  have hr (F) := IsWall.exists_cell_of_mem (S := S) (l := -l) (F := F)
  simp only [Pi.neg_apply, neg_pos] at W' hr
  refine ⟨H, fun h => ?_, fun U => ⟨fun hU => W.eq_refineAlong hU.1 hU.2, ?_⟩⟩
  · obtain ⟨D, hD, hDi⟩ := W.exists_cell
    obtain ⟨x, hx⟩ := W.exists_pos
    obtain ⟨y, hy⟩ := W.neg.exists_pos
    rw [Pi.neg_apply, neg_pos] at hy
    exact W.false_of_sdiff_mem W.isTriangulation_refineAlong hD hD hDi hDi hx hy
      (Or.inr ⟨D, hD, hDi, x, hx, rfl⟩) (h ▸ Or.inr ⟨D, hD, hDi, y, hy, rfl⟩)
  · rintro (rfl | rfl)
    · exact ⟨W.isTriangulation_refineAlong, fun F hF =>
        let ⟨D, hD, hFD, _⟩ := IsWall.exists_cell_of_mem hF
        ⟨D, hD, hFD⟩⟩
    · exact ⟨W', fun F hF => let ⟨D, hD, hFD, _⟩ := hr F hF; ⟨D, hD, hFD⟩⟩

/-- The cells of a regular subdivision are those of a subdivision. -/
theorem isSubdivision_isLowerFacet {A : Set E} (hA : A.Finite) (h : E → ℝ) :
    IsSubdivision A {F | Geometry.IsLowerFacet A h F} := by
  refine ⟨fun C hC => ?_, fun x hx => ?_, fun C hC D hD =>
    ⟨(Geometry.IsLowerFacet.convexHull_inter hC hD).subset, ?_⟩⟩
  · obtain ⟨f, -, rfl, hs⟩ := hC
    exact ⟨sep_subset _ _, hs⟩
  · obtain ⟨F, hF, hxF⟩ := Geometry.exists_isLowerFacet_mem_convexHull hA h hx
    exact mem_biUnion hF hxF
  · obtain ⟨f, hf, rfl, -⟩ := hC
    obtain ⟨g, hg, rfl, -⟩ := hD
    refine ⟨g - f, fun x hx => ?_⟩
    have := hg x hx.1
    simp only [AffineMap.coe_sub, Pi.sub_apply, hx.2, sub_nonpos, sub_eq_zero, mem_ofPred_eq]
    exact ⟨this, fun h => ⟨hx.1, h⟩, fun h => h.2⟩

open Filter Topology in
/-- The refinements of a regular almost-triangulation are regular. -/
theorem IsWall.isRegularTriangulation {h : E → ℝ} {l : E → ℝ}
    (W : IsWall A {F | Geometry.IsLowerFacet (A : Set E) h F} l) :
    Geometry.IsRegularTriangulation (A : Set E)
      (refineAlong {F | Geometry.IsLowerFacet (A : Set E) h F} {y | 0 < l y}) := by
  classical
  obtain ⟨x₀, hx₀⟩ := W.exists_pos
  obtain ⟨C₀, hC₀, hi₀⟩ := W.exists_cell
  have hx₀A : x₀ ∈ A :=
    W.subset C₀ hC₀ (not_not.1 fun h => hx₀.ne' ((W.isDependence hC₀ hi₀).1 x₀ h))
  have hT := W.isTriangulation_refineAlong
  set T := refineAlong {F | Geometry.IsLowerFacet (A : Set E) h F} {y | 0 < l y} with hTdef
  let k : E → ℝ := fun y => if y = x₀ then 1 else 0
  have key : ∀ F ∈ T, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Geometry.IsLowerFacet (A : Set E) (h + ε • k) F := by
    intro F hF
    obtain ⟨C, hC, hFC, hC'⟩ := exists_cell_of_mem hF
    obtain ⟨g, hg⟩ := exists_affineMap_eq (hT.2 F hF) k
    obtain ⟨f, hf, hCf, -⟩ := id hC
    have h1 : ∀ z ∈ A, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∉ F → f z + ε * g z < h z + ε * k z := by
      intro z hz
      by_cases hzC : z ∈ C
      · by_cases hzF : z ∈ F
        · exact Eventually.of_forall fun ε h => absurd hzF h
        obtain hCi | ⟨x, hx, rfl⟩ := hC'
        · exact absurd (eq_of_subset_of_affineSpan_eq hCi hFC ((hT.1.1 F hF).2.trans
            (W.span C hC).symm) ▸ hzC) hzF
        obtain rfl : z = x := not_not.1 fun h => hzF ⟨hzC, h⟩
        have hl := W.isDependence hC fun hCi => by
          have := eq_of_subset_of_affineSpan_eq hCi hFC ((hT.1.1 _ hF).2.trans (W.span C hC).symm)
          exact hzF (this.symm.subset hzC)
        have h2 : l z * (k z - g z) = l x₀ := by
          have h3 : ∑ y ∈ A, l y * (k y - g y) = l x₀ := by
            simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_apply, hl.2.1, hl.2.2]
            simp [k, hx₀A]
          rw [← h3, Finset.sum_eq_single z (fun y _ hy => ?_) fun h => absurd hz h]
          by_cases hyC : y ∈ C
          · rw [hg y ⟨hyC, hy⟩, sub_self, mul_zero]
          · rw [hl.1 y hyC, zero_mul]
        have h4 : 0 < k z - g z := (mul_pos_iff_of_pos_left hx).1 (h2 ▸ hx₀)
        have h5 : f z = h z := by
          rw [hCf] at hzC
          exact hzC.2
        filter_upwards [self_mem_nhdsWithin] with ε hε _
        rw [h5]
        nlinarith [mul_pos hε h4]
      · have h2 : f z < h z := lt_of_le_of_ne (hf z hz) fun h => hzC (hCf ▸ ⟨hz, h⟩)
        have h3 : Tendsto (fun ε : ℝ => f z + ε * g z - ε * k z) (𝓝[>] 0) (𝓝 (f z)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds ?_
          have : Continuous fun ε : ℝ => f z + ε * g z - ε * k z := by fun_prop
          simpa using this.tendsto 0
        filter_upwards [h3.eventually_lt_const h2] with ε hε _
        linarith
    filter_upwards [(Finset.eventually_all A).2 h1] with ε hε
    have h2 : ∀ z ∈ F, f z + ε * g z = h z + ε * k z := fun z hz => by
      have := hFC hz
      rw [hCf] at this
      rw [this.2, hg z hz]
    refine ⟨f + ε • g, fun z hz => ?_, ?_, (hT.1.1 F hF).2⟩
    · by_cases hzF : z ∈ F
      · exact (h2 z hzF).le
      · exact (hε z hz hzF).le
    · ext z
      refine ⟨fun hz => ⟨(hT.1.1 F hF).1 hz, h2 z hz⟩, fun hz => by_contra fun hzF => ?_⟩
      exact (hε z hz.1 hzF).ne hz.2
  have hTf : T.Finite := A.finite_toSet.finite_subsets.subset fun F hF => (hT.1.1 F hF).1
  obtain ⟨ε, hε⟩ := ((hTf.eventually_all).2 key).exists
  have := hT.eq_of_subset ⟨x₀, hx₀A⟩ (isSubdivision_isLowerFacet A.finite_toSet _) hε
  exact ⟨A.finite_toSet, h + ε • k, fun F hF => hT.2 F (this ▸ hF), this⟩

/-- An almost-triangulation has a cell with an affine dependence. -/
theorem IsAlmostTriangulation.exists_isDependence {S : Set (Set E)}
    (H : IsAlmostTriangulation (A : Set E) S) :
    ∃ C ∈ S, ∃ l : E → ℝ, IsDependence A C l ∧ l ≠ 0 := by
  obtain ⟨C, hC, hCi⟩ : ∃ C ∈ S, ¬ AffineIndependent ℝ ((↑) : C → E) := by
    by_contra! h
    exact H.2.1 ⟨H.1, h⟩
  rw [affineIndependent_iff_dependence (H.1.1 C hC).1] at hCi
  push Not at hCi
  exact ⟨C, hC, hCi⟩

/-- Triangulations that differ by a regular flip are regular. -/
theorem IsRegularFlip.isRegularTriangulation {A : Set E} {T T' : Set (Set E)}
    (H : IsRegularFlip A T T') :
    Geometry.IsRegularTriangulation A T ∧ Geometry.IsRegularTriangulation A T' := by
  obtain ⟨hA, h, H⟩ := H
  lift A to Finset E using hA
  obtain ⟨C, hC, l, hl, hl0⟩ := H.1.exists_isDependence
  have W := H.1.isWall hC hl hl0
  have h1 := W.isRegularTriangulation
  have h2 := W.neg.isRegularTriangulation
  simp only [Pi.neg_apply, neg_pos] at h2
  have key (U) : U = T ∨ U = T' → Geometry.IsRegularTriangulation (A : Set E) U := fun hU => by
    obtain rfl | rfl := ((H.1.isFlipOn hC hl hl0).2.2 U).1 ((H.2.2 U).2 hU)
    exacts [h1, h2]
  exact ⟨key T (Or.inl rfl), key T' (Or.inr rfl)⟩

end Published3.RegularFlip
