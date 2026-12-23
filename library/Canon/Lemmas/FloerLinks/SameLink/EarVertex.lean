/-
A polygonal arc across a convex set has a vertex that can be cut off.
-/
import Canon.Lemmas.FloerLinks.SameLink.Collapse
import Canon.Lemmas.FloerLinks.SameLink.Polyline
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Theta
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Ears of a polygonal arc

A simple polygonal arc across a convex set without straight vertices has a vertex whose triangle
with its two neighbours contains no other vertex.  Otherwise take a shortest chord with no point
of the arc inside it and an extreme vertex of the closed polygon it cuts off: this polygon
encloses the points just below the vertex, so also the highest vertex in its triangle, which is
joined to an end of the arc outside.

## Main results

* `FloerLinks.SameLink.IsSimplePolyline.mem_edge`: a vertex lies on its own edges alone.
* `FloerLinks.SameLink.isArc_polyline`: a simple polygonal arc is an arc.
* `FloerLinks.SameLink.exists_ear`: the vertex.
-/

open Set Filter Topology AffineMap Jordan
open GlFoam (planeCross)

namespace FloerLinks.SameLink

variable {v : ℕ → ℝ × ℝ} {n : ℕ}

/-- An edge is on the arc. -/
theorem segment_subset_polyline {i : ℕ} (hi : i < n) :
    segment ℝ (v i) (v (i + 1)) ⊆ polyline v n := fun _ hx =>
  mem_iUnion₂.2 ⟨i, hi, hx⟩

/-- A vertex is on the arc. -/
theorem mem_polyline {i : ℕ} (hn : 0 < n) (hi : i ≤ n) : v i ∈ polyline v n := by
  rcases hi.eq_or_lt with rfl | h
  · refine segment_subset_polyline (i := i - 1) (by omega) ?_
    rw [show i - 1 + 1 = i by omega]
    exact right_mem_segment ℝ _ _
  · exact segment_subset_polyline h (left_mem_segment ℝ _ _)

namespace IsSimplePolyline

/-- A vertex lies on its own edges alone. -/
theorem mem_edge (hv : IsSimplePolyline v n) {m k : ℕ} (hm : m ≤ n) (hk : k < n)
    (h : v m ∈ segment ℝ (v k) (v (k + 1))) : m = k ∨ m = k + 1 := by
  by_contra hcon
  push Not at hcon
  rcases hm.eq_or_lt with rfl | hm
  · have hlt : k < m - 1 := by omega
    obtain ⟨h1, h2⟩ := hv.2 k (m - 1) hlt (by omega)
      ⟨h, by rw [show m - 1 + 1 = m by omega]; exact right_mem_segment ℝ _ _⟩
    have := hv.1 (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    exact this h2.symm
  · rcases Nat.lt_or_ge m k with hmk | hmk
    · obtain ⟨h1, h2⟩ := hv.2 m k hmk hk ⟨left_mem_segment ℝ _ _, h⟩
      exact hv.1 m hm (h1 ▸ h2)
    · obtain ⟨h1, -⟩ := hv.2 k m (by omega) hm ⟨h, left_mem_segment ℝ _ _⟩
      exact hcon.2 h1

/-- The vertices are different. -/
theorem eq_of_apply_eq (hv : IsSimplePolyline v n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : v i = v j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rcases hv.mem_edge hj (show i < n by omega) (h ▸ left_mem_segment ℝ _ _) with e | e
    · exact hne e.symm
    · exact hv.1 i (by omega) (e ▸ h)
  · rcases hv.mem_edge hi (show j < n by omega) (h ▸ left_mem_segment ℝ _ _) with e | e
    · exact hne e
    · exact hv.1 j (by omega) (e ▸ h.symm)

/-- Two edges meet in a common vertex alone. -/
theorem eq_of_mem_edges (hv : IsSimplePolyline v n) {k l : ℕ} (hk : k < n) (hl : l < n)
    (hkl : k ≠ l) {u : ℝ × ℝ} (hu : u ∈ segment ℝ (v k) (v (k + 1)))
    (hu' : u ∈ segment ℝ (v l) (v (l + 1))) :
    l = k + 1 ∧ u = v l ∨ k = l + 1 ∧ u = v k := by
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · exact Or.inl (hv.2 k l h hl ⟨hu, hu'⟩)
  · exact Or.inr (hv.2 l k h hk ⟨hu', hu⟩)

/-- A stretch of a simple arc is simple. -/
theorem shift (hv : IsSimplePolyline v n) {j d : ℕ} (h : j + d ≤ n) :
    IsSimplePolyline (fun i => v (j + i)) d :=
  ⟨fun i hi => hv.1 (j + i) (by omega), fun i k hik hk x hx => by
    obtain ⟨h1, h2⟩ := hv.2 (j + i) (j + k) (by omega) (by omega) hx
    exact ⟨by omega, h2⟩⟩

end IsSimplePolyline

/-- A simple polygonal arc is an arc. -/
theorem isArc_polyline (hv : IsSimplePolyline v n) (hn : 0 < n) :
    IsArc (polyline v n) (v 0) (v n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hsucc : polyline v (n + 1) = polyline v n ∪ segment ℝ (v n) (v (n + 1)) := by
      ext x
      simp only [polyline, mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact Or.inl ⟨i, h, hx⟩
        · exact Or.inr hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨n, by omega, hx⟩
    rw [hsucc]
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · rw [show polyline v 0 = ∅ by simp [polyline], empty_union]
      exact isArc_segment (hv.1 0 hn)
    refine (ih ⟨fun i hi => hv.1 i (by omega), fun i j hij hj => hv.2 i j hij (by omega)⟩ h0).union
      (isArc_segment (hv.1 n (by omega))) (Subset.antisymm ?_ ?_)
    · rintro x ⟨hx, hx'⟩
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
      exact (hv.2 i n hi (by omega) ⟨hx, hx'⟩).2
    · rintro x rfl
      exact ⟨mem_polyline h0 le_rfl, left_mem_segment ℝ _ _⟩

/-- A ray is not bounded. -/
theorem not_isBounded_ray {p u : ℝ × ℝ} (hu : u ≠ 0) :
    ¬ Bornology.IsBounded ((fun t : ℝ => p + t • u) '' Ioi 0) := by
  intro h
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨1, mem_Ioi.2 one_pos, rfl⟩)
  set t := (C + ‖p‖ + 1) / ‖u‖
  have ht : 0 < t := by positivity
  have h1 := hC _ ⟨t, ht, rfl⟩
  have h2 : ‖t • u‖ = C + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hu'.ne']
  have h3 : ‖t • u‖ ≤ ‖p + t • u‖ + ‖p‖ := by
    simpa using norm_sub_le (p + t • u) p
  linarith

/-- A frontier point of a convex body starts a ray outside it. -/
theorem exists_ray_outside {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {p : ℝ × ℝ}
    (hp : p ∈ frontier K) (hne : (interior K).Nonempty) :
    ∃ u : ℝ × ℝ, u ≠ 0 ∧ ∀ t > (0 : ℝ), p + t • u ∉ K := by
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hp.2
  obtain ⟨x, hx⟩ := hne
  have hle : ∀ y ∈ K, g y ≤ g p := by
    intro y hy
    have hy' : y ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior ⟨x, hx⟩]
      exact subset_closure hy
    exact closure_minimal (fun z hz => (hg z hz).le) (isClosed_le g.continuous continuous_const) hy'
  refine ⟨p - x, fun h => (hg x hx).ne (by rw [sub_eq_zero.1 h]), fun t ht hmem => ?_⟩
  have := hle _ hmem
  rw [map_add, map_smul, map_sub, smul_eq_mul] at this
  nlinarith [hg x hx]

/-- If a triangle at a vertex contains another vertex, the highest of them is seen from the
apex. -/
theorem exists_apex_chord (hv : IsSimplePolyline v n) {i : ℕ} (hi : i + 2 ≤ n)
    (T : EarFrame (v i) (v (i + 1)) (v (i + 2)))
    (hbad : ∃ m ≤ n, v m ∈ T.tri ∧ m ≠ i ∧ m ≠ i + 1 ∧ m ≠ i + 2) :
    ∃ w ≤ n, v w ∈ T.tri ∧ (w ≠ i ∧ w ≠ i + 1 ∧ w ≠ i + 2) ∧
      (0 < T.α (v w) ∧ 0 < T.β (v w)) ∧
      (∀ m ≤ n, v m ∈ T.tri → m ≠ i + 1 → T.height (v m) ≤ T.height (v w)) ∧
      ∀ z ∈ openSegment ℝ (v (i + 1)) (v w),
        z ∈ T.tri ∧ T.height (v w) < T.height z ∧ z ∉ polyline v n := by
  classical
  obtain ⟨ha1, hv1, hb1, ha2, hv2, hb2⟩ := T.coords
  obtain ⟨m, hm, hmT, hm'⟩ := hbad
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image ((Finset.range (n + 1)).filter
    fun m => v m ∈ T.tri ∧ m ≠ i ∧ m ≠ i + 1 ∧ m ≠ i + 2) (fun m => T.height (v m))
    ⟨m, by simp [hmT, hm', hm]⟩
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hw hmax
  obtain ⟨hwn, hwT, hw'⟩ := hw
  have hα : 0 < T.α (v w) := hwT.1.lt_of_ne fun h => by
    rcases hv.mem_edge hwn (show i + 1 < n by omega)
      (T.mem_right h.symm hwT.2.1 (by linarith [hwT.2.2])) with e | e <;> omega
  have hβ : 0 < T.β (v w) := hwT.2.1.lt_of_ne fun h => by
    rcases hv.mem_edge hwn (show i < n by omega)
      (T.mem_left h.symm hwT.1 (by linarith [hwT.2.2])) with e | e <;> omega
  have hwh : 0 ≤ T.height (v w) := by
    simp only [EarFrame.height]
    linarith [hwT.2.2]
  have hmax' : ∀ m ≤ n, v m ∈ T.tri → m ≠ i + 1 → T.height (v m) ≤ T.height (v w) := by
    intro m hm hmT hne
    by_cases h1 : m = i
    · subst h1
      simpa [EarFrame.height, ha1, ha2] using hwh
    by_cases h2 : m = i + 2
    · subst h2
      simpa [EarFrame.height, hb1, hb2] using hwh
    exact hmax m ⟨hm, hmT, h1, hne, h2⟩
  refine ⟨w, hwn, hwT, hw', ⟨hα, hβ⟩, hmax', fun z hz => ?_⟩
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  set z := lineMap (v (i + 1)) (v w) t
  have hzα : T.α z = t * T.α (v w) := by
    simp only [z, apply_lineMap, lineMap_apply_ring', hv1]
    ring
  have hzβ : T.β z = t * T.β (v w) := by
    simp only [z, apply_lineMap, lineMap_apply_ring', hv2]
    ring
  have hzT : z ∈ T.tri := by
    refine ⟨by rw [hzα]; positivity, by rw [hzβ]; positivity, ?_⟩
    rw [hzα, hzβ]
    nlinarith [hwT.2.2]
  have hzh : T.height (v w) < T.height z := by
    simp only [EarFrame.height, hzα, hzβ]
    nlinarith
  refine ⟨hzT, hzh, fun hzp => ?_⟩
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzp
  rcases eq_or_ne k i with rfl | hki
  · rw [segment_eq_image_lineMap] at hzk
    obtain ⟨r, -, hr⟩ := hzk
    have h := congrArg T.β hr
    rw [apply_lineMap, ha2, hv2, lineMap_same_apply, hzβ] at h
    nlinarith
  rcases eq_or_ne k (i + 1) with rfl | hki'
  · rw [segment_eq_image_lineMap] at hzk
    obtain ⟨r, -, hr⟩ := hzk
    have h := congrArg T.α hr
    rw [apply_lineMap, hv1, show T.α (v (i + 1 + 1)) = 0 from hb1, lineMap_same_apply, hzα] at h
    nlinarith
  have hle : T.height z ≤ T.height (v w) := by
    refine T.le_of_mem_segment hwh (fun u hu hu' => ?_) (fun hT => ?_) (fun hT => ?_) hzk hzT
    · rcases hu' with hu' | hu'
      · rcases hv.eq_of_mem_edges hk (show i < n by omega) hki hu hu' with ⟨-, e⟩ | ⟨e, -⟩
        · exact Or.inl e
        · omega
      · rcases hv.eq_of_mem_edges hk (show i + 1 < n by omega) hki' hu hu' with ⟨e, -⟩ | ⟨e, e'⟩
        · omega
        · exact Or.inr (by rw [e', e])
    · exact hmax' k (by omega) hT hki'
    · exact hmax' (k + 1) (by omega) hT (by omega)
  linarith

/-- The highest other vertex in the triangle at an extreme corner of a loop does not come after
or before the loop. -/
theorem false_of_corner {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hv : IsSimplePolyline v n) (h0 : v 0 ∈ frontier K) (hn : v n ∈ frontier K)
    (hin : ∀ x ∈ polyline v n, x ≠ v 0 → x ≠ v n → x ∈ interior K) {j k i w : ℕ} (hj : j ≤ i)
    (hk : i + 2 ≤ k) (hkn : k ≤ n) (hchord : ∀ z ∈ openSegment ℝ (v j) (v k), z ∉ polyline v n)
    (T : EarFrame (v i) (v (i + 1)) (v (i + 2))) (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ)
    (hf : ∀ m, j ≤ m → m ≤ k → m ≠ i + 1 → f (v m) < f (v (i + 1))) (hw : w ≤ n)
    (hwjk : w < j ∨ k < w) (hwpos : 0 < T.α (v w) ∧ 0 < T.β (v w))
    (hmax : ∀ m ≤ n, v m ∈ T.tri → m ≠ i + 1 → T.height (v m) ≤ T.height (v w))
    (hwT : v w ∈ T.tri)
    (hfree : ∀ z ∈ openSegment ℝ (v (i + 1)) (v w),
      z ∈ T.tri ∧ T.height (v w) < T.height z ∧ z ∉ polyline v n) : False := by
  classical
  obtain ⟨ha1, hv1, hb1, ha2, hv2, hb2⟩ := T.coords
  have hjk : v j ≠ v k := fun h => by
    have := hv.eq_of_apply_eq (by omega) hkn h
    omega
  have hends : ∀ u ∈ segment ℝ (v j) (v k), u ∈ polyline v n → u = v j ∨ u = v k := by
    intro u hu hup
    by_contra hne
    push Not at hne
    exact hchord u (mem_openSegment_of_ne_left_right hne.1.symm hne.2.symm hu) hup
  set A := polyline (fun m => v (j + m)) (k - j) with hA
  have hedgeA : ∀ u ∈ A, ∃ l, j ≤ l ∧ l < k ∧ u ∈ segment ℝ (v l) (v (l + 1)) := fun u hu => by
    obtain ⟨m, hm, hum⟩ := mem_iUnion₂.1 hu
    exact ⟨j + m, by omega, by omega, hum⟩
  have hAsub : A ⊆ polyline v n := fun u hu => by
    obtain ⟨l, -, hl, hul⟩ := hedgeA u hu
    exact segment_subset_polyline (by omega) hul
  have hedge : ∀ l, j ≤ l → l < k → segment ℝ (v l) (v (l + 1)) ⊆ A := fun l h1 h2 => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact segment_subset_polyline (v := fun m => v (j + m)) (by omega)
  -- the loop
  set J := A ∪ segment ℝ (v j) (v k) with hJ
  have hAarc : IsArc A (v j) (v k) := by
    have h := isArc_polyline (hv.shift (show j + (k - j) ≤ n by omega)) (by omega)
    simpa [show j + (k - j) = k by omega] using h
  have hJc : IsJordanCurve J := by
    refine hAarc.isJordanCurve_union (isArc_segment hjk).symm (Subset.antisymm ?_ ?_)
    · rintro u ⟨hu, hu'⟩
      exact hends u hu' (hAsub hu)
    · rintro u (rfl | rfl)
      · exact ⟨hAarc.left_mem, left_mem_segment ℝ _ _⟩
      · exact ⟨hAarc.right_mem, right_mem_segment ℝ _ _⟩
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  have hJ' : IsJordanCurve (e '' J) := by
    obtain ⟨γ, hγ, hinj, hr⟩ := hJc
    exact ⟨e ∘ γ, e.continuous.comp hγ, e.injective.comp hinj, by rw [range_comp, hr]⟩
  set I := e ⁻¹' inside (e '' J) with hI
  set O := e ⁻¹' outside (e '' J) with hO
  have hIO : Disjoint I O := (disjoint_inside_outside _).preimage e
  have hconn : ∀ S : Set (ℝ × ℝ), IsPreconnected S → Disjoint S J →
      ((∃ x ∈ S, x ∈ I) → S ⊆ I) ∧ ((∃ x ∈ S, x ∈ O) → S ⊆ O) := fun S hS hd => by
    have hS' : IsPreconnected (e '' S) := hS.image e e.continuous.continuousOn
    have hd' : Disjoint (e '' S) (e '' J) := (disjoint_image_iff e.injective).2 hd
    exact ⟨fun ⟨x, hx, hxI⟩ y hy =>
        subset_inside_of_isPreconnected hS' hd' (mem_image_of_mem e hx) hxI
          (mem_image_of_mem e hy),
      fun ⟨x, hx, hxO⟩ y hy =>
        subset_outside_of_isPreconnected hS' hd' (mem_image_of_mem e hx) hxO
          (mem_image_of_mem e hy)⟩
  have hunb : ∀ S : Set (ℝ × ℝ), IsPreconnected S → Disjoint S J → ¬ Bornology.IsBounded S →
      S ⊆ O := by
    intro S hS hd hb
    obtain ⟨x, hx⟩ : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with rfl | h
      · exact absurd Bornology.isBounded_empty hb
      · exact h
    rcases mem_inside_or_mem_outside (K := e '' J) (a := e x)
      fun h => hd.notMem_of_mem_left hx (e.injective.mem_set_image.1 h) with h | h
    · refine absurd ?_ hb
      have h1 : Bornology.IsBounded (e '' S) :=
        (isBounded_inside hJ'.isCompact).subset (image_subset_iff.2 ((hconn S hS hd).1 ⟨x, hx, h⟩))
      have h2 := Complex.equivRealProdCLM.toContinuousLinearMap.lipschitz.isBounded_image h1
      rwa [show Complex.equivRealProdCLM.toContinuousLinearMap '' (e '' S) = S by
        ext y; simp [e]] at h2
    · exact (hconn S hS hd).2 ⟨x, hx, h⟩
  -- the loop is below the corner
  have hJf : ∀ u ∈ J, f u ≤ f (v (i + 1)) := by
    have key : ∀ p q, f p ≤ f (v (i + 1)) → f q ≤ f (v (i + 1)) → ∀ u ∈ segment ℝ p q,
        f u ≤ f (v (i + 1)) := by
      intro p q hp hq u hu
      rw [segment_eq_image_lineMap] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      rw [apply_lineMap, lineMap_apply_ring']
      nlinarith [hr.1, hr.2]
    have hle : ∀ m, j ≤ m → m ≤ k → f (v m) ≤ f (v (i + 1)) := fun m h1 h2 => by
      rcases eq_or_ne m (i + 1) with rfl | h
      · exact le_rfl
      · exact (hf m h1 h2 h).le
    rintro u (hu | hu)
    · obtain ⟨l, h1, h2, hul⟩ := hedgeA u hu
      exact key _ _ (hle l h1 h2.le) (hle (l + 1) (by omega) (by omega)) u hul
    · exact key _ _ (hle j le_rfl (by omega)) (hle k (by omega) le_rfl) u hu
  have hfa := hf i hj (by omega) (by omega)
  have hfb := hf (i + 2) (by omega) hk (by omega)
  have hH : {x | f (v (i + 1)) < f x} ⊆ O := by
    refine hunb _ (((convex_Ioi (f (v (i + 1)))).affine_preimage f).isPreconnected)
      (disjoint_left.2 fun x hx hxJ => (not_le.2 hx) (hJf x hxJ)) fun hb => ?_
    refine not_isBounded_ray (p := v (i + 1)) (u := v (i + 1) - v i) (fun h => ?_) (hb.subset ?_)
    · rw [sub_eq_zero.1 h] at hfa
      exact hfa.false
    rintro _ ⟨r, hr, rfl⟩
    show f (v (i + 1)) < f (v (i + 1) + r • (v (i + 1) - v i))
    rw [show v (i + 1) + r • (v (i + 1) - v i) = lineMap (v i) (v (i + 1)) (1 + r) by
      rw [lineMap_apply_module']
      module, apply_lineMap, lineMap_apply_ring']
    nlinarith [show (0 : ℝ) < r from hr]
  -- the other pieces of the loop are away from the corner
  set R := (⋃ l ∈ {l ∈ Finset.Ico j k | l ≠ i ∧ l ≠ i + 1}, segment ℝ (v l) (v (l + 1))) ∪
    segment ℝ (v j) (v k) with hR
  have hRc : IsClosed R := by
    have hseg : ∀ p q : ℝ × ℝ, IsClosed (segment ℝ p q) := fun p q => by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image lineMap_continuous).isClosed
    exact (Finset.finite_toSet _ |>.isClosed_biUnion fun l _ => hseg _ _).union (hseg _ _)
  have hvR : v (i + 1) ∉ R := by
    rintro (h | h)
    · obtain ⟨l, hl, hvl⟩ := mem_iUnion₂.1 h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hl
      rcases hv.mem_edge (show i + 1 ≤ n by omega) (show l < n by omega) hvl with e | e <;> omega
    · rcases hends _ h (mem_polyline (by omega) (by omega)) with e | e <;>
        have := hv.eq_of_apply_eq (show i + 1 ≤ n by omega) (by omega) e <;> omega
  have hJR : ∀ u ∈ J, u ∈ R ∨ T.β u = 0 ∧ 0 ≤ T.α u ∨ T.α u = 0 ∧ 0 ≤ T.β u := by
    rintro u (hu | hu)
    · obtain ⟨l, h1, h2, hul⟩ := hedgeA u hu
      rcases eq_or_ne l i with rfl | hl
      · rw [segment_eq_image_lineMap] at hul
        obtain ⟨r, hr, rfl⟩ := hul
        refine Or.inr (Or.inl ⟨?_, ?_⟩) <;>
          simp only [apply_lineMap, lineMap_apply_ring', ha1, ha2, hv1, hv2] <;>
          linarith [hr.2]
      rcases eq_or_ne l (i + 1) with rfl | hl'
      · rw [segment_eq_image_lineMap] at hul
        obtain ⟨r, hr, rfl⟩ := hul
        refine Or.inr (Or.inr ⟨?_, ?_⟩) <;>
          simp only [apply_lineMap, lineMap_apply_ring', show T.α (v (i + 1 + 1)) = 0 from hb1,
            show T.β (v (i + 1 + 1)) = 1 from hb2, hv1, hv2] <;> linarith [hr.1]
      refine Or.inl (Or.inl (mem_iUnion₂.2 ⟨l, ?_, hul⟩))
      simp [hl, hl', h1, h2]
    · exact Or.inl (Or.inr hu)
  have hαc : Continuous T.α := T.α.continuous_of_finiteDimensional
  have hβc : Continuous T.β := T.β.continuous_of_finiteDimensional
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    ((hRc.isOpen_compl.inter (isOpen_lt hαc continuous_const)).inter
      (isOpen_lt hβc continuous_const)) (v (i + 1))
    (show v (i + 1) ∈ (Rᶜ ∩ {x | T.α x < 1}) ∩ {x | T.β x < 1} by simp [hvR, hv1, hv2])
  set B := Metric.ball (v (i + 1)) r with hB
  -- small steps from the corner
  have hsmall : ∀ u, ∀ᶠ t in 𝓝[>] (0 : ℝ), lineMap (v (i + 1)) u t ∈ B := fun u =>
    nhdsWithin_le_nhds ((Metric.isOpen_ball.preimage lineMap_continuous).eventually_mem
      (show lineMap (v (i + 1)) u (0 : ℝ) ∈ B by simp [hB, hr]))
  -- beside the sector the points are outside
  set q := (3 : ℝ) • v (i + 1) - v i - v (i + 2) with hq
  have hq' : T.α q = -1 ∧ T.β q = -1 ∧ f (v (i + 1)) < f q := by
    have hval : ∀ g : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
        g q = 3 * g (v (i + 1)) - g (v i) - g (v (i + 2)) := fun g => by
      have hd : ∀ x, g x = g.linear x + g 0 := fun x => congrFun g.decomp x
      rw [hd q, hd (v (i + 1)), hd (v i), hd (v (i + 2)), hq, map_sub, map_sub, map_smul,
        smul_eq_mul]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hval, ha1, hv1, hb1]; norm_num
    · rw [hval, ha2, hv2, hb2]; norm_num
    · rw [hval]; linarith
  have hbeside : ∀ g : (ℝ × ℝ) →ᵃ[ℝ] ℝ, (g = T.α ∨ g = T.β) →
      ∀ x ∈ B, g x < 0 → x ∈ O := by
    intro g hg x hx hgx
    have hconv : Convex ℝ (B ∩ g ⁻¹' Iio 0) :=
      (convex_ball _ _).inter ((convex_Iio 0).affine_preimage g)
    have hd : Disjoint (B ∩ g ⁻¹' Iio 0) J := disjoint_left.2 fun u ⟨huB, hug⟩ huJ => by
      have hug : g u < 0 := hug
      rcases hJR u huJ with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hball huB).1.1 h
      all_goals rcases hg with rfl | rfl <;> linarith
    refine (hconn _ hconv.isPreconnected hd).2 ?_ ⟨hx, hgx⟩
    obtain ⟨t, htB, ht⟩ := ((hsmall q).and self_mem_nhdsWithin).exists
    replace ht : (0 : ℝ) < t := ht
    refine ⟨_, ⟨htB, ?_⟩, hH ?_⟩
    · show g (lineMap (v (i + 1)) q t) < 0
      rw [apply_lineMap, lineMap_apply_ring']
      rcases hg with rfl | rfl
      · rw [hv1, hq'.1]; linarith
      · rw [hv2, hq'.2.1]; linarith
    · show f (v (i + 1)) < f (lineMap (v (i + 1)) q t)
      rw [apply_lineMap, lineMap_apply_ring']
      nlinarith [hq'.2.2]
  -- inside near the corner is in the sector
  have hsector : ∀ x ∈ B, x ∈ I → 0 < T.α x ∧ 0 < T.β x := by
    intro x hxB hxI
    have hα : 0 ≤ T.α x := not_lt.1 fun h =>
      hIO.le_bot ⟨hxI, hbeside _ (Or.inl rfl) x hxB h⟩
    have hβ : 0 ≤ T.β x := not_lt.1 fun h =>
      hIO.le_bot ⟨hxI, hbeside _ (Or.inr rfl) x hxB h⟩
    have hxJ : x ∉ J := fun h => inside_subset_compl hxI (mem_image_of_mem e h)
    refine ⟨hα.lt_of_ne fun h => hxJ (Or.inl (hedge (i + 1) (by omega) (by omega) ?_)),
      hβ.lt_of_ne fun h => hxJ (Or.inl (hedge i hj (by omega) ?_))⟩
    · exact T.mem_right h.symm hβ (hball hxB).2.le
    · exact T.mem_left h.symm hα (hball hxB).1.2.le
  obtain ⟨z, hzB, hzI⟩ : ∃ z ∈ B, z ∈ I := by
    have hmem : e (v (i + 1)) ∈ closure (inside (e '' J)) := by
      refine frontier_subset_closure ?_
      rw [hJ'.frontier_inside]
      exact mem_image_of_mem e (Or.inl (hedge i hj (by omega) (right_mem_segment ℝ _ _)))
    rw [← mem_preimage, e.preimage_closure] at hmem
    obtain ⟨z, hz, hzI⟩ := mem_closure_iff.1 hmem B Metric.isOpen_ball (Metric.mem_ball_self hr)
    exact ⟨z, hz, hzI⟩
  have hP : B ∩ (T.α ⁻¹' Ioi 0 ∩ T.β ⁻¹' Ioi 0) ⊆ I := by
    refine (hconn _ ?_ ?_).1 ⟨z, ⟨hzB, hsector z hzB hzI⟩, hzI⟩
    · exact ((convex_ball _ _).inter (((convex_Ioi 0).affine_preimage T.α).inter
        ((convex_Ioi 0).affine_preimage T.β))).isPreconnected
    · refine disjoint_left.2 fun u ⟨huB, hu1, hu2⟩ huJ => ?_
      have hu1 : 0 < T.α u := hu1
      have hu2 : 0 < T.β u := hu2
      rcases hJR u huJ with h | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (hball huB).1.1 h
      all_goals linarith
  -- so the other vertex is inside
  have hwI : v w ∈ I := by
    have hd : Disjoint (lineMap (v (i + 1)) (v w) '' Ioc (0 : ℝ) 1) J := by
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ huJ
      rcases ht1.eq_or_lt with rfl | ht1
      · rw [lineMap_apply_one] at huJ
        rcases huJ with h | h
        · obtain ⟨l, h1, h2, hl⟩ := hedgeA _ h
          rcases hv.mem_edge hw (show l < n by omega) hl with e | e <;> omega
        · rcases hends _ h (mem_polyline (by omega) hw) with e | e <;>
            have := hv.eq_of_apply_eq hw (by omega) e <;> omega
      obtain ⟨hzT, hzh, hzp⟩ := hfree (lineMap (v (i + 1)) (v w) t)
        (by rw [openSegment_eq_image_lineMap]; exact mem_image_of_mem _ ⟨ht0, ht1⟩)
      rcases huJ with h | h
      · exact hzp (hAsub h)
      refine (not_le.2 hzh) (T.le_of_mem_segment ?_ (fun u hu hu' => ?_)
        (fun hT => hmax j (by omega) hT (by omega)) (fun hT => hmax k hkn hT (by omega)) h hzT)
      · simp only [EarFrame.height]
        linarith [hwT.2.2]
      have hup : u ∈ polyline v n := hu'.elim
        (fun h => segment_subset_polyline (by omega) h)
        (fun h => segment_subset_polyline (show i + 1 < n by omega) h)
      rcases hends u hu hup with rfl | rfl
      · rcases hu' with h | h
        · rcases hv.mem_edge (show j ≤ n by omega) (show i < n by omega) h with e | e
          · exact Or.inl (congrArg v e)
          · omega
        · rcases hv.mem_edge (show j ≤ n by omega) (show i + 1 < n by omega) h with e | e <;> omega
      · rcases hu' with h | h
        · rcases hv.mem_edge hkn (show i < n by omega) h with e | e <;> omega
        · rcases hv.mem_edge hkn (show i + 1 < n by omega) h with e | e
          · omega
          · exact Or.inr (congrArg v e)
    obtain ⟨t, ⟨htB, ht1⟩, ht0⟩ := (((hsmall (v w)).and
      (nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one))).and self_mem_nhdsWithin).exists
    replace ht0 : (0 : ℝ) < t := ht0
    refine (hconn _ (isPreconnected_Ioc.image _ lineMap_continuous.continuousOn) hd).1
      ⟨_, mem_image_of_mem _ ⟨ht0, le_of_lt ht1⟩, hP ⟨htB, ?_, ?_⟩⟩
      ⟨1, ⟨one_pos, le_rfl⟩, lineMap_apply_one _ _⟩
    · show 0 < T.α (lineMap (v (i + 1)) (v w) t)
      rw [apply_lineMap, lineMap_apply_ring', hv1]
      nlinarith [hwpos.1]
    · show 0 < T.β (lineMap (v (i + 1)) (v w) t)
      rw [apply_lineMap, lineMap_apply_ring', hv2]
      nlinarith [hwpos.2]
  -- and outside, being joined to an end
  have hJK : J ⊆ K := by
    have hpK : polyline v n ⊆ K := fun x hx => by
      by_cases h : x = v 0 ∨ x = v n
      · rcases h with rfl | rfl <;> [exact hKc.frontier_subset h0; exact hKc.frontier_subset hn]
      · push Not at h
        exact interior_subset (hin x hx h.1 h.2)
    exact union_subset (hAsub.trans hpK) (hK.segment_subset
      (hpK (mem_polyline (by omega) (by omega))) (hpK (mem_polyline (by omega) hkn)))
  have hoff : ∀ l < n, (l + 1 < j ∨ k < l) →
      Disjoint (segment ℝ (v l) (v (l + 1))) J := by
    intro l hl hlo
    refine disjoint_left.2 fun u hu huJ => ?_
    rcases huJ with h | h
    · obtain ⟨l', h1, h2, hl'⟩ := hedgeA u h
      rcases hv.eq_of_mem_edges hl (show l' < n by omega) (by omega) hu hl' with ⟨e, -⟩ | ⟨e, -⟩
        <;> omega
    · rcases hends u h (segment_subset_polyline hl hu) with rfl | rfl <;>
        rcases hv.mem_edge (by omega) hl hu with e | e <;> omega
  have hend : ∀ p, p ≤ n → (p < j ∨ k < p) → v p ∈ frontier K → v p ∈ O := by
    intro p hp hpjk hpf
    have hint : (interior K).Nonempty :=
      ⟨v (i + 1), hin _ (mem_polyline (by omega) (by omega))
        (fun h => by have := hv.eq_of_apply_eq (by omega) (Nat.zero_le n) h; omega)
        (fun h => by have := hv.eq_of_apply_eq (by omega) le_rfl h; omega)⟩
    obtain ⟨u, hu, hout⟩ := exists_ray_outside hK hpf hint
    refine hunb ((fun t : ℝ => v p + t • u) '' Ici 0) ?_ ?_ ?_ ⟨0, mem_Ici.2 le_rfl, by simp⟩
    · exact isPreconnected_Ici.image _ (by fun_prop)
    · refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ hJ'
      rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht'
      · simp only [zero_smul, add_zero] at hJ'
        rcases hJ' with h | h
        · obtain ⟨l, h1, h2, hl⟩ := hedgeA _ h
          rcases hv.mem_edge hp (show l < n by omega) hl with e | e <;> omega
        · rcases hends _ h (mem_polyline (by omega) hp) with e | e <;>
            have := hv.eq_of_apply_eq hp (by omega) e <;> omega
      · exact hout t ht' (hJK hJ')
    · exact fun h => not_isBounded_ray hu (h.subset (image_mono Ioi_subset_Ici_self))
  refine hIO.le_bot ⟨hwI, ?_⟩
  rcases hwjk with h | h
  · have key : ∀ m, m ≤ w → v m ∈ O := by
      intro m
      induction m with
      | zero => exact fun _ => hend 0 (by omega) (Or.inl (by omega)) h0
      | succ m ih =>
        intro hm
        exact (hconn _ (convex_segment _ _).isPreconnected
          (hoff m (by omega) (Or.inl (by omega)))).2
          ⟨_, left_mem_segment ℝ _ _, ih (by omega)⟩ (right_mem_segment ℝ _ _)
    exact key w le_rfl
  · have key : ∀ d m, m + d = n → k < m → v m ∈ O := by
      intro d
      induction d with
      | zero =>
        intro m hm hkm
        obtain rfl : m = n := by omega
        exact hend m le_rfl (Or.inr hkm) hn
      | succ d ih =>
        intro m hm hkm
        exact (hconn _ (convex_segment _ _).isPreconnected (hoff m (by omega) (Or.inr hkm))).2
          ⟨_, right_mem_segment ℝ _ _, ih (m + 1) (by omega) (by omega)⟩ (left_mem_segment ℝ _ _)
    exact key (n - w) w (by omega) h

/-- A simple polygonal arc across a convex set, with bends at all inner vertices, has a vertex
whose triangle with the neighbours contains no other vertex. -/
theorem exists_ear {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hv : IsSimplePolyline v n) (h0 : v 0 ∈ frontier K) (hn : v n ∈ frontier K)
    (hin : ∀ x ∈ polyline v n, x ≠ v 0 → x ≠ v n → x ∈ interior K) (hn2 : 2 ≤ n)
    (hbend : ∀ i, i + 2 ≤ n → planeCross (v i - v (i + 1)) (v (i + 2) - v (i + 1)) ≠ 0) :
    ∃ i, i + 2 ≤ n ∧ ∃ T : EarFrame (v i) (v (i + 1)) (v (i + 2)),
      ∀ m ≤ n, v m ∈ T.tri → m = i ∨ m = i + 1 ∨ m = i + 2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsee : ∀ i, i + 2 ≤ n → ∃ T : EarFrame (v i) (v (i + 1)) (v (i + 2)),
      ∃ m ≤ n, v m ∈ T.tri ∧ m ≠ i ∧ m ≠ i + 1 ∧ m ≠ i + 2 := fun i hi => by
    obtain ⟨T⟩ := exists_earFrame (hbend i hi)
    obtain ⟨m, hm, hmT, hne⟩ := hcon i hi T
    exact ⟨T, m, hm, hmT, hne⟩
  let P : ℕ → Prop := fun d => ∃ j, j + d ≤ n ∧ 2 ≤ d ∧
    ∀ z ∈ openSegment ℝ (v j) (v (j + d)), z ∉ polyline v n
  have hP : ∃ d, P d := by
    obtain ⟨T, hbad⟩ := hsee 0 hn2
    obtain ⟨w, hw, -, ⟨hw0, hw1, hw2⟩, -, -, hfree⟩ := exists_apex_chord hv hn2 T hbad
    refine ⟨w - 1, 1, by omega, by omega, fun z hz => (hfree z ?_).2.2⟩
    rwa [show 1 + (w - 1) = w by omega] at hz
  obtain ⟨j, hjn, hd2, hchord⟩ := Nat.find_spec hP
  set d := Nat.find hP with hd
  have hjk : v j ≠ v (j + d) := fun h => by
    have := hv.eq_of_apply_eq (by omega) hjn h
    omega
  set δ := v (j + d) - v j with hδ
  -- height over the chord and position along it
  let g : ℕ → ℝ := fun m => planeCross δ (v m - v j)
  obtain ⟨m₀, hm₀, hgm⟩ : ∃ m, (j < m ∧ m < j + d) ∧ g m ≠ 0 := by
    by_contra hflat
    push Not at hflat
    have h1 : g (j + 1) = 0 := hflat (j + 1) ⟨by omega, by omega⟩
    have h2 : g (j + 2) = 0 := by
      rcases (show j + 2 ≤ j + d by omega).eq_or_lt with h | h
      · simp [g, h, δ, planeCross, mul_comm]
      · exact hflat (j + 2) ⟨by omega, h⟩
    refine hbend j (by omega) ?_
    have hne : δ.1 ≠ 0 ∨ δ.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hjk (sub_eq_zero.1 (show δ = 0 from Prod.ext h.1 h.2)).symm
    simp only [g, planeCross, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
    rcases hne with h | h <;> refine (mul_eq_zero.1 ?_).resolve_left h
    · linear_combination ((v (j + 1)).1 - (v j).1) * (-h2) + ((v (j + 2)).1 - (v j).1) * h1
    · linear_combination ((v (j + 1)).2 - (v j).2) * (-h2) + ((v (j + 2)).2 - (v j).2) * h1
  let g' : ℕ → ℝ := fun m => g m₀ * g m
  let s : ℕ → ℝ := fun m => δ.1 * ((v m).1 - (v j).1) + δ.2 * ((v m).2 - (v j).2)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.Icc j (j + d))
    (fun m => toLex (g' m, s m)) ⟨j, by simp⟩
  rw [Finset.mem_Icc] at hi₀
  have hpos : 0 < g' i₀ := by
    have h := Prod.Lex.le_iff.1 (hmax m₀ (by rw [Finset.mem_Icc]; omega))
    have hm : 0 < g' m₀ := mul_self_pos.2 hgm
    simp only [ofLex_toLex] at h
    rcases h with h | ⟨h, -⟩ <;> linarith
  have hg0 : g' j = 0 ∧ g' (j + d) = 0 := by simp [g', g, δ, planeCross, mul_comm]
  have hij : j < i₀ ∧ i₀ < j + d := by
    refine ⟨hi₀.1.lt_of_ne fun h => ?_, hi₀.2.lt_of_ne fun h => ?_⟩
    · rw [← h, hg0.1] at hpos; exact lt_irrefl _ hpos
    · rw [h, hg0.2] at hpos; exact lt_irrefl _ hpos
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℝ, (∀ m ∈ Finset.Icc j (j + d), m ≠ i₀ →
      g' m + η * s m < g' i₀ + η * s i₀) ∧ 0 < η := by
    refine (Filter.Eventually.and (f := 𝓝[>] (0 : ℝ)) ((Finset.eventually_all _).2 fun m hm => ?_)
      self_mem_nhdsWithin).exists
    by_cases hne : m = i₀
    · exact Eventually.of_forall fun _ h => absurd hne h
    have h := Prod.Lex.le_iff.1 (hmax m hm)
    simp only [ofLex_toLex] at h
    rcases h with h | ⟨h1, h2⟩
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt
        (by fun_prop : Continuous fun η : ℝ => g' m + η * s m)
        (by fun_prop : Continuous fun η : ℝ => g' i₀ + η * s i₀)).eventually_mem
        (show g' m + 0 * s m < g' i₀ + 0 * s i₀ by simpa using h))] with η hη _
      exact hη
    · have h3 : s m < s i₀ := h2.lt_of_ne fun e => by
        rw [Finset.mem_Icc] at hm
        refine hne (hv.eq_of_apply_eq (by omega) (by omega) ?_)
        have e1 : g m = g i₀ := mul_left_cancel₀ hgm h1
        simp only [g, s, planeCross, Prod.fst_sub, Prod.snd_sub] at e1 e
        have hsq : 0 < δ.1 * δ.1 + δ.2 * δ.2 := by
          rcases (add_nonneg (mul_self_nonneg δ.1) (mul_self_nonneg δ.2)).eq_or_lt with h | h
          · obtain ⟨h1, h2⟩ := (mul_self_add_mul_self_eq_zero).1 h.symm
            exact absurd (sub_eq_zero.1 (show δ = 0 from Prod.ext h1 h2)).symm hjk
          · exact h
        ext <;> refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hsq.ne')
        · linear_combination δ.1 * e - δ.2 * e1
        · linear_combination δ.2 * e + δ.1 * e1
      filter_upwards [self_mem_nhdsWithin] with η hη _
      rw [h1]
      nlinarith [show (0 : ℝ) < η from hη]
  obtain ⟨i, rfl⟩ : ∃ i, i₀ = i + 1 := ⟨i₀ - 1, by omega⟩
  obtain ⟨T, hbad⟩ := hsee i (by omega)
  obtain ⟨w, hwn, hwT, ⟨hw0, hw1, hw2⟩, hwpos, hwmax, hfree⟩ :=
    exists_apex_chord hv (by omega) T hbad
  by_cases hwjk : w < j ∨ j + d < w
  · let f : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
      ((g m₀ * -δ.2 + η * δ.1) • LinearMap.fst ℝ ℝ ℝ +
        (g m₀ * δ.1 + η * δ.2) • LinearMap.snd ℝ ℝ ℝ).toAffineMap
    have hfv : ∀ m, f (v m) = g' m + η * s m +
        ((g m₀ * -δ.2 + η * δ.1) * (v j).1 + (g m₀ * δ.1 + η * δ.2) * (v j).2) := fun m => by
      simp [f, g', g, s, planeCross]
      ring
    exact false_of_corner hK hKc hv h0 hn hin (show j ≤ i by omega) (show i + 2 ≤ j + d by omega)
      hjn hchord T f (fun m h1 h2 h3 => by
        rw [hfv, hfv]
        linarith [hη m (Finset.mem_Icc.2 ⟨h1, h2⟩) h3]) hwn hwjk hwpos hwmax hwT hfree
  · push Not at hwjk
    rcases Nat.lt_or_ge w (i + 1) with h | h
    · refine Nat.find_min hP (show i + 1 - w < d by omega)
        ⟨w, by omega, by omega, fun z hz => ?_⟩
      rw [show w + (i + 1 - w) = i + 1 by omega, openSegment_symm] at hz
      exact (hfree z hz).2.2
    · refine Nat.find_min hP (show w - (i + 1) < d by omega)
        ⟨i + 1, by omega, by omega, fun z hz => ?_⟩
      rw [show i + 1 + (w - (i + 1)) = w by omega] at hz
      exact (hfree z hz).2.2

end FloerLinks.SameLink
