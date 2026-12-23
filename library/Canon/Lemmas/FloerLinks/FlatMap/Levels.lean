/-
Flat maps of steps whose levels are sections of a height over the polygon.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Knee
import Canon.Lemmas.FloerLinks.FlatMap.Maps

/-!
# Flat maps with Morse levels

The flat map of a step round a polygon is also that of a piece over whose segments the walls reach
up to, and down to, a height that is affine on them and on the fan of the polygon, with prescribed
values at the corners.  So its levels need contain no face of the polygon.

* `FloerLinks.discSupport`, `FloerLinks.fanRegion`, `FloerLinks.levelSupport`: the piece.
* `FloerLinks.support_eq_closure`: a piece is the closure of its part over the interior.
* `FloerLinks.IsFlatStep.exists_isFlatMap_levels`: the flat map.
-/

namespace FloerLinks

open GlFoam GlFoam.Triangulation FoamCat Set Filter
open scoped Topology

/-- The points of the segments of a diagram in a set. -/
def discSupport (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ s ∈ discSegments D U, segment ℝ s.1 s.2

/-- The triangles of the fan of a polygon about a point. -/
def fanRegion {n : ℕ} [NeZero n] (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋃ j, convexHull ℝ (range ![P j, P (j + 1), C])

/-- Walls over `S` up to the height `f`, over `S'` from there on, and the graph of `f` over `Q`. -/
def levelSupport (S S' Q : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Set Space :=
  {x | x.1 ∈ S ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1} ∪ {x | x.1 ∈ S' ∧ f x.1 ≤ x.2 ∧ x.2 ≤ 1} ∪
    {x | x.1 ∈ Q ∧ x.2 = f x.1}

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- **A piece is the closure of its part over the interior of the disc.** -/
theorem support_eq_closure {W : FoamBetween Γ Γ'} (hU : StrictConvex ℝ U)
    (hW : IsWallsOutside U W) {T : LocalTerm N} (hT : T.pieces = localPieces U W) :
    T.support = closure (foamSupport W ∩ interior U ×ˢ univ) := by
  classical
  let K : Set Space := ⋃ t ∈ {t | ∀ i, (W.vertex t i).1 ∈ U},
    convexHull ℝ (range (W.vertex t))
  have hK : T.support = K := by
    ext x
    simp only [LocalTerm.support, hT, K, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨t, r, hall, hp, -⟩, hx⟩
      refine ⟨t, hall, convexHull_mono ?_ hx⟩
      rw [hp]
      exact range_subset_iff.2 fun i => ⟨_, rfl⟩
    · rintro ⟨t, hall, hx⟩
      exact ⟨(fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)),
        ⟨t, 0, hall, rfl, rfl⟩, by simpa using hx⟩
  rw [hK]
  refine Subset.antisymm (iUnion₂_subset fun t hall x hx => ?_) (closure_minimal ?_ ?_)
  · have hv : AffineIndependent ℝ (W.vertex t) := W.embedded.2.1 t
    have hne : ∃ k l, (W.vertex t k).1 ≠ (W.vertex t l).1 := by
      by_contra hcon
      simp only [not_exists, ne_eq, not_not] at hcon
      let z : Fin 3 → ℝ := fun k => (W.vertex t k).2
      have h0 := hv.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := ![z 1 - z 2, z 2 - z 0, z 0 - z 1])
        (by simp [Fin.sum_univ_three]) (by
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_sum, Prod.smul_fst, hcon _ 0, ← Finset.sum_smul]
            simp [Fin.sum_univ_three]
          · simp [Fin.sum_univ_three, z]; ring)
      have e₂ : z 0 = z 1 := by simpa [sub_eq_zero] using h0 2 (Finset.mem_univ _)
      exact absurd (hv.injective (Prod.ext (hcon 0 1) e₂)) (by decide)
    obtain ⟨k, l, hkl⟩ := hne
    have hmid : (1 / 2 : ℝ) • (W.vertex t k).1 + (1 / 2 : ℝ) • (W.vertex t l).1 ∈ interior U :=
      hU (hall k) (hall l) hkl (by norm_num) (by norm_num) (by norm_num)
    set v : Space := (1 / 2 : ℝ) • W.vertex t k + (1 / 2 : ℝ) • W.vertex t l
    have hvm : v ∈ convexHull ℝ (range (W.vertex t)) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ (range (W.vertex t)) ⟨k, rfl⟩)
        (subset_convexHull ℝ (range (W.vertex t)) ⟨l, rfl⟩)
        (by norm_num) (by norm_num) (by norm_num)
    have hxU : x.1 ∈ U := by
      obtain ⟨w, h₀, h₁, rfl⟩ := mem_convexHull_range_iff.1 hx
      simpa [Prod.fst_sum] using hU.convex.sum_mem (fun i _ => h₀ i) h₁ fun i _ => hall i
    refine mem_closure_of_tendsto (f := AffineMap.lineMap x v) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using (AffineMap.lineMap_continuous (p := x) (q := v)).tendsto (0 : ℝ)
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    refine ⟨mem_iUnion.2 ⟨t, (convex_convexHull ℝ _).lineMap_mem hx hvm ⟨hu.1.le, hu.2⟩⟩, ?_,
      mem_univ _⟩
    rw [AffineMap.lineMap_apply_module, add_comm]
    exact hU.convex.combo_interior_self_mem_interior hmid hxU hu.1 (by linarith [hu.2])
      (by ring)
  · rintro x ⟨hx, hx', -⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 hx
    refine mem_iUnion₂.2 ⟨t, fun i => by_contra fun hi => ?_, ht⟩
    exact (hW.subset_walls t ⟨i, hi⟩ ht).1.2 hx'
  · exact (toFinite _).isClosed_biUnion fun t _ => ((finite_range _).isClosed_convexHull ℝ)

section Support

variable {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {m : ℕ} {M : FoamBetween Γ Γ'}

/-- The points of a polygon step between two products. -/
theorem foamSupport_threeStorey (hM : IsPolygonShaped M P C m) :
    foamSupport (threeStorey M) =
      levelSupport (webSupport Γ) (webSupport Γ') (fanRegion P C) fun _ => 5 / 8 := by
  obtain ⟨φ, hφ⟩ := hM.exists_numbering
  have hsupp : foamSupport M = webSupport Γ ×ˢ Icc (0 : ℝ) (1 / 2) ∪
      webSupport Γ' ×ˢ Icc (1 / 2 : ℝ) 1 ∪ fanRegion P C ×ˢ {1 / 2} := by
    have hm : ∀ j, convexHull ℝ (range (polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j))) =
        convexHull ℝ (range ![P j, P (j + 1), C]) ×ˢ {1 / 2} := fun j => by
      rw [polygonVertex_membrane, show range ![(P j, (1 / 2 : ℝ)), (P (j + 1), 1 / 2), (C, 1 / 2)] =
        range ![P j, P (j + 1), C] ×ˢ {(1 / 2 : ℝ)} by
          ext ⟨q, z⟩; simp [Prod.ext_iff]; tauto, convexHull_prod, convexHull_singleton]
    ext ⟨q, z⟩
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := mem_iUnion.1 hx
      obtain ⟨t, rfl⟩ := φ.surjective t
      rw [(hφ t).1] at ht
      rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
      · rw [polygonVertex_lower] at ht
        obtain ⟨h₁, h₂⟩ := wall_proj ht
        exact Or.inl (Or.inl ⟨mem_iUnion.2 ⟨e, by rwa [segment_symm]⟩,
          by rwa [segment_eq_Icc (by norm_num)] at h₂⟩)
      · rw [polygonVertex_upper] at ht
        obtain ⟨h₁, h₂⟩ := wall_proj ht
        exact Or.inl (Or.inr ⟨mem_iUnion.2 ⟨e, h₁⟩,
          by rwa [segment_symm, segment_eq_Icc (by norm_num)] at h₂⟩)
      · rw [hm] at ht
        exact Or.inr ⟨mem_iUnion.2 ⟨j, ht.1⟩, ht.2⟩
    · have cover : ∀ t, (q, z) ∈ convexHull ℝ (range (polygonVertex Γ Γ' P C t)) →
          (q, z) ∈ foamSupport M := fun t ht => mem_iUnion.2 ⟨φ t, by rwa [(hφ t).1]⟩
      rintro ((⟨hq, hz⟩ | ⟨hq, hz⟩) | ⟨hq, hz⟩)
      · obtain ⟨e, he⟩ := mem_iUnion.1 hq
        obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ.head e) (Γ.tail e) 0
          (1 / 2) (show (q, z) ∈ _ from ⟨by rwa [segment_symm],
            by rwa [segment_eq_Icc (by norm_num)]⟩))
        exact cover _ (by rwa [polygonVertex_lower (Γ := Γ) (Γ' := Γ') (P := P) (C := C) e j])
      · obtain ⟨e, he⟩ := mem_iUnion.1 hq
        obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (Γ'.tail e) (Γ'.head e) 1
          (1 / 2) (show (q, z) ∈ _ from ⟨he, by rwa [segment_symm, segment_eq_Icc (by norm_num)]⟩))
        exact cover _ (by rwa [polygonVertex_upper (Γ := Γ) (Γ' := Γ') (P := P) (C := C) e j])
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        exact cover (polygonMembrane Γ Γ' j) (by rw [hm j]; exact ⟨hj, hz⟩)
  rw [threeStorey, foamSupport_stack, foamSupport_stack, foamSupport_productFoam,
    foamSupport_productFoam, hsupp, levelSupport]
  ext ⟨q, z⟩
  constructor
  · rintro (⟨⟨q', w⟩, ⟨hq, hw⟩, e⟩ | ⟨y, hy, e⟩)
    · simp only [lowerHalf, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inl (Or.inl ⟨hq, show 0 ≤ w / 2 by linarith [hw.1],
        show w / 2 ≤ (5 / 8 : ℝ) by linarith [hw.2]⟩)
    · rcases hy with ⟨⟨q', w⟩, hy, rfl⟩ | ⟨⟨q', w⟩, ⟨hq, hw⟩, rfl⟩
      · simp only [lowerHalf, upperHalf, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rcases hy with (⟨hq, hw⟩ | ⟨hq, hw⟩) | ⟨hq, hw⟩
        · exact Or.inl (Or.inl ⟨hq, show 0 ≤ (w / 2 + 1) / 2 by linarith [hw.1],
            show (w / 2 + 1) / 2 ≤ (5 / 8 : ℝ) by linarith [hw.2]⟩)
        · exact Or.inl (Or.inr ⟨hq, show (5 / 8 : ℝ) ≤ (w / 2 + 1) / 2 by linarith [hw.1],
            show (w / 2 + 1) / 2 ≤ 1 by linarith [hw.2]⟩)
        · exact Or.inr ⟨hq, show (w / 2 + 1) / 2 = 5 / 8 by
            have hw' : w = 1 / 2 := hw
            rw [hw']; norm_num⟩
      · simp only [upperHalf, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact Or.inl (Or.inr ⟨hq, show (5 / 8 : ℝ) ≤ ((w + 1) / 2 + 1) / 2 by linarith [hw.1],
          show ((w + 1) / 2 + 1) / 2 ≤ 1 by linarith [hw.2]⟩)
  · rintro ((⟨hq, h₀, h₁⟩ | ⟨hq, h₀, h₁⟩) | ⟨hq, hz⟩) <;> simp only at *
    · rcases le_total z (1 / 2) with hz | hz
      · exact Or.inl ⟨(q, 2 * z), ⟨hq, by linarith, by linarith⟩,
          Prod.ext rfl (show 2 * z / 2 = z by ring)⟩
      · refine Or.inr ⟨(q, 2 * z - 1), Or.inl ⟨(q, 4 * z - 2),
          Or.inl (Or.inl ⟨hq, by linarith, by linarith⟩),
          Prod.ext rfl (show (4 * z - 2) / 2 = 2 * z - 1 by ring)⟩, ?_⟩
        exact Prod.ext rfl (show (2 * z - 1 + 1) / 2 = z by ring)
    · refine Or.inr ⟨(q, 2 * z - 1), ?_, Prod.ext rfl (show (2 * z - 1 + 1) / 2 = z by ring)⟩
      rcases le_total z (3 / 4) with hz | hz
      · exact Or.inl ⟨(q, 4 * z - 2), Or.inl (Or.inr ⟨hq, by linarith, by linarith⟩),
          Prod.ext rfl (show (4 * z - 2) / 2 = 2 * z - 1 by ring)⟩
      · exact Or.inr ⟨(q, 4 * z - 3), ⟨hq, by linarith, by linarith⟩,
          Prod.ext rfl (show (4 * z - 3 + 1) / 2 = 2 * z - 1 by ring)⟩
    · subst hz
      exact Or.inr ⟨(q, 1 / 4), Or.inl ⟨(q, 1 / 2), Or.inr ⟨hq, rfl⟩,
        Prod.ext rfl (show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num)⟩,
        Prod.ext rfl (show ((1 / 4 : ℝ) + 1) / 2 = 5 / 8 by norm_num)⟩

/-- A band shift carries walls up to the knee to walls up to the height of the knee. -/
theorem image_levelSupport {Δ : Space → ℝ} {K s : ℝ} (h : IsBandShift Δ K) (hs : |s| * K < 1)
    (S S' Q : Set (ℝ × ℝ)) :
    shear Δ s '' levelSupport S S' Q (fun _ => 5 / 8) =
      levelSupport S S' Q fun q => 5 / 8 + s * Δ (q, 5 / 8) := by
  have e₀ : ∀ q, (0 : ℝ) + s * Δ (q, 0) = 0 := fun q => by
    rw [h.eq_zero _ fun hm => by linarith [hm.1], mul_zero, add_zero]
  have e₁ : ∀ q, (1 : ℝ) + s * Δ (q, 1) = 1 := fun q => by
    rw [h.eq_zero _ fun hm => by linarith [hm.2], mul_zero, add_zero]
  have hmono := fun q => (h.strictMono hs q).monotone
  ext ⟨q, z⟩
  constructor
  · rintro ⟨⟨q', w⟩, hw, e⟩
    simp only [shear, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases hw with (⟨hq, h₀, h₁⟩ | ⟨hq, h₀, h₁⟩) | ⟨hq, hw⟩
    · exact Or.inl (Or.inl ⟨hq, (e₀ q').ge.trans (hmono q' h₀), hmono q' h₁⟩)
    · exact Or.inl (Or.inr ⟨hq, hmono q' h₀, (hmono q' h₁).trans (e₁ q').le⟩)
    · exact Or.inr ⟨hq, by simp only at hw ⊢; rw [hw]⟩
  · rintro ((⟨hq, h₀, h₁⟩ | ⟨hq, h₀, h₁⟩) | ⟨hq, hz⟩) <;> simp only at *
    · obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 5 / 8 by norm_num)
        (h.continuous q (s := s)).continuousOn (show z ∈ Icc _ _ by
          simp only [e₀]; exact ⟨h₀, h₁⟩)
      exact ⟨(q, w), Or.inl (Or.inl ⟨hq, hw.1, hw.2⟩), Prod.ext rfl hwz⟩
    · obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc (show (5 / 8 : ℝ) ≤ 1 by norm_num)
        (h.continuous q (s := s)).continuousOn (show z ∈ Icc _ _ by
          simp only [e₁]; exact ⟨h₀, h₁⟩)
      exact ⟨(q, w), Or.inl (Or.inr ⟨hq, hw.1, hw.2⟩), Prod.ext rfl hwz⟩
    · exact ⟨(q, 5 / 8), Or.inr ⟨hq, rfl⟩, Prod.ext rfl hz.symm⟩

end Support

/-- Along a segment the height is affine. -/
def IsAffineAlong (f : ℝ × ℝ → ℝ) (a b : ℝ × ℝ) : Prop :=
  ∀ u ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap a b u) = (1 - u) * f a + u * f b

theorem IsAffineAlong.isClosed_below {f : ℝ × ℝ → ℝ} {a b : ℝ × ℝ} (hf : IsAffineAlong f a b)
    (c : ℝ) : IsClosed {x : Space | x.1 ∈ segment ℝ a b ∧ x.2 ∈ uIcc c (f x.1)} := by
  have e : {x : Space | x.1 ∈ segment ℝ a b ∧ x.2 ∈ uIcc c (f x.1)} =
      (fun p : ℝ × ℝ => (AffineMap.lineMap a b p.1,
        (1 - p.2) * c + p.2 * ((1 - p.1) * f a + p.1 * f b))) '' (Icc 0 1 ×ˢ Icc 0 1) := by
    ext ⟨q, z⟩
    simp only [mem_ofPred_eq, segment_eq_image_lineMap, ← segment_eq_uIcc, mem_image,
      Prod.exists, mem_prod, Prod.mk.injEq, AffineMap.lineMap_apply_module, smul_eq_mul]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, v, hv, rfl⟩
      exact ⟨u, v, ⟨hu, hv⟩, rfl, by rw [← hf u hu, AffineMap.lineMap_apply_module]⟩
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, v, hv, by rw [← hf u hu, AffineMap.lineMap_apply_module]⟩
  rw [e]
  refine ((isCompact_Icc.prod isCompact_Icc).image ?_).isClosed
  fun_prop

namespace IsFlatStep

variable {n : ℕ} [NeZero n] {D D' : DrawnDiagram} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
  (h : IsFlatStep D D' U P C)
include h

/-- The corners differ and the inner point is none of them. -/
theorem injective_and_centre_ne : Function.Injective P ∧ ∀ j, C ≠ P j := by
  obtain ⟨σ, hσ, -⟩ := h.convex
  refine ⟨hσ.injective, fun j e => ?_⟩
  have := hσ.turn j
  simp [← e, det2] at this

set_option maxHeartbeats 1600000 in
/-- **Flat maps with levels that are sections of a height over the polygon.** -/
theorem exists_isFlatMap_levels {d : ℤ}
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1)))) (a : Fin n → ℝ) :
    ∃ (s : ℝ) (T : LocalTerm N) (F : GradedChainMap N D D' d) (f : ℝ × ℝ → ℝ), 0 < s ∧
      IsFlatMap U T F ∧
      (∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r)) ∧
      (∀ q, f q ∈ Ioo (1 / 2 : ℝ) (3 / 4)) ∧
      (∀ x ∈ discSegments D U ∪ discSegments D' U, ∀ u ∈ Icc (0 : ℝ) 1,
        f (AffineMap.lineMap x.1 x.2 u) =
          5 / 8 + s * ((1 - u) * cornerShift P a x.1 + u * cornerShift P a x.2)) ∧
      (∀ (i : Fin n) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        f (w 0 • P i + w 1 • P (i + 1) + w 2 • C) =
          5 / 8 + s * (w 0 * a i + w 1 * a (i + 1))) ∧
      T.support = levelSupport (discSupport D U) (discSupport D' U) (fanRegion P C) f := by
  classical
  obtain ⟨hU, hint, hD, hD', hDu, hDu'⟩ := h.disc
  obtain ⟨hP, hC⟩ := h.injective_and_centre_ne
  obtain ⟨T₀, F, hF, hcomp⟩ := h.exists_isFlatMap hd
  let K : ℝ := 8 * ∑ j, |a j|
  choose Δ hΔ haff hvert hout hseg hfan using fun r => exists_kneeShift
    (h.isPolygonShaped_stepBetween r) hP hC hU (h.isClearOutside_both r).1 h.corner_mem a
  let W₃ := fun r => threeStorey (h.stepBetween r)
  have hundec : ∀ r, IsUndecorated (W₃ r) := fun r =>
    isUndecorated_stack (isUndecorated_productFoam _)
      (isUndecorated_stack (isUndecorated_polygonStep _) (isUndecorated_productFoam _))
  have hmap : ∀ r, StateSpace.foamMap N ℤ (W₃ r) = StateSpace.foamMap N ℤ (h.stepBetween r) :=
    fun r => by
      show StateSpace.foamMap N ℤ ((productFoam _).stack ((h.stepBetween r).stack _)) = _
      rw [foamMap_stack, foamMap_stack, foamMap_productFoam, foamMap_productFoam,
        LinearMap.id_comp, LinearMap.comp_id]
  have hwalls : ∀ r, IsWallsOutside U (W₃ r) := fun r =>
    (isWallsOutside_productFoam hU (h.isClearOutside_both r).1).stack hU
      ((h.isWallsOutside_stepBetween r).stack hU
        (isWallsOutside_productFoam hU (h.isClearOutside_both r).2)
        (outerSegments_resolution_congr h.agree r _ (h.sameOuter_state r))) rfl
  have hpieces : ∀ r t, localPieces U (W₃ r) = localPieces U (W₃ t) := fun r t => by
    simp only [W₃, threeStorey, localPieces_stack, h.localPieces_stepBetween_eq r t,
      localPieces_productFoam_congr (h.isClearOutside_both r).1 (h.isClearOutside_both t).1
        (h.innerSegments_eq r t).1,
      localPieces_productFoam_congr (h.isClearOutside_both r).2 (h.isClearOutside_both t).2
        (h.innerSegments_eq r t).2]
  have hsh : ∀ r, ∀ᶠ s in 𝓝 (0 : ℝ), _ := fun r => eventually_exists_sheared (hundec r) (hΔ r)
    (haff r) (threeStorey_low _) (threeStorey_high _)
  have hK : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * K < 1 :=
    (isOpen_lt ((continuous_abs).mul continuous_const) continuous_const).mem_nhds (by simp)
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := ((((eventually_all.2 hsh).and hK).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  choose W hW hWmap hWsupp hWpieces hWwalls using hs₁
  let r₀ : D.State := fun _ => 0
  let T : LocalTerm N := (1, (fun p => (shear (vertexShift P a) s ∘ p.1, p.2)) ''
    localPieces U (W₃ r₀), [])
  have hT : ∀ r, T.pieces = localPieces U (W r) := fun r => by
    rw [hWpieces r U]
    show _ '' localPieces U (W₃ r₀) = _
    rw [hpieces r₀ r]
    refine image_congr fun p ⟨t, k, _, hp, _⟩ => Prod.ext (funext fun i => ?_) rfl
    simp only [Function.comp_apply, shear, hp]
    rw [← hvert r t (i + k)]
  have hone : ∀ p ∈ T.pieces, p.2 = 1 := by
    rintro _ ⟨p, hp, rfl⟩
    show p.2 = 1
    simp only [W₃, threeStorey, localPieces_stack] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, ⟨q', hq, rfl⟩ | ⟨q', hq, rfl⟩, rfl⟩
    · exact thickness_localPieces_productFoam (h.isClearOutside_both r₀).1
        (fun e => thickness_of_inner hU hint hDu hD r₀ e) q hq
    · exact h.thickness_localPieces_stepBetween r₀ q' hq
    · exact thickness_localPieces_productFoam (h.isClearOutside_both r₀).2
        (fun e => thickness_of_inner hU hint hDu' hD' _ e) q' hq
  let f : ℝ × ℝ → ℝ := fun q => 5 / 8 + s * Δ r₀ (q, 5 / 8)
  have hres : ∀ x ∈ discSegments D U ∪ discSegments D' U,
      (∃ e, x = ((D.resolution r₀).tail e, (D.resolution r₀).head e)) ∨
        ∃ e, x = ((D'.resolution (h.state r₀)).tail e, (D'.resolution (h.state r₀)).head e) := by
    rintro x (hx | hx)
    · obtain ⟨e, h₁, h₂⟩ := exists_resolution_of_discSegments hU hint hDu hD r₀ hx
      exact Or.inl ⟨e, Prod.ext h₁.symm h₂.symm⟩
    · obtain ⟨e, h₁, h₂⟩ := exists_resolution_of_discSegments hU hint hDu' hD' (h.state r₀) hx
      exact Or.inr ⟨e, Prod.ext h₁.symm h₂.symm⟩
  have hfseg : ∀ x ∈ discSegments D U ∪ discSegments D' U, ∀ u ∈ Icc (0 : ℝ) 1,
      f (AffineMap.lineMap x.1 x.2 u) =
        5 / 8 + s * ((1 - u) * cornerShift P a x.1 + u * cornerShift P a x.2) := fun x hx u hu => by
    simp only [f, hseg r₀ x (hres x hx) u hu]
  have hffan : ∀ (i : Fin n) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      f (w 0 • P i + w 1 • P (i + 1) + w 2 • C) = 5 / 8 + s * (w 0 * a i + w 1 * a (i + 1)) :=
    fun i w hw hw₁ => by simp only [f, hfan r₀ i w hw hw₁]
  have haffine : ∀ x ∈ discSegments D U ∪ discSegments D' U, IsAffineAlong f x.1 x.2 := by
    intro x hx u hu
    have h0 := hfseg x hx 0 (by norm_num)
    have h1 := hfseg x hx 1 (by norm_num)
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h0 h1
    rw [hfseg x hx u hu, h0, h1]
    ring
  have hrange : ∀ q, f q ∈ Ioo (1 / 2 : ℝ) (3 / 4) := fun q => by
    have hm := (hΔ r₀).strictMono hs₂ q
    have e₀ : Δ r₀ (q, 1 / 2) = 0 := (hΔ r₀).eq_zero _ fun hm => hm.1.ne rfl
    have e₁ : Δ r₀ (q, 3 / 4) = 0 := (hΔ r₀).eq_zero _ fun hm => hm.2.ne rfl
    have l₀ := hm (show (1 / 2 : ℝ) < 5 / 8 by norm_num)
    have l₁ := hm (show (5 / 8 : ℝ) < 3 / 4 by norm_num)
    simp only [e₀, e₁, mul_zero, add_zero] at l₀ l₁
    exact ⟨l₀, l₁⟩
  refine ⟨s, T, F, f, hs, ⟨D.numCrossings, h.agree, rfl, h.card, rfl, rfl, hone,
    fun r r' => ⟨?_, fun hrs => ?_⟩⟩, hcomp, hrange, hfseg, hffan, ?_⟩
  · intro hne
    obtain ⟨m, -, hm, -, -, -, -, hall⟩ := hF
    exact (hall r r').1 (hm ▸ hne)
  · obtain rfl := (h.sameOuter_iff r r').1 hrs
    refine ⟨W r, isRealizedBy_of_localPieces T rfl (hT r)
      (hWwalls r U hU (hwalls r) (hout r)) (hW r), ?_⟩
    rw [hcomp, hWmap, hmap]
  rw [support_eq_closure h.agree.1 (hWwalls r₀ U hU (hwalls r₀) (hout r₀)) (hT r₀), hWsupp r₀,
    foamSupport_threeStorey (h.isPolygonShaped_stepBetween r₀), image_levelSupport (hΔ r₀) hs₂]
  have hwebD : ∀ q ∈ discSupport D U, q ∈ webSupport (D.resolution r₀) := fun q hq => by
    obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 hq
    obtain ⟨e, h₁, h₂⟩ := exists_resolution_of_discSegments hU hint hDu hD r₀ hx
    exact mem_iUnion.2 ⟨e, by rwa [h₁, h₂]⟩
  have hwebD' : ∀ q ∈ discSupport D' U, q ∈ webSupport (D'.resolution (h.state r₀)) :=
    fun q hq => by
      obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 hq
      obtain ⟨e, h₁, h₂⟩ := exists_resolution_of_discSegments hU hint hDu' hD' (h.state r₀) hx
      exact mem_iUnion.2 ⟨e, by rwa [h₁, h₂]⟩
  set Γ := D.resolution r₀
  set Γ' := D'.resolution (h.state r₀)
  have hback : ∀ q ∈ interior U, (q ∈ webSupport Γ → q ∈ discSupport D U) ∧
      (q ∈ webSupport Γ' → q ∈ discSupport D' U) := fun q hq => by
    constructor <;> intro hw <;> obtain ⟨e, he⟩ := mem_iUnion.1 hw
    · rcases (h.isClearOutside_both r₀).1 e with hin | hout'
      · exact mem_iUnion₂.2 ⟨_, mem_discSegments_of_resolution hU hint hD r₀ e hin.1 hin.2, he⟩
      · exact absurd ⟨he, hq⟩ (Set.eq_empty_iff_forall_notMem.1 hout'.1 q)
    · rcases (h.isClearOutside_both r₀).2 e with hin | hout'
      · exact mem_iUnion₂.2
          ⟨_, mem_discSegments_of_resolution hU hint hD' (h.state r₀) e hin.1 hin.2, he⟩
      · exact absurd ⟨he, hq⟩ (Set.eq_empty_iff_forall_notMem.1 hout'.1 q)
  refine Subset.antisymm (closure_minimal ?_ ?_) ?_
  · rintro ⟨q, z⟩ ⟨(⟨hq, hz⟩ | ⟨hq, hz⟩) | hz, hint', -⟩
    · exact Or.inl (Or.inl ⟨(hback q hint').1 hq, hz⟩)
    · exact Or.inl (Or.inr ⟨(hback q hint').2 hq, hz⟩)
    · exact Or.inr hz
  · have hfin : ∀ E : DrawnDiagram, (discSegments E U).Finite := fun E =>
      (Set.finite_range fun e => (E.tail e, E.head e)).subset fun x ⟨e, _, hx⟩ => ⟨e, hx.symm⟩
    refine (IsClosed.union ?_ ?_).union ?_
    · rw [show {x : Space | x.1 ∈ discSupport D U ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1} =
        ⋃ y ∈ discSegments D U, {x : Space | x.1 ∈ segment ℝ y.1 y.2 ∧ x.2 ∈ uIcc 0 (f x.1)} by
          ext x
          simp only [mem_ofPred_eq, discSupport, mem_iUnion,
            uIcc_of_le (show (0 : ℝ) ≤ f x.1 by linarith [(hrange x.1).1]), mem_Icc]
          tauto]
      exact (hfin D).isClosed_biUnion fun y hy => (haffine y (Or.inl hy)).isClosed_below 0
    · rw [show {x : Space | x.1 ∈ discSupport D' U ∧ f x.1 ≤ x.2 ∧ x.2 ≤ 1} =
        ⋃ y ∈ discSegments D' U, {x : Space | x.1 ∈ segment ℝ y.1 y.2 ∧ x.2 ∈ uIcc 1 (f x.1)} by
          ext x
          simp only [mem_ofPred_eq, discSupport, mem_iUnion,
            uIcc_of_ge (show f x.1 ≤ 1 by linarith [(hrange x.1).2]), mem_Icc]
          tauto]
      exact (hfin D').isClosed_biUnion fun y hy => (haffine y (Or.inr hy)).isClosed_below 1
    · have e : {x : Space | x.1 ∈ fanRegion P C ∧ x.2 = f x.1} = ⋃ i,
          (fun w : Fin 3 → ℝ => ((w 0 • P i + w 1 • P (i + 1) + w 2 • C,
            5 / 8 + s * (w 0 * a i + w 1 * a (i + 1))) : Space)) '' stdSimplex ℝ (Fin 3) := by
        ext ⟨q, z⟩
        simp only [mem_ofPred_eq, fanRegion, mem_iUnion, mem_convexHull_range_iff, mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨i, w, h₀, h₁, rfl⟩, rfl⟩
          refine ⟨i, w, ⟨h₀, h₁⟩, by simp [Fin.sum_univ_three], ?_⟩
          rw [← hffan i w h₀ h₁]
          simp [Fin.sum_univ_three]
        · rintro ⟨i, w, ⟨h₀, h₁⟩, rfl, rfl⟩
          exact ⟨⟨i, w, h₀, h₁, by simp [Fin.sum_univ_three]⟩, (hffan i w h₀ h₁).symm⟩
      rw [e]
      exact isClosed_iUnion_of_finite fun i =>
        ((isCompact_stdSimplex ℝ (Fin 3)).image (by fun_prop)).isClosed
  · have approach : ∀ (x y : Space), x.1 ∈ U → y.1 ∈ interior U →
        (∀ u ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap x y u ∈
          levelSupport (webSupport Γ) (webSupport Γ') (fanRegion P C) f) →
        x ∈ closure (levelSupport (webSupport Γ) (webSupport Γ') (fanRegion P C) f ∩
          interior U ×ˢ univ) := by
      intro x y hx hy hmem
      refine mem_closure_of_tendsto (f := AffineMap.lineMap x y) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa using (AffineMap.lineMap_continuous (p := x) (q := y)).tendsto (0 : ℝ)
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
      refine ⟨hmem u hu, ?_, mem_univ _⟩
      rw [AffineMap.lineMap_apply_module, add_comm]
      exact hU.combo_interior_self_mem_interior hy hx hu.1 (by linarith [hu.2]) (by ring)
    have wall : ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ discSegments D U ∪ discSegments D' U →
        ∀ {q : ℝ × ℝ}, q ∈ segment ℝ y.1 y.2 → q ∈ U ∧ ∃ p ∈ interior U,
          p ∈ segment ℝ y.1 y.2 ∧ ∀ v ∈ Icc (0 : ℝ) 1,
            AffineMap.lineMap q p v ∈ segment ℝ y.1 y.2 ∧
              f (AffineMap.lineMap q p v) = (1 - v) * f q + v * f p := by
      intro y hy q hq
      have hyU : y.1 ∈ U ∧ y.2 ∈ U ∧ y.1 ≠ y.2 := by
        rcases hy with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        exacts [⟨he.1, he.2, D.tail_ne_head e⟩, ⟨he.1, he.2, D'.tail_ne_head e⟩]
      refine ⟨hU.segment_subset hyU.1 hyU.2.1 hq, AffineMap.lineMap y.1 y.2 (1 / 2 : ℝ), ?_, ?_,
        fun v hv => ?_⟩
      · rw [AffineMap.lineMap_apply_module]
        exact h.agree.1 hyU.1 hyU.2.1 hyU.2.2 (by norm_num) (by norm_num) (by norm_num)
      · rw [segment_eq_image_lineMap]
        exact ⟨_, by norm_num, rfl⟩
      · rw [segment_eq_image_lineMap] at hq ⊢
        obtain ⟨u, hu, rfl⟩ := hq
        have e : AffineMap.lineMap (AffineMap.lineMap y.1 y.2 u)
            (AffineMap.lineMap y.1 y.2 (1 / 2 : ℝ)) v =
            AffineMap.lineMap y.1 y.2 ((1 - v) * u + v * (1 / 2)) := by
          simp only [AffineMap.lineMap_apply_module]
          module
        have huv : (1 - v) * u + v * (1 / 2) ∈ Icc (0 : ℝ) 1 :=
          convex_Icc 0 1 hu (by norm_num) (by linarith [hv.2]) hv.1 (by ring)
        refine ⟨⟨_, huv, e.symm⟩, ?_⟩
        rw [e, haffine y hy _ huv, haffine y hy u hu, haffine y hy _ (by norm_num)]
        ring
    rintro ⟨q, z⟩ ((⟨hq, h₀, h₁⟩ | ⟨hq, h₀, h₁⟩) | ⟨hq, hz⟩) <;> simp only at *
    · obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hq
      obtain ⟨hqU, p, hp, hpy, hline⟩ := wall (Or.inl hy) hqy
      refine approach (q, z) (p, 0) hqU hp fun u hu => Or.inl (Or.inl ⟨?_, ?_, ?_⟩)
      · simpa [AffineMap.lineMap_apply_module] using hwebD _ (mem_iUnion₂.2
          ⟨y, hy, (hline u ⟨hu.1.le, hu.2⟩).1⟩)
      · simp [AffineMap.lineMap_apply_module]
        nlinarith [hu.1, hu.2]
      · have := (hline u ⟨hu.1.le, hu.2⟩).2
        simp [AffineMap.lineMap_apply_module] at this ⊢
        rw [this]
        nlinarith [hu.1, hu.2, (hrange p).1, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hu.2)]
    · obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 hq
      obtain ⟨hqU, p, hp, hpy, hline⟩ := wall (Or.inr hy) hqy
      refine approach (q, z) (p, 1) hqU hp fun u hu => Or.inl (Or.inr ⟨?_, ?_, ?_⟩)
      · simpa [AffineMap.lineMap_apply_module] using hwebD' _ (mem_iUnion₂.2
          ⟨y, hy, (hline u ⟨hu.1.le, hu.2⟩).1⟩)
      · have := (hline u ⟨hu.1.le, hu.2⟩).2
        simp [AffineMap.lineMap_apply_module] at this ⊢
        rw [this]
        nlinarith [hu.1, hu.2, (hrange p).2, mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hu.2)]
      · simp [AffineMap.lineMap_apply_module]
        nlinarith [hu.1, hu.2]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨w, h₀, h₁, rfl⟩ := mem_convexHull_range_iff.1 hi
      have hwU : ∑ k, w k • (![P i, P (i + 1), C] : Fin 3 → ℝ × ℝ) k ∈ U :=
        hU.sum_mem (fun k _ => h₀ k) h₁ fun k _ => by
          fin_cases k
          exacts [interior_subset (h.corner_mem i), interior_subset (h.corner_mem (i + 1)),
            h.centre_mem]
      refine approach (_, z) (P i, f (P i)) hwU (h.corner_mem i) fun u hu => Or.inr ?_
      let w' : Fin 3 → ℝ := fun k => (1 - u) * w k + u * (![1, 0, 0] : Fin 3 → ℝ) k
      have hw'₀ : ∀ k, 0 ≤ w' k := fun k => by
        have := mul_nonneg (sub_nonneg.2 hu.2) (h₀ k)
        fin_cases k <;> simp [w'] at this ⊢ <;> linarith [hu.1.le]
      have hw'₁ : ∑ k, w' k = 1 := by
        simp only [Fin.sum_univ_three] at h₁
        simp [Fin.sum_univ_three, w']
        linear_combination (1 - u) * h₁
      have eq : (AffineMap.lineMap ((∑ k, w k • (![P i, P (i + 1), C] : Fin 3 → ℝ × ℝ) k, z) :
          Space) (P i, f (P i)) u).1 = w' 0 • P i + w' 1 • P (i + 1) + w' 2 • C := by
        simp [AffineMap.lineMap_apply_module, Fin.sum_univ_three, w']
        module
      refine ⟨mem_iUnion.2 ⟨i, mem_convexHull_range_iff.2 ⟨w', hw'₀, hw'₁, ?_⟩⟩, ?_⟩
      · rw [eq]; simp [Fin.sum_univ_three]
      · rw [eq, hffan i w' hw'₀ hw'₁]
        have e₁ := hffan i w h₀ h₁
        have e₂ := hffan i ![1, 0, 0] (fun k => by fin_cases k <;> simp)
          (by simp [Fin.sum_univ_three])
        simp [Fin.sum_univ_three] at hz e₂
        simp [AffineMap.lineMap_apply_module, w', hz, e₁, e₂]
        ring

end IsFlatStep

end FloerLinks
