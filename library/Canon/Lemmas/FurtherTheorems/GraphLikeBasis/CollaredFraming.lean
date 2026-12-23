/-
Tangles whose bands run along the collar near the banded points.
-/
import Canon.Lemmas.FurtherNotions.PointAction.SideTangle
import Canon.Lemmas.Skein.Relative.EndSpeeds
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Tangles with collared bands

The bands of a tangle may end at the cables of banded points in any way, though their union is a
product near the boundary.  Bands that run along the collar make a tangle, and near the boundary
their middle lines are the lines over the centres of the strands.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming P c T K`: the set `T` consists of such bands, with
  the middle lines `K`.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming.isTangle`
* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming.exists_straight`: the middle lines near the
  boundary.
* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming.exists_param`: bands with one speed at all ends.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A closed set which does not meet the end of a collar does not meet a thinner collar. -/
theorem exists_pos_forall_collar_notMem {N X : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace X] {c : EuclideanHalfSpace 1 × N → X} (hc : Continuous c) {K : Set X}
    (hK : IsClosed K) (h : ∀ y, c (halfLineMk 0, y) ∉ K) :
    ∃ ε > 0, ∀ q, halfLineCoord q.1 < ε → c q ∉ K := by
  have key := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (K := (univ : Set N)) (P := fun r y => c (halfLineMk r, y) ∉ K) fun y _ =>
      (hK.isOpen_compl.preimage (hc.comp (f := fun z : ℝ × N => (halfLineMk z.1, z.2))
        ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))).mem_nhds (h y)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨ε, hε, fun q hq => ?_⟩
  have h1 := hball (y := halfLineCoord q.1) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg _)]
    exact hq) q.2 (mem_univ _)
  rwa [halfLineMk_coord] at h1

variable {S : ExtendedSurface} (P : BandedPoints S) {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [T2Space X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- The set `T` consists of bands which end at the cables of the banded points `P`, seen at height
zero of the collar `c`, and run along the collar there; their middle lines are `K`. -/
def IsCollaredFraming (c : EuclideanHalfSpace 1 × S.surface.carrier → X) (T K : Set X) : Prop :=
  ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → X) (a : Fin m → ℝ × ℝ → X) (δ : ℝ),
    IsRelLinkParam (𝓡∂ (2 + 1)) univ (fun j t => c (halfLineMk 0, P.cable j t)) b a ∧
    T = bandSet b ∪ arcSet a ∧
    K = {x | (∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x} ∧ 0 < δ ∧
    ∀ j e, ∃ i, ∃ v > 0, ∀ p ∈ bandRect, p.1 ≤ δ →
      endGerm (a j) e p = productEnd c (P.cable i) v p

variable {P} {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {T K : Set X}

/-- The set `K` consists of the middle lines of `T`. -/
theorem IsCollaredFraming.isRelFramingOf (h : IsCollaredFraming P c T K) :
    Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ (fun j t => c (halfLineMk 0, P.cable j t)) T K := by
  obtain ⟨n, m, b, a, δ, hp, hT, hK, -⟩ := h
  exact ⟨⟨n, m, b, a, hp, hT⟩, n, m, b, a, hp, hT, hK⟩

/-- Near the boundary the bands are the product of the strands with the collar, and the middle lines
are the lines over the centres of the strands. -/
theorem IsCollaredFraming.exists_straight (hc : IsCollarMap (𝓡∂ (2 + 1)) (𝓡 2) c)
    (h : IsCollaredFraming P c T K) : ∃ ε > 0, ∀ q, halfLineCoord q.1 < ε →
      (c q ∈ T ↔ q.2 ∈ P.cableSet) ∧ (c q ∈ K ↔ ∃ i, P.cable i 0 = q.2) := by
  obtain ⟨n, m, b, a, δ, hp, rfl, rfl, hδ, hgerm⟩ := h
  have hb := hp.1
  let L : Set X := bandSet b ∪ ⋃ j, a j '' (Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1)
  have hsub : Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect :=
    prod_mono (Icc_subset_Icc hδ.le (by linarith)) le_rfl
  have hL₀ : IsClosed (bandSet b) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hb.isCompact_band i).isClosed
  have hL : IsClosed L := hL₀.union (isCompact_iUnion fun j => (isCompact_Icc.prod
    isCompact_Icc).image_of_continuousOn ((hp.2.2.1 j).continuousOn.mono hsub)).isClosed
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_forall_collar_notMem hc.contMDiff.continuous hL
    fun y hy => by
      have h1 := (hc.mem_boundary_iff (halfLineMk 0, y)).2 (halfLineCoord_mk_of_nonneg le_rfl)
      rcases hy with ⟨i, s, t, ht, he⟩ | hy
      · rw [← he] at h1
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hb.2.2.2.2 i s t ht) h1
      · obtain ⟨j, p, hpr, he⟩ := mem_iUnion.1 hy
        rw [← he, ← regionBoundary_univ_eq_boundary, (hp.2.2.2.2.2.2.1 j p (hsub hpr)).2] at h1
        rcases h1 with h1 | h1 <;> linarith [hpr.1.1, hpr.1.2]
  choose ι v hv hgerm using hgerm
  obtain ⟨ε₂, hε₂, h2⟩ := Pi.exists_forall_pos_add_lt (x := 0)
    (y := fun x : Fin m × Bool => v x.1 x.2 * min δ 1) fun x => mul_pos (hv _ _) (lt_min hδ one_pos)
  -- a point of the bands near the boundary
  have key : ∀ q, halfLineCoord q.1 < min ε₁ ε₂ → ∀ j s t, s ∈ Icc (0 : ℝ) 1 → |t| ≤ 1 →
      a j (s, t) = c q → ∃ i t', |t'| = |t| ∧ P.cable i t' = q.2 := by
    intro q hq j s t hs ht he
    have h3 := h1 q (hq.trans_le (min_le_left _ _))
    obtain ⟨e, p, hpr, hpδ, hpt, hep⟩ : ∃ e, ∃ p ∈ bandRect, p.1 ≤ δ ∧ |p.2| = |t| ∧
        endGerm (a j) e p = c q := by
      by_cases hsδ : δ ≤ s
      · refine ⟨true, (1 - s, t), ⟨⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, abs_le.1 ht⟩, ?_, rfl,
          by rw [endGerm_true, sub_sub_cancel, he]⟩
        by_contra hcon
        exact h3 (Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨⟨hsδ, by linarith [not_le.1 hcon]⟩,
          abs_le.1 ht⟩, he⟩))
      · exact ⟨false, (s, -t), ⟨hs, abs_le.1 (by rwa [abs_neg])⟩, (not_le.1 hsδ).le, abs_neg _, by
          rw [endGerm_false, neg_neg, he]⟩
    rw [hgerm j e p hpr hpδ] at hep
    exact ⟨_, _, hpt, congrArg Prod.snd (hc.injective hep)⟩
  have hback : ∀ q, halfLineCoord q.1 < min ε₁ ε₂ → ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.cable i t = q.2 →
      ∃ j s t', s ∈ Icc (0 : ℝ) 1 ∧ |t'| = |t| ∧ a j (s, t') = c q := by
    intro q hq i t ht hqt
    obtain ⟨j, e, he⟩ := hp.exists_end_centre i
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨by norm_num, by norm_num⟩
    rw [hgerm j e _ h0 hδ.le, productEnd_zero] at he
    obtain rfl := (P.cable_eq_cable h0.2 h0.2 (congrArg Prod.snd (hc.injective he))).1
    have h4 := (hq.trans_le (min_le_right _ _)).trans (by simpa using h2 (j, e))
    have h5 : halfLineCoord q.1 / v j e < min δ 1 := by rwa [div_lt_iff₀' (hv j e)]
    have hpr : (halfLineCoord q.1 / v j e, t) ∈ bandRect :=
      ⟨⟨div_nonneg (halfLineCoord_nonneg _) (hv j e).le, h5.le.trans (min_le_right _ _)⟩, ht⟩
    have h6 := hgerm j e _ hpr (h5.le.trans (min_le_left _ _))
    rw [productEnd, mul_div_cancel₀ _ (hv j e).ne', halfLineMk_coord, hqt] at h6
    cases e
    · exact ⟨j, _, -t, hpr.1, abs_neg t, h6⟩
    · exact ⟨j, _, t, ⟨sub_nonneg.2 hpr.1.2, sub_le_self _ hpr.1.1⟩, rfl, h6⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq => ⟨⟨fun hqT => ?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨j, s, t, hs0, hs1, ht, he⟩ := hqT.resolve_left fun h =>
      h1 q (hq.trans_le (min_le_left _ _)) (Or.inl h)
    obtain ⟨i, t', ht', hi⟩ := key q hq j s t ⟨hs0, hs1⟩ ht he
    exact ⟨i, t', abs_le.1 (ht'.trans_le ht), hi⟩
  · rintro ⟨i, t, ht, hqt⟩
    obtain ⟨j, s, t', hs, ht', he⟩ := hback q hq i t ht hqt
    exact Or.inr ⟨j, s, t', hs.1, hs.2, ht'.trans_le (abs_le.2 ht), he⟩
  · rintro (⟨i, s, he⟩ | ⟨j, s, hs0, hs1, he⟩)
    · exact (h1 q (hq.trans_le (min_le_left _ _)) (Or.inl ⟨i, s, 0, by simp, he⟩)).elim
    · obtain ⟨i, t', ht', hi⟩ := key q hq j s 0 ⟨hs0, hs1⟩ (by simp) he
      rw [abs_zero, abs_eq_zero] at ht'
      exact ⟨i, ht' ▸ hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, s, t', hs, ht', he⟩ := hback q hq i 0 (by norm_num) hi
    rw [abs_zero, abs_eq_zero] at ht'
    exact Or.inr ⟨j, s, hs.1, hs.2, ht' ▸ he⟩

/-- **Bands along the collar make a tangle.** -/
theorem IsCollaredFraming.isTangle {M : ClosedOrientedManifold 2} {H : BordismB M S.surface}
    {T K : Set H.carrier} (h : IsCollaredFraming P H.outCollar T K) : P.IsTangle H.outCollar T := by
  obtain ⟨ε, hε, h'⟩ := h.exists_straight H.isCollarMap_outCollar
  exact .of_outCollar h.isRelFramingOf.1 hε fun q hq => (h' q hq).1

/-- The bands can be run through with one speed at all their ends. -/
theorem IsCollaredFraming.exists_param (hc : Injective c) (h : IsCollaredFraming P c T K) {κ : ℝ}
    (hκ : 0 < κ) : ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → X) (a : Fin m → ℝ × ℝ → X) (δ : ℝ),
      IsRelLinkParam (𝓡∂ (2 + 1)) univ (fun j t => c (halfLineMk 0, P.cable j t)) b a ∧
      T = bandSet b ∪ arcSet a ∧
      K = {x | ∃ i s, b i (s, 0) = x} ∪ {x | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = x} ∧ 0 < δ ∧
      ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, P.cable i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a j) e (s, t) = productEnd c (P.cable i) κ (s, t) := by
  obtain ⟨n, m, b, a, δ, hp, rfl, rfl, hδ, hgerm⟩ := h
  choose ι v hv hgerm using hgerm
  obtain ⟨φ, δ₁, hδ₁, -, -, hφI, hp', hset, hend⟩ := hp.exists_endSpeeds (v := fun j e => κ / v j e)
    fun j e => div_pos hκ (hv j e)
  obtain ⟨δ₂, hδ₂, h2⟩ := Pi.exists_forall_pos_add_lt (x := 0)
    (y := fun x : Fin m × Bool => v x.1 x.2 * δ / κ) fun x => div_pos (mul_pos (hv _ _) hδ) hκ
  refine ⟨n, m, b, _, min δ₁ δ₂, hp', by rw [hset], ?_, lt_min hδ₁ hδ₂,
    fun j e i hi s hs t ht => ?_⟩
  · ext x
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, s, h0, h1, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (hφI j).superset ⟨h0, h1⟩
      exact ⟨j, u, hu, rfl⟩
    · rintro ⟨j, s, hs, rfl⟩
      have h1 := (hφI j).subset (mem_image_of_mem _ hs)
      exact ⟨j, _, h1.1, h1.2, rfl⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) δ₁ := ⟨le_rfl, hδ₁.le⟩
    obtain ⟨h3, h4⟩ := hend j e s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have hle : κ / v j e * s ≤ δ := by
      have := (hs.2.trans (min_le_right _ _)).trans (by simpa using (h2 (j, e)).le)
      rw [le_div_iff₀ hκ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ (hv j e)]
      linarith
    have h5 := hi t ht
    rw [(hend j e 0 h0).2, mul_zero, hgerm j e (0, t) ⟨by norm_num, ht⟩ hδ.le,
      productEnd_zero] at h5
    have h6 : P.cable (ι j e) t = P.cable i t := congrArg Prod.snd (hc h5)
    rw [h4, hgerm j e _ ⟨h3, ht⟩ hle, productEnd, productEnd, h6, ← mul_assoc,
      mul_div_cancel₀ _ (hv j e).ne']

end FurtherTheorems.GraphLikeBasis
