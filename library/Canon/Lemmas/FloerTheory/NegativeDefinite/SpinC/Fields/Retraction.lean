/-
Join data from a homotopy on a closed part to which the exterior retracts.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.TraceModel
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# From a closed part to the exterior

A homotopy on a closed part `K` of a set `U` whose zeros are finitely many instants off the points
to which `U` outside `K` retracts is lengthened by the retraction to one on `U` with finitely many
zeros.  So maps on the ends of a bordism with one critical point give join data as soon as they
are joined on a closed part to which the complement of the core retracts.

## Main results

* `FloerTheory.NegativeDefinite.exists_homotopy_of_retraction`: the homotopy.
* `FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_joinData_of_retraction`: the join data.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **A homotopy carried along a retraction.** -/
theorem exists_homotopy_of_retraction {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
    [Zero V] {K U S : Set M} {r : ℝ × M → M} (hr : ContinuousOn r (Icc 0 1 ×ˢ U))
    (hrU : MapsTo r (Icc 0 1 ×ˢ U) U) (hr0 : ∀ y ∈ U, r (0, y) = y)
    (hr1 : ∀ y ∈ U, r (1, y) ∈ K) (hrK : ∀ y ∈ U ∩ K, r (1, y) = y)
    (hrS : ∀ y ∈ U \ K, r (1, y) ∈ S) {a b : M → V} (ha : ContinuousOn a U)
    (ha0 : ∀ y ∈ U, a y ≠ 0) (hb : ContinuousOn b U) (hb0 : ∀ y ∈ U, b y ≠ 0)
    {P : Set (ℝ × M)} (hP : P.Finite) (hPS : ∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S)
    {H : ℝ → M → V} (hH : ContinuousOn (fun p : ℝ × M => H p.1 p.2) (Icc 0 1 ×ˢ K))
    (hH0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, (t, y) ∉ P → H t y ≠ 0)
    (hH01 : ∀ y ∈ K, H 0 y = a y ∧ H 1 y = b y) :
    ∃ (P' : Set (ℝ × M)) (H' : ℝ → M → V), P'.Finite ∧ (∀ p ∈ P', p.1 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ p ∈ P', ∃ t, (t, p.2) ∈ P) ∧
      ContinuousOn (fun p : ℝ × M => H' p.1 p.2) (Icc 0 1 ×ˢ U) ∧
      (∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ U) \ P', H' p.1 p.2 ≠ 0) ∧
      (∀ y ∈ U, H' 0 y = a y ∧ H' 1 y = b y) ∧
      ∀ y ∈ U ∩ K, (∀ t ∈ Icc (0 : ℝ) 1, r (t, y) = y) →
        ∀ t ∈ Icc (0 : ℝ) 1, H' t y = H (max 0 (min 1 (3 * t - 1))) y := by
  set H' : ℝ → M → V := fun t y =>
    if t ≤ 1 / 3 then a (r (3 * t, y))
    else if t ≤ 2 / 3 then H (3 * t - 1) (r (1, y)) else b (r (3 - 3 * t, y)) with hH'
  refine ⟨(fun p : ℝ × M => ((p.1 + 1) / 3, p.2)) '' P, H', hP.image _, ?_,
    forall_mem_image.2 fun p hp => ⟨p.1, hp⟩, ?_, ?_, fun y hy => ⟨?_, ?_⟩,
    fun y hy hst t ht => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨by linarith [(hPS p hp).1.1], by linarith [(hPS p hp).1.2]⟩
  · have hle : ∀ {c : ℝ}, closure {p : ℝ × M | ¬ p.1 ≤ c} ⊆ {p | c ≤ p.1} := fun {c} =>
      closure_minimal (fun p hp => (not_le.1 hp).le) (isClosed_le continuous_const continuous_fst)
    have hle' : ∀ {c : ℝ}, closure {p : ℝ × M | p.1 ≤ c} ⊆ {p | p.1 ≤ c} := fun {c} =>
      (isClosed_le continuous_fst continuous_const).closure_eq.subset
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨⟨-, hy⟩, hp⟩
      have hp' : p.1 = 1 / 3 := frontier_le_subset_eq continuous_fst continuous_const hp
      rw [hp']
      norm_num [(hH01 _ (hr1 _ hy)).1]
    · refine ha.comp (hr.comp (by fun_prop : Continuous fun p : ℝ × M =>
        (3 * p.1, p.2)).continuousOn ?_) ?_
      · rintro p ⟨⟨⟨h1, -⟩, hy⟩, hp⟩
        exact ⟨⟨by linarith, by linarith [show p.1 ≤ 1 / 3 from hle' hp]⟩, hy⟩
      · rintro p ⟨⟨⟨h1, -⟩, hy⟩, hp⟩
        exact hrU ⟨⟨by linarith, by linarith [show p.1 ≤ 1 / 3 from hle' hp]⟩, hy⟩
    · refine ContinuousOn.if ?_ ?_ ?_
      · rintro p ⟨⟨⟨-, hy⟩, -⟩, hp⟩
        have hp' : p.1 = 2 / 3 := frontier_le_subset_eq continuous_fst continuous_const hp
        rw [hp']
        norm_num [(hH01 _ (hr1 _ hy)).2]
      · refine hH.comp ((by fun_prop : Continuous fun p : ℝ × M => 3 * p.1 - 1).continuousOn.prodMk
          (hr.comp (by fun_prop : Continuous fun p : ℝ × M => ((1 : ℝ), p.2)).continuousOn ?_)) ?_
        · exact fun p hp => ⟨right_mem_Icc.2 zero_le_one, hp.1.1.2⟩
        · rintro p ⟨⟨⟨-, hy⟩, hp⟩, hp'⟩
          exact ⟨⟨by linarith [show (1 : ℝ) / 3 ≤ p.1 from hle hp],
            by linarith [show p.1 ≤ 2 / 3 from hle' hp']⟩, hr1 _ hy⟩
      · refine hb.comp (hr.comp (by fun_prop : Continuous fun p : ℝ × M =>
          (3 - 3 * p.1, p.2)).continuousOn ?_) ?_
        · rintro p ⟨⟨⟨⟨-, h1⟩, hy⟩, -⟩, hp⟩
          exact ⟨⟨by linarith, by linarith [show (2 : ℝ) / 3 ≤ p.1 from hle hp]⟩, hy⟩
        · rintro p ⟨⟨⟨⟨-, h1⟩, hy⟩, -⟩, hp⟩
          exact hrU ⟨⟨by linarith, by linarith [show (2 : ℝ) / 3 ≤ p.1 from hle hp]⟩, hy⟩
  · rintro ⟨t, y⟩ ⟨⟨⟨h1, h2⟩, hy⟩, hp⟩
    simp only [hH']
    split_ifs with h h'
    · exact ha0 _ (hrU ⟨⟨by linarith, by linarith⟩, hy⟩)
    · refine hH0 _ ⟨by linarith, by linarith⟩ _ (hr1 _ hy) fun hm => hp ?_
      have hyK : y ∈ K := by_contra fun hK => (hPS _ hm).2 (hrS _ ⟨hy, hK⟩)
      rw [hrK _ ⟨hy, hyK⟩] at hm
      exact ⟨_, hm, Prod.ext (by ring) rfl⟩
    · exact hb0 _ (hrU ⟨⟨by linarith, by linarith⟩, hy⟩)
  · norm_num [hH', hr0 y hy]
  · norm_num [hH', hr0 y hy]
  · simp only [hH']
    split_ifs with h h'
    · rw [hst _ ⟨by linarith [ht.1], by linarith⟩,
        max_eq_left ((min_le_right _ _).trans (by linarith)), (hH01 y hy.2).1]
    · rw [hst 1 (right_mem_Icc.2 zero_le_one), min_eq_right (by linarith),
        max_eq_right (by linarith)]
    · rw [hst _ ⟨by linarith [ht.2], by linarith⟩, min_eq_left (by linarith),
        max_eq_right zero_le_one, (hH01 y hy.2).2]

namespace SpinC.TraceModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (D : TraceModel X M N)

/-- A foot off the core begins an orbit of both ends. -/
theorem point_zero_mem {y : M} (hy : y ∉ D.core) :
    D.lower.point 0 y ∈ D.lower.domain ∩ D.upper.domain ∧
      D.lower.base (D.lower.point 0 y) = y := by
  obtain ⟨h1, h2, -⟩ := D.point_length y hy 0 (left_mem_Icc.2 (D.length_pos y hy).le)
  exact ⟨⟨h1, (D.mem_upper_iff _ h1).2 (h2.symm ▸ hy)⟩, h2⟩

/-- The crossing is continuous off the core. -/
theorem continuousOn_across : ContinuousOn D.across D.coreᶜ := by
  intro y hy
  have hp : ContinuousWithinAt (fun y' => D.lower.point 0 y') D.coreᶜ y := by
    have hm : ∀ y', ((0 : ℝ), y') ∈
        {q : ℝ × M | ∃ x ∈ D.lower.domain, D.lower.base x = q.2 ∧ q.1 ∈ Icc 0 (D.lower.time x)} :=
      fun y' => by
        obtain ⟨x, hx, hxy⟩ := D.lower.exists_foot y'
        exact ⟨x, hx, hxy, left_mem_Icc.2 (D.lower.time_nonneg x hx)⟩
    exact ((D.lower.continuousOn_point.comp_continuous (continuous_const.prodMk continuous_id)
      hm).continuousWithinAt)
  refine ((D.upper.continuousOn_base.continuousAt
    (D.upper.isOpen_domain.mem_nhds (D.point_zero_mem hy).1.2)).comp_continuousWithinAt hp).congr
      (fun y' hy' => ?_) ?_
  · rw [comp_apply, D.base_eq _ (D.point_zero_mem hy').1, (D.point_zero_mem hy').2]
  · rw [comp_apply, D.base_eq _ (D.point_zero_mem hy).1, (D.point_zero_mem hy).2]

/-- The change of frame along the exterior can be inverted. -/
theorem isUnit_transfer {y : M} (hy : y ∉ D.core) : IsUnit (D.transfer y) := by
  obtain ⟨hx, hb⟩ := D.point_zero_mem hy
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hs : Surjective (D.transfer y) := fun u =>
    ⟨D.lower.read _ (D.upper.push _ u), by
      have h := D.read_eq _ hx (D.upper.push _ u)
      rw [hb, D.upper.read_push _ hx.2] at h
      exact h.symm⟩
  exact ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩

/-- **Join data from a homotopy on a closed part.** -/
theorem exists_joinData_of_retraction {K S : Set M} {r : ℝ × M → M}
    (hr : ContinuousOn r (Icc 0 1 ×ˢ D.coreᶜ)) (hrU : MapsTo r (Icc 0 1 ×ˢ D.coreᶜ) D.coreᶜ)
    (hr0 : ∀ y ∉ D.core, r (0, y) = y) (hr1 : ∀ y ∉ D.core, r (1, y) ∈ K)
    (hrK : ∀ y ∈ D.coreᶜ ∩ K, r (1, y) = y) (hrS : ∀ y ∈ D.coreᶜ \ K, r (1, y) ∈ S)
    (hK : Disjoint K D.core) {a : M → ℝ × ℂ} {b : N → ℝ × ℂ} (ha : Continuous a)
    (ha0 : ∀ y, a y ≠ 0) (hb : Continuous b) (hb0 : ∀ y, b y ≠ 0) {P : Set (ℝ × M)}
    (hP : P.Finite) (hPS : ∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S) {H : ℝ → M → ℝ × ℂ}
    (hH : ContinuousOn (fun p : ℝ × M => H p.1 p.2) (Icc 0 1 ×ˢ K))
    (hH0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, (t, y) ∉ P → H t y ≠ 0)
    (hHa : ∀ y ∈ K, H 0 y = a y) (hHb : ∀ y ∈ K, D.transfer y (H 1 y) = b (D.across y)) :
    ∃ (P' : Finset (ℝ × M)) (J : D.JoinData (P' : Set (ℝ × M))),
      J.lowerMap = a ∧ J.upperMap = b ∧ (∀ p ∈ P', ∃ t, (t, p.2) ∈ P) ∧
      ∀ y ∈ D.coreᶜ ∩ K, (∀ t ∈ Icc (0 : ℝ) 1, r (t, y) = y) →
        ∀ t ∈ Icc (0 : ℝ) 1, J.joining t y = H (max 0 (min 1 (3 * t - 1))) y := by
  set b' : M → ℝ × ℂ := fun y => Ring.inverse (D.transfer y) (b (D.across y))
  have hinv : ∀ {y : M}, y ∉ D.core → ∀ v,
      D.transfer y (Ring.inverse (D.transfer y) v) = v ∧
        Ring.inverse (D.transfer y) (D.transfer y v) = v := fun {y} hy v => by
    exact ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ (D.isUnit_transfer hy)) v,
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (D.isUnit_transfer hy)) v⟩
  have hb'c : ContinuousOn b' D.coreᶜ := fun y hy =>
    (show ContinuousWithinAt (fun y => Ring.inverse (D.transfer y)) D.coreᶜ y by
      obtain ⟨u, hu⟩ := D.isUnit_transfer hy
      exact ((hu ▸ NormedRing.inverse_continuousAt u :
        ContinuousAt Ring.inverse (D.transfer y))).comp_continuousWithinAt
          (D.continuousOn_transfer y hy)).clm_apply
      ((hb.comp_continuousOn D.continuousOn_across) y hy)
  have hb'0 : ∀ y ∈ D.coreᶜ, b' y ≠ 0 := fun y hy e => hb0 (D.across y) (by
    rw [← (hinv hy (b (D.across y))).1,
      show Ring.inverse (D.transfer y) (b (D.across y)) = 0 from e,
      map_zero])
  obtain ⟨P', H', hP', hP'I, hP'P, hH'c, hH'0, hH'01, hH'K⟩ :=
    exists_homotopy_of_retraction hr hrU hr0 hr1 hrK
    hrS ha.continuousOn (fun y _ => ha0 y) hb'c hb'0 hP hPS hH hH0 fun y hy => ⟨hHa y hy, by
      show H 1 y = Ring.inverse (D.transfer y) (b (D.across y))
      rw [← hHb y hy, (hinv (disjoint_left.1 hK hy) _).2]⟩
  exact ⟨hP'.toFinset,
    { lowerMap := a
      upperMap := b
      joining := H'
      continuous_lowerMap := ha
      continuous_upperMap := hb
      mem_Ioo := fun q hq => hP'I q (hP'.mem_toFinset.1 hq)
      continuousOn_joining := hH'c.mono sdiff_subset
      lowerMap_ne_zero := ha0
      upperMap_ne_zero := hb0
      joining_ne_zero := fun q hq => hH'0 q ⟨hq.1, fun h => hq.2 (hP'.mem_toFinset.2 h)⟩
      joining_zero := fun y hy => (hH'01 y hy).1
      joining_one := fun y hy => by rw [(hH'01 y hy).2]; exact (hinv hy _).1 }, rfl, rfl,
      fun p hp => hP'P p (hP'.mem_toFinset.1 hp), hH'K⟩

end SpinC.TraceModel

end FloerTheory.NegativeDefinite

end
