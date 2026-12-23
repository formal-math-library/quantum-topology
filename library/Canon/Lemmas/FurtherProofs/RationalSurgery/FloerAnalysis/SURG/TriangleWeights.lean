/-
Points that weigh every periodic domain of the coarse picture of the surgery triangle to zero.
-/
import Canon.Lemmas.FloerAnalysis.Diag.BalancedArea
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleThin

/-!
# Weights of the coarse regions

When the coarse picture is admissible its regions have positive integral areas for which every
periodic domain has area zero.  Taking as many points in each region as its area gives a finite
set of points that filters the complexes of the surgery triangle.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_weighted_points`: the points.
-/

open scoped Manifold Topology
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- A non-empty open subset of a surface is infinite. -/
theorem infinite_of_isOpen {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {O : Set S}
    (hO : IsOpen O) {x : S} (hx : x ∈ O) : O.Infinite := by
  set e := chartAt ℂ x
  have hV : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x))) ?_
    refine (e.continuousAt_symm (e.map_source (mem_chart_source ℂ x))).preimage_mem_nhds ?_
    rw [e.left_inv (mem_chart_source ℂ x)]
    exact hO.mem_nhds hx
  exact ((infinite_of_mem_nhds (e x) hV).image (e.symm.injOn.mono inter_subset_left)).mono
    (image_subset_iff.2 inter_subset_right)

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} (F : TriangleFrame S t)

/-- **The weighted points.**  Finitely many points off the coarse picture, at least one in each
region, on which every coarse periodic domain has total zero. -/
theorem exists_weighted_points
    (hadm : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
      (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) :
    ∃ z : Finset S, (↑z ⊆ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) ∧
      (∀ x ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), ∃ p ∈ z,
        p ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) x) ∧
      ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
        ∑ p ∈ z, φ p = 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set T := univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) with hT
  obtain ⟨B, hB, -, hBoff, hmeet⟩ := F.exists_finite_meets_coarse finite_empty
    (empty_disjoint _)
  rw [show (circleSet F.lower ∪ circleSet F.coarseSystem)ᶜ = T by rw [hT, compl_eq_univ_sdiff]]
    at hmeet
  set R : Finset (Set S) := (hB.toFinset.filter (· ∈ T)).image (connectedComponentIn T) with hR
  have hrep : ∀ r : R, ∃ x ∈ T, connectedComponentIn T x = r.1 := fun r => by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.1 r.2
    exact ⟨x, (Finset.mem_filter.1 hx).2, he⟩
  choose rep hrepT hrepr using hrep
  have hcover : ∀ x ∈ T, ∃ r : R, x ∈ r.1 := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hmeet x hx.2
    have hyT : y ∈ T := connectedComponentIn_subset _ _ hyx
    exact ⟨⟨_, Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hB.mem_toFinset.2 hy, hyT⟩, rfl⟩⟩,
      show x ∈ connectedComponentIn T y from connectedComponentIn_eq hyx ▸
        mem_connectedComponentIn hx⟩
  let res : (S → ℤ) →+ (R → ℤ) := AddMonoidHom.mk' (fun f r => f (rep r)) fun _ _ => rfl
  set P := (periodicDomains univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}).map res
  have hconst : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem)
      {F.base} φ → ∀ r : R, ∀ x ∈ r.1, φ x = res φ r := fun φ hφ r x hx =>
    hφ.1 (rep r) (hrepT r) x (by rw [hrepr r]; exact hx)
  obtain ⟨a, ha, ha0⟩ := Diag.exists_pos_area P (by
    rintro _ ⟨φ, hφ, rfl⟩ hpos
    have hφ' := mem_periodicDomains.1 hφ
    have h0 := hadm φ hφ' fun v hv => by
      obtain ⟨r, hr⟩ := hcover v hv
      rw [hconst φ hφ' r v hr]
      exact hpos r
    exact funext fun r => h0 _ (hrepT r))
  -- integral areas
  set N : ℕ := ∏ r, (a r).den with hN
  have hN0 : (0 : ℚ) < N := by
    rw [hN]
    exact_mod_cast Finset.prod_pos fun r _ => (a r).den_pos
  have hint : ∀ r, ∃ n : ℕ, 0 < n ∧ (n : ℚ) = N * a r := fun r => by
    obtain ⟨c, hc⟩ : (a r).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hnum : 0 < (a r).num := Rat.num_pos.2 (ha r)
    have hval : ((c * (a r).num.toNat : ℕ) : ℚ) = N * a r := by
      rw [hc]
      push_cast
      rw [show ((a r).num.toNat : ℚ) = ((a r).num : ℚ) by
        exact_mod_cast Int.toNat_of_nonneg hnum.le, ← Rat.mul_den_eq_num (a r)]
      ring
    refine ⟨_, ?_, hval⟩
    have : (0 : ℚ) < ((c * (a r).num.toNat : ℕ) : ℚ) := hval ▸ mul_pos hN0 (ha r)
    exact_mod_cast this
  choose n hn hna using hint
  have hpick : ∀ r : R, ∃ s : Finset S, ↑s ⊆ r.1 ∧ s.card = n r := fun r => by
    have hTo : IsOpen T := by
      rw [hT, ← compl_eq_univ_sdiff]
      exact ((isClosed_iUnion_of_finite fun k =>
        (isCompact_range (F.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed).union
          (by
            rw [circleSet_coarseSystem]
            exact (isClosed_iUnion_of_finite fun k => (isCompact_range
              (F.isSmoothEmbedding_meridianSystem k).isEmbedding.continuous).isClosed).union
              (isClosed_iUnion_of_finite fun k => (isCompact_range
                (F.isCurveFamily_coreLongitude.continuous k)).isClosed))).isOpen_compl
    exact (infinite_of_isOpen (hrepr r ▸ hTo.connectedComponentIn)
      (hrepr r ▸ mem_connectedComponentIn (hrepT r))).exists_subset_card_eq (n r)
  choose s hs hcard using hpick
  have hdisj : ∀ r ∈ (Finset.univ : Finset R), ∀ r' ∈ (Finset.univ : Finset R), r ≠ r' →
      Disjoint (s r) (s r') := fun r _ r' _ hne => Finset.disjoint_left.2 fun x hx hx' =>
    hne (Subtype.ext (by
      have h1 : x ∈ connectedComponentIn T (rep r) := (hrepr r).symm ▸ hs r hx
      have h2 : x ∈ connectedComponentIn T (rep r') := (hrepr r').symm ▸ hs r' hx'
      rw [← hrepr r, ← hrepr r', connectedComponentIn_eq h1, connectedComponentIn_eq h2]))
  refine ⟨Finset.univ.biUnion s, fun x hx => ?_, fun x hx => ?_, fun φ hφ => ?_⟩
  · obtain ⟨r, -, hxr⟩ := Finset.mem_biUnion.1 hx
    exact connectedComponentIn_subset T (rep r) (hrepr r ▸ hs r hxr)
  · obtain ⟨r, hr⟩ := hcover x hx
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (hcard r ▸ hn r)
    refine ⟨p, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, hp⟩, ?_⟩
    rw [← connectedComponentIn_eq (hrepr r ▸ hr), hrepr r]
    exact hs r hp
  · have h0 := ha0 _ ⟨φ, mem_periodicDomains.2 hφ, rfl⟩
    rw [Finset.sum_biUnion hdisj]
    have hsum : ∀ r, ∑ p ∈ s r, φ p = n r * res φ r := fun r => by
      rw [Finset.sum_congr rfl fun p hp => hconst φ hφ r p (hs r hp), Finset.sum_const,
        hcard r, nsmul_eq_mul]
    simp only [hsum]
    have : ((∑ r, (n r : ℤ) * res φ r : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [hna, mul_assoc, ← Finset.mul_sum, h0, mul_zero]
    exact_mod_cast this

end TriangleFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
