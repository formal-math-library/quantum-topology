/-
Periodic domains of the cores of a winding frame.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SideTests
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.Naturality.PeriodicSums
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame

/-!
# Periodic domains of a winding frame

The knot of a winding frame is null-homologous: the map of the frame to the circle has degree one
on the meridian and degree zero on the lower circles and the other cores.  So a periodic domain of
the lower circles and the cores does not jump across the meridian, and has one value at the two
basepoints.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.apply_zPoint_of_isPeriodicDomain`.
-/

open scoped Manifold Topology Real
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **A periodic domain of the lower circles and the cores has one value at both basepoints.** -/
theorem apply_zPoint_of_isPeriodicDomain (F : WindingFrame S d) {O : Set S} {φ : S → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core) O φ) :
    φ F.zPoint = φ F.wPoint := by
  have := F.isOfType.compactSpace
  have ha := F.isCurveFamily_lower
  have hb := F.isCurveFamily_core
  have hreg := DomainBoundary.eq_on_regions_of_isPeriodicDomain hφ
  choose A hA using exists_hasJump_of_isPeriodicDomain ha hb F.crosses_lower_core hφ
  choose B hB using exists_hasJump_of_isPeriodicDomain hb ha (MOV.crosses_symm F.crosses_lower_core)
    (isPeriodicDomain_swap hφ)
  -- no jump across the meridian
  have h0 : B F.μ = 0 := by
    have hc (i : Fin 2) : IsCurveFamily (![F.lower, F.core] i) := by fin_cases i <;> assumption
    choose H hH using fun k => exists_isCircleLift F.map (hb.continuous k)
    have h := sum_jump_mul_degree_eq_zero hc (f := φ) (A := ![A, B]) (u := F.map)
      (H := ![fun _ _ => 0, H]) (n := ![0, fun j => if j = F.μ then 1 else 0]) ?_ ?_ ?_ ?_ ?_
    · simpa [Fin.sum_univ_two] using h
    · have hfin (k l) : (range (F.lower k) ∩ range (F.core l)).Finite :=
        (finite_curves_inter ha hb F.crosses_lower_core).subset
          (inter_subset_inter (subset_iUnion (fun k => range (F.lower k)) k)
            (subset_iUnion (fun l => range (F.core l)) l))
      intro i j hij k l
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hfin k l, inter_comm _ _ ▸ hfin l k, absurd rfl hij]
    · intro p hp
      refine DomainBoundary.eventually_eq_of_regions (DomainBoundary.isClosed_curves ha)
        (DomainBoundary.isClosed_curves hb) hreg fun h => hp ?_
      rcases h with h | h
      exacts [mem_iUnion.2 ⟨0, h⟩, mem_iUnion.2 ⟨1, h⟩]
    · intro i k θ h
      fin_cases i
      · exact hA k θ fun h' => h (mem_iUnion₂.2 ⟨1, by decide, h'⟩)
      · exact hB k θ fun h' => h (mem_iUnion₂.2 ⟨0, by decide, h'⟩)
    · intro i k
      fin_cases i
      exacts [isCircleLift_zero (F.map_lower k), hH k]
    · intro i k θ
      fin_cases i
      · simp
      · simpa [apply_ite (Int.cast : ℤ → ℝ), ite_mul] using F.degree_core k (H k) (hH k) θ
  -- the two sides of the meridian
  obtain ⟨κ, -, hκ⟩ := FloerTheory.TorsionNonvanishing.exists_band_jump (F.isBand F.μ)
    (hb.injective F.μ) (hb.contMDiff F.μ) (hb.velocity_ne_zero F.μ) (F.core_exp F.μ)
  have hcore : F.core F.μ (Circle.exp F.s₀) = F.band F.μ (F.s₀, 0) := F.core_exp F.μ F.s₀
  have hlow : F.core F.μ (Circle.exp F.s₀) ∉ circleSet F.lower := hcore ▸ F.notMem_lower (by simp)
  have hside := hκ φ F.s₀ 0 ?_ (h0 ▸ hB F.μ F.s₀ hlow)
  · have hrad {s t : ℝ} (h : ∀ r ∈ uIcc s t, r ≠ 0 ∧ |r| < 1) :
        φ (F.band F.μ (F.s₀, t)) = φ (F.band F.μ (F.s₀, s)) := by
      have hoff : (fun r => F.band F.μ (F.s₀, r)) '' uIcc s t ⊆
          (circleSet F.lower ∪ circleSet F.core)ᶜ := by
        rintro _ ⟨r, hr, rfl⟩
        exact not_or.2 ⟨F.notMem_lower (h r hr).2, F.notMem_core (h r hr).2 (h r hr).1⟩
      exact hreg _ (hoff (mem_image_of_mem _ left_mem_uIcc)) _
        ((isPreconnected_uIcc.image _ ((F.isBand F.μ).contMDiff.continuous.comp
          (by fun_prop)).continuousOn).subset_connectedComponentIn
            (mem_image_of_mem _ left_mem_uIcc) hoff (mem_image_of_mem _ right_mem_uIcc))
    obtain ⟨r, hr, hr0⟩ := (hside.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
    rw [mul_zero, sub_eq_zero] at hr
    refine (hrad (s := r) fun t ht => ?_).trans (hr.trans (hrad (s := -(1 / 4)) fun t ht => ?_))
    · rw [uIcc_of_le hr0.2.le] at ht
      exact ⟨(hr0.1.trans_le ht.1).ne', abs_lt.2 ⟨by linarith [hr0.1, ht.1], by linarith [ht.2]⟩⟩
    · rw [uIcc_of_le (neg_le_neg hr0.2.le)] at ht
      exact ⟨(ht.2.trans_lt (neg_neg_of_pos hr0.1)).ne,
        abs_lt.2 ⟨by linarith [ht.1], by linarith [hr0.1, ht.2]⟩⟩
  · have ho : ∀ᶠ y in 𝓝 (F.core F.μ (Circle.exp F.s₀)), y ∉ circleSet F.lower ∧
        ∀ j, j ≠ F.μ → y ∉ range (F.core j) := by
      refine Eventually.and ((DomainBoundary.isClosed_curves ha).isOpen_compl.mem_nhds hlow)
        (eventually_all.2 fun j => ?_)
      by_cases hj : j = F.μ
      · exact Eventually.of_forall fun _ h => absurd hj h
      · filter_upwards [(isCompact_range (hb.continuous j)).isClosed.isOpen_compl.mem_nhds
          fun h => disjoint_left.1 (hb.disjoint hj) h (mem_range_self _)] with y hy _ using hy
    filter_upwards [ho] with y hy hyμ
    refine DomainBoundary.eventually_eq_of_regions (DomainBoundary.isClosed_curves ha)
      (DomainBoundary.isClosed_curves hb) hreg fun h => h.elim hy.1 fun h' => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    by_cases hjμ : j = F.μ
    exacts [hyμ (hjμ ▸ hj), hy.2 j hjμ hj]

end FloerAnalysis.Surgery.WindingFrame
