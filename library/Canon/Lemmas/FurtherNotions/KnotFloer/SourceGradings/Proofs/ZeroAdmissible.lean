/-
The lower circles of a winding frame and the circles of the zero surgery are admissible.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LoopShift
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Admissible

/-!
# Admissibility of the zero surgery

On the radius of the basepoints the longitude passes once below them and once above.  A function
that is constant on the regions and vanishes between the two has there its jump across the longitude
and the opposite number.  So a non-negative domain of the lower circles and the circles of the zero
surgery does not jump across the longitude, and vanishes if the lower circles and the cores are
admissible.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.eq_zero_of_hasJump_loopShift`: no jump.
* `FloerAnalysis.Surgery.WindingFrame.isAdmissibleDiagram_zeroFamily`: admissibility.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

section Jump

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- **No jump across the longitude** of a non-negative function that is constant on the regions and
vanishes at the basepoint. -/
theorem eq_zero_of_hasJump_loopShift {g : S → ℤ}
    (hg : ContinuousOn g (circleSet F.lower ∪ circleSet (F.wound loopShift))ᶜ) {N : ℤ}
    (hN : ∀ θ, F.wound loopShift F.μ (Circle.exp θ) ∉ circleSet F.lower ∪ circleSet F.core →
      HasJump g (F.wound loopShift F.μ) θ N)
    (hpos : ∀ x ∉ circleSet F.lower ∪ circleSet (F.wound loopShift), 0 ≤ g x)
    (h0 : g F.wPoint = 0) : N = 0 := by
  have hw := F.isCurveFamily_wound isShift_loopShift
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hWc : IsClosed (circleSet (F.wound loopShift)) :=
    isClosed_iUnion_of_finite hw.isClosed_range
  have hband : Continuous fun y : ℝ => F.band F.μ (F.s₀, y) :=
    (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  obtain ⟨t₁, ht₁, e₁⟩ := exists_loopTurns_eq (v := 1) ⟨one_pos, by norm_num⟩
  obtain ⟨t₂, ht₂, e₂⟩ := exists_loopTurns_eq (v := 2) ⟨two_pos, by norm_num⟩
  have hmono := strictMonoOn_loopTurns
  have hI : ∀ {y : ℝ}, y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
    fun h => Ioo_subset_Icc_self h
  have hq : -(1 / 4 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by norm_num
  have hq' : (1 / 4 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by norm_num
  have h1 : t₁ < -(1 / 4) := (hmono.lt_iff_lt (hI ht₁) (hI hq)).1 (by
    rw [e₁]
    exact (loopTurns_mem_middle (by norm_num [abs_of_pos])).1)
  have h2 : 1 / 4 < t₂ := (hmono.lt_iff_lt (hI hq') (hI ht₂)).1 (by
    rw [e₂]
    exact (loopTurns_mem_middle (by norm_num [abs_of_pos])).2)
  -- the radius meets the longitude at these two heights only
  have hoff : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), y ≠ t₁ → y ≠ t₂ →
      F.band F.μ (F.s₀, y) ∉ circleSet F.lower ∪ circleSet (F.wound loopShift) := by
    intro y hy hy1 hy2 h
    have hya : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rcases h with h | h
    · exact F.notMem_lower hya h
    · obtain ⟨k, hk⟩ := (F.band_mem_wound_iff isShift_loopShift (p := (F.s₀, y)) hya).1 h
      simp only [loopShift] at hk
      have hv : loopTurns y = k := by
        have : (loopTurns y - k) * (2 * π) = 0 := by linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne')
      obtain ⟨h3, h4⟩ := loopTurns_mem hy
      rw [hv] at h3 h4
      have h3' : (0 : ℤ) < k := by exact_mod_cast h3
      have h4' : k < 3 := by exact_mod_cast h4
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact hy1 (hmono.injOn (hI hy) (hI ht₁) (by rw [hv, e₁, Int.cast_one]))
      · exact hy2 (hmono.injOn (hI hy) (hI ht₂) (by rw [hv, e₂, Int.cast_ofNat]))
  -- between them the function vanishes
  have hmid : ∀ y ∈ Ioo t₁ t₂, g (F.band F.μ (F.s₀, y)) = 0 := fun y hy => by
    rw [← h0]
    refine eq_of_continuousOn_of_isPreconnected hg
      (isPreconnected_Ioo.image (fun y => F.band F.μ (F.s₀, y)) hband.continuousOn) ?_
      (mem_image_of_mem _ hy) ⟨-(1 / 4), ⟨h1, by linarith⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hoff x ⟨ht₁.1.trans hx.1, hx.2.trans ht₂.2⟩ hx.1.ne' hx.2.ne
  -- the change at one of them
  have key : ∀ {t τ : ℝ} {k : ℕ}, t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → loopTurns t = k → 0 < τ →
      (∀ u ∈ Icc (-τ) τ, u ≠ 0 → F.band F.μ (F.s₀, t + u) ∉
        circleSet F.lower ∪ circleSet (F.wound loopShift)) → t ≠ 0 →
      g (F.band F.μ (F.s₀, t + τ)) - g (F.band F.μ (F.s₀, t - τ)) = -N := by
    intro t τ k ht hk hτ hu ht0
    have hta : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs : ∀ y, F.band F.μ (F.s₀ + loopShift t, y) = F.band F.μ (F.s₀, y) := fun y => by
      rw [loopShift, hk, show F.s₀ + -(2 * π * k) = F.s₀ + ((-k : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, (F.isBand _).periodic_int]
    have hp : F.wound loopShift F.μ (Circle.exp t) = F.band F.μ (F.s₀, t) := by
      rw [F.wound_self_exp _ hta, hs]
    have h := (F.sub_eq_of_radius isShift_loopShift
      (C := circleSet F.lower ∪ circleSet (F.wound loopShift))
      (C' := (⋃ j ∈ {j | j ≠ F.μ}, range (F.wound loopShift j)) ∪ circleSet F.lower)
      (hAc.union hWc) (((Set.toFinite _).isClosed_biUnion fun j _ => hw.isClosed_range j).union hAc)
      (by
        rintro x (hx | hx)
        · exact Or.inr (Or.inr hx)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
          rcases eq_or_ne j F.μ with rfl | hjk
          exacts [Or.inl hj, Or.inr (Or.inl (mem_biUnion hjk hj))])
      (fun u hu v hv => eq_of_continuousOn_of_isPreconnected hg
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hv
        (mem_connectedComponentIn hu)) hta
      (hN t (by
        rw [hp]
        exact fun h => h.elim (F.notMem_lower hta) (F.notMem_core hta ht0))) (by
        rw [hs, ← hp]
        rintro (h | h)
        · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hw.disjoint hj) h (mem_range_self _)
        · rw [hp] at h
          exact F.notMem_lower hta h) hτ fun u hu' hu0 => by
        rw [hs]
        exact hu u hu' hu0).2 (by
      rw [deriv_loopShift]
      have := mul_pos Real.two_pi_pos (deriv_loopTurns_pos ht)
      linarith)
    rwa [hs, hs] at h
  obtain ⟨τ₁, hτ₁, h3, h4⟩ : ∃ τ > 0, -(1 / 2) < t₁ - τ ∧ t₁ + τ < 0 :=
    ⟨min ((t₁ + 1 / 2) / 2) (1 / 4), lt_min (by linarith [ht₁.1]) (by norm_num),
      by linarith [min_le_left ((t₁ + 1 / 2) / 2) (1 / 4), ht₁.1],
      by linarith [min_le_right ((t₁ + 1 / 2) / 2) (1 / 4)]⟩
  obtain ⟨τ₂, hτ₂, h5, h6⟩ : ∃ τ > 0, t₂ + τ < 1 / 2 ∧ 0 < t₂ - τ :=
    ⟨min ((1 / 2 - t₂) / 2) (1 / 4), lt_min (by linarith [ht₂.2]) (by norm_num),
      by linarith [min_le_left ((1 / 2 - t₂) / 2) (1 / 4), ht₂.2],
      by linarith [min_le_right ((1 / 2 - t₂) / 2) (1 / 4)]⟩
  have k₁ := key (k := 1) ht₁ (by rw [e₁, Nat.cast_one]) hτ₁ (fun u hu hu0 =>
    hoff _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by simpa using hu0)
      (show t₁ + u < t₂ by linarith [hu.2]).ne)
    (by linarith)
  have k₂ := key (k := 2) ht₂ (by rw [e₂, Nat.cast_ofNat]) hτ₂ (fun u hu hu0 =>
    hoff _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ (show t₁ < t₂ + u by linarith [hu.1]).ne'
      (by simpa using hu0))
    (by linarith)
  rw [hmid _ ⟨by linarith, by linarith⟩] at k₁
  rw [hmid (t₂ - τ₂) ⟨by linarith, by linarith⟩] at k₂
  have p₁ := hpos _ (hoff (t₁ - τ₁) ⟨h3, by linarith⟩ (by linarith) (by linarith))
  have p₂ := hpos _ (hoff (t₂ + τ₂) ⟨by linarith, h5⟩ (by linarith) (by linarith))
  omega

end Jump

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- **The lower circles and the circles of the zero surgery are admissible**, if the lower circles
and the cores are. -/
theorem isAdmissibleDiagram_zeroFamily
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.wPoint}) :
    IsAdmissibleDiagram univ F.lower F.zeroFamily {F.wPoint} := by
  have : Nonempty S := ⟨F.wPoint⟩
  rw [IsAdmissibleDiagram, circleSet_zeroFamily]
  intro φ hφ hpos y hy
  have hprof := F.isWoundProfile_loopShift
  have ht : |(-(1 / 4) : ℝ)| < 1 := by norm_num [abs_of_pos]
  have hw : F.wPoint ∉ circleSet F.lower ∪ circleSet (F.wound loopShift) ∪ circleSet F.core := by
    rintro ((h | h) | h)
    exacts [F.notMem_lower ht h, F.notMem_loopShift (by norm_num [abs_of_pos]) h,
      F.notMem_core ht (by norm_num) h]
  have hcurves := hprof.iUnion_curve_triple hw
  have hφ' : (hprof.triple hw).IsMultiPeriodicDomain φ :=
    (hprof.triple hw).isMultiPeriodicDomain_of_pair (i := 0) (j := 1) (by decide)
      ⟨hφ.1, by rintro _ ⟨-, rfl⟩; exact hφ.2.1 _ rfl, hφ.2.2⟩
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hU : IsOpen (univ \ (circleSet F.lower ∪ circleSet (F.wound loopShift))) :=
    isOpen_univ.sdiff ((isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range).union
      (isClosed_iUnion_of_finite (F.isCurveFamily_wound hprof.isShift).isClosed_range))
  have hcont : ContinuousOn φ (circleSet F.lower ∪ circleSet (F.wound loopShift))ᶜ := by
    rw [compl_eq_univ_sdiff]
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.congr (f := fun _ => φ x) ?_
    filter_upwards [hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with z hz
    exact (hφ.1 x hx z hz).symm
  -- the jump across the longitude
  obtain ⟨N, hN⟩ := hprof.exists_hasJump hw hφ' F.μ
  obtain rfl : N = 0 := F.eq_zero_of_hasJump_loopShift hcont hN
    (fun x hx => hpos x ⟨mem_univ _, hx⟩) (hφ.2.1 _ rfl)
  have hzero := hprof.eq_zero_of_hasJump_zero hw (fun i p hi hp he =>
      hi (F.band_disjoint i F.μ p _ hp ht he))
    hadm (Z := fun _ => ∅) (fun _ _ h => h.elim)
    (fun _ _ => ⟨π, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, fun _ h => h.elim⟩) hφ' hN
    fun p hp _ => hpos p ⟨mem_univ _, fun h => hp (Or.inl h)⟩
  -- points on the cores
  obtain ⟨q, hq, hqD⟩ := (hprof.triple hw).dense_compl_curves.inter_open_nonempty _
    hU.connectedComponentIn ⟨y, mem_connectedComponentIn hy⟩
  rw [← hφ.1 y hy q hq]
  exact hzero q (hcurves ▸ hqD)

end FloerAnalysis.Surgery.WindingFrame

end
