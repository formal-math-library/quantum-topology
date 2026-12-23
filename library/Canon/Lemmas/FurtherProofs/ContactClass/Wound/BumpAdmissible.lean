/-
Lemmas only: the lower circles and the longitude that winds forth and back are admissible.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Admissible

/-!
# Admissibility beside the longitude

Put the basepoint before the first turn of the returning longitude.  Then it lies beside the
longitude, and a function that is constant on the regions changes by its jump on the way to the
other side, and by the opposite number on the way past the first turn.  So a non-negative domain
of the lower circles and the wound family does not jump across the longitude, and vanishes if the
lower circles and the cores are admissible.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_sub_eq_of_bumpPoint`: the other side.
* `FloerAnalysis.Surgery.WindingFrame.isAdmissibleDiagram_bump_zero`: admissibility.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

section Side

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- **The other side.**  A function that is constant on the regions takes on the other side of the
longitude its value at the basepoint before the first turn and the jump. -/
theorem exists_sub_eq_of_bumpPoint {n : ℕ} (hn : 0 < n) {g : S → ℤ}
    (hg : ContinuousOn g
      (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)ᶜ) {N : ℤ}
    (hN : ∀ θ, F.wound (bumpShift n) F.μ (Circle.exp θ) ∉ circleSet F.lower ∪ circleSet F.core →
      HasJump g (F.wound (bumpShift n) F.μ) θ N) :
    ∃ q ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core,
      g q - g (F.bumpPoint n 0) = N := by
  set C := circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hBc : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite F.isCurveFamily_core.isClosed_range
  have hWc : IsClosed (circleSet (F.wound (bumpShift n))) :=
    isClosed_iUnion_of_finite hw.isClosed_range
  have hband := (F.isBand F.μ).contMDiff.continuous
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- no lower circle on the radii next to that of the longitude
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ : ∃ v : ℝ, v ∈ Ioo (0 : ℝ) (1 / 2) ∧
      ∀ x ∈ Icc (F.s₀ - 2 * π * v) F.s₀, ∀ t : ℝ, |t| < 1 →
        F.band F.μ (x, t) ∉ circleSet F.lower := by
    have hU : {x : ℝ | F.band F.μ (x, 0) ∉ circleSet F.lower} ∈ 𝓝 F.s₀ :=
      (hAc.isOpen_compl.preimage (hband.comp (by fun_prop))).mem_nhds
        (F.notMem_lower (by simp))
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
    have hπ := Real.two_pi_pos
    refine ⟨min (1 / 4) (ε / 2 / (2 * π)), ⟨by positivity, (min_le_left _ _).trans_lt
      (by norm_num)⟩, fun x hx t ht hm => ?_⟩
    have h1 : 2 * π * min (1 / 4) (ε / 2 / (2 * π)) ≤ ε / 2 := by
      calc 2 * π * min (1 / 4) (ε / 2 / (2 * π)) ≤ 2 * π * (ε / 2 / (2 * π)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hπ.le
        _ = ε / 2 := mul_div_cancel₀ _ hπ.ne'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have hxb : x ∈ Metric.ball F.s₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact h hxb (mem_iUnion.2 ⟨i, ((F.isRadial F.μ).mem_iff i (x, 0) (by simp)).2
      (((F.isRadial F.μ).mem_iff i (x, t) ht).1 hi)⟩)
  obtain ⟨ht, hvt⟩ := returnHeight_spec (n := n) (v := v) ⟨hv0, by linarith⟩
  obtain ⟨ht₀, hvt₀⟩ := bumpPoint_height (n := n) (j := 0) hn
  have hbp : F.bumpPoint n 0 = F.band F.μ (F.s₀, returnHeight n ((0 : ℕ) + 1 / 2)) := rfl
  push_cast at ht₀ hvt₀ hbp
  set t := returnHeight n v
  set t₀ := returnHeight n (0 + 1 / 2)
  have hanti := strictAntiOn_bumpTurns hn
  have hI : ∀ {x : ℝ}, x ∈ Ioo (1 / 2 : ℝ) (7 / 8) → x ∈ Icc (1 / 2 : ℝ) (7 / 8) :=
    fun hx => Ioo_subset_Icc_self hx
  have htt₀ : t₀ < t := (hanti.lt_iff_gt (hI ht) (hI ht₀)).1 (by rw [hvt, hvt₀]; linarith)
  have hπ := Real.two_pi_pos
  have hs : F.s₀ + bumpShift n t = F.s₀ - 2 * π * v := by rw [bumpShift, hvt]; ring
  -- the corner between the two radii carries only the longitude
  have hoff : ∀ x ∈ Icc (F.s₀ - 2 * π * v) F.s₀, ∀ y ∈ Icc t₀ (7 / 8),
      x ≠ F.s₀ - 2 * π * bumpTurns n y → F.band F.μ (x, y) ∉ C := by
    intro x hx y hy hne
    have hy1 : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1, ht₀.1], by linarith [hy.2]⟩
    rintro ((h | h) | h)
    · exact hv x hx y hy1 h
    · obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (isShift_bumpShift n) (p := (x, y)) hy1).1 h
      simp only [bumpShift] at hk
      have h1 := (bumpTurns_mem n y).1
      have h2 : bumpTurns n y ≤ 1 / 2 := by
        have := (hanti.le_iff_ge ⟨by linarith [hy.1, ht₀.1], hy.2⟩ (hI ht₀)).2 hy.1
        linarith
      have h3 : (k : ℝ) < 1 := by
        by_contra! h
        nlinarith [hx.2]
      have h4 : (-1 : ℝ) < k := by
        by_contra! h
        nlinarith [hx.1]
      have h3' : k < 1 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      obtain rfl : k = 0 := by omega
      exact hne (by rw [hk]; push_cast; ring)
    · exact F.band_notMem_core (p := (x, y)) hy1 (by linarith [hy.1, ht₀.1]) h
  have hs0 : F.s₀ - 2 * π * v ∈ Icc (F.s₀ - 2 * π * v) F.s₀ := ⟨le_rfl, by nlinarith⟩
  have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcore : F.band F.μ (F.s₀ - 2 * π * v, t) ∉ circleSet F.core :=
    F.band_notMem_core (p := (_, t)) ht1 (by linarith [ht.1])
  set τ := min (7 / 8 - t) (t - t₀)
  have hτ : 0 < τ := lt_min (by linarith [ht.2]) (by linarith)
  have hτ₁ : τ ≤ 7 / 8 - t := min_le_left _ _
  have hτ₂ : τ ≤ t - t₀ := min_le_right _ _
  have hvert : ∀ y ∈ Icc t₀ (7 / 8), y ≠ t → F.band F.μ (F.s₀ - 2 * π * v, y) ∉ C :=
    fun y hy hyt => hoff _ hs0 y hy fun h => hyt (hanti.injOn
      ⟨by linarith [hy.1, ht₀.1], hy.2⟩ (hI ht) (by rw [hvt]; nlinarith))
  have key := (F.sub_eq_of_radius (isShift_bumpShift n) (C := C)
    (C' := (⋃ j ∈ {j | j ≠ F.μ}, range (F.wound (bumpShift n) j)) ∪
      (circleSet F.lower ∪ circleSet F.core))
    ((hAc.union hWc).union hBc)
    (((Set.toFinite _).isClosed_biUnion fun j _ => hw.isClosed_range j).union (hAc.union hBc))
    (by
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        rcases eq_or_ne j F.μ with rfl | hjk
        exacts [Or.inl hj, Or.inr (Or.inl (mem_biUnion hjk hj))]
      · exact Or.inr (Or.inr (Or.inr hx)))
    (fun u hu v hv => eq_of_continuousOn_of_isPreconnected hg
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hv
      (mem_connectedComponentIn hu)) ht1
    (hN t (by
      rw [F.wound_self_exp _ ht1, hs]
      exact fun h => h.elim (hv _ hs0 t ht1) hcore)) (by
      rw [hs]
      rintro (h | h | h)
      · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
        rw [← hs, ← F.wound_self_exp _ ht1] at h
        exact disjoint_left.1 (hw.disjoint hj) h (mem_range_self _)
      · exact hv _ hs0 t ht1 h
      · exact hcore h) hτ fun u hu hu0 => by
      rw [hs]
      exact hvert _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by simpa using hu0)).1 (by
    rw [deriv_bumpShift]
    nlinarith [deriv_bumpTurns_neg hn ht])
  rw [hs] at key
  have e₁ : g (F.band F.μ (F.s₀ - 2 * π * v, t - τ)) =
      g (F.band F.μ (F.s₀ - 2 * π * v, t₀)) :=
    eq_of_continuousOn_of_isPreconnected hg (isPreconnected_Icc.image
      (fun y => F.band F.μ (F.s₀ - 2 * π * v, y)) (hband.comp (by fun_prop)).continuousOn)
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact hvert y ⟨hy.1, by linarith [hy.2, ht.2]⟩ (by linarith [hy.2]))
      ⟨t - τ, ⟨by linarith, le_rfl⟩, rfl⟩ ⟨t₀, ⟨le_rfl, by linarith⟩, rfl⟩
  have e₂ : g (F.band F.μ (F.s₀ - 2 * π * v, t₀)) = g (F.band F.μ (F.s₀, t₀)) :=
    eq_of_continuousOn_of_isPreconnected hg (isPreconnected_Icc.image
      (fun x => F.band F.μ (x, t₀)) (hband.comp (by fun_prop)).continuousOn)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact hoff x hx t₀ ⟨le_rfl, by linarith [ht₀.2]⟩ fun h => by
          rw [hvt₀] at h
          nlinarith [hx.1])
      ⟨_, ⟨le_rfl, hs0.2⟩, rfl⟩ ⟨F.s₀, ⟨hs0.2, le_rfl⟩, rfl⟩
  refine ⟨_, hvert (t + τ) ⟨by linarith, by linarith⟩ (by linarith), ?_⟩
  rw [← key, e₁, e₂, hbp]

end Side

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {n : ℕ}

/-- **The lower circles and the wound family are admissible** for the basepoint before the first
turn of the returning longitude, if the lower circles and the cores are. -/
theorem isAdmissibleDiagram_bump_zero (hn : 2 ≤ n)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 0}) :
    IsAdmissibleDiagram univ F.lower (F.wound (bumpShift n)) {F.bumpPoint n 0} := by
  intro φ hφ hpos y hy
  have hprof := F.isWoundProfile_bumpShift n
  have hw := F.bumpPoint_notMem (n := n) (j := 0) (by omega)
  have hcurves := hprof.iUnion_curve_triple hw
  have hφ' : (hprof.triple hw).IsMultiPeriodicDomain φ :=
    (hprof.triple hw).isMultiPeriodicDomain_of_pair (i := 0) (j := 1) (by decide)
      ⟨hφ.1, by rintro _ ⟨-, rfl⟩; exact hφ.2.1 _ rfl, hφ.2.2⟩
  have hcont : ContinuousOn φ
      (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)ᶜ := by
    refine (hφ'.isSplit 0).continuousOn.mono fun x hx h => hx ?_
    rw [← hcurves]
    rcases h with h | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · obtain ⟨i, -, h⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨i, h⟩
  have hpos' : ∀ x ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core,
      0 ≤ φ x := fun x hx => hpos x ⟨mem_univ _, fun h => hx (Or.inl h)⟩
  have h0 : φ (F.bumpPoint n 0) = 0 := hφ.2.1 _ rfl
  -- the jump across the longitude
  obtain ⟨N, hN⟩ := hprof.exists_hasJump hw hφ' F.μ
  obtain rfl : N = 0 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨ht, hv⟩ := returnHeight_spec (n := n) (v := 1) ⟨one_pos, by linarith⟩
    have ht1 : |returnHeight n 1| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := F.sub_eq_of_bumpPoint (n := n) (k := 0) (by omega) hcont (N := N) (by
      rw [Nat.cast_zero, zero_add]
      refine hN _ ?_
      rw [F.wound_self_exp _ ht1, bumpShift, hv, show F.s₀ + -(2 * π * 1) =
        F.s₀ + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, (F.isBand _).periodic_int]
      exact fun h => h.elim (F.notMem_lower ht1) (F.notMem_core ht1 (by linarith [ht.1])))
    obtain ⟨q, hq, h2⟩ := F.exists_sub_eq_of_bumpPoint (by omega) hcont hN
    have h3 := hpos' q hq
    have h4 := hpos' _ (F.bumpPoint_notMem (n := n) (j := 0 + 1) (by omega))
    omega
  have hzero := hprof.eq_zero_of_hasJump_zero hw (fun i p hi hp he => hi (by
      obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 0) (by omega)
      exact F.band_disjoint i F.μ p _ hp (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) he))
    hadm (Z := fun _ => ∅) (fun _ _ h => h.elim)
    (fun _ _ => ⟨π, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, fun _ h => h.elim⟩) hφ' hN
    fun p hp _ => hpos' p hp
  -- points on the cores
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hU : IsOpen (univ \ (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)))) :=
    isOpen_univ.sdiff ((isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range).union
      (isClosed_iUnion_of_finite (F.isCurveFamily_wound hprof.isShift).isClosed_range))
  obtain ⟨q, hq, hqD⟩ := (hprof.triple hw).dense_compl_curves.inter_open_nonempty _
    hU.connectedComponentIn ⟨y, mem_connectedComponentIn hy⟩
  rw [← hφ.1 y hy q hq]
  exact hzero q (hcurves ▸ hqD)

end FloerAnalysis.Surgery.WindingFrame

end
