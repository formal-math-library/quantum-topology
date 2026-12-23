/-
Lemmas only: the triple of the longitude that winds forth and back is admissible.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Domains
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Radius

/-!
# Admissibility of the triple of the bump

Put the basepoint between two turns of the returning longitude.  A domain that vanishes there and
is non-negative on both sides does not jump across the longitude.  So if the lower circles and the
cores form an admissible diagram, the triple of the bump is admissible, and a domain vanishes also
when it is non-negative only outside a set that leaves room in every lens.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.sub_eq_of_bumpPoint`: the change between two turns.
* `FloerAnalysis.Surgery.WindingFrame.eq_zero_of_nonneg_bump`: the vanishing.
* `FloerAnalysis.Surgery.WindingFrame.isAdmissible_bump`: admissibility.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

section Radius

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

omit [RiemannSurface S] in
/-- The points of the radius of the longitude above the core where the turns are not whole are off
the three families. -/
theorem radius_notMem_bump (n : ℕ) {t : ℝ} (h0 : t ≠ 0) (ht : |t| < 1)
    (h : ∀ m : ℤ, bumpTurns n t ≠ m) :
    F.band F.μ (F.s₀, t) ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core := by
  rintro ((h' | h') | h')
  · exact F.notMem_lower ht h'
  · obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (isShift_bumpShift n) (p := (F.s₀, t)) ht).1 h'
    simp only [bumpShift] at hk
    exact h k (mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith))
  · exact F.notMem_core ht h0 h'

/-- **Between two turns.**  A function that is constant on the regions changes between the
basepoints on both sides of a turn of the returning longitude by its jump. -/
theorem sub_eq_of_bumpPoint {n k : ℕ} (hk : k + 1 < n) {g : S → ℤ}
    (hg : ContinuousOn g
      (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)ᶜ) {N : ℤ}
    (hN : HasJump g (F.wound (bumpShift n) F.μ) (returnHeight n (k + 1)) N) :
    g (F.bumpPoint n k) - g (F.bumpPoint n (k + 1)) = N := by
  set C := circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hAc : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hBc : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite F.isCurveFamily_core.isClosed_range
  have hWc : IsClosed (circleSet (F.wound (bumpShift n))) :=
    isClosed_iUnion_of_finite hw.isClosed_range
  have hkn : (k : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  obtain ⟨ht, hv⟩ := returnHeight_spec (n := n) (v := k + 1) ⟨by linarith, by linarith⟩
  obtain ⟨ht₁, hv₁⟩ := bumpPoint_height (n := n) (j := k) (by omega)
  obtain ⟨ht₂, hv₂⟩ := bumpPoint_height (n := n) (j := k + 1) hk
  push_cast at ht₂ hv₂
  set t := returnHeight n (k + 1)
  set t₁ := returnHeight n (k + 1 / 2)
  set t₂ := returnHeight n (k + 1 + 1 / 2)
  have hanti := strictAntiOn_bumpTurns (n := n) (by omega)
  have hI : ∀ {x : ℝ}, x ∈ Ioo (1 / 2 : ℝ) (7 / 8) → x ∈ Icc (1 / 2 : ℝ) (7 / 8) :=
    fun hx => Ioo_subset_Icc_self hx
  have h₁ : t < t₁ := (hanti.lt_iff_gt (hI ht₁) (hI ht)).1 (by rw [hv, hv₁]; linarith)
  have h₂ : t₂ < t := (hanti.lt_iff_gt (hI ht) (hI ht₂)).1 (by rw [hv, hv₂]; linarith)
  -- between the two basepoints the turns are whole at the height `t` only
  have hoff : ∀ x ∈ Icc t₂ t₁, x ≠ t → F.band F.μ (F.s₀, x) ∉ C := by
    intro x hx hxt
    have hx' : x ∈ Icc (1 / 2 : ℝ) (7 / 8) := ⟨by linarith [hx.1, ht₂.1], by linarith [hx.2, ht₁.2]⟩
    refine F.radius_notMem_bump n (by linarith [hx'.1]) (abs_lt.2 ⟨by linarith [hx'.1],
      by linarith [hx'.2]⟩) fun m hm => hxt ?_
    have h3 : (k : ℝ) + 1 / 2 ≤ m := by
      rw [← hm, ← hv₁]
      exact (hanti.le_iff_ge (hI ht₁) hx').2 hx.2
    have h4 : (m : ℝ) ≤ k + 1 + 1 / 2 := by
      rw [← hm, ← hv₂]
      exact (hanti.le_iff_ge hx' (hI ht₂)).2 hx.1
    have h5 : (k : ℤ) < m := by
      by_contra! h
      have : (m : ℝ) ≤ k := by exact_mod_cast h
      linarith
    have h6 : m < (k : ℤ) + 2 := by
      by_contra! h
      have : ((k : ℤ) + 2 : ℝ) ≤ m := by exact_mod_cast h
      push_cast at this
      linarith
    obtain rfl : m = k + 1 := by omega
    push_cast at hm
    exact hanti.injOn hx' (hI ht) (hm.trans hv.symm)
  have hconst : ∀ a b : ℝ, t ∉ uIcc a b → uIcc a b ⊆ Icc t₂ t₁ →
      g (F.band F.μ (F.s₀, a)) = g (F.band F.μ (F.s₀, b)) := fun a b hab hs =>
    eq_of_continuousOn_of_isPreconnected hg (isPreconnected_uIcc.image _
      (((F.isBand F.μ).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn))
      (by rintro _ ⟨x, hx, rfl⟩; exact hoff x (hs hx) fun h => hab (h ▸ hx))
      ⟨a, left_mem_uIcc, rfl⟩ ⟨b, right_mem_uIcc, rfl⟩
  set τ := min (t₁ - t) (t - t₂)
  have hτ : 0 < τ := lt_min (by linarith) (by linarith)
  have hτ₁ : τ ≤ t₁ - t := min_le_left _ _
  have hτ₂ : τ ≤ t - t₂ := min_le_right _ _
  have hper : ∀ x, F.band F.μ (F.s₀ + bumpShift n t, x) = F.band F.μ (F.s₀, x) := fun x => by
    rw [bumpShift, hv, show F.s₀ + -(2 * π * ((k : ℝ) + 1)) =
      F.s₀ + ((-(k + 1) : ℤ) : ℝ) * (2 * π) by push_cast; ring, (F.isBand _).periodic_int]
  have ht1 : |t| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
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
      (mem_connectedComponentIn hu)) ht1 hN (by
      rw [← F.wound_self_exp _ ht1]
      rintro (h | h | h)
      · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hw.disjoint hj) h (mem_range_self _)
      · rw [F.wound_self_exp _ ht1, hper] at h
        exact F.notMem_lower ht1 h
      · rw [F.wound_self_exp _ ht1, hper] at h
        exact F.notMem_core ht1 (by linarith [ht.1]) h) hτ fun u hu hu0 => by
      rw [hper]
      exact hoff _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by simpa using hu0)).1 (by
    rw [deriv_bumpShift]
    nlinarith [deriv_bumpTurns_neg (n := n) (by omega) ht, Real.two_pi_pos])
  rw [hper, hper] at key
  have e₁ : g (F.bumpPoint n k) = g (F.band F.μ (F.s₀, t + τ)) :=
    hconst t₁ (t + τ) (fun h => by
      rw [uIcc_of_ge (by linarith)] at h
      linarith [h.1]) (by
      rw [uIcc_of_ge (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have e₂ : g (F.bumpPoint n (k + 1)) = g (F.band F.μ (F.s₀, t - τ)) := by
    rw [bumpPoint]
    push_cast
    exact hconst t₂ (t - τ) (fun h => by
      rw [uIcc_of_le (by linarith)] at h
      linarith [h.2]) (by
      rw [uIcc_of_le (by linarith)]
      exact Icc_subset_Icc le_rfl (by linarith))
  rw [e₁, e₂, key]

end Radius

section Triple

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {n j : ℕ}
  {hw : F.bumpPoint n j ∉
    circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
  (hj : 0 < j) (hjn : j + 1 < n) (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n j})

include hj hjn hadm

/-- **Vanishing.**  Let the lower circles and the cores be admissible for a basepoint between two
turns of the returning longitude.  A multi-periodic domain of the triple of the bump that is
non-negative outside a set that leaves room in every lens vanishes. -/
theorem eq_zero_of_nonneg_bump {Z : Fin d → Set (ℝ × ℝ)} (hZ : ∀ i, ∀ p ∈ Z i, |p.2| ≤ 1 / 2)
    (hZl : ∀ i, i ≠ F.μ → ∃ l ∈ Ioo 0 (2 * π), ∀ p ∈ Z i, p.1 ∈ uIcc π l) {φ : S → ℤ}
    (hφ : ((F.isWoundProfile_bumpShift n).triple hw).IsMultiPeriodicDomain φ)
    (hpos : ∀ p ∉ ⋃ i, ⋃ c, range (((F.isWoundProfile_bumpShift n).triple hw).curve i c),
      (∀ i, p ∉ F.band i '' Z i) → 0 ≤ φ p) :
    ∀ p ∉ ⋃ i, ⋃ c, range (((F.isWoundProfile_bumpShift n).triple hw).curve i c), φ p = 0 := by
  have hcurves := (F.isWoundProfile_bumpShift n).iUnion_curve_triple hw
  rw [hcurves] at hpos ⊢
  obtain ⟨N, hN⟩ := (F.isWoundProfile_bumpShift n).exists_hasJump hw hφ F.μ
  have hg : ContinuousOn φ
      (circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)ᶜ := by
    refine (hφ.isSplit 0).continuousOn.mono fun x hx h => hx ?_
    rw [← hcurves]
    rcases h with h | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · obtain ⟨i, -, h⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨i, h⟩
  -- the basepoints between the turns
  have hrad : ∀ k < n, 0 ≤ φ (F.bumpPoint n k) := fun k hk => by
    refine hpos _ (F.bumpPoint_notMem hk) ?_
    obtain ⟨ht, -⟩ := bumpPoint_height hk
    rintro i ⟨p, hp, he⟩
    have hp2 := hZ i p hp
    have ht1 : |returnHeight n (k + 1 / 2)| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain rfl := F.band_disjoint i F.μ p _ (hp2.trans_lt (by norm_num)) ht1 he
    have := ((F.isBand F.μ).injective p _ (hp2.trans_lt (by norm_num)) ht1 he).1
    rw [this, abs_of_pos (by linarith [ht.1])] at hp2
    linarith [ht.1]
  have hcross : ∀ k, k + 1 < n → φ (F.bumpPoint n k) - φ (F.bumpPoint n (k + 1)) = N :=
    fun k hk => by
      have hkn : (k : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hk
      obtain ⟨ht, hv⟩ := returnHeight_spec (n := n) (v := k + 1) ⟨by positivity, by linarith⟩
      have ht1 : |returnHeight n (k + 1)| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine F.sub_eq_of_bumpPoint hk hg (hN _ ?_)
      rw [F.wound_self_exp _ ht1, bumpShift, hv, show F.s₀ + -(2 * π * ((k : ℝ) + 1)) =
        F.s₀ + ((-(k + 1) : ℤ) : ℝ) * (2 * π) by push_cast; ring, (F.isBand _).periodic_int]
      exact fun h => h.elim (F.notMem_lower ht1) (F.notMem_core ht1 (by linarith [ht.1]))
  have hφw : φ (F.bumpPoint n j) = 0 := (hφ 0).2.1 _ ⟨(0 : Fin 1), rfl⟩
  obtain rfl : N = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have h1 := hcross k (by omega)
    have h2 := hcross (k + 1) hjn
    have h3 := hrad k (by omega)
    have h4 := hrad (k + 1 + 1) hjn
    simp only [Nat.succ_eq_add_one] at hφw
    omega
  refine (F.isWoundProfile_bumpShift n).eq_zero_of_hasJump_zero hw (fun i p hi hp he => hi ?_) hadm
    hZ hZl hφ hN hpos
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := j) (by omega)
  exact F.band_disjoint i F.μ p _ hp (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) he

/-- **The triple of the bump is admissible.** -/
theorem isAdmissible_bump : ((F.isWoundProfile_bumpShift n).triple hw).IsAdmissible := by
  have key : ∀ φ, ((F.isWoundProfile_bumpShift n).triple hw).IsMultiPeriodicDomain φ →
      (∀ p ∉ ⋃ i, ⋃ c, range (((F.isWoundProfile_bumpShift n).triple hw).curve i c), 0 ≤ φ p) →
      ∀ p ∉ ⋃ i, ⋃ c, range (((F.isWoundProfile_bumpShift n).triple hw).curve i c), φ p = 0 :=
    fun φ hφ hpos => F.eq_zero_of_nonneg_bump hj hjn hadm (Z := fun _ => ∅) (fun _ _ h => h.elim)
      (fun _ _ => ⟨π, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, fun _ h => h.elim⟩) hφ
      fun p hp _ => hpos p hp
  rintro φ hφ ⟨p, hp, hne⟩
  constructor
  · by_contra! h
    refine hne (neg_eq_zero.1 (key (-φ) hφ.neg (fun q hq => ?_) p hp))
    exact neg_nonneg.2 (h q hq)
  · by_contra! h
    exact hne (key φ hφ h p hp)

end Triple

end FloerAnalysis.Surgery.WindingFrame

end
