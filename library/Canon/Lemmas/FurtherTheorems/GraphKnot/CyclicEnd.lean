/-
Hyperbolic 3-manifolds with an end whose group is cyclic.
-/
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.Displacement
import Canon.Lemmas.Hyperbolic.StructureTransport

/-!
# Ends with cyclic group

A complete hyperbolic 3-manifold of finite volume which is not compact has arbitrarily short loops,
and they lie outside any given compact set.  If the fundamental group of the complement of a compact
set has cyclic image then these loops are powers of one element, which therefore is parabolic, and a
horoball lies over the end.  Only the powers of that element identify points of the horoball, so the
volume is infinite.

## Main results

* `FurtherTheorems.GraphKnot.volume_eq_top_of_isOpenEmbedding`: a hyperbolic manifold with an end of
  cyclic group has infinite volume.
-/

noncomputable section

open Set Metric Topology Hyperbolic
open scoped MatrixGroups

namespace FurtherTheorems.GraphKnot

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- A sequence of points whose translates are uniformly far apart makes the volume infinite. -/
theorem volume_eq_top_of_separated {q : ℕ → UpperHalfSpace} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ m n, ∀ γ ∈ S.Γ, dist (q m) (γ (q n)) < 2 * δ → m = n ∧ γ = 1) : S.volume = ⊤ := by
  have hdist : ∀ {m n : ℕ} {x : UpperHalfSpace} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace},
      x ∈ ball (q n) δ → γ x ∈ ball (q m) δ → dist (q m) (γ (q n)) < 2 * δ :=
    fun {m n x γ} h1 h2 => by
      have h3 : dist (q m) (γ (q n)) ≤ dist (q m) (γ x) + dist (γ x) (γ (q n)) :=
        dist_triangle _ _ _
      rw [γ.dist_eq] at h3
      rw [mem_ball] at h1 h2
      rw [dist_comm] at h2
      linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun n => ball (q n) δ) := fun m n hmn =>
    disjoint_left.2 fun x hm hn => hmn (h m n 1 S.Γ.one_mem (hdist hn hm)).1
  have hv : MeasureTheory.volume (⋃ n, ball (q n) δ) = ⊤ := by
    rw [MeasureTheory.measure_iUnion hdisj fun n => measurableSet_ball]
    simp_rw [UpperHalfSpace.volume_ball_eq _ (q 0)]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (measure_ball_pos _ _ hδ).ne'
  refine top_unique (hv ▸ le_iSup₂ (f := fun B _ => MeasureTheory.volume B) (⋃ n, ball (q n) δ)
    ⟨MeasurableSet.iUnion fun n => measurableSet_ball, fun g hg hg1 => disjoint_left.2 ?_⟩)
  rintro _ ⟨x, hx, rfl⟩ hgx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  obtain ⟨m, hm⟩ := mem_iUnion.1 hgx
  exact hg1 (h m n g hg (hdist hn hm)).2

/-- A noncompact space with a structure of finite volume has arbitrarily short loops. -/
theorem exists_dist_lt (hS : S.volume ≠ ⊤) (hX : ¬ CompactSpace X) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, ∃ γ ∈ S.Γ, γ ≠ 1 ∧ dist p (γ p) < ε := by
  by_contra! hc
  have hfar : ∀ s : Finset UpperHalfSpace, (∀ x ∈ s, True) →
      ∃ p, True ∧ ∀ x ∈ s, ∀ γ ∈ S.Γ, 1 ≤ dist x (γ p) := fun s _ => by
    by_contra! hs
    refine hX ⟨?_⟩
    have hcov : (univ : Set X) = ⋃ x ∈ s, S.proj '' closedBall x 1 := by
      refine (eq_univ_of_forall fun y => ?_).symm
      obtain ⟨p, rfl⟩ := S.proj_surj y
      obtain ⟨x, hx, γ, hγ, hlt⟩ := hs p trivial
      refine mem_iUnion₂.2 ⟨x, hx, γ p, ?_, S.proj_apply_of_mem hγ p⟩
      rw [mem_closedBall, dist_comm]
      exact hlt.le
    rw [hcov]
    exact s.isCompact_biUnion fun x _ => (isCompact_closedBall x 1).image S.proj_continuous
  obtain ⟨q, -, hq⟩ := exists_seq_of_forall_finset_exists _ _ hfar
  refine hS (volume_eq_top_of_separated S (q := q) (δ := min ε 1 / 2) (by positivity)
    fun m n γ hγ hlt => ?_)
  have hlt' : dist (q m) (γ (q n)) < min ε 1 := by linarith
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact absurd (hq m n h γ hγ) (not_le.2 (hlt'.trans_le (min_le_right _ _)))
    · exact h
    · refine absurd (hq n m h γ⁻¹ (S.Γ.inv_mem hγ)) (not_le.2 ?_)
      have : dist (q n) (γ⁻¹ (q m)) = dist (q m) (γ (q n)) := by
        rw [← γ.dist_eq, dist_comm]
        exact congrArg (dist · _) (γ.apply_symm_apply (q m))
      rw [this]
      exact hlt'.trans_le (min_le_right _ _)
  refine ⟨hmn, ?_⟩
  by_contra h1
  subst hmn
  exact absurd (hc (q m) γ hγ h1) (not_le.2 (hlt'.trans_le (min_le_left _ _)))

/-- Over a compact set the elements of the group other than the identity move every point by a
definite amount. -/
theorem exists_pos_forall_le_dist {N : Set X} (hN : IsCompact N) :
    ∃ δ > 0, ∀ p, S.proj p ∈ N → ∀ γ ∈ S.Γ, γ ≠ 1 → δ ≤ dist p (γ p) := by
  refine hN.induction_on (p := fun s => ∃ δ > 0, ∀ p, S.proj p ∈ s → ∀ γ ∈ S.Γ, γ ≠ 1 →
    δ ≤ dist p (γ p)) ⟨1, one_pos, fun p hp => hp.elim⟩ ?_ ?_ fun x _ => ?_
  · rintro s t hst ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun p hp => h p (hst hp)⟩
  · rintro s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun p hp γ hγ hγ1 => ?_⟩
    rcases hp with hp | hp
    · exact (min_le_left _ _).trans (h p hp γ hγ hγ1)
    · exact (min_le_right _ _).trans (h' p hp γ hγ hγ1)
  · obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨ρ, hρ, h⟩ := S.exists_pos_forall_two_mul_le_dist p
    refine ⟨S.proj '' ball p (ρ / 2), mem_nhdsWithin_of_mem_nhds
      ((S.proj_isOpenMap _ isOpen_ball).mem_nhds ⟨p, mem_ball_self (half_pos hρ), rfl⟩), ρ, hρ,
      fun q hq γ hγ hγ1 => ?_⟩
    obtain ⟨r, hr, hrq⟩ := hq
    obtain ⟨g, hg, rfl⟩ := S.proj_eq_iff_exists_mem.1 hrq
    have h1 : dist r ((g⁻¹ * γ * g) r) = dist (g r) (γ (g r)) := by
      rw [← g.dist_eq]
      exact congrArg (dist (g r)) (g.apply_symm_apply (γ (g r)))
    have h2 := h (g⁻¹ * γ * g) (S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hg) hγ) hg) fun h3 => hγ1 (by
      have : γ = g * (g⁻¹ * γ * g) * g⁻¹ := by group
      rw [this, h3]
      group)
    have h3 : dist p ((g⁻¹ * γ * g) p) ≤ dist p r + dist r ((g⁻¹ * γ * g) r) +
        dist ((g⁻¹ * γ * g) r) ((g⁻¹ * γ * g) p) := dist_triangle4 _ _ _ _
    rw [(g⁻¹ * γ * g).dist_eq, h1] at h3
    rw [mem_ball] at hr
    rw [dist_comm p r] at h3
    linarith

section End

variable {N : Set X} {p₀ : UpperHalfSpace} {a : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- The group keeps the points that are joined over the complement of a set. -/
theorem joinedIn_apply {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {p q : UpperHalfSpace}
    (h : JoinedIn (S.proj ⁻¹' Nᶜ) p q) : JoinedIn (S.proj ⁻¹' Nᶜ) (γ p) (γ q) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.map γ.continuous, fun t => ?_⟩
  show S.proj (γ (c t)) ∈ Nᶜ
  rw [S.proj_apply_of_mem hγ]
  exact hc t

/-- A point that is moved less than any point over `N` is joined to its image off `N`. -/
theorem joinedIn_of_dist_lt {δ : ℝ} (hδ : ∀ p, S.proj p ∈ N → ∀ γ ∈ S.Γ, γ ≠ 1 → δ ≤ dist p (γ p))
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (hγ1 : γ ≠ 1) {p : UpperHalfSpace}
    (hp : dist p (γ p) < δ) : JoinedIn (S.proj ⁻¹' Nᶜ) p (γ p) := by
  obtain ⟨c, hc, hc0, hc1⟩ := UpperHalfSpace.exists_isometry_geodesic p (γ p)
  refine ⟨⟨⟨fun t => c (t * dist p (γ p)), hc.continuous.comp (by fun_prop)⟩, by simp [hc0],
    by simp [hc1]⟩, fun t hN => absurd (hδ _ hN γ hγ hγ1) (not_le.2 ?_)⟩
  have hd : 0 ≤ dist p (γ p) := dist_nonneg
  have ht0 := t.2.1
  have ht1 := t.2.2
  have h1 : dist p (c (t * dist p (γ p))) = t * dist p (γ p) := by
    rw [← hc0, hc.dist_eq, hc0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have h2 : dist (c (t * dist p (γ p))) (γ p) = (1 - t) * dist p (γ p) := by
    have h3 := hc.dist_eq (t * dist p (γ p)) (dist p (γ p))
    rw [hc1, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by nlinarith)] at h3
    rw [h3]
    ring
  have h3 : dist (c (t * dist p (γ p))) (γ (c (t * dist p (γ p)))) ≤
      dist (c (t * dist p (γ p))) (γ p) + dist (γ p) (γ (c (t * dist p (γ p)))) :=
    dist_triangle _ _ _
  rw [γ.dist_eq, h1, h2] at h3
  exact (h3.trans_eq (by ring)).trans_lt hp

/-- If the group of the end is cyclic then its powers move points by less than any bound. -/
theorem exists_zpow_dist_lt (hS : S.volume ≠ ⊤) (hX : ¬ CompactSpace X) {δ ε : ℝ}
    (hδ : ∀ p, S.proj p ∈ N → ∀ γ ∈ S.Γ, γ ≠ 1 → δ ≤ dist p (γ p)) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (hconn : ∀ p, S.proj p ∉ N → ∃ γ ∈ S.Γ, JoinedIn (S.proj ⁻¹' Nᶜ) p₀ (γ p))
    (hcyc : ∀ γ ∈ S.Γ, JoinedIn (S.proj ⁻¹' Nᶜ) p₀ (γ p₀) → γ ∈ Subgroup.zpowers a) :
    ∃ p, JoinedIn (S.proj ⁻¹' Nᶜ) p₀ p ∧ ∃ k : ℤ, a ^ k ≠ 1 ∧ dist p ((a ^ k) p) < ε := by
  obtain ⟨p, γ, hγ, hγ1, hlt⟩ := exists_dist_lt S hS hX hε
  have hp : S.proj p ∉ N := fun h => absurd (hδ p h γ hγ hγ1) (not_le.2 (hlt.trans_le hεδ))
  obtain ⟨g, hg, hj⟩ := hconn p hp
  have hγ' : g * γ * g⁻¹ ∈ S.Γ := S.Γ.mul_mem (S.Γ.mul_mem hg hγ) (S.Γ.inv_mem hg)
  have hγ1' : g * γ * g⁻¹ ≠ 1 := fun h => hγ1 (conj_eq_one_iff.1 h)
  have hd : dist (g p) ((g * γ * g⁻¹) (g p)) = dist p (γ p) := by
    rw [← g.dist_eq p]
    exact congrArg (fun x => dist (g p) (g (γ x))) (g.symm_apply_apply p)
  have hj' := joinedIn_of_dist_lt S hδ hγ' hγ1' (p := g p) (by rw [hd]; exact hlt.trans_le hεδ)
  obtain ⟨k, hk⟩ := hcyc _ hγ' ((hj.trans hj').trans (joinedIn_apply S hγ' hj).symm)
  have hk' : a ^ k = g * γ * g⁻¹ := hk
  exact ⟨g p, hj, k, by rwa [hk'], by rwa [hk', hd]⟩

/-- Let a space with a complete hyperbolic structure be the union of a compact set `N` and an end,
the connected complement of `N`.  If only powers of one element carry a point to points that are
joined to it over the end, then the volume is infinite. -/
theorem volume_eq_top_of_cyclic_end (hΓ : S.Γ ≤ orientationPreserving) (hX : ¬ CompactSpace X)
    (hN : IsCompact N) (ha : a ∈ S.Γ)
    (hconn : ∀ p, S.proj p ∉ N → ∃ γ ∈ S.Γ, JoinedIn (S.proj ⁻¹' Nᶜ) p₀ (γ p))
    (hcyc : ∀ γ ∈ S.Γ, JoinedIn (S.proj ⁻¹' Nᶜ) p₀ (γ p₀) → γ ∈ Subgroup.zpowers a) :
    S.volume = ⊤ := by
  by_contra hS
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_forall_le_dist S hN
  obtain ⟨p₁, hp₁, k₁, hk₁, hd₁⟩ := exists_zpow_dist_lt S hS hX hδ hδ0 le_rfl hconn hcyc
  obtain ⟨B, rfl⟩ := hΓ ha
  have hB1 : moebius B ≠ 1 := fun h => hk₁ (by rw [h, one_zpow])
  have hnofix : ¬∃ p : UpperHalfSpace, B • p = p := fun ⟨p, hp⟩ => hB1 (S.free _ ha p hp)
  rw [UpperHalfSpace.exists_smul_eq_self_iff] at hnofix
  push Not at hnofix
  obtain ⟨-, -, hell⟩ := hnofix
  have htr : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = B 0 0 + B 1 1 := Matrix.trace_fin_two _
  by_cases hpar : (B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
      |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2
  · rw [htr] at hpar
    have h2 : |(B 0 0 + B 1 1).re| = 2 := le_antisymm hpar.2 (hell hpar.1)
    have h3 : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
        (B : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
      rw [htr]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 h2 with h | h
      · exact Or.inl (Complex.ext (by simpa using h) (by simpa using hpar.1))
      · exact Or.inr (Complex.ext (by simpa using h) (by simpa using hpar.1))
    obtain ⟨A, hA⟩ := (exists_moebius_eq_conj_translation_iff B).2 ⟨hB1, h3⟩
    rw [moebius_affineMatrix_zero_one] at hA
    have hpow : ∀ (k : ℤ) x, (moebius B ^ k) (moebius A x) = moebius A (translation k x) :=
      fun k x => by
        rw [hA, conj_zpow, translation_zpow, mul_one]
        exact congrArg (fun y => moebius A (translation k y)) ((moebius A).symm_apply_apply x)
    obtain ⟨x₁, rfl⟩ := (moebius A).surjective p₁
    have ht := x₁.t_pos
    rw [hpow, (moebius A).dist_eq] at hd₁
    have hj : ∀ y : UpperHalfSpace, x₁.t ≤ y.t →
        JoinedIn (S.proj ⁻¹' Nᶜ) p₀ (moebius A y) := fun y hy => by
      have hpos : ∀ s : unitInterval, x₁.t ≤ (1 - s) * x₁.t + s * y.t := fun s => by
        nlinarith [s.2.1, mul_le_mul_of_nonneg_left hy s.2.1]
      let c : unitInterval → UpperHalfSpace := fun s =>
        UpperHalfSpace.mk ((1 - (s : ℝ)) * x₁.z + (s : ℝ) * y.z) _ (ht.trans_le (hpos s))
      have hc : Continuous c := by
        rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
        exact (by fun_prop : Continuous fun s : unitInterval =>
          ((1 - ((s : ℝ) : ℂ)) * x₁.z + ((s : ℝ) : ℂ) * y.z, (1 - (s : ℝ)) * x₁.t + s * y.t))
      refine hp₁.trans ⟨⟨⟨fun s => moebius A (c s), (moebius A).continuous.comp hc⟩, ?_, ?_⟩,
        fun s hN => absurd (hδ _ hN _ (S.Γ.zpow_mem ha k₁) hk₁) (not_le.2 (lt_of_le_of_lt ?_ hd₁))⟩
      · exact congrArg (moebius A) (UpperHalfSpace.ext (by simp [c]) (by simp [c]))
      · exact congrArg (moebius A) (UpperHalfSpace.ext (by simp [c]) (by simp [c]))
      · show dist (moebius A (c s)) ((moebius B ^ k₁) (moebius A (c s))) ≤ _
        rw [hpow, (moebius A).dist_eq, dist_comm, dist_comm x₁,
          ← abs_of_nonneg (dist_nonneg (x := translation k₁ (c s))),
          ← abs_of_nonneg (dist_nonneg (x := translation k₁ x₁)), ← Real.cosh_le_cosh,
          cosh_dist_translation_apply, cosh_dist_translation_apply]
        have h4 : x₁.t ≤ (c s).t := hpos s
        gcongr
        exact Complex.normSq_nonneg _
    -- points along a horosphere across the direction of the translation
    let q : ℕ → UpperHalfSpace := fun n =>
      UpperHalfSpace.mk (n * Complex.I) (2 * x₁.t) (by positivity)
    set r : ℝ := dist (translation 1 (q 0)) (q 0) with hr
    have hr0 : 0 < r := dist_pos.2 fun h => by
      simpa using congrArg UpperHalfSpace.z h
    refine hS (volume_eq_top_of_separated S (q := fun n => moebius A (q n))
      (δ := min r (Real.log 2) / 2) (by positivity) fun m n γ hγ hlt => ?_)
    obtain ⟨y, hy⟩ := (moebius A).surjective (γ (moebius A (q n)))
    have hlt' : dist (q m) y < min r (Real.log 2) := by
      rw [← (moebius A).dist_eq, hy]
      linarith
    have hyt : x₁.t ≤ y.t := by
      have h4 := (le_abs_self _).trans_lt ((UpperHalfSpace.abs_log_t_sub_log_t_le (q m) y).trans_lt
        (hlt'.trans_le (min_le_right _ _)))
      have h5 : Real.log (q m).t = Real.log 2 + Real.log x₁.t :=
        Real.log_mul two_ne_zero ht.ne'
      exact ((Real.log_lt_log_iff ht y.t_pos).1 (by linarith)).le
    have hqt : x₁.t ≤ (q n).t := show x₁.t ≤ 2 * x₁.t by linarith
    obtain ⟨j, hj'⟩ := hcyc γ hγ ((hy ▸ hj y hyt).trans (joinedIn_apply S hγ (hj (q n) hqt)).symm)
    obtain rfl : moebius B ^ j = γ := hj'
    rw [hpow] at hy
    obtain rfl := (moebius A).injective hy
    have h7 : Real.cosh (dist (q m) (translation j (q n))) < Real.cosh r := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hr0]
      exact hlt'.trans_le (min_le_left _ _)
    have h8 : Complex.normSq ((q m).z - (translation j (q n)).z) =
        (j : ℝ) ^ 2 + ((m : ℝ) - n) ^ 2 := by
      show Complex.normSq (m * Complex.I - (n * Complex.I + j)) = _
      rw [Complex.normSq_apply]
      simp
      ring
    have h9 : (j : ℝ) ^ 2 + ((m : ℝ) - n) ^ 2 < 1 := by
      rw [UpperHalfSpace.cosh_dist, h8, hr, cosh_dist_translation_apply, map_one] at h7
      have e1 : (q m).t = 2 * x₁.t := rfl
      have e2 : (translation j (q n)).t = 2 * x₁.t := rfl
      have e3 : (q 0).t = 2 * x₁.t := rfl
      rw [e1, e2, e3] at h7
      have h10 := (div_lt_div_iff_of_pos_right (show 0 < 2 * (2 * x₁.t) ^ 2 by positivity)).1
        (show ((j : ℝ) ^ 2 + ((m : ℝ) - n) ^ 2) / (2 * (2 * x₁.t) ^ 2) < 1 / (2 * (2 * x₁.t) ^ 2) by
          have e4 : 2 * (2 * x₁.t) * (2 * x₁.t) = 2 * (2 * x₁.t) ^ 2 := by ring
          rw [sub_self, e4] at h7
          simpa using h7)
      exact h10
    have h11 : (j ^ 2 + ((m : ℤ) - n) ^ 2 : ℤ) < 1 := by exact_mod_cast h9
    have hj0 : j = 0 := by nlinarith [sq_nonneg j, sq_nonneg ((m : ℤ) - n)]
    have hmn : (m : ℤ) - n = 0 := by nlinarith [sq_nonneg j, sq_nonneg ((m : ℤ) - n)]
    exact ⟨by omega, by rw [hj0, zpow_zero]⟩
  · -- the loxodromic case: the powers move all points by a definite amount
    obtain ⟨u, hu, A, hA⟩ := (exists_moebius_eq_conj_dilation_iff B).2 hpar
    obtain ⟨p, -, k, hk, hd⟩ := exists_zpow_dist_lt S hS hX hδ (ε := min δ u.re) (by positivity)
      (min_le_left _ _) hconn hcyc
    have hk0 : k ≠ 0 := fun h => hk (by rw [h, zpow_zero])
    have hpow : moebius B ^ k = moebius A * moebius (affineMatrix (k * u) 0) * (moebius A)⁻¹ := by
      have h := map_zpow (dilationHom (moebius A)) (Multiplicative.ofAdd u) k
      rw [dilationHom_ofAdd, ← hA] at h
      rw [← h, ← ofAdd_zsmul, zsmul_eq_mul, dilationHom_ofAdd]
    obtain ⟨x, rfl⟩ := (moebius A).surjective p
    have h1 : (moebius B ^ k) (moebius A x) = moebius A (affineMatrix (k * u) 0 • x) := by
      rw [hpow]
      exact congrArg (fun y => moebius A (moebius (affineMatrix (k * u) 0) y))
        ((moebius A).symm_apply_apply x)
    rw [h1, (moebius A).dist_eq, dist_comm] at hd
    have h2 := UpperHalfSpace.abs_log_t_sub_log_t_le (affineMatrix (k * u) 0 • x) x
    rw [affineMatrix_smul_t, Real.log_mul (Real.exp_pos _).ne' x.t_pos.ne', Real.log_exp,
      add_sub_cancel_right] at h2
    have h3 : (k * u).re = k * u.re := by simp
    rw [h3, abs_mul, abs_of_pos hu] at h2
    have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h5 := hd.trans_le (min_le_right _ _)
    nlinarith

end End

/-- **A hyperbolic manifold with an end of cyclic group has infinite volume.**  If the complement
of a compact subset of a space with a complete hyperbolic structure is path connected and its
fundamental group has cyclic image, then the volume is infinite. -/
theorem volume_eq_top_of_isOpenEmbedding (hΓ : S.Γ ≤ orientationPreserving) (hX : ¬ CompactSpace X)
    {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] {f : C(Y, X)} (hf : IsOpenEmbedding f)
    (hN : IsCompact (range f)ᶜ) {y : Y} {c : FundamentalGroup X (f y)}
    (hc : ∀ α, FundamentalGroup.map f y α ∈ Subgroup.zpowers c) : S.volume = ⊤ := by
  obtain ⟨p₀, hp₀⟩ := S.proj_surj (f y)
  let e : S.proj ⁻¹' {f y} := ⟨p₀, hp₀⟩
  have hq := S.proj_isQuotientCoveringMap
  let Φ := hq.fundamentalGroupToMulOpposite e
  refine volume_eq_top_of_cyclic_end S hΓ hX hN (p₀ := p₀) (a := (Φ c).unop) (Φ c).unop.2
    (fun p hp => ?_) ?_
  · obtain ⟨z, hz⟩ := not_notMem.1 hp
    let d : Path (f y) (f z) := (PathConnectedSpace.somePath y z).map f.continuous
    have hd0 : (d : C(unitInterval, X)) 0 = S.proj p₀ := d.source.trans hp₀.symm
    let D := S.proj_isCoveringMap.liftPath d p₀ hd0
    have hD : ∀ t, S.proj (D t) = d t := congrFun (S.proj_isCoveringMap.liftPath_lifts d p₀ hd0)
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1
      (hz.symm.trans (d.target.symm.trans (hD 1).symm))
    refine ⟨γ, hγ, ⟨⟨D, S.proj_isCoveringMap.liftPath_zero d p₀ hd0, hγp.symm⟩, fun t => ?_⟩⟩
    show S.proj (D t) ∈ (range f)ᶜᶜ
    rw [hD, compl_compl]
    exact ⟨_, rfl⟩
  · rintro γ hγ ⟨d, hd⟩
    have hd' : ∀ t, S.proj (d t) ∈ range f := fun t => not_notMem.1 (hd t)
    let E := hf.isEmbedding.toHomeomorph
    have hE : ∀ t, f (E.symm ⟨S.proj (d t), hd' t⟩) = S.proj (d t) := fun t =>
      congrArg Subtype.val (E.apply_symm_apply ⟨S.proj (d t), hd' t⟩)
    let l : Path y y :=
      { toFun := fun t => E.symm ⟨S.proj (d t), hd' t⟩
        continuous_toFun := E.symm.continuous.comp
          ((S.proj_continuous.comp d.continuous).subtype_mk _)
        source' := hf.injective ((hE 0).trans ((congrArg S.proj d.source).trans hp₀))
        target' := hf.injective ((hE 1).trans ((congrArg S.proj d.target).trans
          ((S.proj_apply_of_mem hγ p₀).trans hp₀))) }
    have hΦ : Φ (FundamentalGroup.map f y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) = MulOpposite.op ⟨γ, hγ⟩ := by
      refine hq.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
      let e' : S.proj ⁻¹' {f y} := ⟨γ p₀, (S.proj_apply_of_mem hγ p₀).trans hp₀⟩
      refine congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq (ex := e) (ey := e')
        (Path.Homotopic.Quotient.mk d) ?_).symm
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      exact (hE t).symm
    obtain ⟨k, hk⟩ := hc (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
    refine ⟨k, ?_⟩
    have h1 : Φ c ^ k = MulOpposite.op ⟨γ, hγ⟩ := by
      rw [← map_zpow]
      exact (congrArg Φ hk).trans hΦ
    have h2 : (Φ c).unop ^ k = ⟨γ, hγ⟩ := by rw [← MulOpposite.unop_zpow, h1, MulOpposite.unop_op]
    exact congrArg Subtype.val h2

end FurtherTheorems.GraphKnot
