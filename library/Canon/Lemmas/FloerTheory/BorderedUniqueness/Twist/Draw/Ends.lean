/-
The old ends in a fingered twisted diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Upper

/-!
# The old ends

An end of the old code that is not along the loop of the vertical axis keeps its chart, or, just
above that loop, is lifted to the last new crossing over it.  Stretching a family of paths at such
an end gives one at the new end, with the face still on the same side.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsLoopEnd`: the ends along the loop.
* `FloerTheory.BorderedUniqueness.FingerDrawing.newEnd`: the new names of the others.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.exists_moved_end`: the stretch at an end.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable {g m n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {R : ℕ}

/-- The end is along the loop of the vertical axis. -/
def IsLoopEnd (s : TwistSite p₀ edge low P n) (d : Fin m × ZMod 4) : Prop :=
  ∃ k ≤ n, d = (s.pt k, s.dir k) ∨ d = (s.pt k, s.dir k + 2)

/-- The new name of an old end that is not along the loop. -/
def newEnd (s : TwistSite p₀ edge low P n) (R : ℕ) (d : Fin m × ZMod 4) :
    Fin (m + n + (R + R)) × ZMod 4 :=
  fingerEnd s R (s.endImage d)

/-- An old end not along the loop is off it, below it, or above it. -/
theorem end_kinds (s : TwistSite p₀ edge low P n) (R : ℕ) {p : Fin m} {j : ZMod 4}
    (hx : ¬IsLoopEnd s (p, j)) :
    ((∀ k ≤ n, s.pt k ≠ p) ∨ ∃ k ≤ n, s.pt k = p ∧ j = s.dir k + 3) ∧
        newEnd s R (p, j) = (kept R (old n p), j) ∨
      ∃ k ≤ n, s.pt k = p ∧ j = s.dir k + 1 := by
  by_cases hp : ∀ k ≤ n, s.pt k ≠ p
  · refine .inl ⟨.inl hp, ?_⟩
    rw [newEnd, s.endImage_of_ne, fingerEnd_of_not]
    · rintro ⟨h1, -⟩
      simp at h1
    · exact fun e => hp 0 (Nat.zero_le n) (by rw [s.pt_zero]; exact (Prod.ext_iff.1 e).1.symm)
    · exact fun k _ hk e => hp k hk (Prod.ext_iff.1 e).1.symm
  push Not at hp
  obtain ⟨k, hk, rfl⟩ := hp
  rcases TwistSite.eq_add_cases (s.dir k) j with rfl | rfl | rfl | rfl
  · exact absurd ⟨k, hk, .inl rfl⟩ hx
  · exact .inr ⟨k, hk, rfl, rfl⟩
  · exact absurd ⟨k, hk, .inr rfl⟩ hx
  · refine .inl ⟨.inr ⟨k, hk, rfl, rfl⟩, ?_⟩
    rw [newEnd, s.endImage_of_ne, fingerEnd_of_not]
    · rintro ⟨h1, -⟩
      simp at h1
    · intro e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have hk0 : k = 0 := by
        by_contra hne
        exact s.pt_ne (Nat.pos_of_ne_zero hne) hk e1
      subst hk0
      simp [s.dir_zero, show (2 : ZMod 4) + 3 = 1 from rfl, show (1 : ZMod 4) ≠ 3 by decide] at e2
    · intro i hi hi' e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain rfl := s.pt_injOn (mem_Iic.2 hk) (mem_Iic.2 hi') e1
      exact TwistSite.add_ne_add_of_ne _ (by decide) e2

/-- The name of a lifted end. -/
theorem isHeight_newEnd_upper (s : TwistSite p₀ edge low P n) (θ : ℕ → ℝ) {k : ℕ} (hk : k ≤ n)
    (hR : R ≤ n) :
    IsHeight n s R θ (upperBase n k) (upperGraph n R θ k)
        (newEnd s R (s.pt k, s.dir k + 1)).1 ∧
      (newEnd s R (s.pt k, s.dir k + 1)).2 = s.dir (upperBase n k) + upperRay n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [s.dir_zero, show (2 : ZMod 4) + 1 = 3 from rfl, s.pt_zero, newEnd, s.endImage_three,
      upperBase, if_pos rfl, upperGraph, if_pos rfl]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [fingerEnd_of_not]
      · refine ⟨⟨le_rfl, .inl ⟨by simp [s.pt_zero], by simp⟩⟩, ?_⟩
        simp [upperRay, s.dir_zero]
        rfl
      · rintro ⟨h1, -⟩
        simp at h1
    · have hn0 : n ≠ 0 := by omega
      rw [s.fwd_of_pos hn, fingerEnd_of_not]
      · exact ⟨⟨le_rfl, .inr (.inl ⟨hn, rfl, if_neg hn0⟩)⟩, by simp [upperRay, hn0]⟩
      · rintro ⟨-, -, h3⟩
        simp only [place_copy s hn le_rfl] at h3
        exact TwistSite.self_ne_add _ (by decide) h3
  · have hne : k ≠ 0 := by omega
    rw [newEnd, s.endImage_left hk1 hk, upperBase, if_neg hne, upperGraph, if_neg hne]
    by_cases hkR : k ≤ R
    · rw [fingerEnd_crossed s R hk1 hkR hR, if_pos hkR]
      exact ⟨⟨hk, .inr (.inr ⟨hk1, hkR, .inl ⟨rfl, rfl⟩⟩)⟩, by simp [upperRay, hne]⟩
    · rw [fingerEnd_of_not, if_neg hkR]
      · exact ⟨⟨hk, .inr (.inl ⟨hk1, rfl, rfl⟩)⟩, by simp [upperRay, hne]⟩
      · rintro ⟨-, h2, -⟩
        exact hkR (by simpa [place_copy s hk1 hk] using h2)

variable {M : Type*} [TopologicalSpace M]

/-- The coordinates of a family of paths in a chart at its first point. -/
theorem exists_coords {S : Set M} {e : OpenPartialHomeomorph S ℂ} (he : e.target = ball 0 1)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {g : ℝ × ℝ → M}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1)) {x : M} (hx : ((e.symm 0 : S) : M) = x)
    (g0 : g (0, 0) = x) {j jc : ZMod 4}
    (germ : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      g (t, 0) = ((e.symm (ρ * Complex.I ^ j.val) : S) : M))
    (corner : ∀ u ∈ Ioc (0 : ℝ) 1, g (0, u) ∈ cornerSet e jc)
    (off : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) 1, g (t, u) ∈ S) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ ζ : ℝ × ℝ → ℂ, ContinuousOn ζ (Icc 0 δ ×ˢ Icc 0 δ) ∧ ζ (0, 0) = 0 ∧
      (∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, ζ p ∈ ball (0 : ℂ) 1 ∧
        g p = ((e.symm ((r : ℂ) * ζ p) : S) : M)) ∧
      (∀ t ∈ Ioc 0 δ, ∃ ρ ∈ Ioo (0 : ℝ) 1, ζ (t, 0) = ρ * Complex.I ^ j.val) ∧
      ∀ u ∈ Ioc 0 δ, ζ (0, u) ∈ sector jc := by
  classical
  obtain ⟨ε, hε, hgerm⟩ := germ
  have h0t : (0 : ℂ) ∈ e.target := he ▸ mem_ball_self one_pos
  have hxS : x ∈ S := hx ▸ (e.symm 0).2
  have h0s : (⟨x, hxS⟩ : S) ∈ e.source := by
    have := e.map_target h0t
    rwa [show e.symm 0 = ⟨x, hxS⟩ from Subtype.ext hx] at this
  have e0 : e ⟨x, hxS⟩ = 0 := by
    have := e.right_inv h0t
    rwa [show e.symm 0 = ⟨x, hxS⟩ from Subtype.ext hx] at this
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 e.open_source
  have hxO : x ∈ O := hOS.symm.subset h0s
  obtain ⟨δ₁, hδ₁, hg1⟩ := Metric.mem_nhdsWithin_iff.1
    ((hg ((0 : ℝ), (0 : ℝ)) ⟨by norm_num, by norm_num⟩).preimage_mem_nhdsWithin
      (hO.mem_nhds (g0.symm ▸ hxO)))
  set δ₂ := min (min (δ₁ / 2) 1) (ε / 2) with hδ₂
  have hδ₂0 : 0 < δ₂ := lt_min (lt_min (by linarith) one_pos) (by linarith)
  have hmemS : ∀ p ∈ Icc 0 δ₂ ×ˢ Icc 0 δ₂, g p ∈ S ∧ g p ∈ O := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    simp only at ht hu
    have h1 : δ₂ ≤ δ₁ / 2 ∧ δ₂ ≤ 1 ∧ δ₂ ≤ ε / 2 :=
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    refine ⟨?_, hg1 ⟨?_, ⟨⟨ht.1, ht.2.trans h1.2.1⟩, hu.1, hu.2.trans h1.2.1⟩⟩⟩
    · rcases hu.1.lt_or_eq with q | rfl
      · exact off t ⟨ht.1, ht.2.trans h1.2.1⟩ u ⟨q, hu.2.trans h1.2.1⟩
      · rcases ht.1.lt_or_eq with q | rfl
        · obtain ⟨ρ, -, e'⟩ := hgerm t ⟨q, by linarith [ht.2]⟩
          exact e' ▸ Subtype.coe_prop _
        · exact g0 ▸ hxS
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg ht.1, abs_of_nonneg hu.1]
      exact max_lt (by linarith [ht.2]) (by linarith [hu.2])
  let E : M → ℂ := fun y => if hy : y ∈ S then e ⟨y, hy⟩ else 0
  let ξ : ℝ × ℝ → ℂ := fun p => E (g p) / (r : ℂ)
  have hsrc : ∀ p ∈ Icc 0 δ₂ ×ˢ Icc 0 δ₂, ∃ hp : g p ∈ S, (⟨g p, hp⟩ : S) ∈ e.source :=
    fun p hp => ⟨(hmemS p hp).1, hOS.subset (hmemS p hp).2⟩
  have hξc : ContinuousOn ξ (Icc 0 δ₂ ×ˢ Icc 0 δ₂) := by
    have hE : ContinuousOn E ((↑) '' e.source) := by
      rw [IsInducing.subtypeVal.continuousOn_image_iff]
      exact e.continuousOn.congr fun y _ => by simp [E]
    refine (hE.comp (hg.mono (prod_mono (Icc_subset_Icc_right ?_) (Icc_subset_Icc_right ?_)))
      fun p hp => ?_).div_const _
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · obtain ⟨hp', hs⟩ := hsrc p hp
      exact ⟨_, hs, rfl⟩
  have hξ0 : ξ (0, 0) = 0 := by simp [ξ, E, g0, hxS, e0]
  obtain ⟨δ₃, hδ₃, hξ1⟩ := Metric.continuousWithinAt_iff.1
    (hξc ((0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, hδ₂0.le⟩, le_rfl, hδ₂0.le⟩) 1 one_pos
  set δ := min δ₂ (δ₃ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₂0 (by linarith)
  have hsub : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, p ∈ Icc 0 δ₂ ×ˢ Icc 0 δ₂ := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans (min_le_left _ _)⟩, hp.2.1, hp.2.2.trans (min_le_left _ _)⟩
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hball : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, ξ p ∈ ball (0 : ℂ) 1 ∧
      g p = ((e.symm ((r : ℂ) * ξ p) : S) : M) := by
    intro p hp
    obtain ⟨hp', hs⟩ := hsrc p (hsub p hp)
    refine ⟨?_, ?_⟩
    · have := hξ1 (x := p) (hsub p hp) (by
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
        have := min_le_right δ₂ (δ₃ / 2)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_nonneg a1, abs_of_nonneg a3]
        exact max_lt (by linarith) (by linarith))
      rwa [hξ0] at this
    · rw [mul_div_cancel₀ _ hr0]
      simp [E, hp', e.left_inv hs]
  refine ⟨δ, hδ0, (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), ξ,
    hξc.mono hsub, hξ0, hball, fun t ht => ?_, fun u hu => ?_⟩
  · obtain ⟨hb, hge⟩ := hball (t, 0) ⟨Ioc_subset_Icc_self ht, le_rfl, hδ0.le⟩
    obtain ⟨ρ, hρ, e'⟩ := hgerm t ⟨ht.1, by
      linarith [ht.2, min_le_left δ₂ (δ₃ / 2), min_le_right (min (δ₁ / 2) 1) (ε / 2)]⟩
    have hin : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → (r : ℂ) * z ∈ e.target := fun z hz => by
      rw [he, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact (mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hz)).trans_le hr.2
    have hρt : (ρ : ℂ) * Complex.I ^ j.val ∈ e.target := by
      simp [he, abs_of_pos hρ.1, hρ.2]
    have := e.symm.injOn (hin _ hb) hρt (Subtype.ext (hge.symm.trans e'))
    refine ⟨ρ / r, ?_, ?_⟩
    · have hn : ‖ξ (t, 0)‖ = ρ / r := by
        rw [← mul_div_cancel_left₀ (ξ (t, 0)) hr0, this]
        simp [abs_of_pos hρ.1, abs_of_pos hr.1]
      exact ⟨div_pos hρ.1 hr.1, hn ▸ mem_ball_zero_iff.1 hb⟩
    · rw [← mul_div_cancel_left₀ (ξ (t, 0)) hr0, this]
      push_cast
      ring
  · obtain ⟨hb, hge⟩ := hball (0, u) ⟨⟨le_rfl, hδ0.le⟩, Ioc_subset_Icc_self hu⟩
    obtain ⟨z, hz, hze⟩ := corner u ⟨hu.1, hu.2.trans ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))⟩
    have hzt : z ∈ e.target := by
      rw [he, mem_ball_zero_iff]
      exact hz.1
    have := e.symm.injOn hzt (show (r : ℂ) * ξ (0, u) ∈ e.target by
      rw [he, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact (mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hb)).trans_le hr.2)
      (Subtype.ext (hze.trans hge))
    obtain ⟨-, h1, h2⟩ := this ▸ hz
    rw [mul_assoc] at h1 h2
    rw [Complex.re_ofReal_mul] at h1
    rw [Complex.im_ofReal_mul] at h2
    exact ⟨mem_ball_zero_iff.1 hb, pos_of_mul_pos_right h1 hr.1.le,
      pos_of_mul_pos_right h2 hr.1.le⟩

/-- A function without zeros on a square less its corner keeps its sign there. -/
theorem pos_of_punctured {f : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 δ ×ˢ Icc 0 δ))
    (hne : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, p ≠ (0, 0) → f p ≠ 0) (hpos : 0 < f (δ, 0)) :
    ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, p ≠ (0, 0) → 0 < f p := by
  have hA : IsPreconnected (Ioc 0 δ ×ˢ Icc (0 : ℝ) δ ∪ Icc (0 : ℝ) δ ×ˢ Ioc 0 δ) :=
    IsPreconnected.union (δ, δ) ⟨⟨hδ, le_rfl⟩, hδ.le, le_rfl⟩ ⟨⟨hδ.le, le_rfl⟩, hδ, le_rfl⟩
      (isPreconnected_Ioc.prod isPreconnected_Icc) (isPreconnected_Icc.prod isPreconnected_Ioc)
  have hsub : Ioc 0 δ ×ˢ Icc (0 : ℝ) δ ∪ Icc (0 : ℝ) δ ×ˢ Ioc 0 δ ⊆ Icc 0 δ ×ˢ Icc 0 δ :=
    union_subset (prod_mono Ioc_subset_Icc_self subset_rfl)
      (prod_mono subset_rfl Ioc_subset_Icc_self)
  intro p hp hp0
  by_contra! hc
  have hpA : p ∈ Ioc 0 δ ×ˢ Icc (0 : ℝ) δ ∪ Icc (0 : ℝ) δ ×ˢ Ioc 0 δ := by
    obtain ⟨t, u⟩ := p
    rcases hp.1.1.lt_or_eq with q | q
    · exact .inl ⟨⟨q, hp.1.2⟩, hp.2⟩
    · refine .inr ⟨hp.1, hp.2.1.lt_of_ne fun q' => hp0 ?_, hp.2.2⟩
      simp only at q q'
      rw [← q, ← q']
  obtain ⟨z, hz, e⟩ := hA.intermediate_value hpA (.inl ⟨⟨hδ, le_rfl⟩, le_rfl, hδ.le⟩)
    (hf.mono hsub) ⟨hc, hpos.le⟩
  refine hne z (hsub hz) ?_ e
  rintro rfl
  rcases hz with q | q
  · exact lt_irrefl _ q.1.1
  · exact lt_irrefl _ q.2.1

variable [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}
  {up : Fin m → Fin (g + 1)} {θ : ℕ → ℝ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w}

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R) {η : ℝ} {r : Fin m → ℝ}
  {L : ℕ → ℂ → ℝ × ℝ} {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  (hC : IsCharts W c s hS.knots l η r L c')
include hS hC

/-- The kept charts are small parts of the old ones. -/
theorem kept_chart (p : Fin m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (((c' (kept R (old n p))).symm z : ↥(C ∩ U)) : M) =
      (((c p).symm ((r p : ℂ) * z) : ↥(C ∩ U)) : M) := by
  by_cases hp : ∀ k ≤ n, s.pt k ≠ p
  · exact congrArg Subtype.val ((hC.off p hp).2 z hz).1
  push Not at hp
  obtain ⟨k, hk, rfl⟩ := hp
  rw [(hC.shifted k (fun _ => 0) _ ⟨hk, .inl ⟨rfl, rfl⟩⟩).2 z hz, add_zero]
  exact (hC.frame k hk).strip_eq z hz

/-- The lift is the stretch in the coordinates of the strip. -/
theorem stretchMap_strip_lift {k : ℕ} (hk : k ≤ n) {u v : ℝ}
    (hu : u ∈ Ioo (θ k - η) (θ k + η)) (hv : v ∈ Icc (0 : ℝ) 1) :
    stretchMap W n R θ (strip W (u, v)) = strip W (lift n R θ k (u, v)) := by
  have h := hS.knots
  have hh := hC.gap.le_height
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [h.zero] at hu
    unfold lift
    rw [if_pos rfl]
    split_ifs with q
    · rw [← strip_add_int W (u, v) 1]
      rw [Int.cast_one]
      exact stretchMap_strip W h ⟨⟨by linarith [hu.1], by linarith⟩, hv⟩
    · rw [stretchMap_strip W h ⟨⟨not_lt.1 q, by linarith [hu.2]⟩, hv⟩,
        ← strip_add_int W (stretch n R θ (u, v)) 1]
      simp
  · obtain ⟨⟨u0, u1⟩, -⟩ := hC.gap.mem_Ioo_one h hk1 hk hu
    rw [lift, if_neg (by omega), stretchMap_strip W h ⟨⟨u0.le, u1.le⟩, hv⟩]

/-- **The stretch at an old end.** -/
theorem exists_moved_end {g : ℝ × ℝ → M} (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1))
    {p : Fin m} {j jc : ZMod 4} (hx : ¬IsLoopEnd s (p, j)) (hjc : jc = j ∨ jc = j - 1)
    (g0 : g (0, 0) = pt p)
    (germ : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      g (t, 0) = (((c p).symm (ρ * Complex.I ^ j.val) : ↥(C ∩ U)) : M))
    (corner : ∀ u ∈ Ioc (0 : ℝ) 1, g (0, u) ∈ cornerSet (c p) jc)
    (off : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) 1, g (t, u) ∈ offCurves (C ∩ U) a b l) :
    ∃ δ > 0, δ ≤ 1 ∧
      ContinuousWithinAt (Function.update (stretchMap W n R θ ∘ g) (0, 0)
        (newPoint (n := n) W pt R θ (newEnd s R (p, j)).1)) (Icc 0 1 ×ˢ Icc 0 1) (0, 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) δ, g (t, 0) ∉ range (l 0) ∧ ∃ ρ ∈ Ioo (0 : ℝ) 1,
        stretchMap W n R θ (g (t, 0)) = (((c' (newEnd s R (p, j)).1).symm
          (ρ * Complex.I ^ (newEnd s R (p, j)).2.val) : ↥(C ∩ U)) : M)) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ, stretchMap W n R θ (g (0, u)) ∈
        cornerSet (c' (newEnd s R (p, j)).1) ((newEnd s R (p, j)).2 + (jc - j)) := by
  have h := hS.knots
  obtain ⟨hct, hc0, -⟩ := hS.code.2.2.1 p
  obtain ⟨δ, hδ, hδ1, ζ, hζc, hζ0, hζ, hray, hsec⟩ := exists_coords hct (hC.radius p) hg hc0 g0
    germ corner fun t ht u hu => (off t ht u hu).1
  have hnhds : Icc 0 δ ×ˢ Icc 0 δ ∈ 𝓝[Icc 0 1 ×ˢ Icc 0 1] ((0 : ℝ), (0 : ℝ)) := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin _
      ((isOpen_Iio.prod isOpen_Iio).mem_nhds (show ((0 : ℝ), (0 : ℝ)) ∈ Iio δ ×ˢ Iio δ from
        ⟨hδ, hδ⟩))) ?_
    rintro z ⟨⟨⟨a1, -⟩, a3, -⟩, a5, a6⟩
    exact ⟨⟨a1, le_of_lt a5⟩, a3, le_of_lt a6⟩
  have hbox0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨⟨le_rfl, hδ.le⟩, le_rfl, hδ.le⟩
  have hsub : Icc 0 δ ×ˢ Icc 0 δ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc_right hδ1) (Icc_subset_Icc_right hδ1)
  -- at a point of the loop
  have honloop : ∀ k, k ≤ n → s.pt k = p → ∀ i : ZMod 4, j = s.dir k + i → (i = 1 ∨ i = 3) →
      (∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ, L k (ζ q) ∈ box η (θ k) 0 ∧ g q = strip W (L k (ζ q))) ∧
      ContinuousOn (fun q => L k (ζ q)) (Icc 0 δ ×ˢ Icc 0 δ) ∧
      (∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ, q ≠ (0, 0) →
        (i = 1 → 0 < (L k (ζ q)).2) ∧ (i = 3 → (L k (ζ q)).2 < 0)) ∧
      (∀ t ∈ Ioc 0 δ, ((L k (ζ (t, 0))).1 - θ k, (L k (ζ (t, 0))).2) ∈ ray i) ∧
      ∀ u ∈ Ioc 0 δ, ((L k (ζ (0, u))).1 - θ k, (L k (ζ (0, u))).2) ∈ quarter (i + (jc - j)) := by
    rintro k hk rfl i rfl hi
    have hF := hC.frame k hk
    have hgL : ∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ,
        L k (ζ q) ∈ box η (θ k) 0 ∧ g q = strip W (L k (ζ q)) := fun q hq =>
      ⟨hF.mapsTo (hζ q hq).1, by rw [(hζ q hq).2, hF.strip_eq _ (hζ q hq).1]⟩
    have hLc : ContinuousOn (fun q => L k (ζ q)) (Icc 0 δ ×ˢ Icc 0 δ) :=
      (continuousOn_iff_continuous_domRestrict.2 hF.isOpenEmbedding.continuous).comp hζc
        fun q hq => (hζ q hq).1
    have hrayL : ∀ t ∈ Ioc 0 δ, ((L k (ζ (t, 0))).1 - θ k, (L k (ζ (t, 0))).2) ∈ ray i :=
      fun t ht => (hF.exists_mul_I_pow_iff i
        (hζ (t, 0) ⟨Ioc_subset_Icc_self ht, le_rfl, hδ.le⟩).1).1 (hray t ht)
    refine ⟨hgL, hLc, ?_, hrayL, fun u hu => ?_⟩
    · have hne : ∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ, q ≠ (0, 0) → (L k (ζ q)).2 ≠ 0 := by
        rintro ⟨t, u⟩ hq hq0 e
        rcases hq.2.1.lt_or_eq with hu | hu
        · obtain ⟨hb, hgq⟩ := hgL _ hq
          have hoff := off t ⟨hq.1.1, hq.1.2.trans hδ1⟩ u ⟨hu, hq.2.2.trans hδ1⟩
          rw [hgq, strip_mem_offCurves_old W hS.straight hS.annulus_zero hS.disc
            ⟨by linarith [hb.2.1, hC.gap.le_height], by linarith [hb.2.2, hC.gap.le_height]⟩]
            at hoff
          exact hoff.1 e
        · simp only at hu
          subst hu
          have := hrayL t ⟨hq.1.1.lt_of_ne fun q => hq0 (by simp only at q; rw [← q]), hq.1.2⟩
          rcases hi with rfl | rfl <;>
            simp [ray, show (1 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
              show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, e] at this
      have hv : ContinuousOn (fun q => (L k (ζ q)).2) (Icc 0 δ ×ˢ Icc 0 δ) :=
        continuous_snd.comp_continuousOn hLc
      intro q hq hq0
      have hδmem := hrayL δ ⟨hδ, le_rfl⟩
      constructor <;> rintro rfl
      · refine pos_of_punctured hδ hv hne ?_ q hq hq0
        simp [ray, show (1 : ZMod 4) ≠ 0 by decide] at hδmem
        exact hδmem.2
      · refine neg_pos.1 (pos_of_punctured (f := fun q => -(L k (ζ q)).2) hδ hv.neg
          (fun q hq hq0 => neg_ne_zero.2 (hne q hq hq0)) ?_ q hq hq0)
        simp [ray, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
          show (3 : ZMod 4) ≠ 2 by decide] at hδmem
        linarith [hδmem.2]
    · refine (hF.mem_sector_iff _ (hζ (0, u) ⟨⟨le_rfl, hδ.le⟩, Ioc_subset_Icc_self hu⟩).1).1 ?_
      rw [← add_assoc, add_sub_cancel]
      exact hsec u hu
  rcases end_kinds s R hx with ⟨hkind, hnew⟩ | ⟨k, hk, rfl, rfl⟩
  · -- fixed
    rw [hnew]
    have hfix : ∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ, q ≠ (0, 0) → stretchMap W n R θ (g q) = g q := by
      intro q hq hq0
      rcases hkind with hp | ⟨k, hk, hkp, hj⟩
      · refine stretchMap_of_notMem W h fun ⟨v, _, hv⟩ => ?_
        obtain ⟨e1, hout, -⟩ := (hC.off p hp).2 _ (hζ q hq).1
        refine hout ?_
        rw [e1, ← (hζ q hq).2, ← hv]
        exact ((mem_range_strip_iff W).1 ⟨v, rfl⟩).1
      · obtain ⟨hgL, -, hsgn, -, -⟩ := honloop k hk hkp 3 hj (.inr rfl)
        obtain ⟨hb, hgq⟩ := hgL q hq
        rw [hgq]
        exact stretchMap_strip_of_neg W h
          ⟨by linarith [hb.2.1, hC.gap.le_height], (hsgn q hq hq0).2 rfl⟩
    refine ⟨δ, hδ, hδ1, ?_, fun t ht => ?_, fun u hu => ?_⟩
    · rw [newPoint_old, ← g0]
      refine (hg _ (hsub hbox0)).congr_of_eventuallyEq ?_ (Function.update_self _ _ _)
      filter_upwards [hnhds] with q hq
      by_cases hq0 : q = (0, 0)
      · rw [hq0, Function.update_self]
      · rw [Function.update_of_ne hq0, Function.comp_apply, hfix q hq hq0]
    · have hq : ((t, 0) : ℝ × ℝ) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨⟨ht.1.le, ht.2.le⟩, le_rfl, hδ.le⟩
      have hq0 : ((t, 0) : ℝ × ℝ) ≠ (0, 0) := by simp [ht.1.ne']
      refine ⟨?_, ?_⟩
      · intro hl
        rcases hkind with hp | ⟨k, hk, hkp, hj⟩
        · obtain ⟨e1, hout, -⟩ := (hC.off p hp).2 _ (hζ _ hq).1
          rw [e1, ← (hζ _ hq).2] at hout
          obtain ⟨u, hu⟩ := hl
          obtain ⟨x, -, rfl⟩ := exists_eq_exp_two_pi u
          rw [loop_zero_eq_strip W hS.annulus_zero] at hu
          exact hout (hu ▸ ((mem_range_strip_iff W).1 ⟨_, rfl⟩).1)
        · obtain ⟨hgL, -, hsgn, -, -⟩ := honloop k hk hkp 3 hj (.inr rfl)
          obtain ⟨hb, hgq⟩ := hgL _ hq
          rw [hgq, strip_mem_range_loop_zero_iff W hS.annulus_zero
            ⟨by linarith [hb.2.1, hC.gap.le_height], by linarith [hb.2.2, hC.gap.le_height]⟩] at hl
          exact ((hsgn _ hq hq0).2 rfl).ne hl
      · obtain ⟨ρ, hρ, e⟩ := hray t ⟨ht.1, ht.2.le⟩
        refine ⟨ρ, hρ, ?_⟩
        rw [hfix _ hq hq0, (hζ _ hq).2, e, hS.kept_chart hC p (e ▸ (hζ _ hq).1)]
    · have hq : ((0, u) : ℝ × ℝ) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨⟨le_rfl, hδ.le⟩, hu.1.le, hu.2.le⟩
      refine ⟨ζ (0, u), ?_, ?_⟩
      · rw [add_sub_cancel]
        exact hsec u ⟨hu.1, hu.2.le⟩
      · rw [hfix _ hq (by simp [hu.1.ne']), (hζ _ hq).2]
        exact hS.kept_chart hC p (hζ _ hq).1
  · -- above the loop
    obtain ⟨hgL, hLc, hsgn, hrayL, hsecL⟩ := honloop k hk rfl 1 rfl (.inl rfl)
    obtain ⟨hq', he⟩ := isHeight_newEnd_upper s θ hk hS.le
    obtain ⟨δ', hδ', -, hexit⟩ := h.exitSet_lift hk hC.gap
    obtain ⟨δc, hδc, hchart⟩ := hS.strip_mem_cornerSet hC hq' 0
    have hL0 : L k (ζ (0, 0)) = (θ k, 0) := by rw [hζ0, (hC.frame k hk).apply_zero]
    have hv : ∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ, (L k (ζ q)).2 ∈ Icc (0 : ℝ) 1 := fun q hq => by
      refine ⟨?_, by linarith [(hgL q hq).1.2.2, hC.gap.le_height]⟩
      by_cases hq0 : q = (0, 0)
      · rw [hq0, hL0]
      · exact ((hsgn q hq hq0).1 rfl).le
    have hT : ∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ,
        stretchMap W n R θ (g q) = strip W (lift n R θ k (L k (ζ q))) := fun q hq => by
      rw [(hgL q hq).2, ← hS.stretchMap_strip_lift hC hk (hgL q hq).1.1 (hv q hq)]
    have hcl : ContinuousOn (fun q => lift n R θ k (L k (ζ q))) (Icc 0 δ ×ˢ Icc 0 δ) :=
      (h.continuousOn_lift hk hC.gap).comp hLc fun q hq =>
        ⟨Ioo_subset_Icc_self (hgL q hq).1.1, hv q hq⟩
    have hcontΦ : ContinuousOn (stretchMap W n R θ ∘ g) (Icc 0 δ ×ˢ Icc 0 δ) :=
      ((continuous_strip W).comp_continuousOn hcl).congr hT
    set gr := upperGraph n R θ k
    set x := θ (upperBase n k)
    have hgr : Continuous gr := hq'.continuous
    have hloc : Continuous fun z : ℝ × ℝ => toLocal x 0 gr z := by
      unfold toLocal
      fun_prop
    obtain ⟨δ₁, hδ₁, hn1⟩ := Metric.continuousWithinAt_iff.1
      ((hloc.comp_continuousOn hcl) _ hbox0) δc hδc
    obtain ⟨δ₂, hδ₂, hn2⟩ := Metric.continuousWithinAt_iff.1 (hLc _ hbox0) δ' hδ'
    have hz : toLocal x 0 gr (lift n R θ k (L k (ζ (0, 0)))) = 0 := by
      rw [hL0, h.lift_apply hk]
      simp [toLocal, gr, x]
    set δ₀ := min δ (min δ₁ δ₂)
    have hδ₀ : 0 < δ₀ := lt_min hδ (lt_min hδ₁ hδ₂)
    have hclass : ∀ t u : ℝ, (t, u) ∈ Icc 0 δ ×ˢ Icc 0 δ → t < δ₀ → u < δ₀ →
        ((t, u) : ℝ × ℝ) ≠ (0, 0) →
        ‖toLocal x 0 gr (lift n R θ k (L k (ζ (t, u))))‖ < δc ∧
          toLocal x 0 gr (lift n R θ k (L k (ζ (t, u)))) ∈
            exitSet (upperRay n k) (θ k - (L k (ζ (t, u))).1) := by
      intro t u hq ht hu hne
      have hd : dist ((t, u) : ℝ × ℝ) (0, 0) < min δ₁ δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_nonneg hq.1.1, abs_of_nonneg hq.2.1]
        exact max_lt (ht.trans_le (min_le_right _ _)) (hu.trans_le (min_le_right _ _))
      constructor
      · have := hn1 (x := (t, u)) hq (hd.trans_le (min_le_left _ _))
        rwa [Function.comp_apply, Function.comp_apply, hz, dist_zero_right] at this
      · have := hn2 (x := (t, u)) hq (hd.trans_le (min_le_right _ _))
        rw [hL0, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at this
        have hp := (hsgn _ hq hne).1 rfl
        exact hexit _ _ this.1 hp ((le_abs_self _).trans_lt this.2)
    refine ⟨δ₀, hδ₀, (min_le_left _ _).trans hδ1, ?_, fun t ht => ?_, fun u hu => ?_⟩
    · have e0 : newPoint (n := n) W pt R θ (newEnd s R (s.pt k, s.dir k + 1)).1 =
          (stretchMap W n R θ ∘ g) (0, 0) := by
        rw [Function.comp_apply, hT _ hbox0, hL0, h.lift_apply hk, hq'.newPoint_eq hS]
      rw [e0, Function.update_eq_self]
      exact (hcontΦ _ hbox0).mono_of_mem_nhdsWithin hnhds
    · have ht' : t ∈ Ioc 0 δ := ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
      have hq : ((t, 0) : ℝ × ℝ) ∈ Icc 0 δ ×ˢ Icc 0 δ :=
        ⟨Ioc_subset_Icc_self ht', le_rfl, hδ.le⟩
      have hq0 : ((t, 0) : ℝ × ℝ) ≠ (0, 0) := by simp [ht.1.ne']
      refine ⟨fun hl => ?_, ?_⟩
      · obtain ⟨hb, hgq⟩ := hgL _ hq
        rw [hgq, strip_mem_range_loop_zero_iff W hS.annulus_zero
          ⟨by linarith [hb.2.1, hC.gap.le_height], by linarith [hb.2.2, hC.gap.le_height]⟩] at hl
        exact ((hsgn _ hq hq0).1 rfl).ne' hl
      · obtain ⟨hn, hm⟩ := hclass t 0 hq ht.2 hδ₀ hq0
        have hu0 : θ k - (L k (ζ (t, 0))).1 = 0 := by
          have := hrayL t ht'
          simp [ray, show (1 : ZMod 4) ≠ 0 by decide] at this
          linarith [this.1]
        rw [exitSet, if_pos hu0] at hm
        rw [hT _ hq, he]
        exact (hchart _ (upperRay n k) hn).2 hm
    · have hu' : u ∈ Ioc 0 δ := ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩
      have hq : ((0, u) : ℝ × ℝ) ∈ Icc 0 δ ×ˢ Icc 0 δ :=
        ⟨⟨le_rfl, hδ.le⟩, Ioc_subset_Icc_self hu'⟩
      obtain ⟨hn, hm⟩ := hclass 0 u hq hδ₀ hu.2 (by simp [hu.1.ne'])
      rw [hT _ hq, he, add_assoc (s.dir (upperBase n k))]
      refine (hchart _ _ hn).1 ?_
      have hsu := hsecL u hu'
      rcases hjc with rfl | rfl
      · rw [sub_self, add_zero] at hsu ⊢
        simp [quarter, show (1 : ZMod 4) ≠ 0 by decide] at hsu
        rw [exitSet, if_neg (by linarith [hsu.1]), if_pos (by linarith [hsu.1])] at hm
        exact hm
      · rw [sub_sub_cancel_left, ← sub_eq_add_neg, sub_self] at hsu
        rw [sub_sub_cancel_left, ← sub_eq_add_neg]
        simp [quarter] at hsu
        rw [exitSet, if_neg (by linarith [hsu.1]), if_neg (by linarith [hsu.1])] at hm
        exact hm

end IsSetting

end FloerTheory.BorderedUniqueness.FingerDrawing

end
