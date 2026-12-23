/-
Segments from a crossing clear of the lines of a family of bands.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.SegmentSide
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# Segments clear of a family

A compact family of points off a line of a band is off the nearby lines, also after a small move.
So a short segment from a crossing with one circle of a family, over an arc that meets the family
only at the crossing, is clear of the thin strips of the other circles and of the strip of the
crossed circle on one side, which is decided by the direction of the segment.

## Main results

* `FloerTheory.NegativeDefinite.eventually_forall_line_ne`: points clear of nearby lines.
* `FloerTheory.NegativeDefinite.exists_clear_segments`: segments clear of the strips.
-/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Nearby lines.**  A compact family of points off a line of a band, moved a little, is off
the nearby lines. -/
theorem eventually_forall_line_ne [T2Space S] {G : ℝ × ℝ → S} (hG : IsBand G) {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {f : X × Y → S}
    (hf : Continuous f) {x₀ : X} {v₀ : ℝ} (h : ∀ y ∈ K, ∀ t, f (x₀, y) ≠ G (t, v₀)) :
    ∀ᶠ r in 𝓝 (x₀, v₀), ∀ y ∈ K, ∀ t, f (r.1, y) ≠ G (t, r.2) := by
  have hev : ∀ᶠ r in 𝓝 (x₀, v₀), ∀ w ∈ K ×ˢ Icc 0 (2 * π), f (r.1, w.1) ≠ G (w.2, r.2) := by
    refine (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually fun w hw => ?_
    have hc : Continuous fun z : (X × ℝ) × Y × ℝ => (f (z.1.1, z.2.1), G (z.2.2, z.1.2)) :=
      (hf.comp (f := fun z : (X × ℝ) × Y × ℝ => (z.1.1, z.2.1)) (by fun_prop)).prodMk
        (hG.contMDiff.continuous.comp (f := fun z : (X × ℝ) × Y × ℝ => (z.2.2, z.1.2))
          (by fun_prop))
    have hne : ∀ᶠ z in 𝓝 (((x₀, v₀), w) : (X × ℝ) × Y × ℝ),
        (f (z.1.1, z.2.1), G (z.2.2, z.1.2)) ∈ (diagonal S)ᶜ :=
      hc.continuousAt.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        (by simpa using h w.1 hw.1 w.2))
    exact hne.mono fun z hz => hz
  filter_upwards [hev] with r hr y hy t e
  obtain ⟨t', ht', het⟩ := (show Periodic (fun s => G (s, r.2)) (2 * π) from
    fun s => hG.periodic s _).exists_mem_Ico₀ Real.two_pi_pos t
  exact hr (y, t') ⟨hy, Ico_subset_Icc_self ht'⟩ (e.trans het)

variable [RiemannSurface S] {n : ℕ} {g : Fin n → Circle → S} {G : Fin n → ℝ × ℝ → S}

/-- Where two circles of crossing families cross, the middle lines of their bands are
transverse. -/
theorem im_bandDeriv_ne_zero {a : Fin n → Circle → S} (ha : IsCurveFamily a)
    (hg : IsCurveFamily g) (hag : Crosses a g) {i k : Fin n} {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ)
    (hΓ₀ : ∀ t, a i (Circle.exp t) = Γ (t, 0)) (hG : IsBand (G k))
    (hG₀ : ∀ t, g k (Circle.exp t) = G k (t, 0)) {α φ₀ : ℝ} (hx : Γ (α, 0) = G k (φ₀, 0)) :
    (conj (bandDeriv Γ (α, 0) (1, 0)) * bandDeriv (G k) (φ₀, 0) (1, 0)).im ≠ 0 := by
  rw [← Surgery.TriangleFrame.velocity_eq_bandDeriv (q := fun t => (t, (0 : ℝ))) (ha.contMDiff i)
      (hΓ.contMDiff.mdifferentiableAt (by simp))
      ((hasDerivAt_id α).prodMk (hasDerivAt_const α (0 : ℝ))) hΓ₀,
    ← Surgery.TriangleFrame.velocity_eq_bandDeriv (q := fun t => (t, (0 : ℝ))) (hg.contMDiff k)
      (hG.contMDiff.mdifferentiableAt (by simp))
      ((hasDerivAt_id φ₀).prodMk (hasDerivAt_const φ₀ (0 : ℝ))) hG₀]
  exact hag i k _ _ (by rw [hΓ₀, hG₀, hx])

/-- **Clear segments.**  One sign says for every direction from a crossing with the middle line
of `G k` which thin strip beside it the segment misses. -/
theorem exists_clear_segments (hg : IsCurveFamily g) (hG : ∀ j, IsBand (G j))
    (hG₀ : ∀ j t, g j (Circle.exp t) = G j (t, 0)) {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {α : ℝ}
    {k : Fin n} (hk : Γ (α, 0) ∈ range (g k))
    (htr : ∀ φ₀, Γ (α, 0) = G k (φ₀, 0) →
      (conj (bandDeriv Γ (α, 0) (1, 0)) * bandDeriv (G k) (φ₀, 0) (1, 0)).im ≠ 0) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ ∀ u, u ≠ α →
      (∀ θ ∈ uIcc α u, θ ≠ α → Γ (θ, 0) ∉ Manifold3.circleSet g) →
      ∀ s : ℤ, (s = if α < u then -κ else κ) → ∃ η > 0, ∀ᶠ h in 𝓝 (0 : ℝ),
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j t v, |v| ≤ η → (j = k → 0 ≤ (s : ℝ) * v ∧ (τ ≠ 0 ∨ v ≠ 0)) →
          Γ (α + τ * (u - α), τ * h) ≠ G j (t, v) := by
  obtain ⟨w, hw⟩ := hk
  obtain ⟨φ₀, rfl⟩ := Circle.exp_surjective w
  rw [hG₀] at hw
  obtain ⟨κ, hκ, hside⟩ := exists_segment_side hΓ (hG k) hw.symm (htr φ₀ hw.symm)
  refine ⟨κ, hκ, fun u hu hclean s hs => ?_⟩
  have hmem : ∀ j t, G j (t, 0) ∈ Manifold3.circleSet g := fun j t =>
    mem_iUnion.2 ⟨j, _, hG₀ j t⟩
  obtain ⟨η, hη, hη'⟩ := hside u hu (fun θ hθ hθα t e => hclean θ hθ hθα (e ▸ hmem k t)) (-s)
    (by rw [hs]; split_ifs <;> simp)
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, α + τ * (u - α) ∈ uIcc α u := fun τ hτ => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - τ, τ, by linarith [hτ.2], hτ.1, by ring, by simp only [smul_eq_mul]; ring⟩
  have hoth : ∀ᶠ r in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ j, j ≠ k → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      Γ (α + τ * (u - α), τ * r.1) ≠ G j (t, r.2) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Eventually.of_forall fun r h => absurd hj h
    refine (eventually_forall_line_ne (hG j) isCompact_Icc (f := fun r : ℝ × ℝ =>
      Γ (α + r.2 * (u - α), r.2 * r.1)) (hΓ.contMDiff.continuous.comp (by fun_prop))
      fun τ hτ t e => ?_).mono fun r hr _ => hr
    simp only [mul_zero] at e
    by_cases hα : α + τ * (u - α) = α
    · rw [hα, ← hw] at e
      exact Set.disjoint_left.1 (hg.disjoint hj) ⟨_, hG₀ j t⟩ ⟨_, (hG₀ k φ₀).trans e⟩
    · exact hclean _ (hseg τ hτ) hα (e ▸ hmem j t)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hoth
  refine ⟨min η (r / 2), lt_min hη (by linarith), ?_⟩
  filter_upwards [hη', Metric.ball_mem_nhds (0 : ℝ) hr] with h hh hhr τ hτ j t v hv hjk
  by_cases hj : j = k
  · subst hj
    obtain ⟨hsv, hne⟩ := hjk rfl
    have hvs : -(((-s : ℤ) : ℝ) * |v|) = v := by
      rcases hκ with rfl | rfl <;> rw [hs] at hsv ⊢ <;> split_ifs at hsv ⊢ <;>
        push_cast at hsv ⊢ <;>
        first
          | rw [abs_of_nonneg (by linarith)]; ring
          | rw [abs_of_nonpos (by linarith)]; ring
    have h' := hh τ hτ t |v| ⟨abs_nonneg v, hv.trans (min_le_left _ _)⟩
      (hne.imp id fun h => abs_ne_zero.2 h)
    rwa [hvs] at h'
  · refine hball (y := (h, v)) ?_ j hj τ hτ t
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hhr, by rw [Real.dist_0_eq_abs]; linarith [min_le_right η (r / 2)]⟩

end FloerTheory.NegativeDefinite
