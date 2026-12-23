/-
The curves of the isotopy that parks the fingers miss closed sets in the page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedInjective

/-!
# Parked curves off a set in the page

Let a set in the page of angle `π` be missed by the legs of a leg system that leave the curve at
about the height of this page.  Then the curve misses it at all times of the isotopy that parks the
fingers.

## Main results

* `FurtherProofs.ContactClass.mem_of_parkedCurve_mem`: only exceptional points are in the set.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S G : Set M} {q : ℝ → M} {t Θ W : ℝ → ℝ}
  {O : Set ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ : ℝ}

/-- **The parked curve misses sets in the page**, except at exceptional points, if the legs that
leave the curve at about the height of the page do so. -/
theorem mem_of_parkedCurve_mem (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (ht : ∀ u, |t u| < 1 / 4)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hslab : ∀ u u' x x', IsNear b ρ u x → IsNear b ρ u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
        ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ))
    (hK : 0 < K) (hG : ∀ y ∈ G, π y = -1)
    (hGL : ∀ i < N, (0 : ℝ) ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ x,
      t x ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ s, 0 ≤ s → (s ≠ 0 → ∃ m ≤ N, |t x - l m| ≤ δ) →
        Φ s (q x) ∈ G → x ∈ O) {z : ℝ} (hz : t z = 0) (hzΘ : Θ z = 0) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : parkedCurve H Φ q t Θ W b ρ K Ξ a (u, 0) ∈ G) :
    u ∈ O := by
  have hpl : parkedPlace t Θ W b ρ K Ξ a (u, 0) = ((1 - a) * t u + a * Θ u,
      a * (K * (W u + fingerRise b ρ u)), (1 - a) * u + a * fingerFold b ρ u) := by
    simp [parkedPlace]
  have hang : |(1 - a) * t u + a * Θ u| < 1 / 4 := by
    have h1 := (convex_ball (0 : ℝ) (1 / 4)) (mem_ball_zero_iff.2 (ht u))
      (mem_ball_zero_iff.2 (hN.abs_phase_lt u)) (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel 1 a)
    exact mem_ball_zero_iff.1 h1
  rw [parkedCurve, hpl] at hu
  -- the point is at the height of the page
  have h0 : (1 - a) * t u + a * Θ u = 0 := by
    have h1 := (hΦ.legMap_angle h hL.page ((1 - a) * t u + a * Θ u,
      a * (K * (W u + fingerRise b ρ u)), (1 - a) * u + a * fingerFold b ρ u)).2
    rw [hG _ hu, neg_inj] at h1
    have h2 := congrArg Complex.arg h1
    have hπ := Real.pi_gt_three
    obtain ⟨h3, h4⟩ := abs_lt.1 hang
    rw [Complex.arg_one, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨?_, ?_⟩] at h2
    · exact h2.symm
    all_goals dsimp only; linarith
  rw [legMap, h0, h.turn_zero] at hu
  obtain ⟨i, hi, h3, h4⟩ := hslab u z _ z (hN.isNear_place ha u) (Or.inl rfl) a ha
    (by rw [h0, hz, hzΘ, mul_zero, mul_zero, add_zero])
  have hrise : 0 ≤ fingerRise b ρ u := riseProfile_nonneg _
  have h5 := hGL i hi (hz ▸ h4) _ h3 _ (mul_nonneg ha.1 (mul_nonneg hK.le
    (add_nonneg (hN.depth_mem u).1 hrise))) (fun h6 => hN.place_mem ha fun h7 =>
      h6 (by rw [h7, mul_zero, mul_zero])) hu
  -- exceptional places do not move
  by_cases h1 : ∃ k, |u - b k| < 4 * ρ k
  · obtain ⟨k, hk⟩ := h1
    obtain ⟨i, hi, h2⟩ := hN.mem k _ ((hN.abs_place_sub_lt ha hk).le.trans
      (by linarith [hN.radius_pos k]))
    exact absurd h2 (hL.lt_abs i hi _ h5).not_ge
  · push Not at h1
    rwa [hN.fold_eq_self h1, ← add_mul, sub_add_cancel, one_mul] at h5

end FurtherProofs.ContactClass
