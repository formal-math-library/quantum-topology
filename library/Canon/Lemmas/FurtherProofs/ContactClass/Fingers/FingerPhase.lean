/-
The phases in the fingers of a parked curve, and its distance from the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Displaced

/-!
# Phases in the fingers

Between two nodes the height of a parked curve is constant.  So a finger has the same height as the
part of the curve on the other side of the node, along whose leg it runs.  Off the fingers the curve
stays far from the binding.

## Main results

* `FurtherProofs.ContactClass.IsNodes.phase_eq_of_mem`: the phase is constant between the nodes.
* `FurtherProofs.ContactClass.IsNodes.eventually_phase_fold`: the phase of a finger.
* `FurtherProofs.ContactClass.IsLegFlow.exp_lt_norm`: the distance of a leg from the binding.
* `FurtherProofs.ContactClass.eventually_displaced_curve_eq`: the displaced curve in a finger.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Near the tip a finger is a reflection. -/
theorem foldProfile_eq_neg {y : ℝ} (h : |y| ≤ 1 / 2) : foldProfile y = -y := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [foldProfile_of_abs_lt (by linarith) (h2.trans (by norm_num)),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Off the tip a finger is on the legs of the other side. -/
theorem foldProfile_mem {y : ℝ} (h : 1 / 2 ≤ y) (h3 : y ≤ 3) :
    foldProfile y ∈ Icc (-1 : ℝ) (-1 / 2) := by
  rw [foldProfile_of_abs_lt (le_trans (by norm_num) h) h3]
  have h1 := Real.smoothTransition.nonneg (2 * y - 1)
  have h2 := Real.smoothTransition.le_one (2 * y - 1)
  rcases le_total 1 y with h4 | h4
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · constructor <;> nlinarith

namespace IsNodes

variable {t Θ W : ℝ → ℝ} {Z : Set ℝ} {m : ℕ} {b ρ : ℤ → ℝ}

/-- Near the parameters between two nodes the phase is constant. -/
theorem eventually_phase_eq (h : IsNodes t Z m b ρ Θ W) {k : ℤ} {u : ℝ}
    (hu : u ∈ Icc (b k + ρ k / 4) (b (k + 1) - ρ (k + 1) / 4)) :
    ∀ᶠ x in 𝓝 u, Θ x = Θ u := by
  have hmono : StrictMono fun k => b k + 5 * ρ k := strictMono_int_of_lt_succ fun k => by
    linarith [h.lt k, h.radius_pos (k + 1)]
  refine h.phase_eq u fun i => ?_
  have h0 := h.radius_pos i
  rcases lt_trichotomy i k with hi | rfl | hi
  · have h1 := hmono hi
    have h2 := h.radius_pos k
    have h3 := h.lt i
    have h4 := h.strictMono.monotone (Int.add_one_le_iff.2 hi)
    exact le_abs'.2 (Or.inr (by linarith [hu.1]))
  · exact le_abs'.2 (Or.inr (le_sub_iff_add_le'.2 hu.1))
  · rcases (Int.add_one_le_iff.2 hi).eq_or_lt with rfl | hi
    · exact le_abs'.2 (Or.inl (sub_le_iff_le_add'.2 hu.2))
    · have h1 := h.lt (i - 1)
      have h2 := h.radius_pos (k + 1)
      have h4 := hmono.monotone (show k + 1 ≤ i - 1 by omega)
      rw [sub_add_cancel] at h1
      exact le_abs'.2 (Or.inl (by linarith [hu.2]))

/-- The phase is constant between two nodes. -/
theorem phase_eq_of_mem (h : IsNodes t Z m b ρ Θ W) {k : ℤ} {u v : ℝ}
    (hu : u ∈ Icc (b k + ρ k / 4) (b (k + 1) - ρ (k + 1) / 4))
    (hv : v ∈ Icc (b k + ρ k / 4) (b (k + 1) - ρ (k + 1) / 4)) : Θ u = Θ v :=
  isPreconnected_Icc.induction₂ (fun u v => Θ u = Θ v) (fun _ hx =>
    mem_nhdsWithin_of_mem_nhds ((h.eventually_phase_eq hx).mono fun _ => Eq.symm))
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hu hv

/-- **The phase of a finger** is that of the curve on the other side of the node. -/
theorem eventually_phase_fold (h : IsNodes t Z m b ρ Θ W) {k : ℤ} {u : ℝ}
    (hu : |u - b k| ≤ 3 * ρ k) : ∀ᶠ x in 𝓝 u, Θ (2 * b k - fingerFold b ρ x) = Θ x := by
  have h0 := h.radius_pos k
  have hk := h.nodeIndex_eq_of_abs_le (hu.trans (mul_le_mul_of_nonneg_right (by norm_num) h0.le))
  have hf := h.eventually_fold u
  rw [hk] at hf
  have hfu := hf.self_of_nhds
  have hcf : Continuous fun x => 2 * b k - fingerFold b ρ x :=
    continuous_const.sub h.contDiff_fold.continuous
  have hy : |(u - b k) / ρ k| ≤ 3 := by rwa [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have hu' : u = b k + ρ k * ((u - b k) / ρ k) := by
    rw [mul_div_cancel₀ _ h0.ne', add_sub_cancel]
  set y := (u - b k) / ρ k with hydef
  rcases lt_or_ge |y| (1 / 2) with h1 | h1
  · have hc : Continuous fun x => |(x - b k) / ρ k| := by fun_prop
    filter_upwards [hf, hc.continuousAt.eventually_lt_const h1] with x hx hx'
    rw [hx, foldProfile_eq_neg hx'.le]
    congr 1
    field_simp
    ring
  · have key : ∀ i, u ∈ Ioo (b i + ρ i / 4) (b (i + 1) - ρ (i + 1) / 4) →
        2 * b k - fingerFold b ρ u ∈ Ioo (b i + ρ i / 4) (b (i + 1) - ρ (i + 1) / 4) →
        ∀ᶠ x in 𝓝 u, Θ (2 * b k - fingerFold b ρ x) = Θ x := fun i h2 h3 => by
      filter_upwards [isOpen_Ioo.mem_nhds h2,
        hcf.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h3)] with x hx hx'
      exact h.phase_eq_of_mem (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hx)
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    rcases le_abs'.1 h1 with h2 | h2
    · obtain ⟨h3, h4⟩ := foldProfile_mem (y := -y) (by linarith) (neg_le.2 hy1)
      rw [foldProfile_neg] at h3 h4
      have h5 := h.lt (k - 1)
      have h6 := h.radius_pos (k - 1)
      rw [sub_add_cancel] at h5
      refine key (k - 1) ?_ ?_ <;> rw [sub_add_cancel]
      · rw [hu']
        constructor <;> nlinarith
      · rw [hfu]
        constructor <;> nlinarith
    · obtain ⟨h3, h4⟩ := foldProfile_mem h2 hy2
      have h5 := h.lt k
      have h6 := h.radius_pos (k + 1)
      refine key k ?_ ?_
      · rw [hu']
        constructor <;> nlinarith
      · rw [hfu]
        constructor <;> nlinarith

/-- Off the fingers the time is short. -/
theorem depth_add_rise_lt (h : IsNodes t Z m b ρ Θ W) {u : ℝ} (hu : ∀ k, 3 * ρ k < |u - b k|) :
    W u + fingerRise b ρ u < 8 := by
  have h0 := h.radius_pos (nodeIndex b ρ u)
  have h1 : 3 < |(u - b (nodeIndex b ρ u)) / ρ (nodeIndex b ρ u)| := by
    rw [abs_div, abs_of_pos h0, lt_div_iff₀ h0]
    exact hu _
  have h2 := riseProfile_lt h1
  rw [fingerRise]
  linarith [(h.depth_mem u).2]

end IsNodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {Z : Set ℝ} {q : ℝ → M}
  {t Θ W : ℝ → ℝ} {m : ℕ} {b ρ : ℤ → ℝ} {r c s₀ K Ξ ε : ℝ} {ι : ℤ → Fin n} {E R : ℤ → ℝ → ℝ}
  {ψ : Fin n → ℝ → ℝ} {β : ℝ → ℝ} {f : M → M}

/-- **The distance of a leg from the binding** falls at most exponentially. -/
theorem IsLegFlow.exp_lt_norm (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {x : M} (hx : ∀ i p, x = T i p → r < ‖p.2‖) {g s : ℝ}
    (hs : 0 ≤ s) {i : Fin n} {e : ℝ} {w : ℂ} (he : H g (Φ s x) = T i (e, w)) :
    r * Real.exp (-s) < ‖w‖ := by
  by_contra! hw
  have h1 : r * Real.exp (-s) ≤ r := mul_le_of_le_one_right hΦ.radius_pos.le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))
  have h2 := h.turn_tube i (e, w) (hw.trans (h1.trans hΦ.radius_le)) (-g)
  rw [← he, ← h.turn_add, neg_add_cancel, h.turn_zero] at h2
  set w' := Complex.exp ((-g : ℝ) * Complex.I) * w with hw'
  have h3 : ‖(Real.exp s : ℂ) * w'‖ = Real.exp s * ‖w‖ := by
    rw [hw', norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos s).le]
  have h4 : Real.exp s * ‖w‖ ≤ r := by
    rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos s), mul_comm] at hw
  have h5 := hΦ.tube s hs i e ((Real.exp s : ℂ) * w') (h3.trans_le h4)
  have h8 : (Real.exp (-s) : ℂ) * ((Real.exp s : ℂ) * w') = w' := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  rw [h8, ← h2] at h5
  have h6 : T i (e, (Real.exp s : ℂ) * w') = x := by
    have h7 := congrArg (Φ (-s)) h5
    rwa [← hΦ.add, ← hΦ.add, neg_add_cancel, hΦ.zero, hΦ.zero] at h7
  exact (hx i _ h6.symm).not_ge (h3.trans_le h4)

/-- **The displaced curve in a finger.** -/
theorem eventually_displaced_curve_eq (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (ht : ContDiff ℝ ∞ t) (hN : IsNodes t Z m b ρ Θ W)
    (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hf : IsDisplacement T ψ ε β f) (hK0 : 0 < K)
    (hK : s₀ < 7 * K) {k : ℤ} {u : ℝ} (hu : |u - b k| ≤ 3 * ρ k) :
    ∀ᶠ x in 𝓝 u, f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (x, 0)) = T (ι k) (E k (fingerFold b ρ x),
      (β (Real.exp (s₀ - K * (W x + fingerRise b ρ x)) * R k (fingerFold b ρ x)) * ε -
        Real.exp (s₀ - K * (W x + fingerRise b ρ x)) * R k (fingerFold b ρ x) : ℝ) *
          Complex.exp (ψ (ι k) (E k (fingerFold b ρ x)) * Complex.I)) := by
  have h1 : Continuous fun x : ℝ => (x, (0 : ℝ)) := by fun_prop
  filter_upwards [h1.continuousAt.eventually
      (eventually_displaced_eq (Ξ := Ξ) h hΦ ht hN hF hf hK0 hK hu),
    hN.contDiff_fold.continuous.continuousAt.eventually
      (hF.phase_eq k _ (hN.abs_fold_sub_le hu).le),
    hN.eventually_phase_fold hu] with x hx hx1 hx2
  have h2 : parkedPlace t Θ W b ρ K Ξ 1 (x, 0) =
      (Θ x, K * (W x + fingerRise b ρ x), fingerFold b ρ x) := by simp [parkedPlace]
  rw [hx, h2]
  dsimp only
  rw [hx1, hx2]
  congr 2
  push_cast
  ring

end FurtherProofs.ContactClass
