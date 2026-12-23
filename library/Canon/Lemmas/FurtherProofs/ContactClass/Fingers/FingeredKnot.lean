/-
The displaced knot reaches over the binding in fingers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Fingered
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FingerPush

/-!
# Fingered knots from leg systems

A leg system is parked at nodes, and then the binding is displaced.  Near a node the resulting knot
reaches over the binding in a finger, and between the fingers it runs in pages.

## Main results

* `FurtherProofs.ContactClass.exists_isFingered`: the displaced knot is fingered.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {Z : Set ℝ} {q : ℝ → M}
  {t Θ W : ℝ → ℝ} {O : Set ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ ε : ℝ}
  {ι : ℤ → Fin n} {E R : ℤ → ℝ → ℝ} {ψ : Fin n → ℝ → ℝ} {β : ℝ → ℝ} {f : M → M}

/-- Near a node the depth is constant. -/
theorem IsNodes.depth_eq_depth (hN : IsNodes t Z m b ρ Θ W) {k : ℤ} {u : ℝ}
    (hu : |u - b k| ≤ 5 * ρ k) : W u = W (b k) := by
  have h0 := hN.radius_pos k
  refine isPreconnected_Icc.induction₂ (s := Icc (b k - 5 * ρ k) (b k + 5 * ρ k))
    (fun x y => W x = W y) (fun x hx => ?_) (fun x y z _ _ _ => Eq.trans) (fun x y _ _ => Eq.symm)
    ⟨by linarith [(abs_le.1 hu).1], sub_le_iff_le_add'.1 (abs_le.1 hu).2⟩
        ⟨sub_le_self _ (mul_nonneg (by norm_num) h0.le),
        le_add_of_nonneg_right (mul_nonneg (by norm_num) h0.le)⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hN.depth_eq k x
    (abs_le.2 ⟨le_sub_iff_add_le'.2 hx.1, sub_le_iff_le_add'.2 hx.2⟩))] with y hy
  exact hy.symm

/-- The foot of a finger is in the zone of the node. -/
theorem IsNodes.abs_foot_sub_le (hN : IsNodes t Z m b ρ Θ W) (k : ℤ) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    |b k - ρ k * τ - b k| ≤ 4 * ρ k := by
  have h0 := hN.radius_pos k
  rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos h0]
  rcases hτ with rfl | rfl <;> norm_num <;> exact le_mul_of_one_le_left h0.le (by norm_num)

/-- The distance of a finger from the binding. -/
def fingerDist (W : ℝ → ℝ) (b ρ : ℤ → ℝ) (s₀ K : ℝ) (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (s₀ - K * (W u + fingerRise b ρ u)) * R (fingerFold b ρ u)

/-- A foot is not too near the binding. -/
theorem IsFeet.lt_dist (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hq : ∀ u i p, q u = T i p → r < ‖p.2‖) {k : ℤ} {u : ℝ}
    (hu : |u - b k| ≤ 4 * ρ k) : r * Real.exp (-s₀) < R k u := by
  obtain ⟨h1, h2, h3⟩ := (hF.eventually_eq k u hu).self_of_nhds
  have e1 : ‖-(R k u : ℂ)‖ = R k u := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg h1.le]
  rcases le_total 0 s₀ with h0 | h0
  · exact (hΦ.exp_lt_norm h (hq u) (g := 0) h0 ((h.turn_zero _).trans h3)).trans_eq e1
  · have h4 := hΦ.tube _ (neg_nonneg.2 h0) (ι k) (E k u) _ (e1.trans_le h2)
    rw [← h3, ← hΦ.add, neg_add_cancel, hΦ.zero] at h4
    refine absurd (hq u _ _ h4) (not_lt.2 ?_)
    rw [norm_mul, e1, neg_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left h1.le (Real.exp_le_one_iff.2 h0)).trans h2

/-- Beyond the tip a finger runs along one leg. -/
theorem IsNodes.fingerDist_eq (hN : IsNodes t Z m b ρ Θ W) {Q : ℝ → ℝ} {k : ℤ} {τ y : ℝ}
    (hτ : τ = 1 ∨ τ = -1) (hy : y ∈ Icc (1 : ℝ) 3) :
    fingerFold b ρ (b k + ρ k * (τ * y)) = b k - ρ k * τ ∧
    fingerDist W b ρ s₀ K Q (b k + ρ k * (τ * y)) =
      Real.exp (s₀ - K * (W (b k) + (16 - y ^ 2))) * Q (b k - ρ k * τ) := by
  have h0 := hN.radius_pos k
  have h1 : |τ * y| = y := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hy.1)]
    rcases hτ with rfl | rfl <;> norm_num
  have h2 : |b k + ρ k * (τ * y) - b k| ≤ 5 * ρ k := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos h0, h1]
    nlinarith [hy.2]
  have h3 : foldProfile (τ * y) = -τ := by
    rcases hτ with rfl | rfl
    · rw [one_mul, foldProfile_of_mem hy.1 hy.2]
    · rw [neg_one_mul, foldProfile_neg, foldProfile_of_mem hy.1 hy.2]
  have h4 : fingerFold b ρ (b k + ρ k * (τ * y)) = b k - ρ k * τ := by
    rw [fingerFold, hN.nodeIndex_eq_of_abs_le h2, add_sub_cancel_left,
      mul_div_cancel_left₀ _ h0.ne', h3, mul_neg, sub_eq_add_neg]
  refine ⟨h4, ?_⟩
  rw [fingerDist, h4, hN.depth_eq_depth h2, fingerRise, hN.nodeIndex_eq_of_abs_le h2,
    add_sub_cancel_left, mul_div_cancel_left₀ _ h0.ne', riseProfile_of_le (h1.trans_le hy.2),
    ← sq_abs (τ * y), h1]

/-- Beyond the tip the distance of a finger from the binding grows. -/
theorem IsNodes.exists_hasDerivAt_fingerDist (hN : IsNodes t Z m b ρ Θ W) (hK : K ≠ 0) {Q : ℝ → ℝ}
    {k : ℤ} {τ y : ℝ} (hτ : τ = 1 ∨ τ = -1) (hy : y ∈ Ioo (1 : ℝ) 3) (hQ : Q (b k - ρ k * τ) ≠ 0) :
    ∃ v ≠ 0, HasDerivAt (fingerDist W b ρ s₀ K Q) v (b k + ρ k * (τ * y)) := by
  have h0 := hN.radius_pos k
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have h1 : ∀ x, HasDerivAt (fun x => Real.exp (s₀ - K * (W (b k) + (16 - ((x - b k) / ρ k) ^ 2))) *
      Q (b k - ρ k * τ)) (Real.exp (s₀ - K * (W (b k) + (16 - ((x - b k) / ρ k) ^ 2))) *
        (K * (2 * ((x - b k) / ρ k) * (1 / ρ k))) * Q (b k - ρ k * τ)) x := fun x => by
    have h2 : HasDerivAt (fun x => (x - b k) / ρ k) (1 / ρ k) x :=
      ((hasDerivAt_id x).sub_const (b k)).div_const (ρ k)
    have h3 := ((((h2.pow 2).const_sub 16).const_add (W (b k))).const_mul K).const_sub s₀
    exact (h3.exp.mul_const (Q (b k - ρ k * τ))).congr_deriv (by simp)
  refine ⟨_, ?_, (h1 _).congr_of_eventuallyEq ?_⟩
  · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h0.ne']
    have h3 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    have h4 : y ≠ 0 := (zero_lt_one.trans hy.1).ne'
    have h5 := h0.ne'
    positivity
  · have h2 : ContinuousAt (fun x => τ * ((x - b k) / ρ k)) (b k + ρ k * (τ * y)) := by fun_prop
    have h3 : τ * ((b k + ρ k * (τ * y) - b k) / ρ k) = y := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h0.ne', ← mul_assoc, hτ2, one_mul]
    filter_upwards [h2.eventually (Ioo_mem_nhds (h3.symm ▸ hy.1) (h3.symm ▸ hy.2))] with x hx
    have h4 := (hN.fingerDist_eq (s₀ := s₀) (K := K) (Q := Q) (k := k) hτ ⟨hx.1.le, hx.2.le⟩).2
    rw [← mul_assoc τ, hτ2, one_mul, mul_div_cancel₀ _ h0.ne', add_sub_cancel] at h4
    rw [h4, mul_pow, sq τ, hτ2, one_mul]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near the foot of a finger the phase of the binding is constant. -/
theorem IsFeet.eventually_phase (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ)
    (hN : IsNodes t Z m b ρ Θ W) {k : ℤ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {a : ℝ}
    (ha : ∃ i : ℤ, a - E k (b k - ρ k * τ) = i * (2 * Real.pi)) :
    ∀ᶠ x in 𝓝 a, ψ (ι k) x = Θ (b k + ρ k * τ) := by
  have h0 := hN.radius_pos k
  have h1 := hN.abs_foot_sub_le k hτ
  have h2 : ∀ᶠ x in 𝓝 (b k + ρ k * τ), Θ x = Θ (b k + ρ k * τ) := by
    have h3 := hN.lt k
    have h4 := hN.lt (k - 1)
    have h5 := hN.radius_pos (k - 1)
    have h6 := hN.radius_pos (k + 1)
    rw [sub_add_cancel] at h4
    rcases hτ with rfl | rfl
    · exact hN.eventually_phase_eq (k := k) ⟨by linarith, by linarith⟩
    · refine hN.eventually_phase_eq (k := k - 1) ?_
      rw [sub_add_cancel]
      exact ⟨by linarith, by linarith⟩
  have h3 : Tendsto (fun x => 2 * b k - x) (𝓝 (b k - ρ k * τ)) (𝓝 (b k + ρ k * τ)) := by
    have h5 := (continuous_sub_left (2 * b k)).tendsto (b k - ρ k * τ)
    rwa [show 2 * b k - (b k - ρ k * τ) = b k + ρ k * τ by ring] at h5
  have h4 := ((hF.contDiffAt_place k _ h1).hasStrictDerivAt (by simp)).map_nhds_eq
    (left_ne_zero_of_mul (hF.deriv_mul_neg k _ h1).ne)
  have h5 : ∀ᶠ x in 𝓝 (E k (b k - ρ k * τ)), ψ (ι k) x = Θ (b k + ρ k * τ) := by
    rw [← h4, eventually_map]
    filter_upwards [hF.phase_eq k _ h1, h3.eventually h2] with x hx hx'
    rw [hx, hx']
  obtain ⟨i, hi⟩ := ha
  have h6 : Tendsto (fun x => x - i * (2 * Real.pi)) (𝓝 a) (𝓝 (E k (b k - ρ k * τ))) := by
    have h7 := (continuous_sub_right (i * (2 * Real.pi))).tendsto a
    rwa [← hi, sub_sub_cancel, hi] at h7
  filter_upwards [h6.eventually h5] with x hx
  rwa [Periodic.sub_int_mul_eq (hF.phase_add (ι k)) i] at hx

/-- **The ends of the fingers**: on both sides of a node there is a place where the distance of the
finger from the binding is the length of the displacement. -/
theorem IsFeet.exists_fingerDist_eq (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ)
    (h : IsBookPage o π T H j B lam φ) (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (hN : IsNodes t Z m b ρ Θ W) (hq : ∀ u, q (u + 2 * Real.pi) = q u)
    (hqT : ∀ u i p, q u = T i p → r < ‖p.2‖) (hK0 : 0 < K) (hK2 : r * Real.exp (s₀ - 15 * K) < ε)
    (hK3 : ε < r * Real.exp (-(8 * K))) :
    ∃ C : ℤ → ℝ → ℝ, ∀ k τ, τ = 1 ∨ τ = -1 → C (k + m) τ = C k τ ∧ C k τ ∈ Ioo (1 : ℝ) 3 ∧
      fingerDist W b ρ s₀ K (R k) (b k + ρ k * (τ * C k τ)) = ε := by
  have key : ∀ w A : ℝ, ∃ D, w ∈ Icc (0 : ℝ) 1 → r * Real.exp (-s₀) < A → A ≤ r →
      D ∈ Ioo (1 : ℝ) 3 ∧ Real.exp (s₀ - K * (w + (16 - D ^ 2))) * A = ε := by
    intro w A
    by_cases hw : w ∈ Icc (0 : ℝ) 1 ∧ r * Real.exp (-s₀) < A ∧ A ≤ r
    · obtain ⟨hw, hA, hAr⟩ := hw
      have h0 : 0 < A := (mul_pos hΦ.radius_pos (Real.exp_pos _)).trans hA
      have h1 : Continuous fun y : ℝ => Real.exp (s₀ - K * (w + (16 - y ^ 2))) * A := by fun_prop
      have h2 : Real.exp (s₀ - K * (w + (16 - 1 ^ 2))) * A < ε := by
        refine lt_of_le_of_lt ?_ hK2
        rw [mul_comm r]
        exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hw.1])) hAr h0.le (Real.exp_pos _).le
      have h3 : ε < Real.exp (s₀ - K * (w + (16 - 3 ^ 2))) * A := by
        refine hK3.trans (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hA (Real.exp_pos _)))
        rw [mul_left_comm, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hw.2])) hΦ.radius_pos.le
      obtain ⟨D, hD, hDε⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 3) h1.continuousOn
        ⟨h2, h3⟩
      exact ⟨D, fun _ _ _ => ⟨hD, hDε⟩⟩
    · exact ⟨0, fun h1 h2 h3 => (hw ⟨h1, h2, h3⟩).elim⟩
  choose D hD using key
  refine ⟨fun k τ => D (W (b k)) (R k (b k - ρ k * τ)), fun k τ hτ => ?_⟩
  have h1 := fun k => hN.abs_foot_sub_le k hτ
  have h2 := (hF.eventually_eq k _ (h1 k)).self_of_nhds
  obtain ⟨h3, h4⟩ := hD (W (b k)) (R k (b k - ρ k * τ)) (hN.depth_mem _)
    (hF.lt_dist h hΦ hqT (h1 k)) h2.2.1
  refine ⟨?_, h3, ?_⟩
  · have h5 := (hF.eventually_eq (k + m) _ (h1 (k + m))).self_of_nhds.2.2
    have h6 : b (k + m) - ρ (k + m) * τ = b k - ρ k * τ + 2 * Real.pi := by
      rw [hN.node_add, hN.radius_add]
      ring
    rw [h6, hq, h2.2.2] at h5
    dsimp only
    rw [h6, hN.node_add, hN.depth_add,
      Complex.ofReal_injective (neg_injective (T.injective h5).2.1)]
  · rw [(hN.fingerDist_eq hτ ⟨h3.1.le, h3.2.le⟩).2]
    exact h4

omit [IsManifold (𝓡 3) ∞ M] in
/-- A finger is not on the binding. -/
theorem IsFeet.fingerDist_pos (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hN : IsNodes t Z m b ρ Θ W)
    {k : ℤ} {u : ℝ} (hu : |u - b k| ≤ 3 * ρ k) : 0 < fingerDist W b ρ s₀ K (R k) u :=
  mul_pos (Real.exp_pos _) (hF.eventually_eq k _ (hN.abs_fold_sub_le hu).le).self_of_nhds.1

omit [IsManifold (𝓡 3) ∞ M] in
/-- The tip of a finger is near the binding. -/
theorem IsFeet.fingerDist_lt (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hN : IsNodes t Z m b ρ Θ W)
    (hK0 : 0 < K) (hK2 : r * Real.exp (s₀ - 15 * K) < ε) {k : ℤ} {u : ℝ} (hu : |u - b k| ≤ ρ k) :
    fingerDist W b ρ s₀ K (R k) u < ε := by
  have h0 := hN.radius_pos k
  have h1 : |(u - b k) / ρ k| ≤ 1 := by rwa [abs_div, abs_of_pos h0, div_le_one h0]
  have h2 := (hF.eventually_eq k _ (hN.abs_fold_sub_le (hu.trans
      (le_mul_of_one_le_left h0.le (by norm_num)))).le).self_of_nhds
  have h3 : ((u - b k) / ρ k) ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
  refine lt_of_le_of_lt ?_ hK2
  rw [fingerDist, fingerRise, hN.nodeIndex_eq_of_abs_le (hu.trans
      (le_mul_of_one_le_left h0.le (by norm_num))),
    riseProfile_of_le (h1.trans (by norm_num)), mul_comm r]
  exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith [(hN.depth_mem u).1])) h2.2.1 h2.1.le
    (Real.exp_pos _).le

omit [IsManifold (𝓡 3) ∞ M] in
/-- Beyond the tip a finger leaves the binding. -/
theorem IsFeet.strictMonoOn_fingerDist (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ)
    (hN : IsNodes t Z m b ρ Θ W) (hK0 : 0 < K) {k : ℤ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    StrictMonoOn (fun y => fingerDist W b ρ s₀ K (R k) (b k + ρ k * (τ * y))) (Icc 1 3) := by
  intro y hy z hz hyz
  dsimp only
  rw [(hN.fingerDist_eq hτ hy).2, (hN.fingerDist_eq hτ hz).2]
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 ?_) (hF.eventually_eq k _
    (hN.abs_foot_sub_le k hτ)).self_of_nhds.1
  have h2 : y ^ 2 < z ^ 2 := pow_lt_pow_left₀ hyz (zero_le_one.trans hy.1) two_ne_zero
  nlinarith

/-- The page of a point behind the binding. -/
theorem angle_tube_neg (h : IsBookPage o π T H j B lam φ) (i : Fin n) (a θ : ℝ) {σ : ℝ}
    (hσ : σ < 0) : T i (a, σ * Complex.exp (θ * Complex.I)) ∉ (⋃ i, range (L i)) ∧
      π (T i (a, σ * Complex.exp (θ * Complex.I))) = -Complex.exp (θ * Complex.I) := by
  have h1 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne
  have h2 : (σ : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := mul_ne_zero h1 (Complex.exp_ne_zero _)
  refine ⟨fun h3 => ?_, ?_⟩
  · obtain ⟨k, x, hx⟩ := mem_iUnion.1 h3
    rw [← T.core] at hx
    exact h2 (T.injective hx).2.1.symm
  · rw [h.angle_tube _ _ _ h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonpos hσ.le, mul_comm, Complex.ofReal_neg, div_neg, mul_div_cancel_right₀ _ h1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- At its ends a finger crosses the binding. -/
theorem IsDisplacement.crosses (hf : IsDisplacement T ψ ε β f) (hN : IsNodes t Z m b ρ Θ W)
    (hK : K ≠ 0) {Q : ℝ → ℝ} {k : ℤ} {τ y : ℝ} (hτ : τ = 1 ∨ τ = -1) (hy : y ∈ Ioo (1 : ℝ) 3)
    (hQ : fingerDist W b ρ s₀ K Q (b k + ρ k * (τ * y)) = ε) :
    β (fingerDist W b ρ s₀ K Q (b k + ρ k * (τ * y))) * ε -
        fingerDist W b ρ s₀ K Q (b k + ρ k * (τ * y)) = 0 ∧
      deriv (fun x => β (fingerDist W b ρ s₀ K Q x) * ε - fingerDist W b ρ s₀ K Q x)
        (b k + ρ k * (τ * y)) ≠ 0 := by
  have hε := hf.pos
  obtain ⟨v, hv0, hv⟩ := hN.exists_hasDerivAt_fingerDist (s₀ := s₀) hK hτ hy (Q := Q) fun h0 => by
    rw [(hN.fingerDist_eq hτ ⟨hy.1.le, hy.2.le⟩).2, h0, mul_zero] at hQ
    exact hε.ne hQ
  refine ⟨by rw [hQ, hf.eq_one _ (le_mul_of_one_le_left hε.le (by norm_num)), one_mul, sub_self],
      ?_⟩
  have h1 : ∀ᶠ x in 𝓝 (b k + ρ k * (τ * y)), β (fingerDist W b ρ s₀ K Q x) * ε -
      fingerDist W b ρ s₀ K Q x = ε - fingerDist W b ρ s₀ K Q x := by
    filter_upwards [hv.continuousAt.eventually_lt_const
        (hQ.trans_lt (lt_mul_of_one_lt_left hε (by norm_num)) : _ < 8 * ε)] with x hx
    rw [hf.eq_one _ hx.le, one_mul]
  rw [EventuallyEq.deriv_eq h1, (hv.const_sub ε).deriv]
  exact neg_ne_zero.2 hv0

/-- **The displaced knot is fingered.** -/
theorem exists_isFingered [T2Space M] (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hf : IsDisplacement T ψ ε β f) (hK0 : 0 < K)
    (hK1 : s₀ < 7 * K) (hK2 : r * Real.exp (s₀ - 15 * K) < ε)
    (hK3 : 16 * ε < r * Real.exp (-(8 * K))) {Γ : ℝ → M}
    (hΓ : ∀ u, Γ u = f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0))) :
    ∃ x y : ℤ → ℝ, IsFingered π T Γ ψ ε m x y (fun k => Θ (b k + ρ k)) ∧
      ∀ k, x k ∈ Ioo (b k - 3 * ρ k) (b k - ρ k) ∧ y k ∈ Ioo (b k + ρ k) (b k + 3 * ρ k) := by
  have ht := hL.contDiff_height
  have hε := hf.pos
  have hr : r * Real.exp (-(8 * K)) ≤ r :=
    mul_le_of_le_one_right hΦ.radius_pos.le (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg (by norm_num) hK0.le)))
  obtain ⟨C, hC⟩ := hF.exists_fingerDist_eq h hΦ hN hL.periodic hL.lt_norm hK0 hK2
    ((le_mul_of_one_le_left hε.le (by norm_num)).trans_lt hK3 : ε < r * Real.exp (-(8 * K)))
  have hC1 := fun k => hC k 1 (Or.inl rfl)
  have hC2 := fun k => hC k (-1) (Or.inr rfl)
  have hΓT : ∀ {k u}, |u - b k| ≤ 3 * ρ k → Γ u = T (ι k) (E k (fingerFold b ρ u),
      (β (fingerDist W b ρ s₀ K (R k) u) * ε - fingerDist W b ρ s₀ K (R k) u : ℝ) *
        Complex.exp (ψ (ι k) (E k (fingerFold b ρ u)) * Complex.I)) := fun hu =>
    (hΓ _).trans (eventually_displaced_curve_eq h hΦ ht hN hF hf hK0 hK1 hu).self_of_nhds
  have hx : ∀ k, b k + ρ k * (-1 * C k (-1)) ∈ Ioo (b k - 3 * ρ k) (b k - ρ k) := fun k => by
    have h0 := hN.radius_pos k
    constructor <;> nlinarith [(hC2 k).2.1.1, (hC2 k).2.1.2]
  have hy : ∀ k, b k + ρ k * (1 * C k 1) ∈ Ioo (b k + ρ k) (b k + 3 * ρ k) := fun k => by
    have h0 := hN.radius_pos k
    constructor <;> nlinarith [(hC1 k).2.1.1, (hC1 k).2.1.2]
  refine ⟨fun k => b k + ρ k * (-1 * C k (-1)), fun k => b k + ρ k * (1 * C k 1), ?_,
    fun k => ⟨hx k, hy k⟩⟩
  have hlt : ∀ k, b k + 3 * ρ k < b (k + 1) - 3 * ρ (k + 1) := fun k => by
    linarith [hN.lt k, hN.radius_pos k, hN.radius_pos (k + 1)]
  -- the two sides of a finger
  have hside : ∀ k τ, τ = 1 ∨ τ = -1 → ∀ u, ∃ y, u = b k + ρ k * (τ * y) ∧
      τ * (u - b k) = ρ k * y ∧ τ * (u - (b k + ρ k * (τ * C k τ))) = ρ k * (y - C k τ) := by
    intro k τ hτ u
    have h0 := (hN.radius_pos k).ne'
    refine ⟨τ * (u - b k) / ρ k, ?_⟩
    rcases hτ with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  have hfoot : ∀ k τ, τ = 1 ∨ τ = -1 → ∀ u, 0 ≤ τ * (u - (b k + ρ k * (τ * C k τ))) →
      τ * (u - b k) ≤ 3 * ρ k → (0 < τ * (u - (b k + ρ k * (τ * C k τ))) →
        Γ u ∉ (⋃ i, range (L i)) ∧ π (Γ u) = -Complex.exp (Θ (b k + ρ k * τ) * Complex.I)) ∧
      ∀ i e w, Γ u = T i (e, w) → ∀ᶠ x in 𝓝 e, ψ i x = Θ (b k + ρ k * τ) := by
    intro k τ hτ u hu hu'
    have h0 := hN.radius_pos k
    obtain ⟨y, h1, h2, h3⟩ := hside k τ hτ u
    rw [h3] at hu ⊢
    rw [h2, mul_comm, mul_le_mul_iff_left₀ h0] at hu'
    rw [mul_nonneg_iff_of_pos_left h0, sub_nonneg] at hu
    have h4 : y ∈ Icc (1 : ℝ) 3 := ⟨(hC k τ hτ).2.1.1.le.trans hu, hu'⟩
    have h5 : |u - b k| ≤ 3 * ρ k := by
      rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos h0, abs_mul,
        abs_of_pos (zero_lt_one.trans_le h4.1)]
      rcases hτ with rfl | rfl <;> norm_num <;> nlinarith
    have h6 := hΓT h5
    rw [show fingerFold b ρ u = b k - ρ k * τ from
      h1 ▸ (hN.fingerDist_eq (s₀ := s₀) (K := K) (Q := R k) hτ h4).1] at h6
    refine ⟨fun h7 => ?_, fun i e w h7 => ?_⟩
    · rw [h6, (hF.eventually_phase hN hτ (k := k) ⟨0, by simp⟩).self_of_nhds]
      rw [mul_pos_iff_of_pos_left h0, sub_pos] at h7
      have h8 := hF.strictMonoOn_fingerDist (s₀ := s₀) hN hK0 (k := k) hτ
        (Ioo_subset_Icc_self (hC k τ hτ).2.1) h4 h7
      dsimp only at h8
      rw [(hC k τ hτ).2.2, ← h1] at h8
      exact angle_tube_neg h _ _ _ (by nlinarith [(hf.mem (fingerDist W b ρ s₀ K (R k) u)).2])
    · obtain ⟨rfl, -, h8⟩ := T.injective (h7.symm.trans h6)
      exact hF.eventually_phase hN hτ h8
  have htip : ∀ k u, u ∈ Ioo (b k + ρ k * (-1 * C k (-1))) (b k + ρ k * (1 * C k 1)) →
      fingerDist W b ρ s₀ K (R k) u < ε := by
    intro k u hu
    have h0 := hN.radius_pos k
    rcases le_or_gt |u - b k| (ρ k) with h1 | h1
    · exact hF.fingerDist_lt hN hK0 hK2 h1
    obtain ⟨τ, hτ, h2, h3⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ρ k < τ * (u - b k) ∧
        τ * (u - (b k + ρ k * (τ * C k τ))) < 0 := by
      rcases lt_abs.1 h1 with h1 | h1
      · exact ⟨1, Or.inl rfl, by linarith, mul_neg_of_pos_of_neg zero_lt_one (sub_neg.2 hu.2)⟩
      · exact ⟨-1, Or.inr rfl, by linarith, mul_neg_of_neg_of_pos (by norm_num) (sub_pos.2 hu.1)⟩
    obtain ⟨y, h4, h5, h6⟩ := hside k τ hτ u
    rw [h5, lt_mul_iff_one_lt_right h0] at h2
    replace h3 := sub_neg.1 (neg_of_mul_neg_right (h6.symm.trans_lt h3) h0.le)
    have h7 := hF.strictMonoOn_fingerDist (s₀ := s₀) hN hK0 (k := k) hτ
      ⟨h2.le, h3.le.trans (hC k τ hτ).2.1.2.le⟩ (Ioo_subset_Icc_self (hC k τ hτ).2.1) h3
    dsimp only at h7
    rwa [(hC k τ hτ).2.2, ← h4] at h7
  -- the knot between two fingers
  have hpage : ∀ k, ∀ u ∈ Icc (b k + ρ k * (1 * C k 1))
      (b (k + 1) + ρ (k + 1) * (-1 * C (k + 1) (-1))), (u ∈ Ioo (b k + ρ k * (1 * C k 1))
        (b (k + 1) + ρ (k + 1) * (-1 * C (k + 1) (-1))) → Γ u ∉ (⋃ i, range (L i)) ∧
          π (Γ u) = -Complex.exp (Θ (b k + ρ k) * Complex.I)) ∧
      ∀ i e w, Γ u = T i (e, w) → ‖w‖ < 2 * ε → ∀ᶠ x in 𝓝 e, ψ i x = Θ (b k + ρ k) := by
    intro k u hu
    have h0 := hN.radius_pos k
    have h1 := hN.radius_pos (k + 1)
    have h2 := hN.lt k
    have hu1 := (hy k).1.trans_le hu.1
    have hu2 := hu.2.trans_lt (hx (k + 1)).2
    have h3 : b k + ρ k ∈ Icc (b k + ρ k / 4) (b (k + 1) - ρ (k + 1) / 4) :=
      ⟨add_le_add le_rfl (div_le_self h0.le (by norm_num)), by linarith⟩
    have h4 := hN.phase_eq_of_mem (u := u)
        ⟨(add_le_add le_rfl (div_le_self h0.le (by norm_num))).trans hu1.le, hu2.le.trans
        (sub_le_sub le_rfl (div_le_self h1.le (by norm_num)))⟩ h3
    by_cases h5 : ∃ i, |u - b i| ≤ 3 * ρ i
    · obtain ⟨i, h5⟩ := h5
      have h6 : i = k ∨ i = k + 1 := by
        rw [← hN.nodeIndex_eq_of_abs_le (h5.trans
            (mul_le_mul_of_nonneg_right (by norm_num) (hN.radius_pos i).le))]
        rcases lt_or_ge u (b (k + 1) - 5 * ρ (k + 1)) with h6 | h6
        · exact Or.inl (hN.nodeIndex_eq ⟨by linarith, h6⟩)
        · exact Or.inr (hN.nodeIndex_eq_of_abs_le (abs_le.2 ⟨le_sub_iff_add_le'.2 h6, by linarith⟩))
      rcases h6 with rfl | rfl
      · have h6 := hfoot i 1 (Or.inl rfl) u (mul_nonneg zero_le_one (sub_nonneg.2 hu.1))
          (by linarith [(abs_le.1 h5).2])
        rw [mul_one] at h6
        exact ⟨fun h7 => h6.1 (mul_pos zero_lt_one (sub_pos.2 h7.1)), fun i e w h7 _ => h6.2 i e w
            h7⟩
      · have h6 := hfoot (k + 1) (-1) (Or.inr rfl) u
          (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.2 hu.2))
          (by linarith [(abs_le.1 h5).1])
        rw [hN.phase_eq_of_mem (k := k) ⟨by linarith, by linarith⟩ h3] at h6
        exact ⟨fun h7 => h6.1 (mul_pos_of_neg_of_neg (by norm_num) (sub_neg.2 h7.2)), fun i e w h7 _
            => h6.2 i e w h7⟩
    · push Not at h5
      obtain ⟨h6, h7⟩ := hf.eventuallyEq_id (Ξ := Ξ) h hΦ hL hN hK0 hK3 h5
      have h8 := (hΓ u).trans h7.self_of_nhds
      refine ⟨fun _ => ?_, fun i e w h9 h10 => ?_⟩
      · rw [h8, ← h4]
        have h9 := hΦ.legMap_angle h hL.page (parkedPlace t Θ W b ρ K Ξ 1 (u, 0))
        rwa [show (parkedPlace t Θ W b ρ K Ξ 1 (u, 0)).1 = Θ u by simp [parkedPlace]] at h9
      · linarith [h6 i e w (h8.symm.trans h9)]
  exact {
    pos := hN.pos
    left_add := fun k => by
      simp only [hN.node_add, hN.radius_add, (hC2 k).1]
      exact add_right_comm _ _ _
    right_add := fun k => by
      simp only [hN.node_add, hN.radius_add, (hC1 k).1]
      exact add_right_comm _ _ _
    left_lt := fun k => by linarith [(hx k).2, (hy k).1, hN.radius_pos k]
    right_lt := fun k => ((hy k).2.le.trans (hlt k).le).trans_lt (hx (k + 1)).1
    radius_pos := hε
    radius_le := by linarith [hΦ.radius_le]
    contDiff_phase := hF.contDiff_phase
    phase_add := hF.phase_add
    abs_phase_lt := hF.abs_phase_lt
    finger := fun k u hu => by
      have h0 := hN.radius_pos k
      have hu3 : |u - b k| < 3 * ρ k :=
        abs_lt.2 ⟨by linarith [hu.1, (hx k).1], sub_lt_iff_lt_add'.2 (hu.2.trans_lt (hy k).2)⟩
      have hu4 := (hN.abs_fold_sub_le hu3.le).le
      have hd : ContDiffAt ℝ ∞ (fingerDist W b ρ s₀ K (R k)) u :=
        (contDiff_const.sub (contDiff_const.mul
          (hN.contDiff_depth.add hN.contDiff_rise))).exp.contDiffAt.mul
            ((hF.contDiffAt_dist k _ hu4).comp u hN.contDiff_fold.contDiffAt)
      refine ⟨ι k, E k ∘ fingerFold b ρ, fun x => β (fingerDist W b ρ s₀ K (R k) x) * ε -
        fingerDist W b ρ s₀ K (R k) x,
        (hF.contDiffAt_place k _ hu4).comp u hN.contDiff_fold.contDiffAt,
        ((hf.contDiff.contDiffAt.comp u hd).mul contDiffAt_const).sub hd, ?_, fun hu' => ?_, ?_⟩
      · filter_upwards [(continuous_abs.comp (continuous_sub_right
          (b k))).continuousAt.eventually_lt_const hu3] with x hx
        exact hΓT (le_of_lt hx)
      · have h1 := htip k u hu'
        have h2 := hF.fingerDist_pos (s₀ := s₀) (K := K) hN hu3.le
        dsimp only
        rw [hf.eq_one _ (h1.le.trans (le_mul_of_one_le_left (h2.le.trans h1.le) (by norm_num))),
            one_mul]
        exact ⟨sub_pos.2 h1, sub_lt_self _ h2⟩
      · rintro (rfl | rfl)
        · exact hf.crosses hN hK0.ne' (Or.inr rfl) (hC2 k).2.1 (hC2 k).2.2
        · exact hf.crosses hN hK0.ne' (Or.inl rfl) (hC1 k).2.1 (hC1 k).2.2
    page := fun k u hu => (hpage k u (Ioo_subset_Icc_self hu)).1 hu
    phase_eq := fun k u hu => (hpage k u hu).2 }

end FurtherProofs.ContactClass
