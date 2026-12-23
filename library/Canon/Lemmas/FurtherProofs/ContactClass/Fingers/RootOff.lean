/-
Parts of a parked curve that stay away from a closed set after a displacement of the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FingerPush
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FootPoint

/-!
# The root of a displaced curve

A parked curve meets the displaced binding only near the feet of its legs.  Where its phase is zero,
it consists of points of the legs.  So this part of the curve stays away from every set that is
disjoint from the legs and the feet, if the displacement is small.

## Main results

* `FurtherProofs.ContactClass.IsLegSystem.displaced_notMem`: the curve avoids the set.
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
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {q : ℝ → M} {t Θ W : ℝ → ℝ}
  {O : Set ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A displacement moves the points of the tubes at most by its length. -/
theorem IsDisplacement.norm_le {ψ : Fin n → ℝ → ℝ} {ε : ℝ} {β : ℝ → ℝ} {f : M → M}
    (hf : IsDisplacement T ψ ε β f) (a b : ℝ) :
    ‖(β a : ℂ) * (ε * Complex.exp (b * Complex.I))‖ ≤ ε := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hf.pos.le, Real.norm_of_nonneg (hf.mem _).1]
  exact mul_le_of_le_one_left hf.pos.le (hf.mem _).2

/-- Late points of a leg lie near its foot, also after a displacement of the binding. -/
theorem IsLegFlow.exists_displaced_eq (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {ψ : Fin n → ℝ → ℝ} {ε : ℝ} {β : ℝ → ℝ} {f : M → M}
    (hf : IsDisplacement T ψ ε β f) {x : M} {i : Fin n} {y R : ℝ} (hR : 0 < R) (hRr : R ≤ r)
    (hx : Φ s₀ x = T i (y, -(R : ℂ))) {g s : ℝ} (hs : s₀ ≤ s) :
    ∃ w, f (H g (Φ s x)) = T i (y, w) ∧ ‖w‖ ≤ Real.exp (s₀ - s) * r + ε := by
  have e1 : ‖-(R : ℂ)‖ = R := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have e2 : Φ s x = T i (y, Real.exp (-(s - s₀)) * -(R : ℂ)) := by
    rw [← hΦ.tube _ (sub_nonneg.2 hs) _ _ _ (e1.trans_le hRr), ← hx, ← hΦ.add, sub_add_cancel]
  have e3 : ‖(Real.exp (-(s - s₀)) : ℂ) * -(R : ℂ)‖ = Real.exp (s₀ - s) * R := by
    rw [norm_mul, e1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_sub]
  have e4 : Real.exp (s₀ - s) * R ≤ 1 :=
    mul_le_one₀ (Real.exp_le_one_iff.2 (sub_nonpos.2 hs)) hR.le (hRr.trans hΦ.radius_le)
  rw [e2, h.turn_tube _ _ (e3.trans_le e4), hf.apply_tube]
  refine ⟨_, rfl, (norm_add_le _ _).trans (add_le_add ?_ (hf.norm_le _ _))⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, e3]
  gcongr

omit [IsManifold (𝓡 3) ∞ M] in
/-- The place on the leg of a parameter between two nodes is between these nodes. -/
theorem IsNodes.fold_mem {Z : Set ℝ} (hN : IsNodes t Z m b ρ Θ W) {k : ℤ} {u : ℝ}
    (hu : u ∈ Icc (b k - 5 * ρ k) (b (k + 1) + 5 * ρ (k + 1))) :
    fingerFold b ρ u ∈ Icc (b k - 5 * ρ k) (b (k + 1) + 5 * ρ (k + 1)) := by
  have h1 := hN.mem_Ico u
  rw [fingerFold]
  set i := nodeIndex b ρ u
  have h0 := hN.radius_pos i
  rcases le_or_gt 4 |(u - b i) / ρ i| with h2 | h2
  · rwa [foldProfile_eq_self h2, mul_div_cancel₀ _ h0.ne', add_sub_cancel]
  have h3 := abs_lt.1 (abs_foldProfile_lt h2)
  have h4 : k < i + 1 := hN.strictMono.lt_iff_lt.1 (hu.1.trans_lt h1.2)
  have h5 : i < k + 1 + 1 := hN.strictMono.lt_iff_lt.1
    (h1.1.trans_lt (hu.2.trans_lt (hN.lt (k + 1))))
  have h6 := hN.lt k
  have h7 := hN.radius_pos k
  have h8 := hN.radius_pos (k + 1)
  obtain h9 | h9 : i = k ∨ i = k + 1 := by omega
  all_goals
    rw [h9] at h0 h3 ⊢
    constructor <;> nlinarith

/-- **The root stays away from a closed set.** -/
theorem IsLegSystem.displaced_notMem [T2Space M] [CompactSpace M]
    (hL : IsLegSystem π T V Φ q t N l δ r s₀ O) (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ fun _ => 0) {ψ : Fin n → ℝ → ℝ} {ε : ℝ}
    {f : M → M} {β : ℝ → ℝ} (hf : IsDisplacement T ψ ε β f) (hK0 : 0 < K) (hK1 : s₀ < 7 * K)
    (hK3 : 16 * ε < r * Real.exp (-(8 * K))) {E : Set M}
    (hfoot : ∀ k u, |u - b k| ≤ 5 * ρ k → legFoot T Φ q s₀ u ∉ E) {C : Set M} (hCE : Disjoint C E)
    (hε : ∀ i (y : ℝ) (w w' : ℂ), ‖w‖ ≤ 1 → ‖w' - w‖ ≤ ε → T i (y, w) ∈ C → T i (y, w') ∉ E) :
    (∀ x, f (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)) ∈ (⋃ i, range (L i)) →
      f (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)) ∉ E) ∧
    ∀ k, Θ (b k + ρ k) = 0 → (∀ u ∈ Icc (b k - 5 * ρ k) (b (k + 1) + 5 * ρ (k + 1)), ∀ s, 0 ≤ s →
      Φ s (q u) ∈ C) → ∀ x ∈ Icc (b k + ρ k) (b (k + 1) - ρ (k + 1)),
        f (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)) ∉ E := by
  have hp (x : ℝ) : parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (x, 0) =
      H (Θ x) (Φ (K * fingerRise b ρ x) (q (fingerFold b ρ x))) := by
    simp [parkedCurve, parkedPlace, legMap]
  refine ⟨fun x hx => ?_, fun k hk hC x hx => ?_⟩
  · by_cases hx' : ∀ k, 3 * ρ k < |x - b k|
    · rw [(hf.eventuallyEq_id (Ξ := Ξ) h hΦ hL hN hK0 hK3 hx').2.eq_of_nhds] at hx
      exact ((hΦ.legMap_angle h hL.page _).1 hx).elim
    · push Not at hx'
      obtain ⟨k, hk⟩ := hx'
      have h1 := hN.radius_pos k
      have h2 := hN.abs_fold_sub_le hk
      obtain ⟨i, hi, hu⟩ := hN.mem k _ (h2.le.trans
          (mul_le_mul_of_nonneg_right (by norm_num) h1.le))
      obtain ⟨a, y, R, hR, hRr, h3⟩ := hL.exists_eq hi hu
      obtain ⟨w, hw, -⟩ := hΦ.exists_displaced_eq h hf hR hRr h3 (g := Θ x)
        (s := K * fingerRise b ρ x) (by nlinarith [hN.le_depth_add_rise hk])
      rw [hp, hw] at hx ⊢
      obtain ⟨a', z, hz⟩ := mem_iUnion.1 hx
      rw [← T.core] at hz
      rw [← (T.injective hz).2.1, ← legFoot_eq h3]
      exact hfoot k _ (h2.le.trans (mul_le_mul_of_nonneg_right (by norm_num) h1.le))
  · have h1 := hN.radius_pos k
    have h2 := hN.radius_pos (k + 1)
    have h3 : Θ x = 0 := by
      rw [← hk]
      exact hN.phase_eq_of_mem (k := k)
          ⟨(add_le_add le_rfl (div_le_self h1.le (by norm_num))).trans hx.1, hx.2.trans
          (sub_le_sub le_rfl (div_le_self h2.le (by norm_num)))⟩
        ⟨add_le_add le_rfl (div_le_self h1.le (by norm_num)), by linarith [hx.1, hx.2]⟩
    have h4 := hC _ (hN.fold_mem (u := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (K * fingerRise b ρ x) (mul_nonneg hK0.le (riseProfile_nonneg _))
    rw [hp, h3, h.turn_zero]
    generalize Φ (K * fingerRise b ρ x) (q (fingerFold b ρ x)) = z at h4 ⊢
    by_cases h5 : ∀ i e w, z = T i (e, w) → 16 * ε ≤ ‖w‖
    · rw [hf.apply_eq_self z h5]
      exact disjoint_left.1 hCE h4
    · push Not at h5
      obtain ⟨i, y, w, rfl, hw⟩ := h5
      rw [hf.apply_tube]
      refine hε i y w _ ((hw.trans hK3).le.trans (mul_le_one₀ hΦ.radius_le (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by norm_num) hK0.le))))) ?_ h4
      rw [add_sub_cancel_left]
      exact hf.norm_le _ _

end FurtherProofs.ContactClass
