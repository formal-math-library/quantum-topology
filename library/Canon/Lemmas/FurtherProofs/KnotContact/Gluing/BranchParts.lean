/-
The maps near a branch are near its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitNear
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.JoinedBranch
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs

/-!
# The parts of maps near a branch

The maps near a branch agree with its discs away from the necks, at the places and scales of these
discs, and on the necks they are near both discs.

## Main results

* `KnotContact.Gluing.BranchMap.eventually_eq`: where they agree with the discs.
* `KnotContact.Gluing.BranchMap.eventually_relDist_le`: where they are near the discs.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting relDist relDist_scaleFibre)

/-- A joined map is near the first map away from the others. -/
theorem IsJoined.relDist_outer_le {ι : Type*} {L : Set Phase} {D : ℂ → Phase} {E : ι → ℂ → Phase}
    {x lam c : ι → ℝ} {η R r Λ : ℝ} {u : ℂ → Phase}
    (h : IsJoined L D E x lam c (fun _ => η) R r Λ u) (hη : 0 ≤ η)
    (hr : ∀ i, Real.exp 1 * √(lam i) ≤ r) {z : ℂ} (hz : z ∈ upperHalf)
    (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) : relDist (u z) (D z) ≤ η := by
  by_cases h1 : ∀ i, Real.exp 1 * √(lam i) ≤ ‖z - x i‖
  · rw [h.eq_outer z h1]
    simpa [relDist] using hη
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    exact (relDist_le_jetDist (norm_nonneg _)).trans (h.outer i z hz (hzx i) (hi.trans_le (hr i)))

/-- A joined map is near another map at its scale. -/
theorem IsJoined.relDist_inner_le {ι : Type*} {L : Set Phase} {D : ℂ → Phase} {E : ι → ℂ → Phase}
    {x lam c τ : ι → ℝ} {R r Λ : ℝ} {u : ℂ → Phase} (h : IsJoined L D E x lam c τ R r Λ u) {i : ι}
    (hl : 0 < lam i) {z : ℂ} (hz : z ∈ upperHalf) (hzΛ : √(lam i) * ‖z‖ < Real.exp Λ) :
    relDist (u (x i + lam i * z)) (scaleFibre (c i) (E i z)) ≤ τ i := by
  have h1 : (x i + lam i * z : ℂ) ∈ upperHalf := by
    simpa [upperHalf] using mul_nonneg hl.le hz
  have h2 := (relDist_le_jetDist (norm_nonneg _)).trans (h.inner i _ h1 ?_)
  · rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')] at h2
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hl.le]
    nth_rw 1 [← Real.mul_self_sqrt hl.le]
    have h3 := Real.sqrt_pos.2 hl
    nlinarith

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι : Type*} {ν : Type*} [Fintype ι]
  [DecidableEq ι] {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k₀ k₁ n₀ n₁ : ℕ}
  {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν}
  {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}
  (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T)
include M

/-- The scales of the discs of a branch are small in the end. -/
theorem BranchMap.eventually_scale_le {η : ℝ} (hη : 0 < η) (K : ℝ) :
    ∀ᶠ s in atTop, K * √(M.scale s) ≤ η ∧ ∀ i, K * √(M.scale' s i) ≤ η :=
  (Tendsto.eventually_le_const hη (by simpa using M.tendsto_scale.1.sqrt.const_mul K)).and
    (eventually_all.2 fun i => Tendsto.eventually_le_const hη
      (by simpa using (M.tendsto_scale.2 i).sqrt.const_mul K))

/-- The discs of a branch fit into each other in the end. -/
theorem BranchMap.eventually_isSmall : ∀ᶠ s in atTop,
    (0 < M.scale s ∧ 2 * (2 * M.size * M.scale s) ≤ M.radius) ∧
      ∀ i, 0 < M.scale' s i ∧ M.scale' s i ≤ 1 ∧ 2 * (M.size * M.scale' s i) ≤ M.radius := by
  have e1 : ∀ᶠ s in atTop, 2 * (2 * M.size * M.scale s) ≤ M.radius :=
    Tendsto.eventually_le_const M.radius_pos.1
      (by simpa using (M.tendsto_scale.1.const_mul (2 * M.size)).const_mul 2)
  have e2 : ∀ᶠ s in atTop, ∀ i, M.scale' s i ≤ 1 ∧ 2 * (M.size * M.scale' s i) ≤ M.radius :=
    eventually_all.2 fun i => ((M.tendsto_scale.2 i).eventually_le_const one_pos).and
      (Tendsto.eventually_le_const M.radius_pos.1
        (by simpa using ((M.tendsto_scale.2 i).const_mul M.size).const_mul 2))
  filter_upwards [e1, e2] with s h1 h2
    using ⟨⟨(M.scale_pos s).1, h1⟩, fun i => ⟨(M.scale_pos s).2 i, h2 i⟩⟩

/-- **The maps near a branch agree with its discs** away from the necks. -/
theorem BranchMap.eventually_eq (C : ℝ) : ∀ᶠ s in atTop,
    (∀ z : ℂ, M.radius ≤ ‖z - D₀.point p₀‖ → M.map s z = D₀.map z) ∧
    (∀ z : ℂ, ‖z‖ ≤ C → (∀ i, M.radius ≤ ‖z - D₁.point (p i)‖) →
      M.map s (D₀.point p₀ + M.scale s * z) = scaleFibre (Real.exp (-(σ * s))) (D₁.map z)) ∧
    ∀ i, ∀ z : ℂ, ‖z‖ ≤ C →
      M.map s (D₀.point p₀ + M.scale s * (D₁.point (p i) + M.scale' s i * z)) = (E i).map z := by
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨K, hK, hK'⟩ : ∃ K : ℝ, 0 < K ∧ ∀ i, |D₁.point (p i)| + (|C| + 1) ≤ K := by
    obtain ⟨K, hK⟩ := Finite.exists_le fun i => |D₁.point (p i)| + (|C| + 1)
    exact ⟨max K 1, by positivity, fun i => (hK i).trans (le_max_left _ _)⟩
  filter_upwards [M.isJoined 1 one_pos, M.isJoined_middle 1 one_pos,
    M.eventually_scale_le M.radius_pos.1 (Real.exp 1),
    M.eventually_scale_le one_pos (Real.exp 1 * (|C| + 1)),
    M.eventually_scale_le one_pos (Real.exp 1 * K), M.eventually_scale_le one_pos 1]
    with s h0 h1 h2 h3 h4 h5
  have hmid {z : ℂ} (hz : Real.exp 1 * ‖z‖ * √(M.scale s) ≤ 1) :
      M.map s (D₀.point p₀ + M.scale s * z) =
        scaleFibre (Real.exp (-(σ * s))) (M.middle s z) := by
    have hl := (M.scale_pos s).1
    have h6 := h0.eq_inner () (D₀.point p₀ + M.scale s * z) (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hl.le]
      nth_rw 1 [← Real.mul_self_sqrt hl.le]
      have h7 := Real.sqrt_pos.2 hl
      nlinarith)
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')] at h6
  refine ⟨fun z hz => h0.eq_outer z fun _ => h2.1.trans hz, fun z hz hzi => ?_, fun i z hz => ?_⟩
  · rw [hmid, h1.eq_outer z fun i => (h2.2 i).trans (hzi i)]
    refine le_trans ?_ h3.1
    have := le_abs_self C
    gcongr
    linarith
  · have hl := (M.scale_pos s).2 i
    have hz' : ‖z‖ ≤ |C| + 1 := by linarith [le_abs_self C]
    have h6 := h1.eq_inner i (D₁.point (p i) + M.scale' s i * z) (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hl.le]
      nth_rw 1 [← Real.mul_self_sqrt hl.le]
      have h7 := Real.sqrt_pos.2 hl
      have h8 := h3.2 i
      have h9 : Real.exp 1 * ‖z‖ * √(M.scale' s i) ≤ 1 := le_trans (by gcongr) h8
      nlinarith)
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')] at h6
    rw [hmid, h6, scaleFibre_scaleFibre, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · simp [scaleFibre]
    · refine le_trans ?_ h4.1
      have h7 : M.scale' s i ≤ 1 := by
        simpa using (Real.sqrt_le_iff.1 ((one_mul _).ge.trans (h5.2 i))).2
      have h8 : ‖(D₁.point (p i) + M.scale' s i * z : ℂ)‖ ≤ K := by
        refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hK' i))
        · rw [Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, Complex.norm_of_nonneg hl.le]
          exact (mul_le_of_le_one_left (norm_nonneg z) h7).trans hz'
      gcongr

/-- **The maps near a branch are near its discs** up to the necks. -/
theorem BranchMap.eventually_relDist_le (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hV : IsSetting 𝒯 L R V) {η : ℝ} (hη : 0 < η) : ∀ᶠ s in atTop,
    (∀ z ∈ upperHalf, Real.exp (-M.margin) * √(M.scale s) < ‖z - D₀.point p₀‖ →
      relDist (M.map s z) (D₀.map z) ≤ η) ∧
    (∀ z ∈ upperHalf \ D₁.marks, √(M.scale s) * ‖z‖ < Real.exp M.margin →
      (∀ i, Real.exp (-M.margin) * √(M.scale' s i) < ‖z - D₁.point (p i)‖) →
        relDist (M.map s (D₀.point p₀ + M.scale s * z))
          (scaleFibre (Real.exp (-(σ * s))) (D₁.map z)) ≤ η) ∧
    ∀ i, ∀ z ∈ upperHalf \ (E i).marks, √(M.scale' s i) * ‖z‖ < Real.exp M.margin →
      relDist (M.map s (D₀.point p₀ + M.scale s * (D₁.point (p i) + M.scale' s i * z)))
        ((E i).map z) ≤ η := by
  obtain ⟨C₁, hC₁⟩ := h.isEndDisc_middle.exists_isBoundedMap hV h.mem.2.2.1
  choose C' hC' using fun i => (h.isEndDisc_last i).exists_isBoundedMap hV (h.mem.2.2.2 i)
  obtain ⟨η₁, hη₁, hη₁', hη₁''⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 4 ∧ 3 * η₁ ≤ η :=
    ⟨min (1 / 4) (η / 3), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 4) (η / 3)]⟩
  obtain ⟨K, hK⟩ := Finite.exists_le fun i => |D₁.point (p i)| + 1
  have hsum {a b d : Phase} (hb : b.2 ≠ 0) (hd : d.2 ≠ 0) (h1 : relDist a b ≤ η₁)
      (h2 : relDist b d ≤ η₁) : relDist a d ≤ η :=
    (Compactness.relDist_le_add hb hd h1 h2 (by linarith)).trans (by linarith)
  filter_upwards [M.isJoined η₁ hη₁, M.isJoined_middle η₁ hη₁,
    M.eventually_scale_le M.radius_pos.1 (Real.exp 1), M.eventually_scale_le one_pos K,
    M.eventually_scale_le one_pos (Real.exp M.margin)] with s h0 h1 h2 h3 h4
  have hΛ : 1 < Real.exp M.margin := Real.one_lt_exp_iff.2 (one_pos.trans M.one_lt_margin)
  obtain ⟨hl, hl'⟩ := M.scale_pos s
  have hc := Real.exp_pos (-(σ * s))
  refine ⟨fun z hz hz' => (h0.relDist_outer_le hη₁.le (fun _ => h2.1) hz fun _ => hz').trans
    (by linarith), fun z hz hz' hzi => ?_, fun i z hz hz' => ?_⟩
  · have hz0 := hC₁.fibre_ne_zero z hz
    have h5 := h1.relDist_outer_le hη₁.le h2.2 hz.1 hzi
    refine hsum (smul_ne_zero hc.ne' (snd_ne_zero_of_relDist_le hz0 (h5.trans hη₁')))
      (smul_ne_zero hc.ne' hz0) (h0.relDist_inner_le (i := ()) hl hz.1 hz') ?_
    rwa [relDist_scaleFibre hc]
  · have hz0 := (hC' i).fibre_ne_zero z hz
    have h5 := h1.relDist_inner_le (hl' i) hz.1 hz'
    have h6 : relDist (scaleFibre (Real.exp (-(σ * s)))
        (M.middle s (D₁.point (p i) + M.scale' s i * z))) ((E i).map z) ≤ η₁ := by
      rw [← relDist_scaleFibre hc, scaleFibre_scaleFibre, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero] at h5
      simpa [scaleFibre] using h5
    refine hsum (snd_ne_zero_of_relDist_le hz0 (h6.trans hη₁')) hz0
      (h0.relDist_inner_le (i := ()) hl ?_ ?_) h6
    · simpa [upperHalf] using mul_nonneg (hl' i).le hz.1
    · have h7 : M.scale' s i * ‖z‖ ≤ 1 := by
        refine le_trans ?_ (h4.2 i)
        nth_rw 1 [← Real.mul_self_sqrt (hl' i).le]
        rw [mul_assoc, mul_comm]
        gcongr
      have h8 : ‖(D₁.point (p i) + M.scale' s i * z : ℂ)‖ ≤ K := by
        refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hK i))
        · rw [Complex.norm_real, Real.norm_eq_abs]
        · rwa [norm_mul, Complex.norm_of_nonneg (hl' i).le]
      refine lt_of_le_of_lt ?_ hΛ
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)).trans h3.1

end KnotContact.Gluing

end
