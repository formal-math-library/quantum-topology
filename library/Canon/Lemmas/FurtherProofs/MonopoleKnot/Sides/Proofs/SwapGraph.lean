/-
The fibre of a map that was made constant on a side is a graph over a part of the edge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapBand

/-!
# The fibre next to the side

In the band next to the side the fibre over `1` of a map that was made constant on the side is a
graph over the part of the edge where the angle has not the sign that was chosen there.

## Main results

* `MonopoleKnot.Sides.IsSwapBand.exists_signedAngle`
* `MonopoleKnot.Sides.IsSwapBand.exists_homeomorph_edge`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Canon.Sutured (IsEdgeLines swapAngle)
open Complex (exp I)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h X κ : N → ℝ} {E : N → ℂ} {ρ : ℝ → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N}
  {V : (x : N) → TangentSpace (𝓡 3) x}

/-- Over `-δ ≤ h` the fibre over `1` is where the angle with the sign is swapped for `0`. -/
theorem IsSwapBand.swapped_eq_one_iff (B : IsSwapBand h X E ρ δ η M Φ V) {θ : N → ℝ} {x : N}
    (hx : -δ ≤ h x) (hκ : h x ≤ 0 → κ x = 1 ∨ κ x = -1) (hθ : h x ≤ 0 → θ x = κ x * X x) :
    swapped h X E ρ κ x = 1 ↔ swapAngle ρ h θ π x = 0 := by
  rcases le_or_gt (h x) 0 with h1 | h1
  · obtain ⟨h2, h3⟩ := B.apply_eq x hx
    have h4 := B.mem_Icc (h x)
    have h5 : swapAngle ρ h θ π x = κ x * (X x + ρ (h x) * (π * κ x - X x)) := by
      rw [swapAngle, hθ h1]
      rcases hκ h1 with h5 | h5 <;> rw [h5] <;> ring
    have h6 : swapped h X E ρ κ x = exp ((X x + ρ (h x) * (π * κ x - X x) : ℝ) * I) := by
      rw [swapped, if_pos h1, h3, neg_neg, ← Complex.exp_add]
      push_cast
      ring_nf
    obtain ⟨h7, h8⟩ : -(2 * π) < X x + ρ (h x) * (π * κ x - X x) ∧
        X x + ρ (h x) * (π * κ x - X x) < 2 * π := by
      rw [abs_lt] at h2
      rcases hκ h1 with h7 | h7 <;> rw [h7] <;> constructor <;> nlinarith [h4.1, h4.2, Real.pi_pos]
    rw [h5, h6, mul_eq_zero, or_iff_right (by rcases hκ h1 with h9 | h9 <;> norm_num [h9])]
    refine ⟨fun h9 => ?_, fun h9 => by rw [h9]; simp⟩
    have h10 := congrArg Complex.re h9
    rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Real.cos_eq_one_iff_of_lt_of_lt h7 h8] at h10
  · rw [swapped, if_neg h1.not_ge, swapAngle, B.eq_one _ h1.le]
    norm_num [Real.pi_ne_zero]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- A sign that is constant near each point of a closed set is smooth there. -/
theorem exists_contMDiff_sign {C : Set N} (hC : IsClosed C)
    (hκ : ∀ x ∈ C, (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1) :
    ∃ σ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ ∧ ∀ x ∈ C, σ =ᶠ[𝓝 x] κ := by
  let U : ℝ → Set N := fun s => {x | ∀ᶠ y in 𝓝 x, κ y = s}
  have hU : ∀ s, IsClosed (C ∩ (U s)ᶜ) := fun s =>
    hC.inter isOpen_setOfPred_eventually_nhds.isClosed_compl
  have hne : ∀ {x s t}, s ≠ t → x ∈ U s → x ∉ U t := fun hst h2 h3 =>
    hst (h2.self_of_nhds.symm.trans h3.self_of_nhds)
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (hU 1) (hU (-1))
    (disjoint_left.2 fun x hx hx' => (hκ x hx.1).elim hx.2 hx'.2)
  refine ⟨fun x => 2 * f x - 1, (contMDiff_const.mul f.contMDiff).sub contMDiff_const,
    fun x hx => ?_⟩
  rcases hκ x hx with h2 | h2
  · filter_upwards [h2, eventually_nhdsSet_iff_forall.1 h1 x ⟨hx, hne (by norm_num) h2⟩]
      with y hy hy'
    rw [hy, hy']
    norm_num
  · filter_upwards [h2, eventually_nhdsSet_iff_forall.1 h0 x ⟨hx, hne (by norm_num) h2⟩]
      with y hy hy'
    rw [hy, hy']
    norm_num

/-- **The angle with a sign.**  The lines of the angle are lines of the angle with the sign. -/
theorem IsSwapBand.exists_signedAngle (B : IsSwapBand h X E ρ δ η M Φ V) (H : TurnsOutside h E)
    (hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1) :
    ∃ θ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ ∧ IsEdgeLines h θ δ η M Φ V ∧
      ∀ x, |h x| ≤ δ → ∀ᶠ y in 𝓝 x, θ y = κ y * X y := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨σ, hσ, hσκ⟩ := exists_contMDiff_sign (isClosed_le hh.continuous.abs continuous_const) hκ
  obtain ⟨θ, hθ⟩ : ∃ θ : N → ℝ, θ = fun x => σ x * X x := ⟨_, rfl⟩
  have hlines : ∀ x, |h x| ≤ δ → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ θ', IsEdgeLines h θ' δ η M Φ V ∧
      θ =ᶠ[𝓝 x] θ' ∧ θ' x = s * X x := fun x hx => by
    obtain ⟨s, hs, he⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ y in 𝓝 x, κ y = s :=
      (hκ x hx).elim (fun h1 => ⟨1, Or.inl rfl, h1⟩) fun h1 => ⟨-1, Or.inr rfl, h1⟩
    refine ⟨s, hs, _, B.toIsEdgeLines.affine hh B.contMDiff_angle hs 0, ?_, by simp⟩
    filter_upwards [he, hσκ x hx] with y hy hy'
    simp [hθ, hy, hy']
  refine ⟨θ, hθ ▸ hσ.mul B.contMDiff_angle, { B with
    bound := fun x hx => ?_
    still := fun x hx h1 => ?_
    transverse := fun x hx h1 => ?_
    turn := fun x τ n hx hτ hn => ?_ }, fun x hx => (hσκ x hx).mono fun y hy => by rw [hθ, ← hy]⟩
  · obtain ⟨s, hs, θ', L, he, -⟩ := hlines x hx
    rw [he.mfderiv_eq]
    exact L.bound x hx
  · obtain ⟨s, hs, θ', L, he, -⟩ := hlines x hx
    rw [he.mfderiv_eq]
    exact L.still x hx (he.self_of_nhds ▸ h1)
  · obtain ⟨s, hs, θ', L, he, -⟩ := hlines x hx
    rw [((EventuallyEq.refl (𝓝 x) h).prodMk he).mfderiv_eq]
    exact L.transverse x hx (he.self_of_nhds ▸ h1)
  · obtain ⟨s, hs, θ', -, he, h1⟩ := hlines x hx
    have h2 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have h3 : |2 * π * n| < π / 2 := by
      rw [← hn, he.self_of_nhds, h1, abs_mul, h2, one_mul]
      exact (B.apply_eq x (neg_le_of_abs_le hx)).1
    obtain rfl : n = 0 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast (by nlinarith [Real.pi_pos] : |(n : ℝ)| < 1))
    have h4 : X x = 2 * π * (0 : ℤ) := by
      rw [he.self_of_nhds, h1] at hn
      rcases hs with rfl | rfl <;> simpa using hn
    obtain ⟨s', -, θ'', -, he', h1'⟩ := hlines (Φ τ x) (by rwa [B.height x τ hx hτ])
    rw [he'.self_of_nhds, h1', B.turn x τ 0 hx hτ h4]
    simp

/-- **The fibre next to the side is a graph** over a part of the edge. -/
theorem IsSwapBand.exists_homeomorph_edge (B : IsSwapBand h X E ρ δ η M Φ V) (H : TurnsOutside h E)
    (hκ : ∀ x, |h x| ≤ δ → (∀ᶠ y in 𝓝 x, κ y = 1) ∨ ∀ᶠ y in 𝓝 x, κ y = -1) :
    ∃ e : {x | -δ ≤ h x ∧ swapped h X E ρ κ x = 1} ≃ₜ {x | h x = 0 ∧ κ x * X x ≤ 0},
      ∀ x, (e x : N) = Φ (-h x) x ∧ (-δ < h x → κ (e x) * X (e x) < 0) := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨θ, hθ, L, hθκ⟩ := B.exists_signedAngle H hκ
  have hband : ∀ {x}, -δ ≤ h x → h x ≤ 0 → |h x| ≤ δ := fun h1 h2 =>
    abs_le.2 ⟨h1, h2.trans B.pos.le⟩
  have hsign : ∀ {x}, |h x| ≤ δ → κ x = 1 ∨ κ x = -1 := fun hx =>
    (hκ _ hx).imp (fun h1 => h1.self_of_nhds) fun h1 => h1.self_of_nhds
  have hzero : ∀ {x}, h x = 0 → θ x = κ x * X x := fun {x} h1 =>
    (hθκ x (hband (h1 ▸ neg_nonpos.2 B.pos.le) h1.le)).self_of_nhds
  have hB : ∀ x, |h x| ≤ δ → |θ x - π| ≤ 3 * π / 2 := fun x hx => by
    have h1 := abs_lt.1 (B.apply_eq x (neg_le_of_abs_le hx)).1
    rw [(hθκ x hx).self_of_nhds, abs_le]
    rcases hsign hx with h2 | h2 <;> rw [h2] <;> constructor <;> linarith [h1.1, h1.2, Real.pi_pos]
  obtain ⟨e, he⟩ := L.exists_homeomorph_foot (t := π) (c := 0) (sg := -1) (n := 0) B.contDiff hh hθ
    B.mem_Icc le_rfl B.pos.le B.eq_zero B.eq_one B.pos_of_lt B.slope_neg hB
    (isClosed_le continuous_const hh.continuous).isCompact (by simp) (by simp) Real.pi_pos (by simp)
  have h1 : {x | -δ ≤ h x ∧ swapped h X E ρ κ x = 1} = {x | -δ ≤ h x ∧ swapAngle ρ h θ π x = 0} :=
    ext fun x => and_congr_right fun hx => B.swapped_eq_one_iff hx
      (fun h1 => hsign (hband hx h1)) fun h1 => (hθκ x (hband hx h1)).self_of_nhds
  have h2 : {x | h x = 0} ∩ {x | - -1 * θ x ≤ - -1 * 0} = {x | h x = 0 ∧ κ x * X x ≤ 0} :=
    ext fun x => and_congr_right fun hx => by simp [hzero hx]
  refine ⟨(Homeomorph.setCongr h1).trans (e.trans (Homeomorph.setCongr h2)), fun x =>
    ⟨(he ⟨x, h1.subset x.2⟩).1, fun h3 => ?_⟩⟩
  have h4 := (he ⟨x, h1.subset x.2⟩).2 h3
  rw [hzero (e _).2.1] at h4
  show κ (e ⟨x, h1.subset x.2⟩) * X (e ⟨x, h1.subset x.2⟩) < 0
  linarith

end FurtherProofs.MonopoleKnot.Sides
