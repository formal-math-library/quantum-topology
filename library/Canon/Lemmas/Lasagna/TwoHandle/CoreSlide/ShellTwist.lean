/-
Diffeomorphisms of four-space which change the schedule of a motion in the cones over a tube.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Combine
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.Germ
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Shell
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changing the schedule in a shell

Given motions `Φ i` of the open disc and two schedules which agree at `1/2` and `1`, a
diffeomorphism of `ℝ⁴` isotopic to the identity keeps every radius, fixes the spheres of radius
`1/2` and `1`, and carries the sweep of the motion by the first schedule in the cones over the
tube to the sweep by the second, parallel fields to parallel fields where the passage from the
first schedule to the second is a translation.

## Main results

* `Lasagna.exists_shellTwist`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

/-- A function of `2 - ‖w‖` which vanishes for large values is smooth. -/
theorem contDiff_comp_two_sub_norm {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ ρ, 3 / 2 ≤ ρ → φ ρ = 0) : ContDiff ℝ ∞ fun w : ℂ => φ (2 - ‖w‖) :=
  contDiff_iff_contDiffAt.2 fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      exact h0 _ (by linarith [mem_ball_zero_iff.1 hy])
    · exact hφ.contDiffAt.comp w (contDiffAt_const.sub (contDiffAt_norm ℝ hw))

/-- Two stages which translate near one point: near its image by the first, the passage to the
second is a translation. -/
theorem translate_near {U : Set ℂ} {Φ : ℝ → ℂ → ℂ} (hΦ : Manifold.IsSupportedFamily U Φ)
    {s₁ s₂ : ℝ} {z d₁ d₂ : ℂ} (h₁ : ∀ᶠ y in 𝓝 z, Φ s₁ y = y + d₁)
    (h₂ : ∀ᶠ y in 𝓝 z, Φ s₂ y = y + d₂) :
    ∀ᶠ z' in 𝓝 (z + d₁), ∀ y, Φ s₁ y = z' → Φ s₂ y = z' + (d₂ - d₁) := by
  have hc : Tendsto (fun z' : ℂ => z' - d₁) (𝓝 (z + d₁)) (𝓝 z) := by
    have : Continuous fun z' : ℂ => z' - d₁ := by fun_prop
    simpa using this.tendsto (z + d₁)
  filter_upwards [hc.eventually (h₁.and h₂)] with z' ⟨e₁, e₂⟩ y hy
  rw [show y = z' - d₁ from (hΦ.bijective s₁).1 (by rw [hy, e₁, sub_add_cancel]), e₂]
  abel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The change of schedule.**  It carries the point with disc coordinate `Φ i (s₁ ρ) z` at the
radius `ρ` to that with `Φ i (s₂ ρ) z`. -/
theorem exists_shellTwist (T : Knot.Tube L) {Φ : Fin m → ℝ → ℂ → ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Φ i)) {s₁ s₂ : ℝ → ℝ}
    (hs₁ : ContDiff ℝ ∞ s₁) (hs₂ : ContDiff ℝ ∞ s₂) (hhalf : s₁ (1 / 2) = s₂ (1 / 2))
    (hone : s₁ 1 = s₂ 1) :
    ∃ f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧ (∀ x, ‖x‖ = 1 / 2 ∨ ‖x‖ = 1 → f x = x) ∧
      (∀ i, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ t z, ‖z‖ < 1 →
        f (ρ • (T i (t, Φ i (s₁ ρ) z) : EuclideanSpace ℝ (Fin 4))) =
          ρ • (T i (t, Φ i (s₂ ρ) z) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ i, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ t z d v, ‖z‖ < 1 →
        (∀ᶠ z' in 𝓝 z, ∀ y, Φ i (s₁ ρ) y = z' → Φ i (s₂ ρ) y = z' + d) →
          tangentMap (𝓡 4) (𝓡 4) f (radialField ρ (T.parallelField z v i t)) =
            radialField ρ (T.parallelField (z + d) v i t) := by
  -- the cut-off
  let cut : ℝ → ℝ := fun ρ =>
    Real.smoothTransition (8 * ρ - 2) * Real.smoothTransition (12 - 8 * ρ)
  have hcut : ContDiff ℝ ∞ cut :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hcut1 : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, cut ρ = 1 := fun ρ hρ => by
    show Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith [hρ.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hρ.2]), one_mul]
  have hcut0 : ∀ ρ, ρ ≤ 1 / 4 ∨ 3 / 2 ≤ ρ → cut ρ = 0 := fun ρ hρ => by
    show Real.smoothTransition _ * Real.smoothTransition _ = 0
    rcases hρ with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 8 * ρ - 2 ≤ 0), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 12 - 8 * ρ ≤ 0), mul_zero]
  let β : (ℝ → ℝ) → ℂ → ℝ := fun s w => cut (2 - ‖w‖) * s (2 - ‖w‖)
  have hβ : ∀ s, ContDiff ℝ ∞ s → ContDiff ℝ ∞ (β s) := fun s hs =>
    contDiff_comp_two_sub_norm (hcut.mul hs) fun ρ hρ => by
      show cut ρ * s ρ = 0
      rw [hcut0 ρ (Or.inr hρ), zero_mul]
  let C : Set ℂ := closedBall 0 (7 / 4) \ ball 0 (1 / 2)
  let V : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < 2}
  have hC : IsCompact C := (isCompact_closedBall _ _).diff isOpen_ball
  have hCV : C ⊆ V := fun w hw => by
    have h1 := mem_closedBall_zero_iff.1 hw.1
    have h2 : ¬‖w‖ < 1 / 2 := fun h => hw.2 (mem_ball_zero_iff.2 h)
    exact ⟨fun e => h2 (by rw [e, norm_zero]; norm_num), by linarith⟩
  have hβ0 : ∀ s, ∀ w ∉ C, β s w = 0 := fun s w hw => by
    show cut _ * s _ = 0
    rw [hcut0 _ ?_, zero_mul]
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hw ⟨mem_closedBall_zero_iff.2 (by linarith), fun h' => by
      linarith [mem_ball_zero_iff.1 h']⟩
  choose Φ' hΦ' hinv using fun i => (hΦ i).exists_inverse
  -- the family in the radial coordinates
  let Θ : Fin m → ℝ → ℂ × ℂ → ℂ × ℂ := fun i u q =>
    (q.1, Φ i (u * β s₂ q.1) (Φ' i (u * β s₁ q.1) q.2))
  set U : Set (ℂ × ℂ) := V ×ˢ ball (0 : ℂ) 1
  have hΘ : ∀ i, Manifold.IsSupportedFamily U (Θ i) := fun i =>
    ((hΦ i).fibre_snd (hβ _ hs₂) hC hCV (hβ0 _)).comp
      ((hΦ' i).fibre_snd (hβ _ hs₁) hC hCV (hβ0 _))
  have hUR : U ⊆ radialDomain := fun q hq => hq.1
  have hU : IsOpen U :=
    (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).prod isOpen_ball
  choose θ hθ hθoff hθon using fun i => (hΘ i).exists_isFixingIsotopy (I := 𝓡 4) hU
    (fun q hq => IsHandleMaps.isLocalDiffeomorphAt_radialTube (T := T) i (hUR hq))
    (fun q hq q' hq' e => ((radialTube_eq_iff T i (hUR hq) (hUR hq')).1 e).2)
    (fun q _ => BoundarylessManifold.isInteriorPoint)
  obtain ⟨ψ, hψ, hψoff, hψon⟩ := exists_isFixingIsotopy_combine
    (fun i => radialTube T i '' U) (fun i j hij => disjoint_left.2 <| by
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
      exact hij ((radialTube_eq_iff T i (hUR hq) (hUR hq')).1 e.symm).1) θ hθ hθoff
  have hon : ∀ i, ∀ q ∈ U, ψ 1 (radialTube T i q) = radialTube T i (Θ i 1 q) := fun i q hq => by
    rw [hψon i 1 _ (mem_image_of_mem _ hq), hθon i 1 q hq]
  -- the value at a point of the shell
  have hmem : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ t {z : ℂ}, ‖z‖ < 1 → (shellArg ρ t, z) ∈ U :=
    fun ρ hρ t z hz => ⟨shellArg_mem_radialDomain (by linarith [hρ.1]) (by linarith [hρ.2]) t z,
      mem_ball_zero_iff.2 hz⟩
  have hΘ1 : ∀ i, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ t z,
      Θ i 1 (shellArg ρ t, Φ i (s₁ ρ) z) = (shellArg ρ t, Φ i (s₂ ρ) z) := fun i ρ hρ t z => by
    show ((shellArg ρ t, _) : ℂ × ℂ) = _
    simp only [β, norm_shellArg (show ρ ≤ 2 by linarith [hρ.2]) t, sub_sub_cancel, hcut1 ρ hρ,
      one_mul, (hinv i _ z).1]
  have hin : ∀ i u {z : ℂ}, ‖z‖ < 1 → ‖Φ i u z‖ < 1 := fun i u z hz =>
    mem_ball_zero_iff.1 ((hΦ i).mapsTo u (mem_ball_zero_iff.2 hz))
  have hkey : ∀ i, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ t z, ‖z‖ < 1 →
      ψ 1 (radialTube T i (shellArg ρ t, Φ i (s₁ ρ) z)) =
        radialTube T i (shellArg ρ t, Φ i (s₂ ρ) z) := fun i ρ hρ t z hz => by
    rw [hon i _ (hmem ρ hρ t (hin i _ hz)), hΘ1 i ρ hρ]
  refine ⟨ψ 1, hψ.preserves _ 1, fun x => ?_, fun x hx => ?_, fun i ρ hρ t z hz => ?_,
    fun i ρ hρ t z d v hz hev => ?_⟩
  · by_cases h : ∃ i, x ∈ radialTube T i '' U
    · obtain ⟨i, q, hq, rfl⟩ := h
      rw [hon i q hq, norm_radialTube T i hq.1.2.le,
        norm_radialTube T i ((hΘ i).mapsTo 1 hq).1.2.le]
    · rw [hψoff 1 x (not_exists.1 h)]
  · by_cases h : ∃ i, x ∈ radialTube T i '' U
    · obtain ⟨i, q, hq, rfl⟩ := h
      rw [norm_radialTube T i hq.1.2.le] at hx
      have e : β s₁ q.1 = β s₂ q.1 := by
        rcases hx with h | h <;> simp only [β, h, hhalf, hone]
      rw [hon i q hq]
      refine congrArg (radialTube T i) (Prod.ext rfl ?_)
      show Φ i (1 * β s₂ q.1) (Φ' i (1 * β s₁ q.1) q.2) = q.2
      rw [e, (hinv i _ _).2]
    · exact hψoff 1 x (not_exists.1 h)
  · rw [← apply_shellArg i (by linarith [hρ.2]), ← apply_shellArg i (by linarith [hρ.2])]
    exact hkey i ρ hρ t z hz
  · have h0 : 0 < ρ := by linarith [hρ.1]
    have h2 : ρ < 2 := by linarith [hρ.2]
    rw [radialField_parallel_eq_radialTube i h0 h2, radialField_parallel_eq_radialTube i h0 h2]
    have hstep : ∀ z', ‖z'‖ < 1 → (∀ y, Φ i (s₁ ρ) y = z' → Φ i (s₂ ρ) y = z' + d) →
        ψ 1 (radialTube T i (shellArg ρ t, z')) = radialTube T i (shellArg ρ t, z' + d) :=
      fun z' hz' he => by
        obtain ⟨y, rfl⟩ := ((hΦ i).bijective (s₁ ρ)).2 z'
        have hy : ‖y‖ < 1 := mem_ball_zero_iff.1 (((hΦ i).mem_iff (s₁ ρ) y).1
          (mem_ball_zero_iff.2 hz'))
        rw [hkey i ρ hρ t y hy, he y rfl]
    refine Bundle.TotalSpace.ext (hstep z hz hev.self_of_nhds) (heq_of_eq ?_)
    show mfderiv (𝓡 4) (𝓡 4) (ψ 1) _ _ = _
    rw [mfderiv_eq_fderiv]
    have hline : ∀ d : ℂ, HasDerivAt (fun s : ℝ => ((shellArg ρ t, z + s • v + d) : ℂ × ℂ))
        (0, v) 0 := fun d => by
      refine (hasDerivAt_const (0 : ℝ) _).prodMk ?_
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z).add_const d
    have hd : ∀ z' : ℂ, HasFDerivAt (radialTube T i)
        (fderiv ℝ (radialTube T i) (shellArg ρ t, z')) (shellArg ρ t, z') := fun z' =>
      ((contDiffAt_radialTube (T := T) (i := i)
        (shellArg_mem_radialDomain h0 h2 t z')).differentiableAt (by simp)).hasFDerivAt
    have hψd : HasFDerivAt (ψ 1) (fderiv ℝ (ψ 1) (radialTube T i (shellArg ρ t, z))) _ :=
      (((ψ 1).contMDiff.contDiff).differentiable (by simp) _).hasFDerivAt
    have h1 := hψd.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hd z).comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)) (by simp)
    refine h1.unique
      (((hd (z + d)).comp_hasDerivAt_of_eq (0 : ℝ) (hline d) (by simp)).congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
      have : Continuous fun s : ℝ => z + s • v := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually hev,
      hc.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)] with s hs hs'
    show ψ 1 (radialTube T i (shellArg ρ t, z + s • v + 0)) =
      radialTube T i (shellArg ρ t, z + s • v + d)
    rw [add_zero]
    exact hstep _ hs' hs

end Lasagna

end
