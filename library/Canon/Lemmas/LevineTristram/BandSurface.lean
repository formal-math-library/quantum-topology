/-
The end of a level surface flattened into a cylinder over its knot.
-/
import Canon.Lemmas.LevineTristram.NormalRotation
import Canon.Lemmas.LevineTristram.SpaceTime
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flattening the upper end of a surface

A surface below the height `1` with strip coordinates near the top is pulled back by a change of
heights which is constant `1` from some height below `1` on.  The pull back is a cylinder over
the top curve there and is parametrized by the strip.

## Main results

* `Knot.exists_heightFlattening`: the change of heights.
* `Knot.exists_band_parametrization`: the parametrization of the pull back near the top.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- A smooth change of heights which is the identity up to `1 - η / 2`, is `1` from `1 - η / 4`
on, is at most `1` and keeps the heights above `1 - η` there. -/
theorem exists_heightFlattening {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ h ≤ 1 - η / 2, τ h = h) ∧
      (∀ h, 1 - η / 4 ≤ h → τ h = 1) ∧ (∀ h, τ h ≤ 1) ∧ ∀ h, 1 - η < h → 1 - η < τ h := by
  let σ : ℝ → ℝ := fun h => Real.smoothTransition ((h - (1 - η / 2)) / (η / 4))
  have h0 : ∀ h, 0 ≤ σ h := fun h => Real.smoothTransition.nonneg _
  have h1 : ∀ h, σ h ≤ 1 := fun h => Real.smoothTransition.le_one _
  have hone : ∀ h, 1 - η / 4 ≤ h → σ h = 1 := fun h hh =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  refine ⟨fun h => h + (1 - h) * σ h, contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))),
    fun h hh => ?_, fun h hh => ?_, fun h => ?_, fun h hh => ?_⟩
  · have : σ h = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity))
    simp [this]
  · simp [hone h hh]
  · rcases le_or_gt h 1 with hle | hgt
    · nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (h1 h))]
    · simp [hone h (by linarith)]
  · rcases le_or_gt h 1 with hle | hgt
    · nlinarith [mul_nonneg (sub_nonneg.2 hle) (h0 h)]
    · simp only [hone h (by linarith)]
      linarith

/-- **The band over the strip.**  If the points of `F` above the height `a` have strip
coordinates `β`, then the pull back of `F` by a change of heights `τ` is parametrized above `a`
by `(t, h) ↦ ((β (1 - τ h, t)).1, h)`, which is an immersion, open onto its image and injective
up to the period. -/
theorem exists_band_parametrization {F U : Set SpaceTime} {β : ℝ × ℝ → SpaceTime} {ε a : ℝ}
    {τ : ℝ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β (Ico 0 ε ×ˢ univ))
    (hper : ∀ s t, β (s, t + 2 * Real.pi) = β (s, t))
    (hmem : ∀ s t, 0 ≤ s → s < ε → β (s, t) ∈ F ∩ U ∧ 1 - (β (s, t)).2 = s)
    (hinj : ∀ s t t', 0 ≤ s → s < ε → β (s, t) = β (s, t') → ∃ m : ℤ, t - t' = m * (2 * Real.pi))
    (hloc : ∀ x ∈ F ∩ U, 0 ≤ 1 - x.2 ∧ 1 - x.2 < ε ∧ ∃ N ∈ 𝓝 x, ∃ θ : SpaceTime → ℝ,
      ContDiffOn ℝ ∞ θ N ∧ ∀ y ∈ F ∩ N, β (1 - y.2, θ y) = y)
    (hU : ∀ x ∈ F, a < x.2 → x ∈ U) (hτs : ContDiff ℝ ∞ τ) (hτ1 : ∀ h, τ h ≤ 1)
    (hτa : ∀ h, a < h → a < τ h) (hε : 1 - a ≤ ε) :
    ∃ B : ℝ × ℝ → SpaceTime, (∀ v, B v = ((β (1 - τ v.2, v.1)).1, v.2)) ∧
      ContDiffOn ℝ ∞ B (univ ×ˢ Ioi a) ∧
      (∀ v : ℝ × ℝ, a < v.2 → ((B v).1, τ v.2) = β (1 - τ v.2, v.1) ∧ ((B v).1, τ v.2) ∈ F) ∧
      (∀ t t' h, a < h → B (t, h) = B (t', h) →
        ∃ m : ℤ, t = t' + m * (2 * Real.pi) ∧ fderiv ℝ B (t, h) = fderiv ℝ B (t', h)) ∧
      (∀ v : ℝ × ℝ, a < v.2 → Function.Injective (fderiv ℝ B v)) ∧
      (∀ p : SpaceTime, a < p.2 → (p.1, τ p.2) ∈ F → ∃ t, B (t, p.2) = p) ∧
      ∀ V, IsOpen V → V ⊆ univ ×ˢ Ioi a →
        ∃ O : Set SpaceTime, IsOpen O ∧ B '' V = {p | (p.1, τ p.2) ∈ F} ∩ O := by
  set B : ℝ × ℝ → SpaceTime := fun v => ((β (1 - τ v.2, v.1)).1, v.2) with hB
  have hs : ∀ h, a < h → 0 ≤ 1 - τ h ∧ 1 - τ h < ε := fun h hh =>
    ⟨sub_nonneg.2 (hτ1 h), by linarith [hτa h hh]⟩
  have hflat : ∀ v : ℝ × ℝ, a < v.2 →
      ((B v).1, τ v.2) = β (1 - τ v.2, v.1) ∧ ((B v).1, τ v.2) ∈ F := by
    intro v hv
    obtain ⟨hm, hh⟩ := hmem _ v.1 (hs _ hv).1 (hs _ hv).2
    have h : ((B v).1, τ v.2) = β (1 - τ v.2, v.1) := Prod.ext rfl (by
      show τ v.2 = (β (1 - τ v.2, v.1)).2
      linarith)
    exact ⟨h, h ▸ hm.1⟩
  have hperB : ∀ (m : ℤ) (v : ℝ × ℝ), B (v + ((m : ℝ) * (2 * Real.pi), 0)) = B v := by
    intro m v
    have h : ∀ s, Function.Periodic (fun t => β (s, t)) (2 * Real.pi) := fun s t => hper s t
    simp only [B, Prod.snd_add, Prod.fst_add, add_zero]
    rw [show β (1 - τ v.2, v.1 + m * (2 * Real.pi)) = β (1 - τ v.2, v.1) from (h _).int_mul m v.1]
  have hper' : ∀ t t' h, a < h → B (t, h) = B (t', h) →
      ∃ m : ℤ, t = t' + m * (2 * Real.pi) ∧ fderiv ℝ B (t, h) = fderiv ℝ B (t', h) := by
    intro t t' h hh heq
    have h' : β (1 - τ h, t) = β (1 - τ h, t') := by
      rw [← (hflat (t, h) hh).1, ← (hflat (t', h) hh).1, heq]
    obtain ⟨m, hm⟩ := hinj _ t t' (hs h hh).1 (hs h hh).2 h'
    refine ⟨m, by linarith, ?_⟩
    have he : ((t, h) : ℝ × ℝ) = (t', h) + ((m : ℝ) * (2 * Real.pi), 0) := by
      ext <;> simp
      linarith
    have hfun : (fun x => B (x + ((m : ℝ) * (2 * Real.pi), 0))) = B := funext (hperB m)
    rw [he, ← fderiv_comp_add_right, hfun]
  have hsmooth : ContDiffOn ℝ ∞ B (univ ×ˢ Ioi a) := by
    refine ((contDiff_fst.comp_contDiffOn (hβ.comp (f := fun v : ℝ × ℝ => (1 - τ v.2, v.1))
      ((contDiff_const.sub (hτs.comp contDiff_snd)).prodMk contDiff_fst).contDiffOn
      fun v hv => ⟨⟨(hs v.2 hv.2).1, (hs v.2 hv.2).2⟩, mem_univ _⟩)).prodMk
        contDiff_snd.contDiffOn)
  have hopenA : IsOpen (univ ×ˢ Ioi a : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioi
  let T : SpaceTime → SpaceTime := fun p => (p.1, τ p.2)
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk (hτs.comp contDiff_snd)
  -- the strip coordinate recovers the first parameter up to a period
  have hrec : ∀ v : ℝ × ℝ, a < v.2 → ∀ (N : Set SpaceTime) (θ : SpaceTime → ℝ),
      (∀ y ∈ F ∩ N, β (1 - y.2, θ y) = y) → T (B v) ∈ N →
        ∃ m : ℤ, θ (T (B v)) = v.1 + m * (2 * Real.pi) := by
    intro v hv N θ hθ hN
    have he : β (1 - τ v.2, θ (T (B v))) = β (1 - τ v.2, v.1) :=
      (hθ _ ⟨(hflat v hv).2, hN⟩).trans (hflat v hv).1
    obtain ⟨m, hm⟩ := hinj _ _ _ (hs _ hv).1 (hs _ hv).2 he
    exact ⟨m, by linarith⟩
  refine ⟨B, fun v => rfl, hsmooth, hflat, hper', fun v hv => ?_, fun p hp hpF => ?_,
    fun V hV hVsub => ?_⟩
  · -- immersion
    obtain ⟨-, -, N, hN, θ, hθs, hθ⟩ := hloc (T (B v))
      ⟨(hflat v hv).2, hU _ (hflat v hv).2 (hτa _ hv)⟩
    let Θ : SpaceTime → ℝ × ℝ := fun p => (θ (T p), p.2)
    have hBd : DifferentiableAt ℝ B v :=
      (hsmooth.differentiableOn (by simp) v ⟨mem_univ _, hv⟩).differentiableAt
        (hopenA.mem_nhds ⟨mem_univ _, hv⟩)
    have hΘd : DifferentiableAt ℝ Θ (B v) :=
      ((hθs.contDiffAt hN).comp (B v) hT.contDiffAt).differentiableAt (by simp) |>.prodMk
        differentiableAt_snd
    have hBT : ContinuousAt (fun w => T (B w)) v :=
      hT.continuous.continuousAt.comp hBd.continuousAt
    have hgc : ContinuousAt (fun w : ℝ × ℝ => θ (T (B w)) - w.1) v :=
      (ContinuousAt.comp (g := θ) (f := fun w => T (B w))
        (hθs.continuousOn.continuousAt hN) hBT).sub continuousAt_fst
    have hid : (Θ ∘ B) =ᶠ[𝓝 v] fun w => w + (θ (T (B v)) - v.1, 0) := by
      obtain ⟨m₀, hm₀⟩ := hrec v hv N θ hθ (mem_of_mem_nhds hN)
      filter_upwards [hBT.preimage_mem_nhds hN, hopenA.mem_nhds ⟨mem_univ _, hv⟩,
        hgc.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)] with w hwN hwa hwd
      obtain ⟨m, hm⟩ := hrec w hwa.2 N θ hθ hwN
      rw [Real.dist_eq, hm, hm₀] at hwd
      have h1 : |((m - m₀ : ℤ) : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
        refine lt_of_eq_of_lt (congrArg abs ?_) hwd
        push_cast
        ring
      have h2 : m = m₀ := sub_eq_zero.1 (Int.abs_lt_one_iff.1
        (by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le))
      refine Prod.ext ?_ ?_
      · show θ (T (B w)) = w.1 + (θ (T (B v)) - v.1)
        rw [hm, hm₀, h2]
        ring
      · show w.2 = w.2 + 0
        rw [add_zero]
    have h1 : (fderiv ℝ Θ (B v)).comp (fderiv ℝ B v) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← fderiv_comp v hΘd hBd, hid.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    exact fun x y hxy => by
      have h2 := congrArg (fderiv ℝ Θ (B v)) hxy
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1] at h2
      exact h2
  · -- onto
    obtain ⟨-, -, N, hN, θ, -, hθ⟩ := hloc _ ⟨hpF, hU _ hpF (hτa _ hp)⟩
    refine ⟨θ (p.1, τ p.2), Prod.ext ?_ rfl⟩
    exact (congrArg Prod.fst (hθ _ ⟨hpF, mem_of_mem_nhds hN⟩) :)
  · -- open onto the image
    let R : Set (ℝ × ℝ) := ⋃ m : ℤ, (fun x => x + ((m : ℝ) * (2 * Real.pi), 0)) ⁻¹' V
    have hR : IsOpen R := isOpen_iUnion fun m => hV.preimage (continuous_id.add continuous_const)
    refine ⟨⋃ (N : Set SpaceTime) (θ : SpaceTime → ℝ) (_ : IsOpen N) (_ : ContinuousOn θ N)
      (_ : ∀ y ∈ F ∩ N, β (1 - y.2, θ y) = y),
        (T ⁻¹' N ∩ {p | a < p.2}) ∩ (fun p => (θ (T p), p.2)) ⁻¹' R,
      isOpen_iUnion fun N => isOpen_iUnion fun θ => isOpen_iUnion fun hN =>
        isOpen_iUnion fun hθc => isOpen_iUnion fun _ => ?_, Subset.antisymm ?_ ?_⟩
    · exact ((hθc.comp hT.continuous.continuousOn fun p hp => hp.1).prodMk
        continuous_snd.continuousOn).isOpen_inter_preimage
        ((hN.preimage hT.continuous).inter (isOpen_Ioi.preimage continuous_snd)) hR
    · rintro _ ⟨v, hv, rfl⟩
      have hva : a < v.2 := (hVsub hv).2
      obtain ⟨-, -, N, hN, θ, hθs, hθ⟩ := hloc (T (B v))
        ⟨(hflat v hva).2, hU _ (hflat v hva).2 (hτa _ hva)⟩
      obtain ⟨m, hm⟩ := hrec v hva N θ hθ (mem_of_mem_nhds hN)
      simp only [mem_inter_iff, mem_iUnion]
      refine ⟨(hflat v hva).2, interior N, θ, isOpen_interior,
        hθs.continuousOn.mono interior_subset, fun y hy => hθ y ⟨hy.1, interior_subset hy.2⟩,
        ⟨mem_interior_iff_mem_nhds.2 hN, hva⟩, mem_iUnion.2 ⟨-m, ?_⟩⟩
      have he : ((θ (T (B v)), (B v).2) : ℝ × ℝ) + (((-m : ℤ) : ℝ) * (2 * Real.pi), 0) = v := by
        ext
        · simp [hm]
        · simp [B]
      rw [mem_preimage, he]
      exact hv
    · intro p hp
      simp only [mem_inter_iff, mem_iUnion] at hp
      obtain ⟨hpF, N, θ, hN, -, hθ, ⟨hpN, hpa⟩, hpR⟩ := hp
      obtain ⟨m, hm⟩ := mem_iUnion.1 hpR
      refine ⟨_, hm, (hperB m _).trans (Prod.ext ?_ rfl)⟩
      exact (congrArg Prod.fst (hθ _ ⟨hpF, hpN⟩) :)

end Knot
