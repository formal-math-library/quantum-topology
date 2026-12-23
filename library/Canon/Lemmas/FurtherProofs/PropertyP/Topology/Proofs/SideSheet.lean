/-
Sheets in a side outside which a map to the circle turns.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange

/-!
# Sheets in a side

A map to the circle next to a side is a sheet if its fibre over `1` is a surface in the side that is
transverse to the edge and to the curves on the edge where the map `E` is `-1`.  Then next to the
edge and to the sheet a vector can be found with given rates for the height, for the tangent of half
the angle of `E` where this is small, and for the sheet.

## Main definitions and results

* `FurtherProofs.PropertyP.IsSideSheet`
* `FurtherProofs.PropertyP.IsSideSheet.exists_bound`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The map `φ` to the circle is a sheet in the side `0 ≤ h`, transverse to the edge and to the
curves on it where `E` is `-1`. -/
structure IsSideSheet (h : N → ℝ) (E φ : N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ
  eventually_norm : ∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1
  regular : ∀ x, 0 ≤ h x → φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0
  transverse : ∀ x, h x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, (φ y).im)) x)
  transverse_level : ∀ x, h x = 0 → E x = -1 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, (E y).im, (φ y).im)) x)

/-- Three functions are independent when some vector gives them any three rates. -/
theorem surjective_mfderiv_three_iff {f g k : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, g y, k y)) x) ↔
      ∀ a b c : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) f x = a ∧
        rateAlong (fun _ => v) g x = b ∧ rateAlong (fun _ => v) k x = c := by
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, g y, k y)) x
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x).prod
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x))) :=
    ⟨hf.continuousAt.prodMk (hg.continuousAt.prodMk hk.continuousAt),
      hf.hasMFDerivAt.2.prodMk (hg.hasMFDerivAt.2.prodMk hk.hasMFDerivAt.2)⟩
  rw [h.mfderiv]
  refine ⟨fun hs a b c => ?_, fun hs p => ?_⟩
  · obtain ⟨v, hv⟩ := hs (a, b, c)
    exact ⟨v, congrArg Prod.fst hv, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv,
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv⟩
  · obtain ⟨a, b, c⟩ := (p : ℝ × ℝ × ℝ)
    obtain ⟨v, hva, hvb, hvc⟩ := hs a b c
    exact ⟨v, Prod.ext hva (Prod.ext hvb hvc)⟩

variable [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {h u : N → ℝ} {E φ : N → ℂ}

/-- **Independence next to the edge and the sheet.** -/
theorem IsSideSheet.exists_bound (Hφ : IsSideSheet h E φ) (H : TurnsOutside h E)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu1 : ∀ x, 0 ≤ h x → u =ᶠ[𝓝 x] fun y => halfAngle (E y)) :
    ∃ r > 0, r < 1 ∧ (∀ x, -r ≤ h x → ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1) ∧
      ∀ (x : N) (w : Fin 3 → ℝ), ∃ v : EuclideanSpace ℝ (Fin 3),
        (|h x| ≤ r → rateAlong (fun _ => v) h x = w 0) ∧
        (|h x| ≤ r → |u x| ≤ r → rateAlong (fun _ => v) u x = w 1) ∧
        (-r ≤ h x → 1 - r ≤ (φ x).re → rateAlong (fun _ => v) (fun y => (φ y).im) x = w 2) := by
  have hh := H.isCompactSide.contMDiff
  have hφi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp Hφ.contMDiff
  have hφr : Continuous fun y => (φ y).re := Complex.continuous_re.comp Hφ.contMDiff.continuous
  have hone : ∀ x, 0 ≤ h x → 1 ≤ (φ x).re → φ x = 1 := fun x hx h1 => by
    by_contra h2
    exact (re_lt_one (Hφ.eventually_norm x hx).self_of_nhds h2).not_ge h1
  have hsurj : ∀ {g : N → ℝ} {x : N}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x) := fun {g x} hg => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
    exact LinearMap.surjective (f := D.toLinearMap) fun e =>
      hg (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)
  have hφ1 : Continuous fun y => 1 - (φ y).re := continuous_const.sub hφr
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
    Complex.imCLM.contDiff.contMDiff.comp H.contMDiff
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  -- the tangent of half the angle on the side
  have hne : ∀ x, 0 ≤ h x → E x ≠ 1 := fun x hx h1 => by
    have h2 := H.re_neg x hx
    norm_num [h1] at h2
  have hu0 : ∀ x, 0 ≤ h x → u x = 0 → E x = -1 := fun x hx h1 =>
    (halfAngle_eq_zero_iff (H.norm_eq_one x) (hne x hx)).1 ((hu1 x hx).self_of_nhds.symm.trans h1)
  have hur : ∀ x, 0 ≤ h x → ∀ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) u x =
      turnRate (fun _ => v) E x / (1 - (E x).re) := fun x hx v => by
    rw [rateAlong, (hu1 x hx).mfderiv_eq]
    exact rateAlong_halfAngle (X := fun _ => v) (H.contMDiff x)
      (Eventually.of_forall H.norm_eq_one) (hne x hx)
  have h0 := exists_pos_surjective_mfderiv hh isCompact_univ hh.continuous.abs
    fun y _ hy => hsurj (H.isCompactSide.regular y (abs_nonpos_iff.1 hy))
  have h1 := exists_pos_surjective_mfderiv (hh.prodMk_space hu) isCompact_univ
    (hh.continuous.abs.max hu.continuous.abs) fun y _ hy => by
      obtain ⟨hy0, hy1⟩ := max_le_iff.1 hy
      have hy0 := abs_nonpos_iff.1 hy0
      obtain ⟨v, hv, hvh⟩ := H.exists_turn y hy0.le
      have hy2 := hu0 y hy0.ge (abs_nonpos_iff.1 hy1)
      refine surjective_mfderiv_pair (hmd hh y) (hmd hu y) (H.isCompactSide.regular y hy0) (v := v)
        ((hvh hy0).trans (by simp [hy2])) ?_
      change rateAlong (fun _ => v) u y ≠ 0
      rw [hur y hy0.ge]
      exact (div_pos hv (by norm_num [hy2])).ne'
  have h2 := exists_pos_surjective_mfderiv (hh.prodMk_space hφi) isCompact_univ
    (hh.continuous.abs.max hφ1) fun y _ hy => by
      obtain ⟨hy0, hy1⟩ := max_le_iff.1 hy
      have hy0 := abs_nonpos_iff.1 hy0
      exact Hφ.transverse y hy0 (hone y hy0.ge (sub_nonpos.1 hy1))
  have h3 := exists_pos_surjective_mfderiv (hh.prodMk_space (hu.prodMk_space hφi)) isCompact_univ
    (hh.continuous.abs.max (hu.continuous.abs.max hφ1)) fun y _ hy => by
      obtain ⟨hy0, hy1⟩ := max_le_iff.1 hy
      obtain ⟨hy1, hy2⟩ := max_le_iff.1 hy1
      have hy0 := abs_nonpos_iff.1 hy0
      have hyE := hu0 y hy0.ge (abs_nonpos_iff.1 hy1)
      refine (surjective_mfderiv_three_iff (hmd hh y) (hmd hu y) (hmd hφi y)).2 fun a b c => ?_
      obtain ⟨v, hva, hvb, hvc⟩ := (surjective_mfderiv_three_iff (hmd hh y) (hmd him y)
        (hmd hφi y)).1 (Hφ.transverse_level y hy0 hyE (hone y hy0.ge (sub_nonpos.1 hy2)))
          a (-2 * b) c
      refine ⟨v, hva, ?_, hvc⟩
      rw [hur y hy0.ge, turnRate, hvb, hyE]
      norm_num
  have h4 := exists_pos_surjective_mfderiv hφi isCompact_univ (hh.continuous.neg.max hφ1)
    fun y _ hy => by
      obtain ⟨hy0, hy1⟩ := max_le_iff.1 hy
      have hy0 := neg_nonpos.1 hy0
      exact hsurj (Hφ.regular y hy0 (hone y hy0 (sub_nonpos.1 hy1)))
  obtain ⟨d, hd, h5⟩ := exists_subset_of_le (f := fun x => -h x) hh.continuous.neg
    (isOpen_setOfPred_eventually_nhds (p := fun y => ‖φ y‖ = 1))
    fun x hx => Hφ.eventually_norm x (neg_nonpos.1 hx)
  obtain ⟨r, ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hr1, hr2⟩, hr⟩ :=
    ((((((h0.and h1).and h2).and h3).and h4).and ((eventually_lt_nhds one_pos).and
      (eventually_lt_nhds hd))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨r, hr, hr1, fun x hx => h5 x (by linarith), fun x w => ?_⟩
  by_cases hx : |h x| ≤ r
  · have hx' : -r ≤ h x := (abs_le.1 hx).1
    by_cases hxu : |u x| ≤ r
    · by_cases hxφ : 1 - r ≤ (φ x).re
      · obtain ⟨v, hv0, hv1, hv2⟩ := (surjective_mfderiv_three_iff (hmd hh x) (hmd hu x)
          (hmd hφi x)).1 (h3 x (mem_univ x) (max_le hx (max_le hxu (by linarith))))
          (w 0) (w 1) (w 2)
        exact ⟨v, fun _ => hv0, fun _ _ => hv1, fun _ _ => hv2⟩
      · obtain ⟨v, hv0, hv1⟩ := (surjective_mfderiv_pair_iff (hmd hh x) (hmd hu x)).1
          (h1 x (mem_univ x) (max_le hx hxu)) (w 0) (w 1)
        exact ⟨v, fun _ => hv0, fun _ _ => hv1, fun _ h => absurd h hxφ⟩
    · by_cases hxφ : 1 - r ≤ (φ x).re
      · obtain ⟨v, hv0, hv2⟩ := (surjective_mfderiv_pair_iff (hmd hh x) (hmd hφi x)).1
          (h2 x (mem_univ x) (max_le hx (by linarith))) (w 0) (w 2)
        exact ⟨v, fun _ => hv0, fun _ h => absurd h hxu, fun _ _ => hv2⟩
      · obtain ⟨v, hv0⟩ := h0 x (mem_univ x) hx (w 0)
        exact ⟨v, fun _ => hv0, fun _ h => absurd h hxu, fun _ h => absurd h hxφ⟩
  · by_cases hxφ : -r ≤ h x ∧ 1 - r ≤ (φ x).re
    · obtain ⟨v, hv2⟩ := h4 x (mem_univ x) (max_le (neg_le.1 hxφ.1) (by linarith)) (w 2)
      exact ⟨v, fun h => absurd h hx, fun h => absurd h hx, fun _ _ => hv2⟩
    · exact ⟨0, fun h => absurd h hx, fun h => absurd h hx, fun h h' => absurd ⟨h, h'⟩ hxφ⟩

end FurtherProofs.PropertyP

end
