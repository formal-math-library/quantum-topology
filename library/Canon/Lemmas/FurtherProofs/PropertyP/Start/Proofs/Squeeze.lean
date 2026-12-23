/-
A map to the circle whose turning tells the sign of a side is squeezed to minus one on the side.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosureField
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Recentring
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange

/-!
# Squeezing a map to the circle on a side

Let a map to the circle turn along a field outside a side, and let it tell, by one value of its
angle, where the field enters and where it leaves the side.  Then it can be changed to a map that
turns outside the side, is near `-1` on the side and has its fibres over `1` and `-1` among those of
the given map.

## Main results

* `FurtherProofs.PropertyP.exists_turnsOutside`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- No half angle is that of `1`. -/
theorem ofHalfAngle_ne_one (p : ℝ) : ofHalfAngle p ≠ 1 := fun h => by
  have h1 := normSq_ofHalfAngle_sub_one p
  rw [h, sub_self, map_zero] at h1
  have : 0 < 4 / (1 + p ^ 2) := by positivity
  exact this.ne h1

/-- The half angle of `-1` vanishes. -/
theorem ofHalfAngle_eq_neg_one_iff {p : ℝ} : ofHalfAngle p = -1 ↔ p = 0 := by
  have h0 : ofHalfAngle 0 = -1 := Complex.ext (by simp [ofHalfAngle]) (by simp [ofHalfAngle])
  refine ⟨fun h => ?_, fun h => h ▸ h0⟩
  rw [← halfAngle_ofHalfAngle p, h, ← h0, halfAngle_ofHalfAngle]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {X : N → EuclideanSpace ℝ (Fin 3)} {h s : N → ℝ} {Θ : N → ℂ} {q : ℝ}

/-- **Squeezing on a side.** Let `Θ` turn along `X` outside the side `0 ≤ h` and differ from `1` on
it, and let the sign of its half angle minus `q` tell where `X` enters and where it leaves.  Then
some map `G` turns outside the side, is `Θ` next to the fibre over `1`, has the fibre of `Θ` with
half angle `q` as its fibre over `-1`, and below the height `-η` turns in proportion to `Θ`. -/
theorem exists_turnsOutside (hh : Chartwise.IsCompactSide h)
    (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ) (hn : ∀ x, ‖Θ x‖ = 1)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (ht : ∀ x, h x ≤ 0 → 0 < turnRate X Θ x) (hne : ∀ x, 0 ≤ h x → Θ x ≠ 1)
    (hc : ∀ x, h x = 0 → ∃ c > 0, rateAlong X h x = -(c * s x)) (hq : q ≤ 0)
    (hs : ∀ x, h x = 0 → (0 < s x ↔ q < halfAngle (Θ x)) ∧ (s x = 0 ↔ halfAngle (Θ x) = q))
    {η : ℝ} (hη : 0 < η) :
    ∃ G : N → ℂ, TurnsOutside h G ∧ (∀ x, Θ x = 1 → G =ᶠ[𝓝 x] Θ) ∧ (∀ x, G x = 1 → Θ x = 1) ∧
      (∀ x, G x = -1 ↔ Θ x = ofHalfAngle q) ∧
      (∀ x, h x = 0 → (0 < s x ↔ (G x).im < 0) ∧ (s x = 0 ↔ (G x).im = 0)) ∧
      ∀ x, h x < -η → ∃ k > 0, ∀ v : EuclideanSpace ℝ (Fin 3),
        turnRate (fun _ => v) G x = k * turnRate (fun _ => v) Θ x := by
  classical
  have hhc := hh.contMDiff.continuous
  obtain ⟨U, hU, hU', hUq, hUout⟩ := exists_recentring hq
  have hUm : StrictMono U := strictMono_of_deriv_pos hU'
  have hre : ∀ {x}, Θ x ≠ 1 → (Θ x).re ≠ 1 := fun hx => (re_lt_one (hn _) hx).ne
  -- the recentred half angle
  set u : N → ℝ := fun x => U (halfAngle (Θ x))
  have hp : ∀ {x}, Θ x ≠ 1 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => halfAngle (Θ y)) x :=
    fun hx => (contDiffAt_halfAngle (hre hx)).contMDiffAt.comp _ (hΘ _)
  have hu : ∀ {x}, Θ x ≠ 1 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ u x := fun hx =>
    hU.contDiffAt.contMDiffAt.comp _ (hp hx)
  have hrate : ∀ {x}, Θ x ≠ 1 → ∃ k > 0, ∀ Z : N → EuclideanSpace ℝ (Fin 3),
      rateAlong Z u x = k * turnRate Z Θ x := fun {x} hx => by
    have h1 : 0 < 1 - (Θ x).re := sub_pos.2 (re_lt_one (hn x) hx)
    refine ⟨deriv U (halfAngle (Θ x)) / (1 - (Θ x).re), div_pos (hU' _) h1, fun Z => ?_⟩
    rw [rateAlong_real_comp Z (f := U) (hU.differentiable (by simp)).differentiableAt
      ((hp hx).mdifferentiableAt (by simp)),
      rateAlong_halfAngle (hΘ x) (Eventually.of_forall hn) hx]
    ring
  have hsu : ∀ x, h x = 0 → (0 < s x ↔ 0 < u x) ∧ (s x = 0 ↔ u x = 0) := fun x hx => by
    rw [(hs x hx).1, (hs x hx).2, ← hUq]
    exact ⟨hUm.lt_iff_lt.symm, hUm.injective.eq_iff.symm⟩
  -- the angle is not one next to the side
  obtain ⟨η₀, hη₀, h0⟩ : ∃ η₀ > 0, ∀ x, -η₀ ≤ h x → Θ x ≠ 1 := by
    obtain ⟨a, ha, h1⟩ := (isClosed_eq hΘ.continuous continuous_const : IsClosed {x | Θ x = 1})
      |>.isCompact.exists_forall_le' (f := fun x => -h x) (a := 0) hhc.neg.continuousOn
        fun x hx => neg_pos.2 (not_le.1 fun h2 => hne x h2 hx)
    exact ⟨a / 2, half_pos ha, fun x h2 h3 => by linarith [h1 x h3]⟩
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    (isClosed_eq hΘ.continuous continuous_const : IsClosed {x | Θ x = 1})
    (isClosed_le continuous_const hhc : IsClosed {x | -η₀ ≤ h x})
    (disjoint_left.2 fun x hx hx1 => h0 x hx1 hx)
  set f : N → ℝ := fun x => χ x * u x
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun x => by
    by_cases hx : Θ x = 1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
      simp [f, hy]
    · exact (χ.contMDiff x).mul (hu hx)
  have hfu : ∀ x, -η₀ ≤ h x → f =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
    simp [f, hy]
  have h0η : ∀ {x}, h x = 0 → -η₀ ≤ h x := fun hx => by rw [hx]; linarith
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  set κ : ℝ := (|M| + 2)⁻¹
  have hκ : 0 < κ := by positivity
  have hκ1 : κ < 1 := inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg M])
  have hκf : ∀ x, |κ * f x| < 1 := fun x => by
    rw [abs_mul, abs_of_pos hκ]
    have h1 : |f x| ≤ |M| := (hM x (mem_univ x)).trans (le_abs_self M)
    calc κ * |f x| ≤ κ * |M| := by gcongr
      _ < κ * (|M| + 2) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  -- the slow step
  have hXf : ∀ x, h x = 0 → 0 < rateAlong X f x := fun x hx => by
    obtain ⟨k, hk, hr⟩ := hrate (h0 x (h0η hx))
    rw [rateAlong, (hfu x (h0η hx)).mfderiv_eq]
    exact (mul_pos hk (ht x hx.le)).trans_eq (hr X).symm
  obtain ⟨O, hO, hstep⟩ := exists_transition (g := fun x => κ * f x) hh hX hf
    (contMDiff_const.mul hf) hXf (fun x hx => by
      rw [rateAlong_mul X mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
        rateAlong_const, mul_zero, add_zero]
      exact mul_pos hκ (hXf x hx)) fun x hx => by
    obtain ⟨c, hc0, hcr⟩ := hc x hx
    have h1 : 0 ≤ s x * f x := by
      rw [(hfu x (h0η hx)).self_of_nhds]
      rcases lt_trichotomy (s x) 0 with h2 | h2 | h2
      · refine mul_nonneg_of_nonpos_of_nonpos h2.le (not_lt.1 fun h3 => ?_)
        exact h2.not_gt ((hsu x hx).1.2 h3)
      · rw [h2, zero_mul]
      · exact mul_nonneg h2.le ((hsu x hx).1.1 h2).le
    rw [hcr, show -(c * s x) * (κ * f x - f x) = c * ((1 - κ) * (s x * f x)) by ring]
    exact mul_nonneg hc0.le (mul_nonneg (by linarith) h1)
  obtain ⟨η₁, hη₁, h1⟩ := exists_mem_of_height hhc hO
  set η₂ : ℝ := min (min η₁ η₀) η / 2
  have hη₂ : 0 < η₂ := by positivity
  have hle : η₂ < η₁ ∧ η₂ < η₀ ∧ η₂ < η := by
    have h2 : η₂ < min (min η₁ η₀) η := half_lt_self (by positivity)
    exact ⟨h2.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h2.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h2.trans_le (min_le_right _ _)⟩
  obtain ⟨ρ, hρ, hρI, hρ0, ⟨δ, hδ, hρ1⟩, hpos⟩ := hstep η₂ hη₂
  -- the new half angle and the new map
  set w : N → ℝ := fun x => (1 + ρ (h x) * (κ - 1)) * u x
  have hfac : ∀ t, 0 < 1 + ρ t * (κ - 1) := fun t => by
    have := hρI t
    nlinarith [this.1, this.2]
  have hw : ∀ {x}, Θ x ≠ 1 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ w x := fun hx =>
    (contMDiffAt_const.add (((hρ.contMDiff.comp hh.contMDiff) _).mul contMDiffAt_const)).mul (hu hx)
  set G : N → ℂ := fun x => if Θ x = 1 then 1 else ofHalfAngle (w x)
  have hGx : ∀ {x}, Θ x ≠ 1 → G x = ofHalfAngle (w x) := fun hx => if_neg hx
  have hG : ∀ {x}, Θ x ≠ 1 → G =ᶠ[𝓝 x] fun y => ofHalfAngle (w y) := fun {x} hx =>
    (hΘ.continuous.continuousAt.eventually_ne hx).mono fun y hy => hGx hy
  have hwlow : ∀ x, h x < -η₂ → w =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [hhc.continuousAt.eventually_lt_const hx] with y hy
    simp [w, hρ0 (h y) hy.le]
  have hwf : ∀ x, -η₂ ≤ h x → w =ᶠ[𝓝 x] fun y => f y + ρ (h y) * (κ * f y - f y) := fun x hx => by
    filter_upwards [hfu x (by linarith [hle.2.1])] with y hy
    rw [hy]
    simp only [w]
    ring
  have hlow : ∀ {x}, Θ x = 1 → h x < -η₂ := fun {x} hx => not_le.1 fun h2 =>
    h0 x (by linarith [hle.2.1]) hx
  have hG1 : ∀ x, Θ x = 1 → G =ᶠ[𝓝 x] Θ := fun x hx => by
    have h2 : ∀ᶠ y in 𝓝 x, Complex.normSq (Θ y - 1) < 4 / (1 + (1 - q) ^ 2) := by
      refine (Complex.continuous_normSq.comp
        (hΘ.continuous.sub continuous_const)).continuousAt.eventually_lt_const ?_
      show Complex.normSq (Θ x - 1) < _
      rw [hx, sub_self, map_zero]
      positivity
    filter_upwards [h2, hwlow x (hlow hx)] with y hy hwy
    by_cases hy1 : Θ y = 1
    · simp [G, hy1]
    · have h3 := ofHalfAngle_halfAngle (hn y) hy1
      rw [hGx hy1, hwy]
      simp only [u]
      rw [hUout _ ?_, h3]
      rw [← h3, normSq_ofHalfAngle_sub_one, div_lt_div_iff_of_pos_left (by norm_num) (by positivity)
        (by positivity)] at hy
      exact abs_le_of_sq_le_sq' (by simpa using (add_lt_add_iff_left 1).1 hy |>.le) (abs_nonneg _)
        |>.2
  have hwrate : ∀ x, h x ≤ 0 → Θ x ≠ 1 → 0 < rateAlong X w x := fun x hx hx1 => by
    rcases lt_or_ge (h x) (-η₂) with h2 | h2
    · obtain ⟨k, hk, hr⟩ := hrate hx1
      rw [rateAlong, (hwlow x h2).mfderiv_eq]
      exact (mul_pos hk (ht x hx)).trans_eq (hr X).symm
    · rw [rateAlong, (hwf x h2).mfderiv_eq]
      exact hpos x (h1 x (by linarith [hle.1]) hx) hx
  have hturn : ∀ x, h x ≤ 0 → 0 < turnRate X G x := fun x hx => by
    by_cases hx1 : Θ x = 1
    · rw [turnRate_congr (hG1 x hx1)]
      exact ht x hx
    · rw [turnRate_congr (hG hx1), turnRate_ofHalfAngle ((hw hx1).mdifferentiableAt (by simp))]
      have := hwrate x hx hx1
      positivity
  have hsw : ∀ x, h x = 0 → (0 < s x ↔ 0 < w x) ∧ (s x = 0 ↔ w x = 0) := fun x hx => by
    rw [(hsu x hx).1, (hsu x hx).2]
    simp only [w]
    exact ⟨(mul_pos_iff_of_pos_left (hfac _)).symm, by simp [(hfac (h x)).ne']⟩
  have him : ∀ p : ℝ, ((ofHalfAngle p).im < 0 ↔ 0 < p) ∧ ((ofHalfAngle p).im = 0 ↔ p = 0) :=
    fun p => by
      have h2 : 0 < 1 + p ^ 2 := by positivity
      simp only [ofHalfAngle]
      rw [div_lt_iff₀ h2, zero_mul, div_eq_zero_iff, or_iff_left h2.ne']
      constructor <;> constructor <;> intro h <;> linarith
  refine ⟨G, ⟨hh, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, hG1, fun x hx => ?_,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : Θ x = 1
    · exact (hΘ x).congr_of_eventuallyEq (hG1 x hx)
    · exact (contDiff_ofHalfAngle.contMDiff.contMDiffAt.comp x (hw hx)).congr_of_eventuallyEq
        (hG hx)
  · by_cases hx : Θ x = 1
    · simp [G, hx]
    · rw [hGx hx, norm_ofHalfAngle]
  · have h2 : w x = κ * f x := by
      rw [(hwf x (by linarith)).self_of_nhds]
      simp [hρ1 (h x) (by linarith)]
    rw [hGx (hne x hx), h2]
    exact re_ofHalfAngle_neg (hκf x)
  · by_cases hx0 : h x = 0
    · obtain ⟨c, hc0, hcr⟩ := hc x hx0
      have hx1 := hne x hx0.ge
      by_cases hsx : s x = 0
      · refine ⟨X x, hturn x hx, fun _ => ?_⟩
        rw [hGx hx1, ((hsw x hx0).2.1 hsx), (him 0).2.2 rfl]
        exact hcr.trans (by rw [hsx, mul_zero, neg_zero])
      · set k : ℝ := -(ofHalfAngle (w x)).im / (c * s x)
        have hk : 0 < k := by
          rcases lt_or_gt_of_ne hsx with h2 | h2
          · refine div_pos_of_neg_of_neg ?_ (mul_neg_of_pos_of_neg hc0 h2)
            rw [neg_lt_zero]
            refine lt_of_le_of_ne (not_lt.1 fun h3 => ?_) fun h3 => ?_
            · exact h2.not_gt ((hsw x hx0).1.2 ((him _).1.1 h3))
            · exact hsx ((hsw x hx0).2.2 ((him _).2.1 h3.symm))
          · exact div_pos (neg_pos.2 ((him _).1.2 ((hsw x hx0).1.1 h2))) (mul_pos hc0 h2)
        refine ⟨k • X x, ?_, fun _ => ?_⟩
        · rw [turnRate_smul (fun _ => X x) (fun _ => k)]
          exact mul_pos hk (hturn x hx)
        · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
          refine (L.map_smul k (X x)).trans ?_
          rw [hGx hx1, show L (X x) = -(c * s x) from hcr, smul_eq_mul]
          have : c * s x ≠ 0 := mul_ne_zero hc0.ne' hsx
          simp only [k]
          field_simp
    · exact ⟨X x, hturn x hx, fun h2 => absurd h2 hx0⟩
  · by_contra hx1
    rw [hGx hx1] at hx
    exact ofHalfAngle_ne_one _ hx
  · by_cases hx : Θ x = 1
    · simp only [G, hx, if_true]
      exact iff_of_false (by norm_num) fun h2 => ofHalfAngle_ne_one _ h2.symm
    · rw [hGx hx, ofHalfAngle_eq_neg_one_iff, mul_eq_zero, or_iff_right (hfac _).ne', ← hUq,
        hUm.injective.eq_iff]
      constructor
      · intro h2
        rw [← h2, ofHalfAngle_halfAngle (hn x) hx]
      · intro h2
        rw [h2, halfAngle_ofHalfAngle]
  · rw [hGx (hne x hx.ge), (him _).1, (him _).2]
    exact hsw x hx
  · by_cases hx1 : Θ x = 1
    · exact ⟨1, one_pos, fun v => by rw [turnRate_congr (hG1 x hx1), one_mul]⟩
    · obtain ⟨k, hk, hr⟩ := hrate hx1
      refine ⟨2 * k / (1 + w x ^ 2), by positivity, fun v => ?_⟩
      rw [turnRate_congr (hG hx1), turnRate_ofHalfAngle ((hw hx1).mdifferentiableAt (by simp)),
        show rateAlong (fun _ => v) w x = rateAlong (fun _ => v) u x by
          rw [rateAlong, (hwlow x (by linarith [hle.2.2])).mfderiv_eq]; rfl, hr]
      ring

end FurtherProofs.PropertyP

end
