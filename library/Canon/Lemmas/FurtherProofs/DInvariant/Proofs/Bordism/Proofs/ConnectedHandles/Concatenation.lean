import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SmallFacts.Proofs.CriticalPoints

/-!
# Concatenation of collared heights

A bordism glued from two has an adapted Morse function whose restrictions are those of the two
pieces, squeezed into the lower and the upper half of the unit interval by a change of variable
which is a translation near both ends of the interval.  Near the seam it is the coordinate of the
bicollar, so the critical points are those of the pieces.

## Main results

* `FurtherProofs.DInvariant.BordismB.exists_halving`: the change of variable;
* `FurtherProofs.DInvariant.BordismB.exists_concatenation`: the function on the glued bordism.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus FurtherProofs.DInvariant.HandleCalculus

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

/-- An increasing change of variable which squeezes the unit interval to half its length and is a
translation near both ends. -/
theorem exists_halving : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    (∀ t ≤ (1 / 16 : ℝ), φ t = t) ∧ ∀ t, (15 / 16 : ℝ) ≤ t → φ t = t - 1 / 2 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 10, 7 / 16, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hi : ∀ s t : ℝ, IntervalIntegrable b MeasureTheory.volume s t := fun s t =>
    b.continuous.intervalIntegrable s t
  have hout : ∀ s : ℝ, s ≤ 1 / 16 ∨ 15 / 16 ≤ s → b s = 0 := fun s hs => b.zero_of_le_dist <| by
    show (7 / 16 : ℝ) ≤ dist s (1 / 2)
    rw [Real.dist_eq]
    rcases hs with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  set I := ∫ s in (0 : ℝ)..1, b s
  have hI : 3 / 5 ≤ I := by
    have h1 : (∫ s in (1 / 5 : ℝ)..(4 / 5), b s) = 3 / 5 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_]
      · simp; norm_num
      · rw [uIcc_of_le (by norm_num)] at hs
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> show _ ≤ _ <;> linarith [hs.1, hs.2]
    rw [← h1]
    exact intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      (Eventually.of_forall fun s => b.nonneg) (hi 0 1)
  set c := 1 / (2 * I)
  have hd : ∀ t, HasDerivAt (fun t => t - c * ∫ s in (0 : ℝ)..t, b s) (1 - c * b t) t := fun t =>
    (hasDerivAt_id t).sub (((b.continuous).integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul c)
  refine ⟨fun t => t - c * ∫ s in (0 : ℝ)..t, b s,
    contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · rw [funext fun t => (hd t).deriv]
    exact contDiff_const.sub (contDiff_const.mul hb)
  · rw [(hd t).deriv]
    have hc : c * b t ≤ 5 / 6 := by
      refine (mul_le_of_le_one_right (by positivity) b.le_one).trans ?_
      rw [show c = 1 / (2 * I) from rfl, div_le_iff₀ (by linarith)]
      linarith
    linarith
  · show t - c * ∫ s in (0 : ℝ)..t, b s = t
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hout s (.inl ?_)]
    · simp
    · exact hs.2.trans (max_le (by norm_num) ht)
  · have h1 : (∫ s in (1 : ℝ)..t, b s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hout s (.inr ?_)]
      · simp
      · exact (le_min (by norm_num) ht).trans hs.1
    show t - c * (∫ s in (0 : ℝ)..t, b s) = t - 1 / 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 t), h1, add_zero]
    rw [show c * I = 1 / 2 by simp only [c]; field_simp]

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- Near a point at which it is a local diffeomorphism, a map along which a function reads as a
smooth one carries critical points, their non-degeneracy and smoothness. -/
private theorem local_reading {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) Y] [IsManifold (𝓡∂ (m + 1)) ∞ Y]
    {j : Y → X.carrier} {f : X.carrier → ℝ} {g : Y → ℝ} {w : Y}
    (hj : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w)
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hfg : f ∘ j = g) :
    ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f (j w) ∧
      (IsCriticalPoint (𝓡∂ (m + 1)) f (j w) ↔ IsCriticalPoint (𝓡∂ (m + 1)) g w) ∧
      (IsNondegenerateCriticalPoint (𝓡∂ (m + 1)) g w →
        IsNondegenerateCriticalPoint (𝓡∂ (m + 1)) f (j w)) := by
  set k := hj.localInverse
  have hkw : k (j w) = w := hj.localInverse_left_inv hj.localInverse_mem_target
  have hev : f =ᶠ[𝓝 (j w)] g ∘ k := hj.localInverse_eventuallyEq_right.mono fun x hx => by
    rw [comp_apply, ← hfg, comp_apply]
    exact congrArg f hx.symm
  have hs : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f (j w) :=
    ((hkw.symm ▸ hg w : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g (k (j w))).comp (j w)
      hj.localInverse_contMDiffAt).congr_of_eventuallyEq hev
  refine ⟨hs, ?_, fun hnd => ?_⟩
  · rw [← SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff hj
      (hs.mdifferentiableAt (by simp)), hfg]
  · have h := IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt
      hj.localInverse_isLocalDiffeomorphAt (hkw.symm ▸ hnd)
    obtain ⟨hi, h2, ⟨hd, hd0⟩, hn⟩ := h
    refine ⟨hi, h2.congr_of_eventuallyEq hev, ⟨hd.congr_of_eventuallyEq hev,
      hev.mfderiv_eq.trans hd0⟩, fun u hu => hn u fun v => ?_⟩
    have hev' : f ∘ (extChartAt (𝓡∂ (m + 1)) (j w)).symm =ᶠ[
        𝓝 (extChartAt (𝓡∂ (m + 1)) (j w) (j w))]
        (g ∘ k) ∘ (extChartAt (𝓡∂ (m + 1)) (j w)).symm := by
      have hc := (continuousAt_extChartAt_symm (I := 𝓡∂ (m + 1)) (j w)).tendsto
      rw [extChartAt_to_inv] at hc
      exact hev.comp_tendsto hc
    have := hu v
    rwa [chartHessian, hev'.fderiv.fderiv_eq] at this

/-- **Concatenation.**  Adapted collared heights of two bordisms give one of their gluing, equal
to the squeezed heights on the two pieces and with just their critical points. -/
theorem exists_concatenation (h : IsGluing W₁ W₂ X j₁ j₂) {f₁ : W₁.carrier → ℝ}
    {f₂ : W₂.carrier → ℝ} {δ₁ δ₂ : ℝ}
    (hf₁ : IsAdaptedMorseFunction (𝓡∂ (m + 1)) f₁
      (W₁.inCollar '' {p | p.1.1 0 = 0}) (W₁.outCollar '' {p | p.1.1 0 = 0}))
    (hh₁ : IsCollaredHeight W₁ f₁ δ₁)
    (hf₂ : IsAdaptedMorseFunction (𝓡∂ (m + 1)) f₂
      (W₂.inCollar '' {p | p.1.1 0 = 0}) (W₂.outCollar '' {p | p.1.1 0 = 0}))
    (hh₂ : IsCollaredHeight W₂ f₂ δ₂) :
    ∃ (f : X.carrier → ℝ) (δ : ℝ) (φ : ℝ → ℝ), IsAdaptedMorseFunction (𝓡∂ (m + 1)) f
        (X.inCollar '' {p | p.1.1 0 = 0}) (X.outCollar '' {p | p.1.1 0 = 0}) ∧
      IsCollaredHeight X f δ ∧ (ContDiff ℝ ∞ φ ∧ ∀ t, 0 < deriv φ t) ∧ φ 0 = 0 ∧ φ 1 = 1 / 2 ∧
      (∀ w, f (j₁ w) = φ (f₁ w)) ∧ (∀ w, f (j₂ w) = φ (f₂ w) + 1 / 2) ∧
      ∀ x, IsCriticalPoint (𝓡∂ (m + 1)) f x ↔
        (∃ w, IsCriticalPoint (𝓡∂ (m + 1)) f₁ w ∧ j₁ w = x) ∨
          ∃ w, IsCriticalPoint (𝓡∂ (m + 1)) f₂ w ∧ j₂ w = x := by
  classical
  obtain ⟨φ, hφ, hφd, hφlo, hφhi⟩ := exists_halving
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφd
  have hφ0 : φ 0 = 0 := hφlo 0 (by norm_num)
  have hφ1 : φ 1 = 1 / 2 := by rw [hφhi 1 (by norm_num)]; norm_num
  have hcoord : ∀ {t}, 0 ≤ t → (Manifold.halfLineMk t).1 0 = t := fun ht =>
    Manifold.halfLineCoord_mk_of_nonneg ht
  have hout₁ : ∀ y, f₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = 1 := fun y => by
    rw [hh₁.outCollar _ ((hcoord le_rfl).trans_lt hh₁.pos), hcoord le_rfl, sub_zero]
  have hin₂ : ∀ y, f₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) = 0 := fun y => by
    rw [hh₂.inCollar _ ((hcoord le_rfl).trans_lt hh₂.pos), hcoord le_rfl]
  let f : X.carrier → ℝ := fun x => if hx : ∃ w, j₁ w = x then φ (f₁ hx.choose)
    else if hx : ∃ w, j₂ w = x then φ (f₂ hx.choose) + 1 / 2 else 0
  have e₁ : ∀ w, f (j₁ w) = φ (f₁ w) := fun w => by
    have hx : ∃ w', j₁ w' = j₁ w := ⟨w, rfl⟩
    simp only [f, dif_pos hx]
    rw [h.injective_left hx.choose_spec]
  have e₂ : ∀ w, f (j₂ w) = φ (f₂ w) + 1 / 2 := fun w => by
    by_cases hx : ∃ w', j₁ w' = j₂ w
    · obtain ⟨w', hw'⟩ := hx
      obtain ⟨y, hy₁, hy₂⟩ := (h.eq_iff w' w).1 hw'
      rw [← hw', e₁, hy₁, hy₂, hout₁, hin₂, hφ0, hφ1, zero_add]
    · have hx' : ∃ w', j₂ w' = j₂ w := ⟨w, rfl⟩
      simp only [f, dif_neg hx, dif_pos hx']
      rw [h.injective_right hx'.choose_spec]
  obtain ⟨ε, hε, hεin⟩ := h.exists_inCollar
  obtain ⟨ε', hε', hεout⟩ := h.exists_outCollar
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδε, hδε', hδ16⟩ : ∃ δ > 0,
      δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ ε ∧ δ ≤ ε' ∧ δ ≤ 1 / 16 :=
    ⟨min (min δ₁ δ₂) (min (min ε ε') (1 / 16)),
      lt_min (lt_min hh₁.pos hh₂.pos) (lt_min (lt_min hε hε') (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hXin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < δ →
      f (X.inCollar p) = p.1.1 0 := fun p hp => by
    rw [← hεin p (hp.trans_le hδε), e₁, hh₁.inCollar p (hp.trans_le hδ₁),
      hφlo _ (hp.le.trans hδ16)]
  have hXout : ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < δ →
      f (X.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [← hεout p (hp.trans_le hδε'), e₂, hh₂.outCollar p (hp.trans_le hδ₂),
      hφhi _ (by linarith [show p.1.1 0 ≤ 1 / 16 from hp.le.trans hδ16])]
    ring
  have hh : IsCollaredHeight X f δ := by
    refine ⟨hδ, hδ16.trans (by norm_num), hXin, hXout, fun x hx => ?_⟩
    rcases (h.range_union.ge (mem_univ x) : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [e₁]
      have hge : δ ≤ f₁ w := le_of_not_gt fun hlt => by
        obtain ⟨p, hp, hpw⟩ := hh₁.exists_inCollar (hlt.trans_le hδ₁)
        exact hx (.inl ⟨p, hp.trans_lt hlt,
          (hεin p (by rw [hp]; linarith)).symm.trans (by rw [hpw])⟩)
      exact ⟨(hφlo δ hδ16).symm.le.trans (hmono.monotone hge),
        ((hmono.monotone (hh₁.mem_unitInterval w).2).trans hφ1.le).trans (by linarith)⟩
    · rw [e₂]
      have hle : f₂ w ≤ 1 - δ := le_of_not_gt fun hlt => by
        obtain ⟨p, hp, hpw⟩ := hh₂.exists_outCollar (x := w) (by linarith)
        exact hx (.inr ⟨p, show p.1.1 0 < δ by rw [hp]; linarith,
          (hεout p (by rw [hp]; linarith)).symm.trans (by rw [hpw])⟩)
      have h0 := hmono.monotone (hh₂.mem_unitInterval w).1
      have h1 := hmono.monotone hle
      rw [hφ0] at h0
      rw [hφhi (1 - δ) (by linarith)] at h1
      exact ⟨by linarith, by linarith⟩
  -- near the seam the function is the coordinate of the bicollar
  have hseam : ∀ y, f ∘ bicollar W₁ W₂ j₁ j₂ =ᶠ[𝓝 ((0 : ℝ), y)] fun p => 1 / 2 + p.1 :=
    fun y => by
      filter_upwards [continuousAt_fst.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)] with p hp
      rw [Real.dist_eq, sub_zero, abs_lt] at hp
      simp only [comp_apply, bicollar]
      split_ifs with hs
      · rw [e₁, hh₁.outCollar _ (by rw [hcoord (by linarith)]; linarith), hcoord (by linarith),
          hφhi _ (by linarith)]
        ring
      · rw [e₂, hh₂.inCollar _ (by rw [hcoord (by linarith)]; linarith), hcoord (by linarith),
          hφlo _ (by linarith)]
        ring
  have hat : ∀ y, ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f (bicollar W₁ W₂ j₁ j₂ (0, y)) ∧
      ¬IsCriticalPoint (𝓡∂ (m + 1)) f (bicollar W₁ W₂ j₁ j₂ (0, y)) := fun y => by
    have hb := h.isLocalDiffeomorphAt_bicollar y
    set k := hb.localInverse
    have hky : k (bicollar W₁ W₂ j₁ j₂ (0, y)) = (0, y) :=
      hb.localInverse_left_inv hb.localInverse_mem_target
    have hcs : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f (bicollar W₁ W₂ j₁ j₂ (0, y)) := by
      have hlin : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × N.carrier => 1 / 2 + p.1) := contMDiff_const.add contMDiff_fst
      refine ((hlin _).comp _ hb.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      have hk : Tendsto k (𝓝 (bicollar W₁ W₂ j₁ j₂ (0, y))) (𝓝 (0, y)) := by
        have hcont := hb.localInverse_contMDiffAt.continuousAt
        rw [ContinuousAt, hky] at hcont
        exact hcont
      filter_upwards [hb.localInverse_eventuallyEq_right, hk.eventually (hseam y)] with x hx hx'
      simp only [comp_apply, id_eq] at hx hx' ⊢
      rw [hx] at hx'
      exact hx'
    refine ⟨hcs, fun hc => ?_⟩
    have hcc := (SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff hb
      (hcs.mdifferentiableAt (by simp))).2 hc
    have h0 := hcc.2
    rw [(hseam y).mfderiv_eq] at h0
    have h0' : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ)
        ((fun _ => (1 / 2 : ℝ)) + Prod.fst) ((0 : ℝ), y) = 0 := h0
    have hd := (hasMFDerivAt_const (1 / 2 : ℝ) ((0 : ℝ), y)).add
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 m) ((0 : ℝ), y))
    rw [hd.mfderiv] at h0'
    have h1 : (1 : ℝ) = 0 := (zero_add (1 : ℝ)).symm.trans (DFunLike.congr_fun h0' ((1 : ℝ), 0))
    exact one_ne_zero h1
  -- the three kinds of points
  have hcomp₁ : f ∘ j₁ = φ ∘ f₁ := funext e₁
  have hcomp₂ : f ∘ j₂ = fun w => φ (f₂ w) + 1 / 2 := funext e₂
  have hs₁ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (φ ∘ f₁) := hφ.contMDiff.comp hf₁.isMorse.1
  have hs₂ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun w => φ (f₂ w) + 1 / 2) :=
    (hφ.contMDiff.comp hf₂.isMorse.1).add contMDiff_const
  have hc₁ : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) (φ ∘ f₁) w ↔
      IsCriticalPoint (𝓡∂ (m + 1)) f₁ w := fun w =>
    isCriticalPoint_comp_of_deriv_ne_zero (hf₁.isMorse.1.mdifferentiableAt (by simp))
      (hφ.differentiable (by simp) _) (hφd _).ne'
  have hψ : ContDiff ℝ ∞ fun t => φ t + 1 / 2 := hφ.add contDiff_const
  have hψd : ∀ t, deriv (fun t => φ t + 1 / 2) t ≠ 0 := fun t => by
    rw [deriv_add_const]; exact (hφd t).ne'
  have hc₂ : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) (fun w => φ (f₂ w) + 1 / 2) w ↔
      IsCriticalPoint (𝓡∂ (m + 1)) f₂ w := fun w =>
    isCriticalPoint_comp_of_deriv_ne_zero (f := f₂) (g := fun t => φ t + 1 / 2)
      (hf₂.isMorse.1.mdifferentiableAt (by simp)) (hψ.differentiable (by simp) _) (hψd _)
  have hend₁ : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) f₁ w →
      w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun w hw he =>
    absurd (hf₁.preimage_one.symm ▸ he : w ∈ f₁ ⁻¹' {1})
      (fun e => (hf₁.criticalValue_mem_Ioo hw).2.ne e)
  have hend₂ : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) f₂ w →
      w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w hw he =>
    absurd (hf₂.preimage_zero.symm ▸ he : w ∈ f₂ ⁻¹' {0})
      (fun e => (hf₂.criticalValue_mem_Ioo hw).1.ne' e)
  have hptwise : ∀ x, ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f x ∧
      (IsCriticalPoint (𝓡∂ (m + 1)) f x → IsNondegenerateCriticalPoint (𝓡∂ (m + 1)) f x ∧
        ((∃ w, IsCriticalPoint (𝓡∂ (m + 1)) f₁ w ∧ j₁ w = x) ∨
          ∃ w, IsCriticalPoint (𝓡∂ (m + 1)) f₂ w ∧ j₂ w = x)) := by
    intro x
    rcases (h.range_union.ge (mem_univ x) : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨u, y⟩, hu, rfl⟩ := hw
        have hu' : u = Manifold.halfLineMk 0 := by
          rw [← Manifold.halfLineMk_coord u]; exact congrArg _ hu
        have hb : bicollar W₁ W₂ j₁ j₂ (0, y) = j₁ (W₁.outCollar (u, y)) := by
          simp [bicollar, hu']
        exact ⟨hb ▸ (hat y).1, fun hc => absurd (hb.symm ▸ hc) (hat y).2⟩
      · obtain ⟨h1, h2, h3⟩ := local_reading (h.isLocalDiffeomorphAt_left w hw) hs₁ hcomp₁
        refine ⟨h1, fun hc => ?_⟩
        have hw' := (hc₁ w).1 (h2.1 hc)
        exact ⟨h3 (isNondegenerateCriticalPoint_comp_of_deriv_ne_zero
          (hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hφd _).ne' (hf₁.isMorse.2 w hw')),
          .inl ⟨w, hw', rfl⟩⟩
    · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨u, y⟩, hu, rfl⟩ := hw
        have hu' : u = Manifold.halfLineMk 0 := by
          rw [← Manifold.halfLineMk_coord u]; exact congrArg _ hu
        have hb : bicollar W₁ W₂ j₁ j₂ (0, y) = j₂ (W₂.inCollar (u, y)) := by
          simp only [bicollar, neg_zero, le_refl, if_true, hu']
          exact (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
        exact ⟨hb ▸ (hat y).1, fun hc => absurd (hb.symm ▸ hc) (hat y).2⟩
      · obtain ⟨h1, h2, h3⟩ := local_reading (h.isLocalDiffeomorphAt_right w hw) hs₂ hcomp₂
        refine ⟨h1, fun hc => ?_⟩
        have hw' := (hc₂ w).1 (h2.1 hc)
        exact ⟨h3 (isNondegenerateCriticalPoint_comp_of_deriv_ne_zero (f := f₂)
          (g := fun t => φ t + 1 / 2) (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (hψd _) (hf₂.isMorse.2 w hw')), .inr ⟨w, hw', rfl⟩⟩
  have hiff : ∀ x, IsCriticalPoint (𝓡∂ (m + 1)) f x ↔
      (∃ w, IsCriticalPoint (𝓡∂ (m + 1)) f₁ w ∧ j₁ w = x) ∨
        ∃ w, IsCriticalPoint (𝓡∂ (m + 1)) f₂ w ∧ j₂ w = x := fun x => by
    refine ⟨fun hc => ((hptwise x).2 hc).2, ?_⟩
    rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (local_reading (h.isLocalDiffeomorphAt_left w (hend₁ w hw)) hs₁ hcomp₁).2.1.2
        ((hc₁ w).2 hw)
    · exact (local_reading (h.isLocalDiffeomorphAt_right w (hend₂ w hw)) hs₂ hcomp₂).2.1.2
        ((hc₂ w).2 hw)
  have hlow : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) f₁ w → f (j₁ w) ∈ Ioo (0 : ℝ) (1 / 2) :=
    fun w hw => e₁ w ▸ ⟨hφ0 ▸ hmono (hf₁.criticalValue_mem_Ioo hw).1,
      hφ1 ▸ hmono (hf₁.criticalValue_mem_Ioo hw).2⟩
  have hhigh : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) f₂ w → f (j₂ w) ∈ Ioo (1 / 2 : ℝ) 1 :=
    fun w hw => by
      rw [e₂]
      have h1 := hmono (hf₂.criticalValue_mem_Ioo hw).1
      have h2 := hmono (hf₂.criticalValue_mem_Ioo hw).2
      rw [hφ0] at h1
      rw [hφ1] at h2
      exact ⟨by linarith, by linarith⟩
  refine ⟨f, δ, φ, ⟨⟨fun x => (hptwise x).1, fun x hx => ((hptwise x).2 hx).1⟩,
    hh.mem_unitInterval, ?_, ?_, X.boundary_eq, ?_, ?_, ?_⟩, hh, ⟨hφ, hφd⟩, hφ0, hφ1, e₁, e₂, hiff⟩
  · ext x
    refine ⟨fun (hx : f x = 0) => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hh.exists_inCollar (x := x) (hx.trans_lt hδ)
      exact ⟨p, hp.trans hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hXin p (hp.trans_lt hδ)).trans hp
  · ext x
    refine ⟨fun (hx : f x = 1) => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hh.exists_outCollar (x := x) (by rw [hx]; linarith)
      exact ⟨p, hp.trans (by rw [hx, sub_self]), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rw [mem_preimage, mem_singleton_iff, hXout p (hp.trans_lt hδ), show p.1.1 0 = 0 from hp,
        sub_zero]
  · refine ((hf₁.finite_criticalPoints.image j₁).union
      (hf₂.finite_criticalPoints.image j₂)).subset fun x hx => ?_
    rcases (hiff x).1 hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    exacts [.inl ⟨w, hw, rfl⟩, .inr ⟨w, hw, rfl⟩]
  · intro x hx x' hx' he
    rcases (hiff x).1 hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
      rcases (hiff x').1 hx' with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · rw [e₁, e₁] at he
      rw [hf₁.injOn_criticalPoints hw hw' (hmono.injective he)]
    · exact absurd he ((hlow w hw).2.trans (hhigh w' hw').1).ne
    · exact absurd he.symm ((hlow w' hw').2.trans (hhigh w hw).1).ne
    · rw [e₂, e₂] at he
      rw [hf₂.injOn_criticalPoints hw hw' (hmono.injective (add_right_cancel he))]
  · intro x hx
    rcases (hiff x).1 hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨(hlow w hw).1, (hlow w hw).2.trans (by norm_num)⟩
    · exact ⟨by linarith [(hhigh w hw).1], (hhigh w hw).2⟩

end FurtherProofs.DInvariant.BordismB

end
