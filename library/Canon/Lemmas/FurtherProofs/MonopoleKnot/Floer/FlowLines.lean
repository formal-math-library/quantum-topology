/-
The flow lines of monopole Floer theory are the solutions on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.FlowLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.VonNeumann.Modular.Kernel

/-!
# Flow lines as monopoles on the cylinder

A flow line of the perturbed functional between non-degenerate monopoles, as a field on the
cylinder, solves the equations and has the two monopoles as its limits.  Up to gauge all solutions
with limits are of this kind.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFlowLine_of_hasLimit`: solutions which tend to
  pairs are flow lines.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.mem_between`: flow lines are solutions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isFlowLine`: solutions are flow lines.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq
  norm_spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

/-- Gauge transformations preserve smooth convergence. -/
theorem TendsToField.gaugeField [CompactSpace Y] {l : Filter ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x) (h : TendsToField e l z x) :
    TendsToField e l (fun t => MonopoleFloer.gaugeField he u g (z t))
      (MonopoleFloer.gaugeField he u g x) := by
  constructor
  · set c := (MonopoleFloer.gaugeField he u g 0).1
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c :=
      (isSmoothField_gaugeField hn hg (x := 0) ⟨contMDiff_const, contMDiff_const⟩).1
    have h1 (x : MonopoleFloer.Field Y) : (MonopoleFloer.gaugeField he u g x).1 = x.1 + c := by
      funext y k
      simp [MonopoleFloer.gaugeField, c, sub_eq_add_neg]
    simp only [h1]
    exact tendsSmoothly_add he (fun t => (hz t).1) (fun _ => hc) hx.1 hc h.1
      fun w ε hε => .of_forall fun t p => by simpa using hε
  · have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun y =>
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (spinorSMul (direction he u y) (g y) 1) :=
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp
        (contMDiff_spinorSMul hn hg.1 contMDiff_const)
    have h1 := tendsSmoothly_clm_apply he (fun t => (hz t).2) hx.2 hA h.2
    simpa [spinorSMul, MonopoleFloer.gaugeField, mul_sub] using h1

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A flow line is exponentially close to each path which joins its limits in a bounded time. -/
private theorem exists_norm_sub_le [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hx : IsMonopole he u q x) (hxN : IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y) (hyN : IsNondegenerate he u q (blowUp e y))
    (hz : IsFlowLine he u q x y z) {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (hwx : ∀ t ≤ -1, w t = x) (hwy : ∀ t ≥ 1, w t = y) :
    ∃ δ > 0, ∃ C, ∀ t p, ‖(z t - w t).1 p‖ ≤ C * Real.exp (-δ * |t|) ∧
      ‖(z t - w t).2 p‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, h1⟩ := hz.exists_pathNormNat_sub_le hu hu0 hq
    (hx.isMorseAt hu hu0 hq hxN) (hy.isMorseAt hu hu0 hq hyN)
  obtain ⟨C, hC⟩ := h1 3
  obtain ⟨A, hA, hA'⟩ := exists_fieldNorm_le_pathNormNat he 2
  obtain ⟨B, hB, hB'⟩ := exists_norm_le_fieldNorm he
  have hd : IsSmoothFamily fun t => z t - w t := ⟨hz.smooth.1.sub hw.1, hz.smooth.2.sub hw.2⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ (univ : Set Y)) (contMDiff_cylinderField hd).continuous.continuousOn
  have key {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {a s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
      (h : pathNormNat e 3 (fun s => z (s + a) - x) ≤ r) (p : Y) :
      ‖(z (s + a) - x).1 p‖ ≤ B * (A * r) ∧ ‖(z (s + a) - x).2 p‖ ≤ B * (A * r) := by
    have h5 : IsSmoothFamily fun s => z (s + a) - x := by
      have h6 := isSmoothFamily_comp hz.smooth (contDiff_id.add (contDiff_const (c := a)))
      exact ⟨h6.1.sub (hx.1.comp contMDiff_snd), h6.2.sub (hx.2.comp contMDiff_snd)⟩
    have h7 := mul_le_mul_of_nonneg_left
      ((hA' _ h5 s hs).trans (mul_le_mul_of_nonneg_left h hA)) hB
    have h8 := hB' _ (isSmoothField_slice h5 s) p
    exact ⟨h8.1.trans h7, h8.2.trans h7⟩
  refine ⟨δ, hδ, max (B * (A * C)) (|K| * Real.exp δ), fun t p => ?_⟩
  have h0 := Real.exp_pos (-δ * |t|)
  have h2 : B * (A * (C * Real.exp (-δ * |t|))) ≤
      max (B * (A * C)) (|K| * Real.exp δ) * Real.exp (-δ * |t|) := by
    exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  rcases le_or_gt t (-1) with ht | ht
  · have h3 := key hx.smooth (a := t - 1) (s := 1) (by simp) (r := C * Real.exp (-δ * |t|)) (by
      rw [abs_of_neg (by linarith)]
      convert (hC (-t) (by linarith)).2 using 5
      ring) p
    rw [add_sub_cancel, ← hwx t ht] at h3
    exact ⟨h3.1.trans h2, h3.2.trans h2⟩
  rcases le_or_gt 1 t with ht' | ht'
  · have h3 := key hy.smooth (a := t) (s := 0) (by simp) (r := C * Real.exp (-δ * |t|)) (by
      rw [abs_of_pos (by linarith)]
      convert (hC t (by linarith)).1 using 5
      ring) p
    rw [zero_add, ← hwy t ht'] at h3
    exact ⟨h3.1.trans h2, h3.2.trans h2⟩
  · have h5 : ‖cylinderField (fun t => z t - w t) (t, p)‖ ≤ K := hK _ ⟨⟨ht.le, ht'.le⟩, mem_univ _⟩
    have h6 : K ≤ max (B * (A * C)) (|K| * Real.exp δ) * Real.exp (-δ * |t|) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le)
      rw [mul_assoc, ← Real.exp_add]
      refine (le_abs_self K).trans (le_mul_of_one_le_right (abs_nonneg K) (Real.one_le_exp ?_))
      nlinarith [abs_le.2 ⟨ht.le, ht'.le⟩]
    exact ⟨((norm_fst_le _).trans h5).trans h6, ((norm_snd_le _).trans h5).trans h6⟩

end

namespace SliceDatum

variable (D : SliceDatum)

/-- The size of a path as a field on the cylinder. -/
theorem norm_pathEquiv_le (z : ℝ → MonopoleFloer.Field D.Slice) (p : ℝ × D.Slice) :
    ‖D.pathEquiv (0, z) p‖ ≤ ‖(z p.1).1 p.2‖ + ‖(z p.1).2 p.2‖ := by
  have h1 : ‖(D.pathEquiv (0, z) p).fst‖ ≤ ‖(z p.1).1 p.2‖ := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    have h2 (i : Fin 3) : ‖(D.pathEquiv (0, z) p).fst i.succ‖ ^ 2 ≤ (‖(z p.1).1 p.2‖ / 2) ^ 2 := by
      have h3 : (D.pathEquiv (0, z) p).fst i.succ = (z p.1).1 p.2 i / 2 := rfl
      rw [h3, norm_div, Real.norm_two]
      gcongr
      exact norm_le_pi_norm _ i
    have h4 : (D.pathEquiv (0, z) p).fst 0 = 0 := rfl
    rw [Fin.sum_univ_succ, h4]
    have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    norm_num at h5 ⊢
    nlinarith [sq_nonneg ‖(z p.1).1 p.2‖]
  have h2 : ‖(D.pathEquiv (0, z) p).snd‖ = ‖(z p.1).2 p.2‖ :=
    norm_toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
  rw [WithLp.prod_norm_eq_of_L2, h2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg (D.pathEquiv (0, z) p).fst, norm_nonneg ((z p.1).2 p.2)]

variable {D}

/-- A path converges in a direction if a field which is gauge equivalent does. -/
private theorem exists_pathLimit {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    {g : ℝ × D.Slice → ℂ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ p, ‖g p‖ = 1) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {ε : ℝ}
    (hε : ε * ε = 1)
    (h : D.HasLimit ε (D.pathEquiv.symm (gauge D.metric.cylinder g (D.pathEquiv (0, z)))) x) :
    ∃ g₀ ∈ gaugeGroup D.Slice, TendsToField D.frame (Filter.map (ε * ·) atTop) z
      (gaugeField D.isLocalFrameOn D.field g₀ x) := by
  rw [D.gauge_pathEquiv hg, Equiv.symm_apply_apply] at h
  obtain ⟨r, δ, hδ, h0, h⟩ := h
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  set G : D.Slice → ℂ := fun y => g (ε * (r + 1), y) with hG
  have hGg : G ∈ gaugeGroup D.Slice :=
    ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun y => hg1 _⟩
  have hgG (t : ℝ) (ht : r < ε * t) (y : D.Slice) : g (t, y) = G y := by
    refine eq_of_im_inv_mul_deriv_eq_zero (f := fun t => g (t, y)) (s := {t | r < ε * t})
      ((hg.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
        (by simp)).differentiableOn (fun t => hg1 _)
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))
      (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul ε) r).isPreconnected
      (fun t ht => neg_eq_zero.1 ((zero_sub _).symm.trans (congrFun (h0 t ht) y))) ht ?_
    show r < ε * (ε * (r + 1))
    rw [← mul_assoc, hε]
    linarith
  have hzs := isSmoothField_slice hz
  have hGz (t : ℝ) : IsSmoothField (gaugeField D.isLocalFrameOn D.field G (z t)) :=
    isSmoothField_gaugeField hn hGg (hzs t)
  have h1 : TendsToField D.frame (Filter.map (ε * ·) atTop)
      (fun t => gaugeField D.isLocalFrameOn D.field G (z t)) x := by
    refine (tendsToField_iff D.isLocalFrameOn hGz hx).2 fun k => tendsto_map'_iff.2 ?_
    obtain ⟨C, hC⟩ := h (k + 1)
    obtain ⟨A, hA, hA'⟩ := exists_fieldNorm_le_pathNormNat D.isLocalFrameOn k
    have h2 : Tendsto (fun s => A * (C * Real.exp (-δ * s))) atTop (𝓝 (A * (C * 0))) :=
      ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).const_mul A
    rw [mul_zero, mul_zero] at h2
    refine squeeze_zero' (.of_forall fun t => Real.sqrt_nonneg _) ?_ h2
    filter_upwards [eventually_gt_atTop r] with s hs
    have h3 : IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field
        (fun y => g (ε * (s + t), y)) (z (ε * (s + t))) - x := by
      have h4 := isSmoothFamily_comp (isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field
        D.field_ne_zero hz (G := fun t y => g (t, y)) hg fun t y => hg1 _)
          ((contDiff_const (c := ε)).mul ((contDiff_const (c := s)).add contDiff_id))
      exact ⟨h4.1.sub (hx.1.comp contMDiff_snd), h4.2.sub (hx.2.comp contMDiff_snd)⟩
    have h4 := (hA' _ h3 0 (by simp)).trans (mul_le_mul_of_nonneg_left (hC s hs) hA)
    have h6 : (fun y => g (ε * s, y)) = G := funext (hgG _ (by rwa [← mul_assoc, hε, one_mul]))
    rwa [add_zero, h6] at h4
  refine ⟨_, inv_mem_gaugeGroup hGg, ?_⟩
  have h2 := h1.gaugeField hn (inv_mem_gaugeGroup hGg) hGz hx
  simpa only [gaugeField_inv_gaugeField D.field_ne_zero hGg] using h2

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {C : Λ → (ℝ × D.Slice → PairSpace) → Φ} {l : Λ}

/-- The limits of a pair on the cylinder do not depend on where an end begins. -/
theorem hasLimit_of_translate {v : ℝ × D.Slice → PairSpace} {σ a : ℝ} (hσ : σ * σ = 1)
    {x : MonopoleFloer.Field D.Slice}
    (h : D.HasLimit σ (D.pathEquiv.symm fun p => v (translate D.Slice a p)) x) :
    D.HasLimit σ (D.pathEquiv.symm v) x :=
  h.shift hσ (R := 0) (a := -a) fun t _ => by
    rw [D.pathEquiv_symm_translate]
    simp

/-- **Solutions on the cylinder with limits are flow lines** up to gauge. -/
theorem exists_isFlowLine_of_hasLimit {v w : ℝ × D.Slice → PairSpace}
    (hv : D.spinc.theory.IsField v) (h : ((D.family Λ).problem C).equation (l, v) = 0)
    (hvw : IsGaugeEquivalent D.metric.cylinder v w) {x y : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) (hy : IsSmoothField y) (hwx : D.HasLimit (-1) (D.pathEquiv.symm w) x)
    (hwy : D.HasLimit 1 (D.pathEquiv.symm w) y) :
    ∃ g ∈ gaugeGroup D.Slice, ∃ g' ∈ gaugeGroup D.Slice, ∃ z,
      IsFlowLine D.isLocalFrameOn D.field D.perturbation (gaugeField D.isLocalFrameOn D.field g x)
        (gaugeField D.isLocalFrameOn D.field g' y) z ∧
          IsGaugeEquivalent D.metric.cylinder v (D.pathEquiv (0, z)) := by
  obtain ⟨z, hz, hvz⟩ := D.exists_isGaugeEquivalent_pathEquiv hv.1
  obtain ⟨g, hg, hg1, rfl⟩ := (equivalence_isGaugeEquivalent _).trans
    ((equivalence_isGaugeEquivalent _).symm hvz) hvw
  obtain ⟨g₁, hg₁, hz₁⟩ := exists_pathLimit hz hg hg1 hx (by norm_num) hwx
  obtain ⟨g₂, hg₂, hz₂⟩ := exists_pathLimit hz hg hg1 hy (by norm_num) hwy
  -- the path solves the equation
  have heq : ((D.family Λ).problem C).equation (l, D.pathEquiv (0, z)) = D.pathEquiv (0, 0) := by
    obtain ⟨g, hg, hg1, h2⟩ := hvz
    have h3 : D.pathEquiv (0, 0) = 0 := by
      funext p
      have h4 := toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 0 0 0 p
      rw [add_zero, add_zero] at h4
      exact left_eq_add.1 h4
    rw [h3, ← h2]
    funext p
    refine (congrArg₂ (· + ·) (theory_equation_gauge _ hg hg1 hv.1 p)
      ((D.family Λ).term_gauge hg hg1 hv.1 l p)).trans ((map_add _ _ _).symm.trans ?_)
    exact (congrArg _ (congrFun h p)).trans (map_zero _)
  rw [D.equation_pathEquiv C l (c := 0)
    (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2))] at heq
  have hflow (t : ℝ) :
      timeDeriv 1 z t = -gradient D.isLocalFrameOn D.field D.perturbation (z t) := by
    have h2 := congrFun (Prod.ext_iff.1 (D.pathEquiv.injective heq)).2 t
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h2)
    exact (add_zero _).symm.trans (congrArg (_ + ·) orbitDirection_zero.symm)
  exact ⟨g₁, hg₁, g₂, hg₂, z, ⟨hz, hflow, by simpa using hz₁, by simpa using hz₂⟩, hvz⟩

namespace IsRegular

variable (hD : D.IsRegular) {a b : D.CriticalClass}
include hD

/-- **Flow lines are solutions on the cylinder.** -/
theorem mem_between {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    D.spinc.theory.IsField (D.pathEquiv (0, z)) ∧
      ((D.family Λ).problem C).equation (l, D.pathEquiv (0, z)) = 0 ∧
        D.pathEquiv (0, z) ∈ D.cylinder.between (fun _ => a) fun _ => b := by
  have hxM := hx.isMonopole
  have hyM := hy.isMonopole
  have hxs := hxM.smooth
  have hys := hyM.smooth
  set β : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2) with hβ
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2)
  set w : ℝ → MonopoleFloer.Field D.Slice := fun t => (1 - β t) • x + β t • y with hw
  have hws : IsSmoothFamily w := by
    have h1 := hβs.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ)
      (N := D.Slice) (n := ∞))
    exact ⟨((contMDiff_const.sub h1).smul (hxs.1.comp contMDiff_snd)).add
      (h1.smul (hys.1.comp contMDiff_snd)), ((contMDiff_const.sub h1).smul
        (hxs.2.comp contMDiff_snd)).add (h1.smul (hys.2.comp contMDiff_snd))⟩
  have hwx (t : ℝ) (ht : t ≤ -1) : w t = x := by
    simp only [hw, hβ, Real.smoothTransition.zero_of_nonpos (show (t + 1) / 2 ≤ 0 by linarith)]
    simp
  have hwy (t : ℝ) (ht : t ≥ 1) : w t = y := by
    simp only [hw, hβ, Real.smoothTransition.one_of_one_le (show 1 ≤ (t + 1) / 2 by linarith)]
    simp
  obtain ⟨δ, hδ, B, hB⟩ := exists_norm_sub_le D.contMDiff_field D.field_ne_zero D.isTame hxM
    (hD.isNondegenerate hxM).2 hyM (hD.isNondegenerate hyM).2 hz hws hwx hwy
  have hzs : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z)) :=
    (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2
      (contMDiff_const.prodMk_space (hz.smooth.1.prodMk_space hz.smooth.2))
  have hws' : D.spinc.pairs.IsSmooth (D.pathEquiv (0, w)) :=
    (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2
      (contMDiff_const.prodMk_space (hws.1.prodMk_space hws.2))
  have hzw (p : ℝ × D.Slice) : ‖D.pathEquiv (0, z) p - D.pathEquiv (0, w) p‖ ≤
      2 * B * Real.exp (-δ * |p.1|) := by
    have h1 := toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 0
      (fun t => z t - w t) w p
    have h2 : D.pathEquiv (0, z) p - D.pathEquiv (0, w) p =
        D.pathEquiv (0, fun t => z t - w t) p := by
      refine sub_eq_iff_eq_add.2 (Eq.trans ?_ h1)
      rw [add_zero, show (fun t => z t - w t) + w = z from sub_add_cancel z w]
      rfl
    rw [h2]
    have h3 := hB p.1 p.2
    exact (D.norm_pathEquiv_le _ p).trans ((add_le_add h3.1 h3.2).trans_eq (by ring))
  obtain ⟨K, hK⟩ : ∃ K, ∀ p, ‖D.pathEquiv (0, w) p‖ ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Icc (-1 : ℝ) 1 ×ˢ (univ : Set D.Slice))
        (contMDiff_cylinderField hws).continuous.continuousOn
    have h1 (t : ℝ) (p : D.Slice) : ‖cylinderField w (t, p)‖ ≤ K := by
      have h2 : ∃ s ∈ Icc (-1 : ℝ) 1, w t = w s := by
        rcases le_or_gt t (-1) with h | h
        · exact ⟨-1, by norm_num, by rw [hwx t h, hwx _ le_rfl]⟩
        rcases le_or_gt 1 t with h' | h'
        · exact ⟨1, by norm_num, by rw [hwy t h', hwy _ le_rfl]⟩
        · exact ⟨t, ⟨h.le, h'.le⟩, rfl⟩
      obtain ⟨s, hs, h3⟩ := h2
      have h4 : cylinderField w (t, p) = cylinderField w (s, p) := by simp only [cylinderField, h3]
      exact h4 ▸ hK (s, p) ⟨hs, mem_univ p⟩
    refine ⟨K + K, fun p => (D.norm_pathEquiv_le w p).trans (add_le_add ?_ ?_)⟩
    exacts [(norm_fst_le _).trans (h1 p.1 p.2), (norm_snd_le _).trans (h1 p.1 p.2)]
  have hb (p : ℝ × D.Slice) : ‖D.pathEquiv (0, z) p - D.pathEquiv (0, w) p‖ ≤ |2 * B| :=
    (hzw p).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2
        (by nlinarith [abs_nonneg p.1]))))
  refine ⟨⟨hzs, |2 * B| + K, fun p => ?_⟩, ?_, D.pathEquiv (0, w), D.pathEquiv (0, z), 0, hws',
    (equivalence_isGaugeEquivalent _).refl _, ⟨?_, _, hb⟩, ?_⟩
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (hb p) (hK p))
  · rw [D.equation_pathEquiv C l (c := 0)
      (contMDiff_const.prodMk_space (hz.smooth.1.prodMk_space hz.smooth.2))]
    funext p
    refine norm_le_zero_iff.1 ((D.norm_pathEquiv_le _ p).trans_eq ?_)
    rw [hz.flow, neg_add_cancel, zero_add, Pi.zero_apply, orbitDirection_zero]
    simp
  · have hm := hzs.stronglyMeasurable.sub hws'.stronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
    have : IsFiniteMeasure D.metric.volume :=
      SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
    have : SecondCountableTopology D.Slice :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
    have h1 : Integrable (fun p : ℝ × D.Slice => (2 * B) ^ 2 * Real.exp (-(2 * δ) * |p.1|))
        D.metric.cylinder.volume := by
      rw [MetricFrame.volume_cylinder]
      exact ((TomitaTakesaki.integrable_exp_neg_abs (mul_pos two_pos hδ)).comp_fst _).const_mul _
    refine h1.mono' (hm.norm.measurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hzw p) 2
    rw [mul_pow, ← Real.exp_nat_mul] at h2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine h2.trans_eq ?_
    congr 2
    push_cast
    ring
  · rintro (k | k)
    · refine ⟨x, hx, fun t ht => ?_⟩
      show (D.pathEquiv.symm fun p => D.pathEquiv (0, w) (translate D.Slice (-1) p)).1 t = 0 ∧
        (D.pathEquiv.symm fun p => D.pathEquiv (0, w) (translate D.Slice (-1) p)).2 t = x
      rw [D.pathEquiv_symm_translate, Equiv.symm_apply_apply]
      exact ⟨rfl, hwx _ (by simpa using ht.le)⟩
    · refine ⟨y, hy, fun t ht => ?_⟩
      show (D.pathEquiv.symm fun p => D.pathEquiv (0, w) (translate D.Slice 1 p)).1 t = 0 ∧
        (D.pathEquiv.symm fun p => D.pathEquiv (0, w) (translate D.Slice 1 p)).2 t = y
      rw [D.pathEquiv_symm_translate, Equiv.symm_apply_apply]
      exact ⟨rfl, hwy _ (by simpa using ht.le)⟩

/-- **Solutions on the cylinder are flow lines.** -/
theorem exists_isFlowLine {v : ℝ × D.Slice → PairSpace} (hv : D.spinc.theory.IsField v)
    (h : ((D.family Λ).problem C).equation (l, v) = 0)
    (hv' : v ∈ D.cylinder.between (fun _ => a) fun _ => b) : ∃ x y z,
      a.IsRepresentedBy x ∧ b.IsRepresentedBy y ∧
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z ∧
          IsGaugeEquivalent D.metric.cylinder v (D.pathEquiv (0, z)) := by
  obtain ⟨R, hR⟩ := D.isAdapted_family (Λ := Λ)
  have h1 (p : ℝ × D.Slice) : D.spinc.equation v p + (D.family Λ).term l v p = 0 :=
    (congrArg (· + _) (D.spinc.theory_equation_eq hv.1 (.of_forall fun _ => rfl)).symm).trans
      (congrFun h p)
  obtain ⟨w, hvw, r, δ, hδ, hw⟩ := exists_isAsymptotic_of_mem_withLimits D.cylinder.isEndSystem
    (fun k => by rcases k with k | k <;> exact hD) hv.1 hv' (R := R) fun k t y ht =>
      (congrArg (_ + ·) (hR k l v t y ht).symm).trans (h1 _)
  obtain ⟨x, hx, hwx⟩ := hw (.inl ())
  obtain ⟨y, hy, hwy⟩ := hw (.inr ())
  obtain ⟨g, hg, g', hg', z, hz, hvz⟩ := exists_isFlowLine_of_hasLimit hv h hvw
    hx.isMonopole.smooth hy.isMonopole.smooth
    (hasLimit_of_translate (a := -1) (by norm_num) ⟨r, δ, hδ, hwx.time_eq_zero, hwx.pathNorm_le⟩)
    (hasLimit_of_translate (a := 1) (by norm_num) ⟨r, δ, hδ, hwy.time_eq_zero, hwy.pathNorm_le⟩)
  exact ⟨_, _, z, hx.gaugeField hg, hy.gaugeField hg', hz, hvz⟩

end SliceDatum.IsRegular

end FurtherProofs.MonopoleKnot
