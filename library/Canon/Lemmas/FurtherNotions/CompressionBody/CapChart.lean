/-
A chart of a collar of the top over the disc that caps off a circle with a handle.
-/
import Canon.Lemmas.FurtherNotions.CompressionBody.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Caps

After a handle has been attached along a circle in the top of a product, the top is the surface cut
along the circle with the two sides capped off by discs.  A punctured disc in the surface that ends
in one side of the circle is filled by a cap, and the product over it becomes, away from the
bottom, a product over the disc.

## Main results

* `FurtherNotions.IsHandleAttachment.exists_capChart`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

/-- The level whose odds are those of the level `t` divided by `m`. -/
private def tilt (m : ℝ) (t : I) : I := projIcc 0 1 zero_le_one (t / (t + m * (1 - t)))

private theorem tilt_den_pos {m : ℝ} (hm : 0 < m) {t : I} (ht : t ≠ 0) :
    0 < (t : ℝ) + m * (1 - t) := by
  have h0 : 0 < (t : ℝ) := t.2.1.lt_of_ne fun h => ht (Subtype.ext h.symm)
  have := mul_nonneg hm.le (sub_nonneg.2 t.2.2)
  linarith

private theorem coe_tilt {m : ℝ} (hm : 0 < m) {t : I} (ht : t ≠ 0) :
    (tilt m t : ℝ) = t / (t + m * (1 - t)) := by
  have hd := tilt_den_pos hm ht
  refine congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨div_nonneg t.2.1 hd.le, (div_le_one hd).2 ?_⟩)
  linarith [mul_nonneg hm.le (sub_nonneg.2 t.2.2)]

private theorem tilt_ne_zero {m : ℝ} (hm : 0 < m) {t : I} (ht : t ≠ 0) : tilt m t ≠ 0 := fun h => by
  have h1 : (tilt m t : ℝ) = 0 := congrArg Subtype.val h
  rw [coe_tilt hm ht, div_eq_zero_iff, or_iff_left (tilt_den_pos hm ht).ne'] at h1
  exact ht (Subtype.ext h1)

private theorem tilt_inv_tilt {m : ℝ} (hm : 0 < m) {t : I} (ht : t ≠ 0) :
    tilt m⁻¹ (tilt m t) = t := by
  have hd := tilt_den_pos hm ht
  have h0 : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
  refine Subtype.ext ?_
  rw [coe_tilt (inv_pos.2 hm) (tilt_ne_zero hm ht), coe_tilt hm ht]
  have h1 : (t : ℝ) / (t + m * (1 - t)) + m⁻¹ * (1 - t / (t + m * (1 - t))) =
      1 / (t + m * (1 - t)) := by
    field_simp
    ring
  rw [h1]
  field_simp

private theorem tilt_one (t : I) : tilt 1 t = t := by
  rw [tilt, show (t : ℝ) + 1 * (1 - t) = 1 by ring, div_one, projIcc_val]

/-- The scale by which the levels are tilted: the square of half the distance from the centre near
it, and one away from it. -/
private def capScale (z : ℂ) : ℝ :=
  (1 - Real.smoothTransition (16 * ‖z‖ ^ 2 - 1)) * (‖z‖ ^ 2 / 4) +
    Real.smoothTransition (16 * ‖z‖ ^ 2 - 1)

private theorem contDiff_capScale : ContDiff ℝ ∞ capScale := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := contDiff_id.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (16 * ‖z‖ ^ 2 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul h1).sub contDiff_const)
  exact ((contDiff_const.sub h2).mul (h1.div_const 4)).add h2

private theorem capScale_pos {z : ℂ} (hz : z ≠ 0) : 0 < capScale z := by
  have h0 : 0 < ‖z‖ ^ 2 / 4 := by have := norm_pos_iff.2 hz; positivity
  have h1 := Real.smoothTransition.nonneg (16 * ‖z‖ ^ 2 - 1)
  have h2 := Real.smoothTransition.le_one (16 * ‖z‖ ^ 2 - 1)
  unfold capScale
  rcases h1.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have := mul_nonneg (sub_nonneg.2 h2) h0.le
    linarith

private theorem capScale_of_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : capScale z = ‖z‖ ^ 2 / 4 := by
  have : 16 * ‖z‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg z]
  rw [capScale, Real.smoothTransition.zero_of_nonpos this]
  ring

private theorem capScale_of_ge {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : capScale z = 1 := by
  have : 1 ≤ 16 * ‖z‖ ^ 2 - 1 := by nlinarith [norm_nonneg z]
  rw [capScale, Real.smoothTransition.one_of_one_le this]
  ring

/-- The interval coordinate is smooth. -/
private theorem contMDiffAt_coe_snd (p : ℂ × I) :
    ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × I => (p.2 : ℝ)) p :=
  (contMDiff_subtypeVal_Icc _).comp p contMDiffAt_snd

/-- Tilted levels depend smoothly on the point. -/
private theorem contMDiffAt_tilt {f : ℂ → ℝ} {p : ℂ × I} (hf : ContDiffAt ℝ ∞ f p.1)
    (h : ∀ᶠ z in 𝓝 p.1, 0 < f z) (hp : p.2 ≠ 0) :
    ContMDiffAt productModel productModel ∞ (fun p : ℂ × I => (p.1, tilt (f p.1) p.2)) p := by
  refine contMDiffAt_fst.prodMk (contMDiffAt_unitInterval ?_)
  have hg : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => y.2 / (y.2 + y.1 * (1 - y.2))) (f p.1, (p.2 : ℝ)) :=
    contDiffAt_snd.div (by fun_prop) (tilt_den_pos h.self_of_nhds hp).ne'
  have hc : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞
      (fun p : ℂ × I => (p.2 : ℝ) / (p.2 + f p.1 * (1 - p.2))) p :=
    ContMDiffAt.comp (g := fun y : ℝ × ℝ => y.2 / (y.2 + y.1 * (1 - y.2))) p hg.contMDiffAt
      ((hf.contMDiffAt.comp p contMDiffAt_fst).prodMk_space (contMDiffAt_coe_snd p))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto p).eventually h,
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp] with r hr hr'
  exact coe_tilt hr hr'

/-- Tilting the levels is a local diffeomorphism off the centre and the bottom. -/
private theorem isLocalDiffeomorphAt_tilt {p : ℂ × I} (hp : p.1 ≠ 0) (hp' : p.2 ≠ 0) :
    IsLocalDiffeomorphAt productModel productModel ∞
      (fun p : ℂ × I => (p.1, tilt (capScale p.1) p.2)) p := by
  have hO : IsOpen {p : ℂ × I | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  have hev : ∀ {z : ℂ}, z ≠ 0 → ∀ᶠ w in 𝓝 z, 0 < capScale w := fun hz =>
    eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => capScale_pos hw
  refine isLocalDiffeomorphAt_of_invOn
    (g := fun p : ℂ × I => (p.1, tilt (capScale p.1)⁻¹ p.2)) hO hO
    (fun r hr => (contMDiffAt_tilt contDiff_capScale.contDiffAt (hev hr.1) hr.2).contMDiffWithinAt)
    (fun r hr => (contMDiffAt_tilt (contDiff_capScale.contDiffAt.inv (capScale_pos hr.1).ne')
      ((hev hr.1).mono fun w hw => inv_pos.2 hw) hr.2).contMDiffWithinAt)
    (fun r hr => ⟨hr.1, tilt_ne_zero (capScale_pos hr.1) hr.2⟩)
    (fun r hr => ⟨hr.1, tilt_ne_zero (inv_pos.2 (capScale_pos hr.1)) hr.2⟩)
    ⟨fun r hr => Prod.ext rfl (tilt_inv_tilt (capScale_pos hr.1) hr.2), fun r hr => Prod.ext rfl ?_⟩
    ⟨hp, hp'⟩
  have := tilt_inv_tilt (inv_pos.2 (capScale_pos hr.1)) hr.2
  rwa [inv_inv] at this

/-- The level in a handle at which a level over the centre of its cap is. -/
private def capHeight (t : I) : I :=
  ⟨(1 + √t) / 2, by positivity, by
    have := Real.sqrt_le_one.2 t.2.2
    linarith⟩

/-- The product over a disc in the coordinates of the handle. -/
private def capCoord (p : ℂ × I) : ℂ × I := (((√(p.2 : ℝ))⁻¹ : ℝ) * p.1, capHeight p.2)

private def capCoordInv (q : ℂ × I) : ℂ × I :=
  (((2 * q.2 - 1 : ℝ) : ℂ) * q.1, ⟨(2 * q.2 - 1) ^ 2, sq_nonneg _, by
    nlinarith [mul_nonneg q.2.2.1 (sub_nonneg.2 q.2.2.2)]⟩)

private theorem isLocalDiffeomorphAt_capCoord {p : ℂ × I} (hp : p.2 ≠ 0) :
    IsLocalDiffeomorphAt productModel productModel ∞ capCoord p := by
  have hpos : ∀ {t : I}, t ≠ 0 → 0 < √(t : ℝ) := fun {t} ht =>
    Real.sqrt_pos.2 (t.2.1.lt_of_ne fun h => ht (Subtype.ext h.symm))
  refine isLocalDiffeomorphAt_of_invOn (g := capCoordInv) (U := {p | p.2 ≠ 0})
    (V := {q | 1 / 2 < (q.2 : ℝ)}) (isOpen_ne_fun continuous_snd continuous_const)
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_)
    ⟨fun r hr => ?_, fun r hr => ?_⟩ hp
  · have hs : ContDiffAt ℝ ∞ (fun t : ℝ => √t) r.2 :=
      contDiffAt_id.sqrt (Real.sqrt_pos.1 (hpos hr)).ne'
    have hs' : ContMDiffAt productModel 𝓘(ℝ, ℝ) ∞ (fun p : ℂ × I => √(p.2 : ℝ)) r :=
      hs.contMDiffAt.comp r (contMDiffAt_coe_snd r)
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ (contMDiffAt_unitInterval ?_))
    · have hg : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => ((y.1⁻¹ : ℝ) : ℂ) * y.2) (√(r.2 : ℝ), r.1) :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.inv (hpos hr).ne')).mul
          contDiffAt_snd
      exact ContMDiffAt.comp (g := fun y : ℝ × ℂ => ((y.1⁻¹ : ℝ) : ℂ) * y.2) r hg.contMDiffAt
        (hs'.prodMk_space contMDiffAt_fst)
    · have hg : ContDiff ℝ ∞ fun y : ℝ => (1 + y) / 2 := by fun_prop
      exact (hg.contMDiff _).comp r hs'
  · refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ (contMDiffAt_unitInterval ?_))
    · have hg : ContDiff ℝ ∞ fun y : ℝ × ℂ => ((2 * y.1 - 1 : ℝ) : ℂ) * y.2 :=
        (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
          contDiff_snd
      exact ContMDiffAt.comp (g := fun y : ℝ × ℂ => ((2 * y.1 - 1 : ℝ) : ℂ) * y.2) r
        (hg.contMDiff _) ((contMDiffAt_coe_snd r).prodMk_space contMDiffAt_fst)
    · have hg : ContDiff ℝ ∞ fun y : ℝ => (2 * y - 1) ^ 2 := by fun_prop
      exact (hg.contMDiff _).comp r (contMDiffAt_coe_snd r)
  · show 1 / 2 < (1 + √(r.2 : ℝ)) / 2
    linarith [hpos hr]
  · intro h
    have h1 : (2 * (r.2 : ℝ) - 1) ^ 2 = 0 := congrArg Subtype.val h
    have h2 : 1 / 2 < (r.2 : ℝ) := hr
    nlinarith
  · have h0 := hpos hr
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show ((2 * ((1 + √(r.2 : ℝ)) / 2) - 1 : ℝ) : ℂ) * (((√(r.2 : ℝ))⁻¹ : ℝ) * r.1) = r.1
      rw [← mul_assoc, ← Complex.ofReal_mul,
        show (2 * ((1 + √(r.2 : ℝ)) / 2) - 1) = √(r.2 : ℝ) by ring, mul_inv_cancel₀ h0.ne',
        Complex.ofReal_one, one_mul]
    · show (2 * ((1 + √(r.2 : ℝ)) / 2) - 1) ^ 2 = (r.2 : ℝ)
      rw [show (2 * ((1 + √(r.2 : ℝ)) / 2) - 1) = √(r.2 : ℝ) by ring, Real.sq_sqrt r.2.2.1]
  · have h0 : 0 < 2 * (r.2 : ℝ) - 1 := by linarith [show 1 / 2 < (r.2 : ℝ) from hr]
    have h1 : √((2 * (r.2 : ℝ) - 1) ^ 2) = 2 * r.2 - 1 := Real.sqrt_sq h0.le
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show ((√((2 * (r.2 : ℝ) - 1) ^ 2))⁻¹ : ℝ) * (((2 * r.2 - 1 : ℝ) : ℂ) * r.1) = r.1
      rw [h1, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h0.ne', Complex.ofReal_one,
        one_mul]
    · show (1 + √((2 * (r.2 : ℝ) - 1) ^ 2)) / 2 = (r.2 : ℝ)
      rw [h1]
      ring

/-- In polar coordinates the coordinates of a cap are the tilted levels. -/
private theorem polarCorner_capCoord {p : ℂ × I} (hp : p.1 ≠ 0) (hp' : p.2 ≠ 0) :
    polarCorner (capCoord p) = ((PlanarDomain.dir p.1, ‖p.1‖), tilt (‖p.1‖ ^ 2 / 4) p.2) := by
  have ht : 0 < (p.2 : ℝ) := p.2.2.1.lt_of_ne fun h => hp' (Subtype.ext h.symm)
  have h0 : 0 < √(p.2 : ℝ) := Real.sqrt_pos.2 ht
  have hz : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  have hn : ‖(capCoord p).1‖ = (√(p.2 : ℝ))⁻¹ * ‖p.1‖ := by
    rw [show (capCoord p).1 = ((√(p.2 : ℝ))⁻¹ : ℝ) * p.1 from rfl, norm_mul,
      Complex.norm_of_nonneg (inv_pos.2 h0).le]
  have hs : ((capCoord p).2 : ℝ) = (1 + √(p.2 : ℝ)) / 2 := rfl
  refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
  · show PlanarDomain.dir (((√(p.2 : ℝ))⁻¹ : ℝ) * p.1) = PlanarDomain.dir p.1
    conv_lhs => rw [← PlanarDomain.norm_mul_dir hp, ← mul_assoc, ← Complex.ofReal_mul]
    exact PlanarDomain.dir_mul_coe (mul_pos (inv_pos.2 h0) hz) _
  · show ‖(capCoord p).1‖ * (2 * (capCoord p).2 - 1) = ‖p.1‖
    rw [hn, hs]
    field_simp
    ring
  · have hm : 0 < ‖p.1‖ ^ 2 / 4 := by positivity
    rw [coe_tilt hm hp']
    show (1 + ‖(capCoord p).1‖ ^ 2 * ((capCoord p).2 * (1 - (capCoord p).2)))⁻¹ = _
    have h1 : ‖(capCoord p).1‖ ^ 2 * (((capCoord p).2 : ℝ) * (1 - (capCoord p).2)) =
        ‖p.1‖ ^ 2 / 4 * (1 - p.2) / p.2 := by
      rw [hn, hs, mul_pow, inv_pow, Real.sq_sqrt ht.le, show (1 + √(p.2 : ℝ)) / 2 *
        (1 - (1 + √(p.2 : ℝ)) / 2) = (1 - √(p.2 : ℝ) ^ 2) / 4 by ring, Real.sq_sqrt ht.le]
      field_simp
    rw [h1]
    field_simp

variable {X M : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) M] {ι : Type*}

/-- **The product over a capped side of a circle.** -/
theorem IsHandleAttachment.exists_capChart {K : Set (X × I)} {q : ι → ℂ × I → X × I}
    {j : X × I → M} {h : ι → ℂ × I → M} (A : IsHandleAttachment K q j h) {i : ι}
    {e : Circle × ℝ → X} (hq : q i = attachingMap e) {V : Set ℂ} {Q : ℂ → X}
    (hQ : ∀ z ∈ V, z ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q z) (hQi : InjOn Q (V \ {0}))
    (hQK : ∀ z ∈ V, z ≠ 0 → ∀ t, (Q z, t) ∉ K) {ε : ℝ} (hε : 0 < ε)
    (hQe : ∀ (u : Circle) (r : ℝ), 0 < r → r < ε → Q (r * u) = e (u, r)) :
    ∃ E : ℂ × I → M,
      (∀ p : ℂ × I, p.1 ∈ V → p.2 ≠ 0 → IsLocalDiffeomorphAt productModel productModel ∞ E p) ∧
      InjOn E {p | p.1 ∈ V ∧ p.2 ≠ 0} ∧
      (∀ z ∈ V, z ≠ 0 → ∀ t : I, t ≠ 0 → ∃ t' : I, t' ≠ 0 ∧ E (z, t) = j (Q z, t')) ∧
      (∀ t : I, t ≠ 0 → ∃ s : I, E (0, t) = h i (0, s)) ∧
      ∀ z ∈ V, 1 / 2 ≤ ‖z‖ → ∀ t : I, E (z, t) = j (Q z, t) := by
  classical
  let E : ℂ × I → M := fun p =>
    if p.1 = 0 then h i (0, capHeight p.2) else j (Q p.1, tilt (capScale p.1) p.2)
  have hE0 : ∀ t, E (0, t) = h i (0, capHeight t) := fun t => if_pos rfl
  have hE : ∀ {z}, z ≠ 0 → ∀ t, E (z, t) = j (Q z, tilt (capScale z) t) := fun hz t => if_neg hz
  refine ⟨E, fun p hpV hp => ?_, fun p hp r hr hpr => ?_, fun z _ hz t ht =>
    ⟨_, tilt_ne_zero (capScale_pos hz) ht, hE hz t⟩, fun t _ => ⟨_, hE0 t⟩, fun z _ hz t => ?_⟩
  · by_cases h0 : p.1 = 0
    · obtain ⟨z, t⟩ := p
      obtain rfl : z = 0 := h0
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorphAt_capCoord hp).comp productModel M (A.isLocalDiffeomorph i _)) ?_
      have hn : ∀ᶠ r in 𝓝 ((0 : ℂ), t), ‖r.1‖ < min ε (1 / 4) :=
        (continuous_fst.norm.tendsto _).eventually (gt_mem_nhds (by simpa using hε))
      filter_upwards [hn, (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp] with r hr hr'
      obtain ⟨z, s⟩ := r
      by_cases hz : z = 0
      · subst hz
        rw [hE0, comp_apply]
        refine congrArg (h i) (Prod.ext ?_ rfl)
        exact mul_zero _
      · have hs : 0 < √(s : ℝ) :=
          Real.sqrt_pos.2 (s.2.1.lt_of_ne fun h => hr' (Subtype.ext h.symm))
        have hc : (capCoord (z, s)).1 ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hs.ne')) hz
        have hQz : Q z = e (PlanarDomain.dir z, ‖z‖) := by
          rw [← hQe _ _ (norm_pos_iff.2 hz) (hr.trans_le (min_le_left _ _)),
            PlanarDomain.norm_mul_dir hz]
        rw [hE hz, comp_apply, A.apply_eq i _ hc, hq, hQz,
          capScale_of_le (hr.trans_le (min_le_right _ _)).le]
        exact congrArg (fun r => j (Prod.map e id r)) (polarCorner_capCoord hz hr')
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (((isLocalDiffeomorphAt_tilt h0 hp).comp productModel (X × I) ((hQ p.1 hpV h0).prodMap
          ((Diffeomorph.refl (𝓡∂ 1) I ∞).isLocalDiffeomorph _))).comp productModel M
            (A.isLocalDiffeomorphAt _ (hQK p.1 hpV h0 _))) ?_
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds h0] with r hr
      exact (hE hr r.2).symm
  · obtain ⟨z, t⟩ := p
    obtain ⟨w, s⟩ := r
    by_cases hz : z = 0 <;> by_cases hw : w = 0
    · subst hz hw
      rw [hE0, hE0] at hpr
      have h1 : (1 + √(t : ℝ)) / 2 = (1 + √(s : ℝ)) / 2 :=
        congrArg Subtype.val (A.injective i i _ _ hpr).2
      exact Prod.ext rfl (Subtype.ext ((Real.sqrt_inj t.2.1 s.2.1).1 (by linarith)))
    · subst hz
      rw [hE0, hE hw] at hpr
      exact absurd hpr.symm (A.apply_ne i _ _ (hQK w hr.1 hw _))
    · subst hw
      rw [hE0, hE hz] at hpr
      exact absurd hpr (A.apply_ne i _ _ (hQK z hp.1 hz _))
    · rw [hE hz, hE hw] at hpr
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (A.injOn (hQK z hp.1 hz _) (hQK w hr.1 hw _) hpr)
      obtain rfl := hQi ⟨hp.1, hz⟩ ⟨hr.1, hw⟩ h1
      refine Prod.ext rfl ?_
      rw [← tilt_inv_tilt (capScale_pos hz) hp.2, ← tilt_inv_tilt (capScale_pos hz) hr.2]
      exact congrArg _ h2
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [hE hz0, capScale_of_ge hz, tilt_one]

end FurtherNotions

end
