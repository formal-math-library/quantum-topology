/-
The critical points of the corrected middle corner.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Bump
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# Critical points of the middle corner

The smoothed corner of `-(f + a)` and of the rounded minimum of `f + a + 2 δ ν` and the pushed
`f - a`, corrected near the centres of the boxes, has at or below zero only non-degenerate low
critical points of negative value: the centres, and the lifts of the low points of the side.

## Main definitions and results

* `HandleCalculus.Trisect.middleCorner`, `correctedCorner`, `IsMiddleScale`.
* `HandleCalculus.Trisect.correctedCorner_sign`: the correction keeps the sublevels.
* `HandleCalculus.Trisect.IsTubeSide.isLowPoint_of_isCriticalPoint`.
-/

noncomputable section

open Set Filter Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*}

/-- The smoothed corner of the middle piece over the level `{f = -a}`. -/
def middleCorner (f ν : M → ℝ) (φ : ℝ → M → M) (a s δ η ε : ℝ) (x : M) : ℝ :=
  softMax ε (-(f x + a)) (roundMin η (f x + a + 2 * δ * ν x) (f (φ s x) - a))

/-- The corner corrected by `Q`. -/
def correctedCorner (f ν Q : M → ℝ) (φ : ℝ → M → M) (a s δ η ε : ℝ) (x : M) : ℝ :=
  softMax ε (middleCorner f ν φ a s δ η ε x) (Q x)

/-- Parameters small enough, each with respect to those before it. -/
structure IsMiddleScale (a τ κ c R s δ η ε : ℝ) : Prop where
  /-- The factor of the pushed cut is small. -/
  exp_le : Real.exp (-(2 * s)) ≤ 1 / 2
  /-- The boxes which stay are in the tubes. -/
  exp_le_width : 2 * a * Real.exp (-(2 * s)) ≤ τ
  /-- The scale is positive. -/
  scale_pos : 0 < δ
  /-- The scale is small. -/
  scale_lt : δ * R < κ / 8
  /-- The radius of rounding is positive. -/
  radius_pos : 0 < η
  /-- The radius of rounding is small. -/
  radius_lt : η < κ / 8
  /-- The smoothing is positive. -/
  soft_pos : 0 < ε
  /-- The smoothing is small against the collar. -/
  soft_lt : 20 * ε < κ
  /-- The smoothing is small against the part well below zero. -/
  soft_lt_scale : 20 * ε < δ * c

variable {m : ℕ} {f ν Q : M → ℝ} {φ : ℝ → M → M} {C : Fin m → ℂ × ℂ → M}
  {a τ κ A B c R s δ η ε : ℝ}

/-- The correction does not change where the corner is not positive, nor where it is negative. -/
theorem correctedCorner_sign (hQ : ∀ x, Q x ≤ -(a / 4)) (hε : 0 < ε) (h : 20 * ε < a) (x : M) :
    (correctedCorner f ν Q φ a s δ η ε x ≤ 0 ↔ middleCorner f ν φ a s δ η ε x ≤ 0) ∧
      (correctedCorner f ν Q φ a s δ η ε x < 0 ↔ middleCorner f ν φ a s δ η ε x < 0) := by
  set H := middleCorner f ν φ a s δ η ε x
  have h1 := (le_max_left H (Q x)).trans (max_le_softMax hε H (Q x))
  have hq := hQ x
  show (softMax ε H (Q x) ≤ 0 ↔ H ≤ 0) ∧ (softMax ε H (Q x) < 0 ↔ H < 0)
  rcases le_or_gt (Q x + 2 * ε) H with hge | hlt
  · rw [softMax_eq_max hε (by rw [abs_of_nonneg (by linarith)]; linarith),
      max_eq_left (by linarith)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h2 := softMax_le hε H (Q x)
    have h3 : max H (Q x) ≤ Q x + 2 * ε := max_le hlt.le (by linarith)
    exact ⟨iff_of_true (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩

variable [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {X : M → E4}

omit [T2Space M] in
/-- The corner is smooth. -/
theorem contMDiff_middleCorner (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) (hφ : IsFlowOf φ X) (a s δ η ε : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (middleCorner f ν φ a s δ η ε) :=
  (contDiff_softMax ε).contMDiff.comp (((hf.add contMDiff_const).neg).prodMk_space
    (contMDiff_roundMin ((hf.add contMDiff_const).add (contMDiff_const.mul hν))
      ((hf.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).sub contMDiff_const) η))

omit [T2Space M] in
/-- The pushed function in a box. -/
theorem IsBoxData.apply_push (hD : IsBoxData f X φ C a) {i : Fin m} {z : ℂ × ℂ} (hz : z ∈ boxDomain)
    (hz' : boxFlow s z ∈ boxDomain) :
    f (φ s (C i z)) - a = boxUpper a (Real.exp (-(2 * s))) z := by
  rw [(hD.box i).flow_eq z hz s hz', hD.apply_box i _ hz', (norm_sq_boxFlow s z).1,
    (norm_sq_boxFlow s z).2, boxUpper, Real.exp_neg, div_inv_eq_mul]
  ring

namespace IsTubeSide

variable (hS : IsTubeSide f X φ C a ν τ κ A B) (hD : IsBoxData f X φ C a)
include hS hD

omit [T2Space M] in
/-- The field moves `f` in the collar. -/
theorem rate_pos {x : M} (hx : |f x + a| < κ) : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f x (X x) := by
  refine hD.pseudoGradient.pos x fun hc => ?_
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have := hS.depth_le
  have := hD.lt_quarter
  have := hD.pos
  obtain ⟨i, hi⟩ := hD.exists_eq_center x hc (by linarith) (by linarith)
  have : f x = 0 := by rw [← hi, hD.apply_box i 0 (by simp [boxDomain])]; simp
  linarith

variable (hs : ∀ x, -a ≤ f x → f (φ s x) ≤ 3 * a / 2 →
    ∃ i z, C i z = x ∧ ‖z.1‖ ^ 2 < 2 * a ∧ ‖z.2‖ ^ 2 < 2 * a ∧
      ‖z.2‖ ^ 2 * Real.exp (2 * s) < 2 * a)
  (hR : ∀ x, |ν x| ≤ R) (hQ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Q)
  (hQb : ∀ x, -(a / 2) ≤ Q x ∧ Q x ≤ -(a / 4))
  (hQC : ∀ i z, ‖z.1‖ ^ 2 ≤ 4 * a → ‖z.2‖ ^ 2 ≤ 4 * a →
    Q (C i z) = boxBump (a / 2) (1 / 48) z)
  (hsc : IsMiddleScale a τ κ c R s δ η ε)
include hs hR hQ hQb hQC hsc

omit [T2Space M] hs hR hQb in
/-- At a centre the corrected corner is the correction, with a non-degenerate low point of
negative value. -/
theorem center_isLowPoint (i : Fin m) :
    IsNondegenerateCriticalPoint (𝓡 4) (correctedCorner f ν Q φ a s δ η ε) (C i 0) ∧
      IsLowPoint (correctedCorner f ν Q φ a s δ η ε) (C i 0) ∧
      correctedCorner f ν Q φ a s δ η ε (C i 0) < 0 := by
  have ha := hD.pos
  have hε := hsc.soft_pos
  have := hsc.soft_lt
  have := hS.depth_le
  have h0 : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  have hloc := (hD.box i).isLocalDiffeomorphAt 0 h0
  set F := correctedCorner f ν Q φ a s δ η ε
  have hval : middleCorner f ν φ a s δ η ε (C i 0) + 2 * ε < Q (C i 0) := by
    have h1 : f (C i 0) = 0 := by rw [hD.apply_box i 0 h0]; simp
    have h2 : f (φ s (C i 0)) - a = -a := by
      rw [hD.apply_push h0 (by simp [boxDomain])]
      simp [boxUpper]
    have h3 := softMax_le hε (-(f (C i 0) + a))
      (roundMin η (f (C i 0) + a + 2 * δ * ν (C i 0)) (f (φ s (C i 0)) - a))
    have h4 : max (-(f (C i 0) + a))
        (roundMin η (f (C i 0) + a + 2 * δ * ν (C i 0)) (f (φ s (C i 0)) - a)) ≤ -a :=
      max_le (by linarith) ((roundMin_le_right hsc.radius_pos).trans h2.le)
    rw [hQC i 0 (by simp; linarith) (by simp; linarith),
      show boxBump (a / 2) (1 / 48) (0 : ℂ × ℂ) = -(a / 2) by simp [boxBump]]
    simp only [middleCorner]
    linarith
  have hev : F =ᶠ[𝓝 (C i 0)] Q := by
    filter_upwards [(((contMDiff_middleCorner hD.morse.1 hS.contMDiff hD.isFlow a s δ η
      ε).continuous.add continuous_const).tendsto (C i 0)).eventually_lt (hQ.continuous.tendsto _)
      hval] with y hy
    simp only [Pi.add_apply] at hy
    show softMax ε _ _ = _
    rw [softMax_eq_max hε (by rw [abs_of_nonpos (by linarith)]; linarith),
      max_eq_right (by linarith)]
  have hev' : Q ∘ C i =ᶠ[𝓝 (0 : ℂ × ℂ)] boxBump (a / 2) (1 / 48) := by
    have hc : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ‖z.1‖ ^ 2 < 4 * a ∧ ‖z.2‖ ^ 2 < 4 * a :=
      (((continuous_fst.norm.pow 2).tendsto' _ _ (by simp)).eventually
        (eventually_lt_nhds (by linarith : (0 : ℝ) < 4 * a))).and
      (((continuous_snd.norm.pow 2).tendsto' _ _ (by simp)).eventually
        (eventually_lt_nhds (by linarith : (0 : ℝ) < 4 * a)))
    filter_upwards [hc] with z hz using hQC i z hz.1.le hz.2.le
  set L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
    (1 / 24 : ℝ) • ((innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℂ ℂ)
      (ContinuousLinearMap.fst ℝ ℂ ℂ) + (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℂ ℂ)
      (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hb : ∀ z, HasFDerivAt (boxBump (a / 2) (1 / 48)) (L z) z := fun z => by
    refine ((((hasFDerivAt_fst (𝕜 := ℝ)).norm_sq.add
      (hasFDerivAt_snd (𝕜 := ℝ)).norm_sq).const_mul (1 / 48 : ℝ)).sub_const (a / 2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hfd : fderiv ℝ (boxBump (a / 2) (1 / 48)) = fun z => L z := funext fun z => (hb z).fderiv
  have hQc : IsCriticalPoint (𝓡 4) Q (C i 0) := by
    refine (isCriticalPoint_comp_isLocalDiffeomorphAt_iff hloc
      ((hQ _).mdifferentiableAt (by simp))).1
      ⟨((hQ _).comp (0 : ℂ × ℂ) hloc.contMDiffAt).mdifferentiableAt (by simp), ?_⟩
    rw [mfderiv_eq_fderiv, hev'.fderiv_eq, (hb 0).fderiv, map_zero]; rfl
  have hH : ∀ w, chartHessian (𝓡 4) Q (C i 0) (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (C i) 0 w)
      (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (C i) 0 w) =
      (1 / 24 : ℝ) * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := fun w => by
    rw [← chartHessian_comp_isLocalDiffeomorphAt hloc BoundarylessManifold.isInteriorPoint
      ((hQ _).of_le (WithTop.coe_le_coe.2 le_top)) hQc w w]
    simp only [chartHessian, extChartAt, chartAt_self_eq, OpenPartialHomeomorph.extend,
      OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_trans, modelWithCornersSelf_partialEquiv,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq]
    rw [hev'.fderiv.fderiv_eq, hfd, L.fderiv]
    simp [L]
    ring
  have hpos : ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 4) Q (C i 0) v v := fun v hv => by
    let e := hloc.mfderivToContinuousLinearEquiv (by simp)
    obtain ⟨w, rfl⟩ := e.surjective v
    have hew : e w = differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (C i) 0 w :=
      DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hloc (by simp)) w
    rw [hew]
    refine lt_of_lt_of_eq ?_ (hH w).symm
    have hw : w ≠ 0 := fun hw => hv (by rw [hw, map_zero]; rfl)
    have h1 : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≠ 0 := fun h => by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      exact hw (Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
        (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)))
    exact mul_pos (by norm_num) (lt_of_le_of_ne (by positivity) h1.symm)
  refine ⟨(show IsNondegenerateCriticalPoint (𝓡 4) Q (C i 0) from
      ⟨BoundarylessManifold.isInteriorPoint, (hQ _).of_le (WithTop.coe_le_coe.2 le_top), hQc,
        fun v hv => by_contra fun hne => (hpos v hne).ne' (hv v)⟩).congr_of_eventuallyEq hev,
    IsLowPoint.congr ?_ (chartHessian_congr_of_eventuallyEq hev), ?_⟩
  · obtain ⟨P, hP⟩ : ∃ P : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4, Function.Injective P :=
      ⟨((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] E4).comp
        (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1,
          EuclideanSpace.proj 2, 0]), fun u v huv => by
        ext k
        fin_cases k
        · simpa using congrArg (fun w : E4 => w 0) huv
        · simpa using congrArg (fun w : E4 => w 1) huv
        · simpa using congrArg (fun w : E4 => w 2) huv⟩
    exact ⟨P, fun v hv => hpos _ fun h => hv (hP (by rw [h, map_zero]))⟩
  · rw [hev.eq_of_nhds, hQC i 0 (by simp; linarith) (by simp; linarith)]
    simp only [boxBump]
    norm_num
    linarith

omit [T2Space M] in
/-- **At or below zero the corrected corner has only non-degenerate low critical points of
negative value: centres, and points over critical points of the side.** -/
theorem isLowPoint_of_isCriticalPoint {x : M}
    (hcx : IsCriticalPoint (𝓡 4) (correctedCorner f ν Q φ a s δ η ε) x)
    (hle : correctedCorner f ν Q φ a s δ η ε x ≤ 0)
    (hc : ∀ y, |f y + a| < κ → ν y < 0 → IsCriticalPoint (𝓡 4) ν y →
      (∀ i, ∀ z ∈ boxDomain, ‖z.2‖ ^ 2 ≤ τ → C i z ≠ y) → ν y ≤ -c) :
    IsNondegenerateCriticalPoint (𝓡 4) (correctedCorner f ν Q φ a s δ η ε) x ∧
      IsLowPoint (correctedCorner f ν Q φ a s δ η ε) x ∧
      correctedCorner f ν Q φ a s δ η ε x < 0 ∧
      ((∃ i, C i 0 = x) ∨ (f x + a + δ * ν x = 0 ∧ |f x + a| < κ ∧ ν x < 0 ∧
        IsCriticalPoint (𝓡 4) ν x ∧ ∀ i, ∀ z ∈ boxDomain, ‖z.2‖ ^ 2 ≤ τ → C i z ≠ x)) := by
  have ha := hD.pos
  have ha4 := hD.lt_quarter
  have hε := hsc.soft_pos
  have hη := hsc.radius_pos
  have hδ := hsc.scale_pos
  have hηκ := hsc.radius_lt
  have hδκ := hsc.scale_lt
  have hεκ := hsc.soft_lt
  have hκ := hS.depth_le
  have hκ0 := hS.depth_pos
  set h := fun y => f y + a
  set u := fun y => h y + 2 * δ * ν y
  set v := fun y => f (φ s y) - a
  set H := middleCorner f ν φ a s δ η ε
  set F := correctedCorner f ν Q φ a s δ η ε
  have hHeq : ∀ y, H y = softMax ε (-h y) (roundMin η (u y) (v y)) := fun y => rfl
  have hFeq : ∀ y, F y = softMax ε (H y) (Q y) := fun y => rfl
  have huc : Continuous u := (hD.morse.1.continuous.add continuous_const).add
    (continuous_const.mul hS.contMDiff.continuous)
  have hvc : Continuous v := (hD.morse.1.continuous.comp
    (hD.isFlow.continuous.comp (continuous_const.prodMk continuous_id))).sub continuous_const
  have hHc : Continuous H :=
    (contMDiff_middleCorner hD.morse.1 hS.contMDiff hD.isFlow a s δ η ε).continuous
  have hH0 : H x ≤ 0 := ((correctedCorner_sign (fun y => (hQb y).2) hε (by linarith) x).1.1 hle)
  have hmax : max (-h x) (roundMin η (u x) (v x)) ≤ 0 := (max_le_softMax hε _ _).trans hH0
  have hh0 : 0 ≤ h x := neg_nonpos.1 ((le_max_left _ _).trans hmax)
  have hrm : roundMin η (u x) (v x) ≤ 0 := (le_max_right _ _).trans hmax
  have hmin : min (u x) (v x) ≤ η / 16 := by linarith [min_sub_le_roundMin hη (u := u x) (v := v x)]
  have hδν : ∀ y, |δ * ν y| ≤ δ * R := fun y => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hR y) hδ.le
  obtain ⟨hν1, hν2⟩ := abs_le.1 (hδν x)
  rcases le_or_gt (v x) η with hv | hv
  · -- in a box
    obtain ⟨i, z, rfl, hX2, hY2, hYe⟩ :=
        hs x (show -a ≤ f x by linarith [show 0 ≤ f x + a from hh0])
      (show f (φ s x) ≤ 3 * a / 2 by linarith [show f (φ s x) - a ≤ η from hv])
    have he : ∀ r : ℝ, Real.exp (-(2 * r)) * Real.exp (2 * r) = 1 := fun r => by
      rw [← Real.exp_add]; simp
    have hYτ : ‖z.2‖ ^ 2 < τ := by
      refine lt_of_lt_of_le ?_ hsc.exp_le_width
      have := mul_lt_mul_of_pos_left hYe (Real.exp_pos (-(2 * s)))
      rw [show Real.exp (-(2 * s)) * (‖z.2‖ ^ 2 * Real.exp (2 * s)) =
        ‖z.2‖ ^ 2 * (Real.exp (-(2 * s)) * Real.exp (2 * s)) by ring, he, mul_one] at this
      linarith
    rcases eq_or_ne z 0 with rfl | hz
    · obtain ⟨h1, h2, h3⟩ := hS.center_isLowPoint hD hQ hQC hsc i
      exact ⟨h1, h2, h3, Or.inl ⟨i, rfl⟩⟩
    exfalso
    have hz0 : z ∈ (boxDomain : Set (ℂ × ℂ)) :=
      mem_boxDomain_of_sq (by linarith) (by linarith)
    have hloc := (hD.box i).isLocalDiffeomorphAt z hz0
    have hzs : boxFlow s z ∈ (boxDomain : Set (ℂ × ℂ)) := by
      obtain ⟨e1, e2⟩ := norm_sq_boxFlow s z
      refine mem_boxDomain_of_sq ?_ ?_
      · rw [e1]
        linarith [mul_le_of_le_one_left (sq_nonneg ‖z.1‖)
          (show Real.exp (-(2 * s)) ≤ 1 by linarith [hsc.exp_le])]
      · rw [e2]; linarith
    have hev : ∀ᶠ w in 𝓝 z, w ∈ (boxDomain : Set (ℂ × ℂ)) ∧
        boxFlow s w ∈ (boxDomain : Set (ℂ × ℂ)) ∧ ‖w.2‖ ^ 2 < τ ∧
          ‖w.1‖ ^ 2 < 4 * a ∧ ‖w.2‖ ^ 2 < 4 * a := by
      refine (isOpen_boxDomain.eventually_mem hz0).and
        (((isOpen_boxDomain.preimage (boxFlow s).continuous).eventually_mem hzs).and ?_)
      exact (((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.2‖ ^ 2).tendsto z).eventually
        (eventually_lt_nhds hYτ)).and
        ((((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.1‖ ^ 2).tendsto z).eventually
          (eventually_lt_nhds (by linarith))).and
        (((by fun_prop : Continuous fun w : ℂ × ℂ => ‖w.2‖ ^ 2).tendsto z).eventually
          (eventually_lt_nhds (by linarith))))
    have hCt : Tendsto (C i) (𝓝 z) (𝓝 (C i z)) := hloc.contMDiffAt.continuousAt
    have hv' : ∀ w, w ∈ (boxDomain : Set (ℂ × ℂ)) → boxFlow s w ∈ (boxDomain : Set (ℂ × ℂ)) →
        v (C i w) = boxUpper a (Real.exp (-(2 * s))) w := fun w => hD.apply_push
    have hh' : ∀ w, w ∈ (boxDomain : Set (ℂ × ℂ)) → h (C i w) = boxLevel a w := fun w hw => by
      show f (C i w) + a = _
      rw [hD.apply_box i w hw]; rfl
    -- the rounded minimum in the box
    obtain ⟨cf, hcf, hcases⟩ : ∃ cf : ℂ × ℂ → ℝ,
        (∀ᶠ w in 𝓝 z, roundMin η (u (C i w)) (v (C i w)) = cf w) ∧
        ((∀ᶠ w in 𝓝 z, cf w = boxUpper a (Real.exp (-(2 * s))) w) ∨ (z.1 ≠ 0 ∧ ∀ᶠ w in 𝓝 z,
          cf w = roundMin η (boxLevel a w + 2 * δ * boxTube A B w)
            (boxUpper a (Real.exp (-(2 * s))) w))) := by
      by_cases hcol : |h (C i z)| < κ
      · refine ⟨fun w => roundMin η (boxLevel a w + 2 * δ * boxTube A B w)
          (boxUpper a (Real.exp (-(2 * s))) w), ?_, Or.inr ⟨fun h1 => ?_,
            Eventually.of_forall fun _ => rfl⟩⟩
        · filter_upwards [hev, ((((hD.morse.1.continuous.add continuous_const).abs.tendsto
            (C i z)).comp hCt).eventually (eventually_lt_nhds hcol))] with w hw hwc
          rw [hv' w hw.1 hw.2.1, ← hS.apply_box i w hw.1 hwc hw.2.2.1.le, ← hh' w hw.1]
        · have h2 := (abs_lt.1 hcol).2
          rw [hh' z hz0, boxLevel, h1, norm_zero] at h2
          nlinarith [sq_nonneg ‖z.2‖]
      · refine ⟨boxUpper a (Real.exp (-(2 * s))), ?_, Or.inl (Eventually.of_forall fun _ => rfl)⟩
        have hlt : v (C i z) < u (C i z) - η / 16 := by
          have h1 : κ ≤ h (C i z) := by
            rw [not_lt, abs_of_nonneg hh0] at hcol
            exact hcol
          show _ < h (C i z) + 2 * δ * ν (C i z) - η / 16
          linarith
        filter_upwards [hev, ((hvc.tendsto (C i z)).comp hCt).eventually_lt
          (((huc.sub continuous_const).tendsto (C i z)).comp hCt) hlt] with w hw hwl
        simp only [Function.comp_apply, Pi.sub_apply] at hwl
        rw [roundMin_eq_right hη (le_of_lt hwl), hv' w hw.1 hw.2.1]
    have hF : ∀ᶠ w in 𝓝 z, F (C i w) =
        softMax ε (softMax ε (-boxLevel a w) (cf w)) (boxBump (a / 2) (1 / 48) w) := by
      filter_upwards [hev, hcf] with w hw hwc
      rw [hFeq, hHeq, hwc, hh' w hw.1, hQC i w hw.2.2.2.1.le hw.2.2.2.2.le]
    obtain ⟨α, β, d, hd, hder⟩ := exists_pos_rate_box (F := fun w => F (C i w)) (c := cf)
      (m := a / 2) (μ := 1 / 48) (Real.exp_pos _) hsc.exp_le hδ hS.factor_pos (by norm_num) hη hε
      hε (by linarith) hz hF hcases
    have hzero : HasFDerivAt (fun w => F (C i w)) (0 : ℂ × ℂ →L[ℝ] ℝ) z :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hcx.2 ▸ hcx.1.hasMFDerivAt).comp z
        (hloc.mdifferentiableAt (by simp)).hasMFDerivAt |>.congr_mfderiv
          (ContinuousLinearMap.zero_comp _))
    have hγ : HasDerivAt (fun t : ℝ => ((1 + α * t) • z.1, (1 + β * t) • z.2))
        (α • z.1, β • z.2) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul α).const_add 1).smul_const z.1 |>.prodMk
        ((((hasDerivAt_id (0 : ℝ)).const_mul β).const_add 1).smul_const z.2)
      simpa using this
    have := hder.unique ((hzero.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)))
    simp only [zero_apply] at this
    exact hd.ne' this
  · -- away from the boxes
    have hu : u x ≤ η / 16 := by
      rcases min_le_iff.1 hmin with h1 | h1
      · exact h1
      · linarith
    have hux : u x = h x + 2 * δ * ν x := rfl
    have hcol : |h x| < κ := by
      rw [abs_of_nonneg hh0]
      linarith
    have hHev : H =ᶠ[𝓝 x] fun y => δ * ν y + softAbs ε (h y + δ * ν y) := by
      filter_upwards [(huc.tendsto x).eventually_lt ((hvc.sub continuous_const).tendsto x)
        (show u x < v x - η / 16 by linarith)] with y hy
      rw [hHeq, roundMin_eq_left hη (le_of_lt hy)]
      exact softMax_neg_eq ε δ (h y) (ν y)
    have hHQ : Q x + 2 * ε < H x := by
      rw [hHev.eq_of_nhds]
      linarith [(hQb x).2, abs_le_softAbs hε (h x + δ * ν x), abs_nonneg (h x + δ * ν x)]
    have hFev : F =ᶠ[𝓝 x] fun y => δ * ν y + softAbs ε (h y + δ * ν y) := by
      filter_upwards [hHev, ((hQ.continuous.add continuous_const).tendsto x).eventually_lt
        (hHc.tendsto x) hHQ] with y hy hyQ
      simp only [Pi.add_apply] at hyQ
      rw [hFeq, softMax_eq_max hε (by rw [abs_of_nonneg (by linarith)]; linarith),
        max_eq_left (by linarith), hy]
    have hhs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hD.morse.1.add contMDiff_const
    have hhd : differential (𝓡 4) 𝓘(ℝ, ℝ) h x = differential (𝓡 4) 𝓘(ℝ, ℝ) f x :=
      (((hD.morse.1 x).mdifferentiableAt (by simp)).hasMFDerivAt.add
        (hasMFDerivAt_const a x)).mfderiv.trans (add_zero _)
    have hhv : differential (𝓡 4) 𝓘(ℝ, ℝ) h x (X x) ≠ 0 := by
      rw [hhd]; exact (hS.rate_pos hD hcol).ne'
    obtain ⟨hlev, hνc⟩ := eq_zero_of_isCriticalPoint_corner hhs hS.contMDiff hδ.ne' hε
      (hS.rate_eq_zero x hcol) hhv ((isCriticalPoint_iff_of_eventuallyEq hFev).1 hcx)
    have hνneg : ν x < 0 := lt_of_le_of_ne (by nlinarith) (hS.regular x hcol hνc)
    have hout : ∀ i, ∀ z ∈ boxDomain, ‖z.2‖ ^ 2 ≤ τ → C i z ≠ x := by
      intro i z hz hzτ e
      subst e
      have hX' : ‖z.1‖ ^ 2 < 4 := by nlinarith [hz.1, norm_nonneg z.1]
      have hhz : h (C i z) = ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2 + a := by
        show f (C i z) + a = _
        rw [hD.apply_box i z hz]
      -- along the first axis `ν` moves unless it is that axis or the other
      have hq : ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 = 0 := by
        have hγt : Tendsto (fun t : ℝ => ((1 + t) • z.1, z.2)) (𝓝 0) (𝓝 z) :=
          ((by fun_prop : Continuous fun t : ℝ => ((1 + t) • z.1, z.2))).tendsto' _ _ (by simp)
        have hloc := (hD.box i).isLocalDiffeomorphAt z hz
        have hzero : HasFDerivAt (fun w => ν (C i w)) (0 : ℂ × ℂ →L[ℝ] ℝ) z :=
          hasMFDerivAt_iff_hasFDerivAt.1 ((hνc.2 ▸ hνc.1.hasMFDerivAt).comp z
            (hloc.mdifferentiableAt (by simp)).hasMFDerivAt |>.congr_mfderiv
              (ContinuousLinearMap.zero_comp _))
        have hd0 : HasDerivAt (fun t : ℝ => ((1 + t) • z.1, z.2)) (z.1, 0) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const z.1).prodMk
            (hasDerivAt_const (0 : ℝ) z.2))
        have h1 := hzero.comp_hasDerivAt_of_eq (0 : ℝ) hd0 (by simp)
        have h2 : HasDerivAt (fun t : ℝ => boxTube A B ((1 + t) • z.1, z.2))
            (B * (2 * ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2)) 0 := by
          simpa [boxTube] using
            (((hasDerivAt_norm_sq_ray 1 z.1).mul_const (‖z.2‖ ^ 2)).const_mul B).sub_const A
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
            boxTube A B ((1 + t) • z.1, z.2) = ν (C i ((1 + t) • z.1, z.2)) := by
          filter_upwards [hγt.eventually ((isOpen_boxDomain.eventually_mem hz).and
            ((((hD.morse.1.continuous.add continuous_const).abs.tendsto (C i z)).comp
              hloc.contMDiffAt.continuousAt).eventually (eventually_lt_nhds hcol)))] with t ht
          exact (hS.apply_box i _ ht.1 ht.2 hzτ).symm
        have := (h2.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)).unique h1
        simp only [zero_apply, mul_eq_zero] at this
        rcases this with h' | h'
        · exact absurd h' hS.factor_pos.ne'
        · rcases h' with h' | h'
          · rcases h' with h' | h'
            · norm_num at h'
            · rw [h', zero_mul]
          · rw [h', mul_zero]
      rcases mul_eq_zero.1 hq with h1 | h1
      · obtain ⟨-, hlt⟩ := abs_lt.1 hcol
        rw [hhz, h1] at hlt
        linarith [sq_nonneg ‖z.2‖]
      · have hle1 : Real.exp (-(2 * s)) ≤ 1 := by linarith [hsc.exp_le]
        have hzs : boxFlow s z ∈ (boxDomain : Set (ℂ × ℂ)) := by
          obtain ⟨e1, e2⟩ := norm_sq_boxFlow s z
          refine mem_boxDomain_of_sq ?_ ?_
          · rw [e1]; linarith [mul_le_of_le_one_left (sq_nonneg ‖z.1‖) hle1]
          · rw [e2, h1, mul_zero]; norm_num
        have hve : v (C i z) = boxUpper a (Real.exp (-(2 * s))) z := hD.apply_push hz hzs
        rw [hve, boxUpper, h1, zero_div] at hv
        linarith [mul_nonneg (Real.exp_pos (-(2 * s))).le (sq_nonneg ‖z.1‖)]
    obtain ⟨hnd, hlow⟩ := (hS.lift x hcol hνneg hνc hout).isLowPoint_corner hhs hS.contMDiff hδ
      hε hlev hνc hhv
    refine ⟨hnd.congr_of_eventuallyEq hFev, hlow.congr (chartHessian_congr_of_eventuallyEq hFev),
      ?_, Or.inr ⟨hlev, hcol, hνneg, hνc, hout⟩⟩
    rw [hFev.eq_of_nhds]
    show δ * ν x + softAbs ε (h x + δ * ν x) < 0
    have h1 := mul_le_mul_of_nonneg_left (hc x hcol hνneg hνc hout) hδ.le
    have h2 := softAbs_le hε (h x + δ * ν x)
    rw [hlev] at h2 ⊢
    simp only [abs_zero, zero_add] at h2
    linarith [hsc.soft_lt_scale]

end IsTubeSide

end HandleCalculus.Trisect

end
