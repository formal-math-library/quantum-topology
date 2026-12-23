/-
The covering of the ring without two strands is put into itself so that it misses discs across them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SquareRing

/-!
# Discs across the strands are avoided

Near two strands in the ring the points are moved away from the strands, so that they miss discs
across them.  The points move along the rays of the values of the function whose zeros are the
strands.  This map lifts to the covering off the strands, and the covering embeds in the sum along
the slits.

## Main definitions

* `FurtherProofs.PropertyP.rayMap μ u`: maps of the plane along the rays.
* `FurtherProofs.PropertyP.RingHole.push`: the map of the ring.

## Main results

* `FurtherProofs.PropertyP.RingHole.exists_isPart_slitSum`: the covering in the slit sum.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {A' : Fin 2 → W' → ℂ} {U' : Opens W'} {hA' : IsLabelling I' A' U'} {hE' : finrank ℝ E' = 4}
  {he' : IsLocalFrameOn I' E' ∞ e' univ} {g : W → W'} {r : Fin 2 → W → ℂ}

/-- The square roots at the image of a point. -/
theorem IsLabelling.root_map (hg : MapsTo g U U')
    (hr : ∀ i, ∀ w ∈ U, A' i (g w) = r i w ^ 2 * A i w) (i : Fin 2)
    (x : hA.piece hE he) : hA'.root hE' he' i (map hA hE he hA' hE' he' hg hr x) =
      r i (hA.base hE he x) * hA.root hE he i x := by
  have := sigmaCompactSpace_opens I U
  have := sigmaCompactSpace_opens I' U'
  exact congrArg (hA'.rootData.root i)
    ((hA'.rootData.toPiece hE' (isLocalFrameOn_restrict he' U')).symm_apply_apply _)

end Map

/-- The matrix of an injective map is regular. -/
theorem det_ringMatrix_ne_zero {A : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hA : ∀ v, A v = 0 → v = 0) :
    (ringMatrix A).det ≠ 0 := fun h => by
  obtain ⟨c, hc, hc'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have h1 : A (∑ i, c i • ringBasis i) = ∑ j, (c ᵥ* ringMatrix A) j • ringBasis j := by
    simp only [map_sum, map_smul, ← sum_ringMatrix_smul A, Matrix.vecMul, dotProduct,
      Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  rw [hc'] at h1
  have h2 : ((⟨c 0, c 1⟩, ⟨c 2, c 3⟩) : ℂ × ℂ) = 0 :=
    (sum_smul_ringFrame c 0).symm.trans (hA _ (h1.trans (by simp)))
  simp only [Prod.ext_iff, Complex.ext_iff] at h2
  exact hc (funext (Fin.forall_fin_succ.2
    ⟨h2.1.1, Fin.forall_fin_succ.2 ⟨h2.1.2, Fin.forall_fin_two.2 h2.2⟩⟩))

/-! ### Maps along the rays -/

/-- The square of the new distance to zero, as a function of the square `s` of the old one. -/
def pushSquare (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (s - 2)) * (1 + s / 2) + Real.smoothTransition (s - 2) * s

theorem contDiff_pushSquare : ContDiff ℝ ∞ pushSquare := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (s - 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  unfold pushSquare
  fun_prop

theorem pushSquare_eq {s : ℝ} (hs : 3 ≤ s) : pushSquare s = s := by
  rw [pushSquare, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem one_lt_pushSquare {s : ℝ} (hs : 0 < s) : 1 < pushSquare s := by
  have h1 := Real.smoothTransition.nonneg (s - 2)
  have h2 := Real.smoothTransition.le_one (s - 2)
  rw [pushSquare]
  rcases le_or_gt s 2 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h.le), mul_nonneg h1 (sub_nonneg.2 h.le)]

theorem pushSquare_lt {s : ℝ} (hs : s < 4) : pushSquare s < 4 := by
  have h1 := Real.smoothTransition.nonneg (s - 2)
  have h2 := Real.smoothTransition.le_one (s - 2)
  rw [pushSquare]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hs.le), mul_nonneg h1 (sub_nonneg.2 hs.le)]

theorem exists_hasDerivAt_pushSquare (s : ℝ) : ∃ c > 0, HasDerivAt pushSquare c s := by
  set σ : ℝ → ℝ := fun s => Real.smoothTransition (s - 2) with hσ
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h1 := (hσc.differentiable (by simp) s).hasDerivAt
  refine ⟨-deriv σ s * (1 + s / 2) + (1 - σ s) * (1 / 2) + (deriv σ s * s + σ s * 1), ?_,
    ((h1.const_sub 1).mul (((hasDerivAt_id s).div_const 2).const_add _)).add
      (h1.mul (hasDerivAt_id s))⟩
  have h2 : 0 ≤ deriv σ s * (s / 2 - 1) := by
    rcases lt_or_ge s 2 with h | h
    · have h3 : σ =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with t ht
        exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (le_of_lt ht))
      rw [h3.deriv_eq, deriv_const, zero_mul]
    · exact mul_nonneg (Monotone.deriv_nonneg fun x y hxy => Real.smoothTransition.monotone
        (by linarith)) (by linarith)
  have h3 : 0 ≤ σ s := Real.smoothTransition.nonneg _
  linarith

/-- The factor by which a number with the square `s` of the distance to zero is moved along its
ray, at the time `u`. -/
def rayFactor (u s : ℝ) : ℝ := √(1 + u * (pushSquare s / s - 1))

section Ray

variable {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : 0 < s)

include hu hs

theorem rayFactor_arg_pos : 0 < 1 + u * (pushSquare s / s - 1) := by
  have h1 : 0 < pushSquare s / s := div_pos (one_pos.trans (one_lt_pushSquare hs)) hs
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_pos h h1, hu.2]

theorem rayFactor_pos : 0 < rayFactor u s := Real.sqrt_pos.2 (rayFactor_arg_pos hu hs)

theorem rayFactor_sq_mul : rayFactor u s ^ 2 * s = (1 - u) * s + u * pushSquare s := by
  rw [rayFactor, Real.sq_sqrt (rayFactor_arg_pos hu hs).le]
  field_simp
  ring

theorem contDiffAt_rayFactor : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rayFactor p.1 p.2) (u, s) := by
  refine ContDiffAt.sqrt ?_ (rayFactor_arg_pos hu hs).ne'
  exact contDiffAt_const.add (contDiffAt_fst.mul (((contDiff_pushSquare.contDiffAt.comp _
    contDiffAt_snd).div contDiffAt_snd hs.ne').sub contDiffAt_const))

omit hu in
theorem rayFactor_eq_one (h : u = 0 ∨ 3 ≤ s) : rayFactor u s = 1 := by
  rcases h with rfl | h
  · simp [rayFactor]
  · simp [rayFactor, pushSquare_eq h, hs.ne']

end Ray

/-- The map along the rays which makes a disc with the radius `μ` free. -/
def rayMap (μ u : ℝ) (w : ℂ) : ℂ := rayFactor u (‖w‖ ^ 2 / μ ^ 2) * w

section RayMap

variable {μ u : ℝ} (hμ : 0 < μ) (hu : u ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : w ≠ 0)

include hμ hu hw

theorem norm_rayMap_sq : ‖rayMap μ u w‖ ^ 2 =
    μ ^ 2 * ((1 - u) * (‖w‖ ^ 2 / μ ^ 2) + u * pushSquare (‖w‖ ^ 2 / μ ^ 2)) := by
  have hs : 0 < ‖w‖ ^ 2 / μ ^ 2 := div_pos (pow_pos (norm_pos_iff.2 hw) 2) (pow_pos hμ 2)
  rw [← rayFactor_sq_mul hu hs, rayMap, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp

/-- The derivative of the map is injective. -/
theorem eq_zero_of_hasFDerivAt_rayMap {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt (rayMap μ u) A w) {v : ℂ}
    (hv : A v = 0) : v = 0 := by
  have hs : 0 < ‖w‖ ^ 2 / μ ^ 2 := div_pos (pow_pos (norm_pos_iff.2 hw) 2) (pow_pos hμ 2)
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_pushSquare (‖w‖ ^ 2 / μ ^ 2)
  have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 / μ ^ 2) _ w :=
    ((hasFDerivAt_id w).norm_sq).mul_const (μ ^ 2)⁻¹
  have h2 := (((hasDerivAt_id _).const_mul (1 - u)).add (hd.const_mul u)).comp_hasFDerivAt w h1
  have h3 := (h2.const_mul (μ ^ 2)).unique (hA.norm_sq.congr_of_eventuallyEq ?_)
  · have h4 : 0 < 1 - u + u * c := by
      rcases hu.1.eq_or_lt with h | h
      · simp [← h]
      · linarith [mul_pos h hc, hu.2]
    have h5 : v.re * w.re + v.im * w.im = 0 := by
      have h5 := DFunLike.congr_fun h3 v
      simp only [hv, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_zero,
        smul_zero] at h5
      simpa [hμ.ne', h4.ne', ← mul_add] using h5
    have h6 : HasDerivAt (rayFactor u) _ (‖w‖ ^ 2 / μ ^ 2) := (((contDiffAt_rayFactor hu hs).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have h7 := (Complex.ofRealCLM.hasFDerivAt.comp w (h6.comp_hasFDerivAt w h1)).mul
      (hasFDerivAt_id w)
    have h8 := DFunLike.congr_fun (h7.unique hA) v
    simp only [hv, add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply] at h8
    have h9 : (innerSL ℝ w) v = 0 := by
      simpa [Complex.inner, mul_comm] using h5
    simp [h9] at h8
    exact h8.resolve_left (rayFactor_pos hu hs).ne'
  · filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact (norm_rayMap_sq hμ hu hz).symm

theorem contDiffAt_rayMap : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => rayMap μ p.1 p.2) (u, w) := by
  have hs : 0 < ‖w‖ ^ 2 / μ ^ 2 := div_pos (pow_pos (norm_pos_iff.2 hw) 2) (pow_pos hμ 2)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (ContDiffAt.comp (u, w)
    (contDiffAt_rayFactor hu hs) (contDiffAt_fst.prodMk ((contDiff_snd.norm_sq ℝ).div_const
      _).contDiffAt))).mul contDiffAt_snd

theorem norm_rayMap_lt (h : ‖w‖ < 2 * μ) : ‖rayMap μ u w‖ < 2 * μ := by
  have hs : ‖w‖ ^ 2 / μ ^ 2 < 4 := by
    rw [div_lt_iff₀ (pow_pos hμ 2)]
    nlinarith [norm_nonneg w]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [norm_rayMap_sq hμ hu hw]
  have h1 := pushSquare_lt hs
  have h2 : (1 - u) * (‖w‖ ^ 2 / μ ^ 2) + u * pushSquare (‖w‖ ^ 2 / μ ^ 2) < 4 := by
    rcases hu.1.eq_or_lt with h | h
    · simpa [← h] using hs
    · nlinarith [mul_pos h (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hs.le)]
  nlinarith [pow_pos hμ 2]

omit hu in
theorem lt_norm_rayMap : μ < ‖rayMap μ 1 w‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_rayMap_sq hμ ⟨zero_le_one, le_rfl⟩ hw, sub_self, zero_mul, zero_add, one_mul]
  exact lt_mul_of_one_lt_right (pow_pos hμ 2) (one_lt_pushSquare (div_pos (pow_pos
    (norm_pos_iff.2 hw) 2) (pow_pos hμ 2)))

omit hu in
theorem rayMap_eq (h : u = 0 ∨ 3 * μ ^ 2 ≤ ‖w‖ ^ 2) : rayMap μ u w = w := by
  rw [rayMap, rayFactor_eq_one (div_pos (pow_pos (norm_pos_iff.2 hw) 2) (pow_pos hμ 2))
    (h.imp_right fun h => (le_div_iff₀ (pow_pos hμ 2)).2 h), Complex.ofReal_one, one_mul]

theorem eq_of_rayMap_eq {w' : ℂ} (hw' : w' ≠ 0) (h : rayMap μ u w = rayMap μ u w') : w = w' := by
  have h1 : StrictMono fun s => (1 - u) * s + u * pushSquare s :=
      strictMono_of_deriv_pos fun s => by
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_pushSquare s
    have h1 : HasDerivAt (fun s => (1 - u) * s + u * pushSquare s) ((1 - u) * 1 + u * c) s :=
      ((hasDerivAt_id' s).const_mul (1 - u)).add (hd.const_mul u)
    rw [h1.deriv]
    rcases hu.1.eq_or_lt with h | h
    · simp [← h]
    · linarith [mul_pos h hc, hu.2]
  have h2 := congrArg (‖·‖ ^ 2) h
  simp only [norm_rayMap_sq hμ hu hw, norm_rayMap_sq hμ hu hw'] at h2
  have h3 := h1.injective (mul_left_cancel₀ (pow_pos hμ 2).ne' h2)
  have hs : 0 < ‖w‖ ^ 2 / μ ^ 2 := div_pos (pow_pos (norm_pos_iff.2 hw) 2) (pow_pos hμ 2)
  rw [rayMap, rayMap, ← h3] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (rayFactor_pos hu hs).ne') h

end RayMap

/-! ### Strands in the ring -/

/-- The time of the map along the rays over a point of the ring, which is zero off a neighbourhood
of the slits. -/
def pushTime (r R₀ R t : ℝ) (q : ℂ × ℂ) : ℝ :=
  Real.smoothTransition t * (Real.smoothTransition (2 - 4 * ringLog q ^ 2 / r ^ 2) *
    RingHole.discCut R₀ ((R₀ + R) / 2) q)

theorem pushTime_mem (r R₀ R t : ℝ) (q : ℂ × ℂ) : pushTime r R₀ R t q ∈ Icc (0 : ℝ) 1 :=
  have h1 (t : ℝ) := And.intro (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
  ⟨mul_nonneg (h1 _).1 (mul_nonneg (h1 _).1 (h1 _).1),
    mul_le_one₀ (h1 _).2 (mul_nonneg (h1 _).1 (h1 _).1) (mul_le_one₀ (h1 _).2 (h1 _).1 (h1 _).2)⟩

theorem contDiffAt_ringLog {q : ℂ × ℂ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ ringLog q :=
  contDiffOn_log_norm.contDiffAt ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hq)

theorem contDiffAt_pushTime (r R₀ R : ℝ) {p : ℝ × (ℂ × ℂ)} (hp : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => pushTime r R₀ R p.1 p.2) p := by
  refine (Real.smoothTransition.contDiffAt.comp p contDiffAt_fst).mul
    ((Real.smoothTransition.contDiffAt.comp p (contDiffAt_const.sub ((contDiffAt_const.mul
      (((contDiffAt_ringLog hp).comp p contDiffAt_snd).pow 2)).div_const _))).mul
        ((RingHole.contDiff_discCut _ _).contDiffAt.comp p contDiffAt_snd))

namespace RingHole

variable (F : RingHole) (r R₀ R : ℝ)

/-- The value of `F` at the point to which a point is moved. -/
def pushed (t : ℝ) (q : ℂ × ℂ) : ℂ := rayMap (3 * r / 2) (pushTime r R₀ R t q) (F q)

/-- The points near the strands are moved away from them. -/
def push (a : ℝ → ℂ) (t : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1, q.2 * Complex.exp ((Complex.log (1 - F.pushed r R₀ R t q / a (ringLog q)) -
    Complex.log (1 - F q / a (ringLog q))) / 2))

/-- The part near the slits. -/
def nearPart : Set (ℂ × ℂ) := {q | q ∈ F.part ∧ |ringLog q| < 2 * r ∧ ‖q.2‖ < R₀ ∧ ‖F q‖ < 3 * r}

variable {F r R₀ R} {F₀ : RingHole} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c : ℝ}

theorem continuousAt_hole {q : ℂ × ℂ} (hq : q ∈ F.part) : ContinuousAt F q :=
  F.contDiffOn.continuousOn.continuousAt ((isOpen_ring 3).mem_nhds hq.1)

theorem isOpen_nearPart : IsOpen (F.nearPart r R₀) := isOpen_iff_mem_nhds.2 fun q hq => by
  filter_upwards [F.part.2.mem_nhds hq.1,
    (contDiffAt_ringLog hq.1.1.1).continuousAt.abs.eventually_lt continuousAt_const hq.2.1,
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq.2.2.1,
    (continuousAt_hole hq.1).norm.eventually_lt continuousAt_const hq.2.2.2] with p h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

section Push

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
include h hr

/-- Off this part the points do not move. -/
theorem eventually_pushed_eq {q : ℂ × ℂ} (hq : q ∈ F.part) (hq' : q ∉ F.nearPart r R₀) :
    ∀ᶠ p in 𝓝 q, ∀ t, F.pushed r R₀ R t p = F p := by
  have hr0 := hr.pos
  have hμ : 0 < 3 * r / 2 := by linarith
  have key : (∀ᶠ p in 𝓝 q, (∀ t, pushTime r R₀ R t p = 0) ∨ 3 * (3 * r / 2) ^ 2 ≤ ‖F p‖ ^ 2) →
      ∀ᶠ p in 𝓝 q, ∀ t, F.pushed r R₀ R t p = F p := fun h1 => by
    filter_upwards [h1, F.part.2.mem_nhds hq] with p hp hp' t
    exact rayMap_eq hμ hp'.2 (hp.imp_left fun h => h t)
  have h1 (x : ℝ) := And.intro (Real.smoothTransition.nonneg x) (Real.smoothTransition.le_one x)
  by_cases hy : 2 * r ≤ |ringLog q|
  · refine key ?_
    filter_upwards [continuousAt_const.eventually_lt (contDiffAt_ringLog hq.1.1).continuousAt.abs
      (show r < |ringLog q| by linarith)] with p hp
    refine .inl fun t => ?_
    rw [pushTime, Real.smoothTransition.zero_of_nonpos (x := 2 - _), zero_mul, mul_zero]
    rw [sub_nonpos, le_div_iff₀ (pow_pos hr0 2), ← sq_abs (ringLog p)]
    nlinarith
  by_cases hF : 3 * r ≤ ‖F q‖
  · refine key ?_
    filter_upwards [continuousAt_const.eventually_lt ((continuousAt_hole hq).norm.pow 2)
      (show 3 * (3 * r / 2) ^ 2 < ‖F q‖ ^ 2 by nlinarith)] with p hp
    exact .inr hp.le
  · refine key ?_
    rw [not_le] at hy hF
    have h2 : R ≤ ‖q.2‖ := by
      by_contra! h2
      exact hq' ⟨hq, hy, h.norm_snd_lt hr hq.1.1 (hy.le.trans hr.lt.le) h2 hF.le, hF⟩
    have h3 := h.radius_lt
    have h4 := h.radius_pos
    filter_upwards [continuousAt_const.eventually_lt continuous_snd.norm.continuousAt
      (show (R₀ + R) / 2 < ‖q.2‖ by linarith)] with p hp
    refine .inl fun t => ?_
    rw [pushTime, discCut_of_ge h4 (by linarith) hp.le, mul_zero, mul_zero]

omit h hr in
theorem push_eq_of_pushed_eq {t : ℝ} {q : ℂ × ℂ} (hq : F.pushed r R₀ R t q = F q) :
    F.push r R₀ R a t q = q := by
  simp [push, hq]

omit h in
theorem lt_norm_coeff {y : ℝ} (hy : |y| ≤ 2 * r) : 3 * r < ‖a y‖ := by
  have h1 := hr.norm_sub_lt hy
  have h2 := norm_sub_norm_le (a 0) (a y)
  rw [norm_sub_rev] at h2
  linarith

omit h in
theorem pushed_ne_zero (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ F.part) : F.pushed r R₀ R t q ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (rayFactor_pos (pushTime_mem _ _ _ _ _) (div_pos (pow_pos
    (norm_pos_iff.2 hq.2) 2) (pow_pos (by linarith [hr.pos]) 2))).ne') hq.2

/-- The square roots near the slits. -/
theorem push_of_mem (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ F.nearPart r R₀) :
    F.push r R₀ R a t q ∈ F.nearPart r R₀ ∧ F (F.push r R₀ R a t q) = F.pushed r R₀ R t q ∧
      (F.push r R₀ R a t q).2 ^ 2 + a (ringLog q) = F.pushed r R₀ R t q := by
  have hr0 := hr.pos
  have h1 := lt_norm_coeff hr hq.2.1.le
  have h2 : ‖F.pushed r R₀ R t q‖ < 3 * r := by
    have h2 := norm_rayMap_lt (μ := 3 * r / 2) (by linarith) (pushTime_mem r R₀ R t q) hq.1.2
      (by linarith [hq.2.2.2])
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    exact h2
  have h3 : a (ringLog q) ≠ 0 := norm_pos_iff.1 (by linarith)
  have h4 {x : ℂ} (hx : ‖x‖ < 3 * r) : 1 - x / a (ringLog q) ≠ 0 := fun h4 => by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq h3] at h4
    rw [h4] at hx
    linarith
  have h5 := h.new_eq hq.1.1.1 (hq.2.1.trans (hr.lt.trans h.length_lt)) (hq.2.2.1.trans h.radius_lt)
  have h6 : (F.push r R₀ R a t q).2 ^ 2 + a (ringLog q) = F.pushed r R₀ R t q := by
    have h6 := h4 hq.2.2.2
    show (q.2 * Complex.exp _) ^ 2 + _ = _
    rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_sub, Complex.exp_log (h4 h2), Complex.exp_log h6, eq_sub_of_add_eq h5.symm]
    field_simp
    have h7 : a (ringLog q) - F q ≠ 0 := fun h7 => h6 (by
      rw [← sub_eq_zero.1 h7, div_self h3, sub_self])
    field_simp
    ring
  have h7 : ‖(F.push r R₀ R a t q).2‖ < R₀ := by
    refine lt_of_pow_lt_pow_left₀ 2 h.radius_pos.le ?_
    rw [← norm_pow, eq_sub_of_add_eq h6]
    linarith [norm_sub_le (F.pushed r R₀ R t q) (a (ringLog q)),
      hr.norm_lt (hq.2.1.le.trans hr.lt.le)]
  have h8 : F (F.push r R₀ R a t q) = F.pushed r R₀ R t q :=
    (h.new_eq (q := F.push r R₀ R a t q) hq.1.1.1 (hq.2.1.trans (hr.lt.trans h.length_lt))
      (h7.trans h.radius_lt)).trans h6
  refine ⟨⟨⟨⟨hq.1.1.1, ?_⟩, ?_⟩, hq.2.1, h7, h8 ▸ h2⟩, h8, h6⟩
  · have h9 := h.sq_add_sq_le
    have h10 : |ringLog q| < c := hq.2.1.trans (hr.lt.trans h.length_lt)
    show ringLog q ^ 2 + ‖(F.push r R₀ R a t q).2‖ ^ 2 < 3 ^ 2
    rw [← sq_abs]
    nlinarith [abs_nonneg (ringLog q), norm_nonneg (F.push r R₀ R a t q).2, h7.trans h.radius_lt]
  · rw [h8]
    exact pushed_ne_zero hr t hq.1

theorem push_mem (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ F.part) :
    F.push r R₀ R a t q ∈ F.part ∧ F (F.push r R₀ R a t q) = F.pushed r R₀ R t q := by
  by_cases hq' : q ∈ F.nearPart r R₀
  · have h1 := push_of_mem h hr t hq'
    exact ⟨h1.1.1, h1.2.1⟩
  · have h1 := (eventually_pushed_eq h hr hq hq').self_of_nhds t
    rw [push_eq_of_pushed_eq h1, h1]
    exact ⟨hq, rfl⟩

omit h in
theorem contDiffAt_pushed (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ F.part) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => F.pushed r R₀ R p.1 p.2) (t, q) :=
  (contDiffAt_rayMap (μ := 3 * r / 2) (by linarith [hr.pos]) (pushTime_mem r R₀ R t q) hq.2).comp
    (t, q) (f := fun p : ℝ × (ℂ × ℂ) => (pushTime r R₀ R p.1 p.2, F p.2))
      ((contDiffAt_pushTime r R₀ R (p := (t, q)) hq.1.1).prodMk ((F.contDiffOn.contDiffAt
        ((isOpen_ring 3).mem_nhds hq.1)).comp (t, q) contDiffAt_snd))

theorem contDiffAt_push (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ F.part) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => F.push r R₀ R a p.1 p.2) (t, q) := by
  by_cases hq' : q ∈ F.nearPart r R₀
  · have h1 := lt_norm_coeff hr hq'.2.1.le
    have h2 : a (ringLog q) ≠ 0 := h.coeff_ne_zero _
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => a (ringLog p.2)) (t, q) :=
      h.contDiff_coeff.contDiffAt.comp (t, q) (f := fun p : ℝ × (ℂ × ℂ) => ringLog p.2)
        (ContDiffAt.comp (t, q) (g := ringLog) (contDiffAt_ringLog hq.1.1) contDiffAt_snd)
    have h4 {f : ℝ × (ℂ × ℂ) → ℂ} (hf : ContDiffAt ℝ ∞ f (t, q)) (hf' : ‖f (t, q)‖ < 3 * r) :
        ContDiffAt ℝ ∞ (fun p => Complex.log (1 - f p / a (ringLog p.2))) (t, q) := by
      have h5 : ContDiffAt ℝ ∞ (fun p => f p / a (ringLog p.2)) (t, q) := hf.mul (h3.inv h2)
      refine ((Complex.contDiffAt_log (n := ∞) ?_).restrict_scalars ℝ).comp (t, q)
        (contDiffAt_const.sub h5)
      rw [sub_eq_add_neg]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 h2)]
      exact hf'.trans h1
    have h5 := push_of_mem h hr t hq'
    exact contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.mul (((h4 (contDiffAt_pushed hr t hq)
      (h5.2.1 ▸ h5.1.2.2.2)).sub (h4 ((F.contDiffOn.contDiffAt ((isOpen_ring 3).mem_nhds
        hq.1)).comp (t, q) contDiffAt_snd) hq'.2.2.2)).div_const 2).cexp)
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_pushed_eq h hr hq hq')]
      with p hp using push_eq_of_pushed_eq (hp p.1)

omit hr in
/-- On the part near the slits the time depends only on the first coordinate. -/
theorem pushTime_of_mem (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ F.nearPart r R₀) :
    pushTime r R₀ R t q =
      Real.smoothTransition t * Real.smoothTransition (2 - 4 * ringLog q ^ 2 / r ^ 2) := by
  rw [pushTime, discCut_of_le h.radius_pos (by linarith [h.radius_lt]) hq.2.2.1.le, mul_one]

theorem eq_of_push_eq (t : ℝ) {q p : ℂ × ℂ} (hq : q ∈ F.part) (hp : p ∈ F.part)
    (hqp : F.push r R₀ R a t q = F.push r R₀ R a t p) : q = p := by
  have hq' := fun h1 => push_eq_of_pushed_eq (a := a)
    ((eventually_pushed_eq h hr hq h1).self_of_nhds t)
  have hp' := fun h1 => push_eq_of_pushed_eq (a := a)
    ((eventually_pushed_eq h hr hp h1).self_of_nhds t)
  by_cases h1 : q ∈ F.nearPart r R₀
  · by_cases h2 : p ∈ F.nearPart r R₀
    · have h3 : q.1 = p.1 := (Prod.ext_iff.1 hqp).1
      have h4 : ringLog q = ringLog p := congrArg (fun z => Real.log ‖z‖) h3
      have h5 : F q = F p := by
        have h5 := (push_of_mem h hr t h1).2.1.symm.trans
          ((congrArg F hqp).trans (push_of_mem h hr t h2).2.1)
        rw [pushed, pushed, pushTime_of_mem h t h1, pushTime_of_mem h t h2, h4] at h5
        have h6 := pushTime_mem r R₀ R t p
        rw [pushTime_of_mem h t h2] at h6
        exact eq_of_rayMap_eq (by linarith [hr.pos]) h6 hq.2 hp.2 h5
      have h6 : F.pushed r R₀ R t q = F.pushed r R₀ R t p :=
        (push_of_mem h hr t h1).2.1.symm.trans ((congrArg F hqp).trans (push_of_mem h hr t h2).2.1)
      have h7 := congrArg Prod.snd hqp
      simp only [push, h4, h5, h6] at h7
      exact Prod.ext h3 (mul_right_cancel₀ (Complex.exp_ne_zero _) h7)
    · exact absurd (hp' h2 ▸ hqp ▸ (push_of_mem h hr t h1).1) h2
  · by_cases h2 : p ∈ F.nearPart r R₀
    · exact absurd (hq' h1 ▸ hqp ▸ (push_of_mem h hr t h2).1) h1
    · rw [← hq' h1, hqp, hp' h2]

/-- The derivative is injective. -/
theorem eq_zero_of_fderiv_push (t : ℝ) {q : ℂ × ℂ} (hq : q ∈ F.part) {v : ℂ × ℂ}
    (hv : fderiv ℝ (F.push r R₀ R a t) q v = 0) : v = 0 := by
  by_cases hq' : q ∈ F.nearPart r R₀
  · have hd : HasFDerivAt (F.push r R₀ R a t) (fderiv ℝ (F.push r R₀ R a t) q) q :=
      (((contDiffAt_push h hr t hq).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasFDerivAt
    have h1 : v.1 = 0 := by
      have h1 := DFunLike.congr_fun ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).unique hd.fst) v
      exact h1.trans (congrArg Prod.fst hv)
    have h2 : HasFDerivAt (fun z => F.push r R₀ R a t (q.1, z)) _ q.2 := hd.comp q.2
      (f := fun z => (q.1, z)) ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
    set u := Real.smoothTransition t * Real.smoothTransition (2 - 4 * ringLog q ^ 2 / r ^ 2)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      mem_of_eq_of_mem (pushTime_of_mem h t hq').symm (pushTime_mem r R₀ R t q)
    have hμ : 0 < 3 * r / 2 := by linarith [hr.pos]
    have h3 {p : ℂ × ℂ} (hp : p ∈ F.nearPart r R₀) : F p = p.2 * p.2 + a (ringLog p) := by
      rw [← sq]
      exact h.new_eq hp.1.1.1 (hp.2.1.trans (hr.lt.trans h.length_lt)) (hp.2.2.1.trans h.radius_lt)
    have hF : q.2 * q.2 + a (ringLog q) ≠ 0 := h3 hq' ▸ hq.2
    have h4 : HasFDerivAt (rayMap (3 * r / 2) u) _ (q.2 * q.2 + a (ringLog q)) :=
      (((contDiffAt_rayMap hμ hu hF).comp _ (contDiffAt_const.prodMk
        contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have h5 := h4.comp q.2 (((hasFDerivAt_id q.2).mul (hasFDerivAt_id q.2)).add_const
      (a (ringLog q)))
    have h6 := ((h2.snd.mul h2.snd).add_const (a (ringLog q))).unique
      (h5.congr_of_eventuallyEq ?_)
    · have h7 := DFunLike.congr_fun h6 v.2
      have hv' : ((0, v.2) : ℂ × ℂ) = v := Prod.ext h1.symm rfl
      have h8 : fderiv ℝ (F.push r R₀ R a t) q (0, v.2) = 0 := by rw [hv', hv]
      simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, _root_.zero_apply, ContinuousLinearMap.id_apply, h8,
        map_zero, smul_zero, add_zero] at h7
      have h9 : q.2 * v.2 + q.2 * v.2 = 0 := eq_zero_of_hasFDerivAt_rayMap hμ hu hF h4 h7.symm
      have h10 : q.2 ≠ 0 := fun h10 => by
        have h11 := h3 hq'
        rw [h10, mul_zero, zero_add] at h11
        have h12 := lt_norm_coeff hr hq'.2.1.le
        rw [← h11] at h12
        exact h12.not_gt hq'.2.2.2
      rw [← two_mul, mul_eq_zero, mul_eq_zero] at h9
      exact Prod.ext h1 ((h9.resolve_left two_ne_zero).resolve_left h10)
    · have h7 : ∀ᶠ z in 𝓝 q.2, (q.1, z) ∈ F.nearPart r R₀ :=
        (Continuous.prodMk_right q.1).continuousAt.eventually (isOpen_nearPart.mem_nhds hq')
      filter_upwards [h7] with z hz
      have h8 := (push_of_mem h hr t hz).2.2
      rw [sq, pushed, pushTime_of_mem h t hz, h3 hz] at h8
      exact h8
  · have h1 : F.push r R₀ R a t =ᶠ[𝓝 q] id := (eventually_pushed_eq h hr hq hq').mono fun p hp =>
      push_eq_of_pushed_eq (hp t)
    rw [h1.fderiv_eq, fderiv_id] at hv
    exact hv

/-- The discs across the strands are avoided. -/
theorem lt_norm_push {q : ℂ × ℂ} (hq : q ∈ F.part) (hy : |ringLog q| < r / 2)
    (hR : ‖(F.push r R₀ R a 1 q).2‖ < R₀) : 3 * r / 2 < ‖F (F.push r R₀ R a 1 q)‖ := by
  have hr0 := hr.pos
  by_cases hq' : q ∈ F.nearPart r R₀
  · rw [(push_mem h hr 1 hq).2, pushed, pushTime_of_mem h 1 hq', Real.smoothTransition.one, one_mul,
      Real.smoothTransition.one_of_one_le]
    · exact lt_norm_rayMap (by linarith) hq.2
    · have h1 : 4 * ringLog q ^ 2 / r ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hr0 2), ← sq_abs]
        nlinarith [abs_nonneg (ringLog q)]
      linarith
  · have h1 := (eventually_pushed_eq h hr hq hq').self_of_nhds 1
    rw [push_eq_of_pushed_eq h1] at hR ⊢
    by_contra! h2
    exact hq' ⟨hq, by linarith, hR, by linarith⟩

/-- The map of the ring lifts to the covering. -/
theorem exists_slitPush (m : ℕ) : ∃ p : F.piece m → F.piece m, Piece.IsPart p ∧
    (∃ S : SpinTurn (F.piece m), S.IsTurn p ∧ (∀ x, S.left x = 1 ∧ S.right x = 1) ∧
      ∀ x, F.base m x ∉ F.nearPart r R₀ → S.IsReflAt x ∧ p x = x) ∧
    ∀ x, F.base m (p x) = F.push r R₀ R a 1 (F.base m x) := by
  let P : ℝ × (ℂ × ℂ) → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    ringMatrix (fderiv ℝ (F.push r R₀ R a p.1) p.2)
  have hP (i j : Fin 4) : ContDiffOn ℝ ∞ (fun p => P p i j) (univ ×ˢ F.part) := fun p hp => by
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => fderiv ℝ (F.push r R₀ R a p.1) p.2) p :=
      ContDiffAt.fderiv (f := fun p : ℝ × (ℂ × ℂ) => F.push r R₀ R a p.1) (n := ∞) (m := ∞)
        ((contDiffAt_push h hr p.1 hp.2).comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
          contDiffAt_snd (by simp)
    exact ((ringDual j).contDiff.contDiffAt.comp p
      (h2.clm_apply contDiffAt_const)).contDiffWithinAt
  have hP1 {t : ℝ} {q : ℂ × ℂ} (h : F.push r R₀ R a t =ᶠ[𝓝 q] id) : P (t, q) = 1 := by
    show ringMatrix (fderiv ℝ _ q) = 1
    rw [h.fderiv_eq, fderiv_id, ringMatrix_id]
  have hfar {q : ℂ × ℂ} (hq : q ∈ F.part) (hq' : q ∉ F.nearPart r R₀) (t : ℝ) :
      F.push r R₀ R a t =ᶠ[𝓝 q] id := (eventually_pushed_eq h hr hq hq').mono fun p hp =>
    push_eq_of_pushed_eq (hp t)
  have hμ : 0 < 3 * r / 2 := by linarith [hr.pos]
  have hs {q : ℂ × ℂ} (hq : q ∈ F.part) : 0 < ‖F q‖ ^ 2 / (3 * r / 2) ^ 2 :=
    div_pos (pow_pos (norm_pos_iff.2 hq.2) 2) (pow_pos hμ 2)
  let k (q : ℂ × ℂ) : ℝ := rayFactor (pushTime r R₀ R 1 q) (‖F q‖ ^ 2 / (3 * r / 2) ^ 2)
  have hk {q : ℂ × ℂ} (hq : q ∈ F.part) : 0 < k q := rayFactor_pos (pushTime_mem _ _ _ _ _) (hs hq)
  have hkc : ContinuousOn k F.part := fun q hq => by
    have h1 : ContinuousAt (fun q => pushTime r R₀ R 1 q) q := ((contDiffAt_pushTime r R₀ R
      (p := (1, q)) hq.1.1).comp q (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
    exact ((contDiffAt_rayFactor (pushTime_mem r R₀ R 1 q) (hs hq)).continuousAt.comp
      (f := fun q => (pushTime r R₀ R 1 q, ‖F q‖ ^ 2 / (3 * r / 2) ^ 2)) (h1.prodMk
        (((continuousAt_hole hq).norm.pow 2).div_const _))).continuousWithinAt
  have hg : MapsTo (F.push r R₀ R a 1) F.part F.part := fun q hq => (push_mem h hr 1 hq).1
  have hroot : ∀ i, ∀ q ∈ F.part, F.label m i (F.push r R₀ R a 1 q) =
      (![fun q => (√(k q) : ℂ), fun _ => 1] : Fin 2 → ℂ × ℂ → ℂ) i q ^ 2 * F.label m i q :=
    Fin.forall_fin_two.2 ⟨fun q hq => by
      show q.1 ^ m * F (F.push r R₀ R a 1 q) = (√(k q) : ℂ) ^ 2 * (q.1 ^ m * F q)
      rw [(push_mem h hr 1 hq).2, ← Complex.ofReal_pow, Real.sq_sqrt (hk hq).le, mul_left_comm]
      rfl, fun q _ => by
      show q.1 = 1 ^ 2 * q.1
      rw [one_pow, one_mul]⟩
  obtain ⟨h1, S, hS, hS1, hSr⟩ := IsLabelling.exists_spinTurn_map (hA := F.isLabelling m)
    (hA' := F.isLabelling m) (hE := finrank_ring) (hE' := finrank_ring)
    (he := isLocalFrameOn_ringFrame) (he' := isLocalFrameOn_ringFrame) hg hroot
    (fun q hq => (((contDiffAt_push h hr 1 hq).comp q
      (contDiffAt_const.prodMk contDiffAt_id)).contMDiffAt).contMDiffWithinAt)
    (Fin.forall_fin_two.2 ⟨Complex.continuous_ofReal.comp_continuousOn hkc.sqrt,
      continuousOn_const⟩) (fun q hq p hp => eq_of_push_eq h hr 1 hq hp)
    (P := P) (fun i j => contMDiffOn_time_prod_iff.2 (hP i j))
    (fun t q hq => det_ringMatrix_ne_zero fun v => eq_zero_of_fderiv_push h hr t hq)
    (fun q hq => hP1 (Filter.eventually_of_mem (F.part.2.mem_nhds hq) fun p hp =>
      push_eq_of_pushed_eq (rayMap_eq hμ hp.2 (.inl (by
        rw [pushTime, Real.smoothTransition.zero, zero_mul])))))
    (fun i q hq => by
      rw [mfderiv_eq_fderiv]
      exact (sum_ringMatrix_smul _ i).symm)
  refine ⟨_, h1, ⟨S, hS, hS1, fun x hx => ?_⟩, fun x => IsLabelling.base_map hg hroot x⟩
  have h2 := hfar (IsLabelling.base_mem x) hx
  refine ⟨hSr x fun t => hP1 (h2 t), IsLabelling.ext ((IsLabelling.base_map hg hroot x).trans
    (h2 1).self_of_nhds) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
  · refine (IsLabelling.root_map hg hroot 0 x).trans ?_
    have h3 : F.pushed r R₀ R 1 (F.base m x) = F (F.base m x) :=
      (eventually_pushed_eq h hr (IsLabelling.base_mem x) hx).self_of_nhds 1
    have h4 : (k (F.base m x) : ℂ) = 1 := mul_right_cancel₀ (b := F (F.base m x))
      (IsLabelling.base_mem x : F.base m x ∈ F.part).2 (h3.trans (one_mul _).symm)
    show (√(k (F.base m x)) : ℂ) * _ = _
    rw [Complex.ofReal_eq_one.1 h4, Real.sqrt_one, Complex.ofReal_one, one_mul]
  · exact (IsLabelling.root_map hg hroot 1 x).trans (one_mul _)

/-- The lift avoids the slits. -/
theorem slit_of_eq_push {m : ℕ} {x y : F.piece m}
    (hxy : F.base m y = F.push r R₀ R a 1 (F.base m x)) :
    -F.slit m r ε R₀ R y ∈ Complex.slitPlane ∧ r / 2 ≤ ‖F.slit m r ε R₀ R y‖ := by
  have hr0 := hr.pos
  have hr1 := hr.lt.trans h.length_lt
  have hc : c ^ 2 + R ^ 2 ≤ 4 := h.sq_add_sq_le
  have hR : 0 < R := h.radius_pos.trans h.radius_lt
  have hr2 : r < 1 := by nlinarith
  have hy : F.base m y ∈ F.part := IsLabelling.base_mem y
  have him : |(F.slit m r ε R₀ R y).im| = |ringLog (F.base m y)| := by
    rw [slit]
    rcases h.sign_eq with h1 | h1 <;> simp [h1]
  rcases le_or_gt (r / 2) |ringLog (F.base m y)| with h1 | h1
  · rw [← him] at h1
    refine ⟨.inr ?_, h1.trans (Complex.abs_im_le_norm _)⟩
    rw [Complex.neg_im, neg_ne_zero, ← abs_pos]
    linarith
  · have h2 : (F.slit m r ε R₀ R y).re ≤ -(r / 2) := by
      have h2 : (F.slit m r ε R₀ R y).re =
        discCut R₀ R (F.base m y) * (r - ‖F (F.base m y)‖ + 1) - 1 := rfl
      rcases lt_or_ge ‖(F.base m y).2‖ R₀ with h3 | h3
      · have h4 := lt_norm_push h hr (q := F.base m x) (IsLabelling.base_mem x)
          (by rwa [hxy] at h1) (by rwa [hxy] at h3)
        rw [h2, discCut_of_le h.radius_pos h.radius_lt h3.le, hxy]
        linarith
      · rcases le_or_gt R ‖(F.base m y).2‖ with h4 | h4
        · rw [h2, discCut_of_ge h.radius_pos h.radius_lt h4]
          linarith
        · have h5 : 3 * r < ‖F (F.base m y)‖ := by
            by_contra! h5
            exact h3.not_gt (h.norm_snd_lt hr hy.1.1 (by linarith [hr.lt]) h4 h5)
          have h6 : 0 ≤ discCut R₀ R (F.base m y) := Real.smoothTransition.nonneg _
          have h7 : discCut R₀ R (F.base m y) ≤ 1 := Real.smoothTransition.le_one _
          rw [h2]
          rcases le_or_gt (r - ‖F (F.base m y)‖ + 1) 0 with h8 | h8
          · linarith [mul_nonpos_of_nonneg_of_nonpos h6 h8]
          · linarith [mul_le_of_le_one_left h8.le h7]
    refine ⟨.inl ?_, le_trans ?_ (Complex.abs_re_le_norm _)⟩
    · rw [Complex.neg_re]
      linarith
    · rw [le_abs]
      exact .inr (by linarith)

/-- **The new covering in the slit sum.** -/
theorem exists_isPart_slitSum {m : ℕ} {T : F.piece m → F.piece m} {χ : F.piece m → ℝ}
    (hχ0 : ∀ x, 4 < ringHeight (F.base m x) → χ x = 0) {W : Piece (Fin 2 → ℤˣ) pairTwist}
    {l k : F.piece m → W}
    (hW : Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k) :
    ∃ p : F.piece m → F.piece m, Piece.IsPart (l ∘ p) ∧
      (∃ S : SpinTurn (F.piece m), S.IsTurn (l ∘ p) ∧
        (∀ x, unitI = star (S.left x) * unitI * S.left x) ∧
        ∀ x, 4 < ringHeight (F.base m x) → S.IsReflAt x) ∧
      (∀ x, 4 < ringHeight (F.base m x) → p x = x) ∧
      (∀ x, F.base m (p x) = F.push r R₀ R a 1 (F.base m x)) ∧
      ∀ x, -F.slit m r ε R₀ R (p x) ∈ Complex.slitPlane ∧ r / 2 ≤ ‖F.slit m r ε R₀ R (p x)‖ := by
  obtain ⟨p, hp, ⟨S, hS, hS1, hSr⟩, hpb⟩ := exists_slitPush h hr m
  have hs (x : F.piece m) := slit_of_eq_push h hr (hpb x)
  have hfar {x : F.piece m} (hx : 4 < ringHeight (F.base m x)) : F.base m x ∉ F.nearPart r R₀ :=
    fun hx' => by
      have h1 := h.sq_add_sq_le
      have h2 := hx'.2.1.trans (hr.lt.trans h.length_lt)
      have h3 := hx'.2.2.1.trans h.radius_lt
      have h4 : 4 < ringLog (F.base m x) ^ 2 + ‖(F.base m x).2‖ ^ 2 := hx
      rw [← sq_abs] at h4
      nlinarith [abs_nonneg (ringLog (F.base m x)), norm_nonneg (F.base m x).2]
  let u (x : F.piece m) : ℍ[ℝ] :=
    unitQuaternion unitI (slitTurn (χ (p x)) (F.slit m r ε R₀ R (p x)))
  have hu1 (x : F.piece m) : ‖u x‖ = 1 := norm_unitQuaternion unitI_mul_self (norm_slitTurn _ _)
  have hsl := contMDiff_slit (F := F) (m := m) r ε R₀ R
  have hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u := contMDiff_unitQuaternion contMDiff_const fun x =>
    (contDiffAt_slitTurn (p := (χ (p x), F.slit m r ε R₀ R (p x))) (hs x).1).comp_contMDiffAt
      (f := fun x => (χ (p x), F.slit m r ε R₀ R (p x)))
      (((hW.contMDiff_cut.comp hp.contMDiff).prodMk_space (hsl.comp hp.contMDiff)) x)
  have hslG (g : Fin 2 → ℤˣ) (x : F.piece m) : F.slit m r ε R₀ R (g • x) = F.slit m r ε R₀ R x := by
    rw [slit, slit, base_smul]
  have huG (g : Fin 2 → ℤˣ) (x : F.piece m) : u (g • x) = u x := by
    simp only [u, hp.map_smul, hW.cut_smul, hslG]
  let S' : SpinTurn (F.piece m) := { S with
    left := u
    right := u
    contMDiff_left := hu
    contMDiff_right := hu
    norm_left := hu1
    norm_right := hu1
    left_smul := huG
    right_smul := huG }
  have hu0 {x : F.piece m} (hx : 4 < ringHeight (F.base m x)) : u x = 1 := by
    simp only [u, (hSr x (hfar hx)).2, hχ0 x hx, slitTurn_zero]
    simp [unitQuaternion]
  refine ⟨p, Piece.isPartOn_univ.1 (hW.isPartOn_left.comp (Piece.isPartOn_univ.2 hp) fun x _ =>
    (hs x).1), ⟨S', fun i x => ?_, fun x => ?_, fun x hx => ⟨hu0 hx, hu0 hx,
      (hSr x (hfar hx)).1.2.2⟩⟩, fun x hx => (hSr x (hfar hx)).2, hpb, hs⟩
  · have h1 : S'.matrix x = S.matrix x * pairTurn (u x) (u x) := by
      rw [SpinTurn.matrix, SpinTurn.matrix, (hS1 x).1, (hS1 x).2, pairTurn_one, mul_one]
    rw [mfderiv_comp_apply x ((hW.isPartOn_left.contMDiffAt (hs x).1).mdifferentiableAt (by simp))
      ((hp.contMDiff x).mdifferentiableAt (by simp)), hS, map_sum]
    simp only [_root_.map_smul, hW.mfderiv_left _ (hs x).1, h1]
    exact sum_smul_sum_smul _ _ _ _
  · have h1 : unitI * u x = u x * unitI := by
      simp only [u, unitQuaternion, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        one_mul]
    rw [mul_assoc, h1, ← mul_assoc, star_mul_self_of_norm_eq_one (hu1 x), one_mul]

end Push

end RingHole

end FurtherProofs.PropertyP
