/-
Derivatives in time of smooth paths of component tuples of a coordinate model.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Flow
import Canon.Lemmas.Gauge.CylinderDecay.Pairing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Derivatives in time

For a path of component tuples which is smooth in time and space together, the derivative in time
is again smooth, commutes with the partial derivatives in space and with integration against a
cut-off function, and that of a path of forms or connections is a path of forms.

## Main results

* `Gauge.CylinderDecay.hasDerivAt_pd_path`: time and space derivatives commute.
* `Gauge.CylinderDecay.hasDerivAt_curv_path`, `Gauge.CylinderDecay.hasDerivAt_covRot_path`: the
  derivatives of curvature and rotation.
* `Gauge.CylinderDecay.hasDerivAt_integral_mul_path`: differentiation under the integral.
* `Gauge.CylinderDecay.Model.isForm_velocity`, `Gauge.CylinderDecay.Model.IsFlow.isForm_velocity`:
  the derivatives of paths of forms and of connections are paths of forms.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set Coord}
  {F : ℝ → Coord → V} {t : ℝ} {x : Coord}

/-- A path of functions smooth in time and space is differentiable in time. -/
theorem hasDerivAt_path (hQ : IsOpen Q)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => F p.1 p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t)
    (hx : x ∈ Q) :
    HasDerivAt (fun s => F s x) (fderiv ℝ (fun p : ℝ × Coord => F p.1 p.2) (t, x) (1, 0)) t := by
  have h := ((hF.contDiffAt ((isOpen_Ioi.prod hQ).mem_nhds (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ Q from ⟨ht, hx⟩))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h

/-- The time derivative of a path of functions smooth in time and space is smooth in both. -/
theorem contDiffOn_deriv_path (hQ : IsOpen Q)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => F p.1 p.2) (Ioi 0 ×ˢ Q)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord => deriv (fun s => F s p.2) p.1) (Ioi 0 ×ˢ Q) :=
  ((hF.fderiv_of_isOpen (isOpen_Ioi.prod hQ) le_rfl).clm_apply contDiffOn_const).congr
    fun p hp => (hasDerivAt_path hQ hF hp.1 hp.2).deriv

/-- A slice at a positive time of a path of functions smooth in time and space is smooth. -/
theorem contDiffOn_slice
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => F p.1 p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t) :
    ContDiffOn ℝ ∞ (F t) Q :=
  hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => ⟨ht, hy⟩

/-- The partial derivatives in space of a path of functions are its derivatives in both variables
along the coordinate directions. -/
theorem pd_slice (hQ : IsOpen Q)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => F p.1 p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t)
    (hx : x ∈ Q) (i : Fin 3) :
    pd i (F t) x = fderiv ℝ (fun p : ℝ × Coord => F p.1 p.2) (t, x) (0, Pi.single i 1) := by
  have h := ((hF.contDiffAt ((isOpen_Ioi.prod hQ).mem_nhds (show (t, x) ∈ Ioi (0 : ℝ) ×ˢ Q from ⟨ht, hx⟩))).differentiableAt
    (by simp)).hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [pd]
  change HasFDerivAt (F t) _ x at h
  rw [h.fderiv]
  rfl

/-- A derivative of second order along two vectors, as the derivative along a line of the
derivative along the other vector. -/
theorem hasDerivAt_fderiv_line {G : ℝ × Coord → V} {p : ℝ × Coord}
    (h : DifferentiableAt ℝ (fderiv ℝ G) p) (v w : ℝ × Coord) :
    HasDerivAt (fun s : ℝ => fderiv ℝ G (p + s • v) w) (fderiv ℝ (fderiv ℝ G) p v w) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ G (p + s • v)) (fderiv ℝ (fderiv ℝ G) p v) 0 :=
    h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  simpa using h2.clm_apply (hasDerivAt_const 0 w)

/-- Derivatives in time and in space commute. -/
theorem hasDerivAt_pd_path (hQ : IsOpen Q)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => F p.1 p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t)
    (hx : x ∈ Q) (i : Fin 3) :
    HasDerivAt (fun s => pd i (F s) x) (pd i (fun y => deriv (fun s => F s y) t) x) t := by
  have hWo : IsOpen (Ioi (0 : ℝ) ×ˢ Q) := isOpen_Ioi.prod hQ
  have hmem : (t, x) ∈ Ioi (0 : ℝ) ×ˢ Q := ⟨ht, hx⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × Coord → V, G = fun p => F p.1 p.2 := ⟨_, rfl⟩
  have hGs : ContDiffOn ℝ ∞ G (Ioi 0 ×ˢ Q) := hG ▸ hF
  have hdd : DifferentiableAt ℝ (fderiv ℝ G) (t, x) :=
    ((hGs.fderiv_of_isOpen hWo le_rfl).contDiffAt (hWo.mem_nhds hmem)).differentiableAt
      (by exact WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have hsymm := (hGs.contDiffAt (hWo.mem_nhds hmem)).isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have ht' : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht
  have h1 := hasDerivAt_fderiv_line hdd (1, 0) (0, Pi.single i 1)
  have h1' : HasDerivAt (fun s => fderiv ℝ G (s, x) (0, Pi.single i 1))
      (fderiv ℝ (fderiv ℝ G) (t, x) (1, 0) (0, Pi.single i 1)) t := by
    have h2 := h1.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
    simp only [Function.comp_def, one_smul, id_eq] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp
  have e2 : pd i (fun y => deriv (fun s => F s y) t) x =
      fderiv ℝ (fderiv ℝ G) (t, x) (0, Pi.single i 1) (1, 0) := by
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ G (t, y) (1, 0)) x :=
      (hdd.comp x ((differentiableAt_const t).prodMk differentiableAt_fun_id)).clm_apply
        (differentiableAt_const _)
    rw [pd_congr (f' := fun y => fderiv ℝ G (t, y) (1, 0)) ?_ i, pd]
    · have h3 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Coord)).const_add x) (by simp)
      simp only [one_smul] at h3
      refine h3.unique ?_
      refine (hasDerivAt_fderiv_line hdd (0, Pi.single i 1) (1, 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      simp
    · filter_upwards [hQ.mem_nhds hx] with y hy
      rw [hG]
      exact (hasDerivAt_path hQ hF ht hy).deriv
  rw [e2, hsymm.eq]
  refine h1'.congr_of_eventuallyEq ?_
  filter_upwards [ht'] with s hs
  rw [hG]
  exact pd_slice hQ hF hs hx i

/-- The covariant derivative along a path of forms and connections has as derivative the covariant
derivative of the derivative and the bracket with the derivative of the connection. -/
theorem hasDerivAt_covd_path {a : ℝ → Fin 3 → Coord → Fib} {u : ℝ → Coord → Fib} (hQ : IsOpen Q)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => a p.1 i p.2) (Ioi 0 ×ˢ Q))
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => u p.1 p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t)
    (hx : x ∈ Q) (i : Fin 3) :
    HasDerivAt (fun s => covd (a s) i (u s) x)
      (covd (a t) i (fun y => deriv (fun s => u s y) t) x +
        br (deriv (fun s => a s i x) t) (u t x)) t := by
  have d1 := hasDerivAt_pd_path hQ hu ht hx i
  have d2 : HasDerivAt (fun s => br (a s i x) (u s x))
      (br (deriv (fun s => a s i x) t) (u t x) + br (a t i x) (deriv (fun s => u s x) t)) t := by
    have h := (br.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_path (F := fun s y => a s i y) hQ (ha i) ht hx).differentiableAt.hasDerivAt)).clm_apply
      (hasDerivAt_path hQ hu ht hx).differentiableAt.hasDerivAt
    exact h
  refine (d1.fun_add d2).congr_deriv ?_
  simp only [covd]
  abel

/-- The curvature along a path of connection forms has as derivative the rotation of the derivative
of the path. -/
theorem hasDerivAt_curv_path {a : ℝ → Fin 3 → Coord → Fib} (hQ : IsOpen Q)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => a p.1 i p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t)
    (hx : x ∈ Q) (i : Fin 3) :
    HasDerivAt (fun s => curv (a s) i x)
      (covRot (a t) (fun j y => deriv (fun s => a s j y) t) i x) t := by
  have d : ∀ k, HasDerivAt (fun s => a s k x) (deriv (fun s => a s k x) t) t := fun k =>
    (hasDerivAt_path (F := fun s y => a s k y) hQ (ha k) ht hx).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_pd_path (F := fun s y => a s (i + 2) y) hQ (ha (i + 2)) ht hx (i + 1)).fun_sub
    (hasDerivAt_pd_path (F := fun s y => a s (i + 1) y) hQ (ha (i + 1)) ht hx (i + 2))).fun_add
    ((br.hasFDerivAt.comp_hasDerivAt t (d (i + 1))).clm_apply (d (i + 2)))
  refine h.congr_deriv ?_
  simp only [covRot, covd, Function.comp_apply,
    br_swap (deriv (fun s => a s (i + 1) x) t) (a t (i + 2) x)]
  abel

/-- The rotation along a path of one-forms and connections has as derivative the rotation of the
derivative and brackets with the derivative of the connection. -/
theorem hasDerivAt_covRot_path {a u : ℝ → Fin 3 → Coord → Fib} (hQ : IsOpen Q)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => a p.1 i p.2) (Ioi 0 ×ˢ Q))
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => u p.1 i p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t)
    (hx : x ∈ Q) (i : Fin 3) :
    HasDerivAt (fun s => covRot (a s) (u s) i x)
      (covRot (a t) (fun j y => deriv (fun s => u s j y) t) i x +
        (br (deriv (fun s => a s (i + 1) x) t) (u t (i + 2) x) -
          br (deriv (fun s => a s (i + 2) x) t) (u t (i + 1) x))) t := by
  refine ((hasDerivAt_covd_path (u := fun s y => u s (i + 2) y) hQ ha (hu (i + 2)) ht hx (i + 1)).fun_sub
    (hasDerivAt_covd_path (u := fun s y => u s (i + 1) y) hQ ha (hu (i + 1)) ht hx (i + 2))).congr_deriv ?_
  simp only [covRot]
  abel

/-- Differentiation under the integral against a cut-off function. -/
theorem hasDerivAt_integral_mul_path {F : ℝ → Coord → ℝ} {φ : Coord → ℝ} (hQ : IsOpen Q)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (h : tsupport φ ⊆ Q)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Coord => F p.1 p.2) (Ioi 0 ×ˢ Q)) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, φ x * F s x)
      (∫ x, φ x * deriv (fun s => F s x) t) t := by
  have hd := (contDiffOn_deriv_path hQ hF).continuousOn
  set I := Icc (t / 2) (2 * t) with hI
  have hIpos : ∀ s ∈ I, (0 : ℝ) < s := fun s hs => lt_of_lt_of_le (by linarith) hs.1
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hc.isCompact : IsCompact (I ×ˢ tsupport φ))
    |>.exists_bound_of_continuousOn (hd.mono fun p hp => ⟨hIpos _ hp.1, h hp.2⟩)
  have hIn : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hint : ∀ s, 0 < s → ∀ {G : ℝ → Coord → ℝ},
      ContinuousOn (fun p : ℝ × Coord => G p.1 p.2) (Ioi 0 ×ˢ Q) →
      Integrable fun x => φ x * G s x := fun s hs G hG =>
    integrable_mul_of_tsupport_subset hQ hφ hc
      (hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hs, hy⟩) h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => φ x * F s x) (F' := fun s x => φ x * deriv (fun r => F r x) s)
    (bound := fun x => |φ x| * B) hIn ?_ (hint t ht hF.continuousOn)
    (hint t ht (G := fun s x => deriv (fun r => F r x) s) hd).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => ?_)
    ((hφ.abs.integrable_of_hasCompactSupport hc.norm).mul_const B)
    (Eventually.of_forall fun x s hs => ?_)).2
  · filter_upwards [hIn] with s hs
    exact (hint s (hIpos s hs) hF.continuousOn).aestronglyMeasurable
  · by_cases hx : x ∈ tsupport φ
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB (s, x) ⟨hs, hx⟩) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · by_cases hx : x ∈ tsupport φ
    · exact ((hasDerivAt_path hQ hF (hIpos s hs) (h hx)).differentiableAt.hasDerivAt).const_mul _
    · simpa [image_eq_zero_of_notMem_tsupport hx] using hasDerivAt_const s (0 : ℝ)

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι) {a : ℝ → ι → Fin 3 → Coord → Fib}

/-- The derivative of a smooth path of one-forms is a path of one-forms. -/
theorem isForm_velocity
    (hs : ∀ γ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => a p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ))
    (hf : ∀ t > 0, Y.IsForm (a t)) {t : ℝ} (ht : 0 < t) : Y.IsForm (velocity a t) := by
  have d : ∀ γ i, ∀ x ∈ Y.Q γ, HasDerivAt (fun s => a s γ i x) (velocity a t γ i x) t :=
    fun γ i x hx =>
      (hasDerivAt_path (F := fun s y => a s γ i y) (Y.isOpen_Q γ) (hs γ i) ht hx).differentiableAt.hasDerivAt
  refine ⟨fun γ i => contDiffOn_slice (F := fun s x => velocity a s γ i x)
    (contDiffOn_deriv_path (F := fun s y => a s γ i y) (Y.isOpen_Q γ) (hs γ i)) ht, fun γ δ x hx i => ?_⟩
  have h1 := d γ i x (Y.O_subset γ δ hx)
  have h2 : HasDerivAt (fun s => Y.g γ δ x
      (∑ j, jac (Y.τ γ δ) x i j • a s δ j (Y.τ γ δ x)))
      (Y.g γ δ x (∑ j, jac (Y.τ γ δ) x i j • velocity a t δ j (Y.τ γ δ x))) t :=
    (Y.g γ δ x).hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum fun j _ =>
      (d δ j _ (Y.O_subset δ γ (Y.τ_mem γ δ hx))).const_smul (jac (Y.τ γ δ) x i j))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds ht] with s hs' using (hf s hs').trans γ δ x hx i

namespace IsFlow

variable {Y}

/-- The velocity of a flow is smooth in time and space. -/
theorem smooth_velocity (ha : Y.IsFlow a) (γ : ι) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord => velocity a p.1 γ i p.2) (Ioi 0 ×ˢ Y.Q γ) :=
  contDiffOn_deriv_path (F := fun s y => a s γ i y) (Y.isOpen_Q γ) (ha.smooth γ i)

/-- A flow has its velocity as derivative. -/
theorem hasDerivAt (ha : Y.IsFlow a) {t : ℝ} (ht : 0 < t) (γ : ι) (i : Fin 3) {x : Coord}
    (hx : x ∈ Y.Q γ) : HasDerivAt (fun s => a s γ i x) (velocity a t γ i x) t :=
  (hasDerivAt_path (F := fun s y => a s γ i y) (Y.isOpen_Q γ) (ha.smooth γ i) ht hx).differentiableAt.hasDerivAt

/-- The velocity of a flow is a one-form with values in the adjoint bundle. -/
theorem isForm_velocity (ha : Y.IsFlow a) {t : ℝ} (ht : 0 < t) : Y.IsForm (velocity a t) := by
  refine ⟨fun γ i => contDiffOn_slice (F := fun s x => velocity a s γ i x)
    (ha.smooth_velocity γ i) ht, fun γ δ x hx i => eq_of_br_eq fun w => ?_⟩
  -- every element of the fibre is in the image of the rotation
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := (Y.g γ δ x).toLinearMap)).1
    (Y.g_isRot γ δ x hx).injective w
  have h1 : HasDerivAt (fun s => pd i (Y.g γ δ) x v + br (a s γ i x) (Y.g γ δ x v))
      (br (velocity a t γ i x) (Y.g γ δ x v)) t := by
    refine (((br.hasFDerivAt.comp_hasDerivAt t (ha.hasDerivAt ht γ i (Y.O_subset γ δ hx))).clm_apply
      (hasDerivAt_const t (Y.g γ δ x v))).const_add _).congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun s => Y.g γ δ x
      (br (∑ j, jac (Y.τ γ δ) x i j • a s δ j (Y.τ γ δ x)) v))
      (br (Y.g γ δ x (∑ j, jac (Y.τ γ δ) x i j • velocity a t δ j (Y.τ γ δ x)))
        (Y.g γ δ x v)) t := by
    refine ((Y.g γ δ x).hasFDerivAt.comp_hasDerivAt t ((br.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.fun_sum fun j _ => (ha.hasDerivAt ht δ j
        (Y.O_subset δ γ (Y.τ_mem γ δ hx))).const_smul (jac (Y.τ γ δ) x i j))).clm_apply
      (hasDerivAt_const t v))).congr_deriv ?_
    simp [(Y.g_isRot γ δ x hx).map_br]
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds ht] with s hs using (ha.isConn s hs).trans γ δ x hx i v

end IsFlow

end Model

end Gauge.CylinderDecay

end
