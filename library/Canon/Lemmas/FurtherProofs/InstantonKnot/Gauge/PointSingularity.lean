/-
Point singularities of anti-self-dual connections on four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.AlongMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.RadialSingularity

/-!
# Point singularities of connections

Let a connection over a four-manifold be anti-self-dual off a point, and let it agree with a smooth
connection on the radial vectors of some coordinates about the point.  If the difference grows less
than the inverse of the radius, and the curvature less than the inverse square, then the connection
itself is smooth at the point.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isSmoothAt_eventuallyEq`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Metric Filter
open Gauge.CurvatureEstimates (dualForm basisVec)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (formPullback formPullback_apply)

private abbrev Space := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

/-- The coefficients of the coordinate fields in the frame `e`. -/
private def coordMatrix {e : Fin 4 → (x : N) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (p : Space → N) (y : Space) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun i j => he.coeff i (p y) (mfderiv 𝓘(ℝ, Space) I p y (basisVec j))

section

variable {e : Fin 4 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p : Space → N} {W : Set Space} {y : Space}

private theorem contDiffOn_coordMatrix (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, Space) I ∞ p W)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (fun y => coordMatrix he p y i j) W := by
  have h1 := (PropertyP.contDiffOn_formPullback (he := he) hW hp
    (A := fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) fun k => contMDiff_const).clm_apply
      (contDiffOn_const (c := basisVec j))
  refine (PropertyP.realPart.contDiff.comp_contDiffOn h1).congr fun y _ => ?_
  rw [Function.comp_apply, formPullback_apply, PropertyP.realPart_apply]
  simp [coordMatrix]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
private theorem det_coordMatrix_ne_zero
    (h : Function.Injective (mfderiv 𝓘(ℝ, Space) I p y)) : (coordMatrix he p y).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let L (i : Fin 4) : Space →ₗ[ℝ] ℝ :=
    (he.coeff i (p y)).comp (show Space →L[ℝ] E from mfderiv 𝓘(ℝ, Space) I p y).toLinearMap
  have h1 (i : Fin 4) : L i (WithLp.toLp 2 v) = 0 := by
    have h2 : (WithLp.toLp 2 v : Space) = ∑ j, v j • basisVec j := by
      ext l
      simp [basisVec, Finset.sum_apply, Pi.single_apply]
    rw [h2, map_sum]
    refine Eq.trans ?_ (show ∑ j, coordMatrix he p y i j * v j = 0 from congrFun hv0 i)
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (mul_comm _ _)
  have h2 : mfderiv 𝓘(ℝ, Space) I p y (WithLp.toLp 2 v : Space) = 0 :=
    (PropertyP.eq_sum_coeff he _).trans (Finset.sum_eq_zero fun i _ =>
      (congrArg (· • e i (p y)) (h1 i)).trans (zero_smul ℝ _))
  have h3 : (WithLp.toLp 2 v : Space) = 0 := h (h2.trans (map_zero _).symm)
  exact hv (congrArg WithLp.ofLp h3)

omit [BoundarylessManifold I N] in
/-- The components of a form from its pull-back to coordinates. -/
private theorem formPullback_frameDeriv {ψ : N → Space} {x : N} {α : Fin 4 → N → ℍ[ℝ]}
    (hp : MDifferentiableAt 𝓘(ℝ, Space) I p (ψ x)) (hψ : MDifferentiableAt I 𝓘(ℝ, Space) ψ x)
    (h : p ∘ ψ =ᶠ[𝓝 x] id) (i : Fin 4) :
    formPullback he p α (ψ x) (frameDeriv e i ψ x) = α i x := by
  have h1 := mfderiv_comp x hp hψ
  rw [h.mfderiv_eq, mfderiv_id] at h1
  have h2 (y : N) (hy : y = x) (u : TangentSpace I y) (hu : (u : E) = e i x) :
      ∑ l, he.coeff l y u • α l y = α i x := by
    subst hy
    rw [show u = e i y from hu]
    simp [he.coeff_self (mem_univ y)]
  exact h2 _ h.self_of_nhds _ (DFunLike.congr_fun h1 (e i x)).symm

end

namespace QuaternionBundle

variable {T : MetricFrame I N 4} {F : QuaternionBundle T} {q : Space → N}
  {A A₀ B : N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {k : T.Index} {W : Set Space} {r : Space → T.piece k}

section

variable (hr : IsPieceMap W q r)
include hr


private theorem contDiffOn_formPullback (hB : F.IsConnection B) :
    ContDiffOn ℝ ∞ (formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k B)) W :=
  PropertyP.contDiffOn_formPullback hr.isOpen hr.contMDiffOn fun i y =>
    isSmoothAt_forms_iff.1 (hB.1.isSmoothAt y) i

omit [BoundarylessManifold I N] in
private theorem formPullback_eventuallyEq {z : Space} (hz : z ∈ W) (hB : B =ᶠ[𝓝 (q z)] A) :
    formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A) =ᶠ[𝓝 z]
      formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k B) := by
  have h1 (i : Fin 4) : F.localForm k B i =ᶠ[𝓝 (r z)] F.localForm k A i :=
    localForm_eventuallyEq (by rwa [hr.coe_eq hz]) i
  filter_upwards [(hr.contMDiffAt hz).continuousAt.eventually (eventually_all.2 h1)] with y hy
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [formPullback_apply, hy]

omit [BoundarylessManifold I N] hr in
private theorem formPullback_sub_eq (z v : Space) :
    formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A) z v -
      formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A₀) z v =
        formPullback (T.isLocalFrameOn_gaugeFrame k) r
          (fun i y => F.forms.read k (A - A₀) y i) z v := by
  simp only [formPullback_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  have h1 : F.forms.read k (A - A₀) (r z) =
    F.forms.read k A (r z) - F.forms.read k A₀ (r z) := map_sub (F.forms.turn k (r z)) _ _
  rw [localForm_eq, localForm_eq, h1, add_sub_add_right_eq_sub]
  rfl

/-- The radial vectors. -/
private theorem formPullback_radial_eq {D : Set N} (hD : Dense D) {z : Space} (hz : z ∈ W)
    (hq : IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ q z) (hA₀ : F.IsConnection A₀)
    (hB : F.IsConnection B) (hBA : B =ᶠ[𝓝 (q z)] A) (h : ∀ᶠ z in 𝓝 z, q z ∈ D →
      T.value (A (q z) - A₀ (q z)) (q z) (mfderiv 𝓘(ℝ, Space) I q z z) = 0) :
    formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A) z z =
      formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A₀) z z := by
  have hW := hr.isOpen.mem_nhds hz
  have h1 : ContinuousAt (fun z => formPullback (T.isLocalFrameOn_gaugeFrame k) r
      (F.localForm k A) z z - formPullback (T.isLocalFrameOn_gaugeFrame k) r
        (F.localForm k A₀) z z) z :=
    ((((contDiffOn_formPullback hr hB).contDiffAt hW).congr_of_eventuallyEq
      (formPullback_eventuallyEq hr hz hBA)).continuousAt.clm_apply continuousAt_id).sub
        (((contDiffOn_formPullback hr hA₀).contDiffAt hW).continuousAt.clm_apply continuousAt_id)
  obtain ⟨Φ, hzΦ, hΦ⟩ := hq
  have h2 : map q (𝓝 z) = 𝓝 (q z) := by
    have h2 := Φ.toOpenPartialHomeomorph.map_nhds_eq hzΦ
    rw [show Φ.toOpenPartialHomeomorph z = q z from (hΦ hzΦ).symm] at h2
    refine (map_congr ?_).trans h2
    filter_upwards [Φ.open_source.mem_nhds hzΦ] with y hy using hΦ hy
  have h3 : ∃ᶠ z in 𝓝 z, q z ∈ D := by
    have h3 := mem_closure_iff_frequently.1 (hD (q z))
    rwa [← h2, frequently_map] at h3
  have h4 : ∃ᶠ z in 𝓝 z, formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A) z z -
      formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A₀) z z ∈ ({0} : Set ℍ[ℝ]) :=
    (h3.and_eventually (h.and hW)).mono fun y hy => by
      rw [formPullback_sub_eq, hr.formPullback_read hy.2.2]
      exact (congrArg (F.turn k (q y)) (hy.2.1 hy.1)).trans (map_zero _)
  exact sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto h4 h1)

end

/-- The form in the coordinates is smooth. -/
private theorem exists_contDiffOn {R : ℝ} (hR : 0 < R) {r : Space → T.piece k}
    (hr : IsPieceMap (ball 0 R) q r)
    (hq : ∀ z ∈ ball 0 R, IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ q z) (hre : ∀ x i, (A x i).re = 0)
    (hA₀ : F.IsConnection A₀) {D : Set N} (hD : Dense D) {ε K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∀ z ∈ ball 0 R \ {0}, (∃ B, F.IsConnection B ∧ B =ᶠ[𝓝 (q z)] A) ∧
      (q z ∈ D → T.value (A (q z) - A₀ (q z)) (q z) (mfderiv 𝓘(ℝ, Space) I q z z) = 0) ∧
      ‖A (q z) - A₀ (q z)‖ ≤ K * ‖z‖ ^ (ε - 1) ∧
      (∀ i j, ‖F.curvature A i j (q z)‖ ≤ K * ‖z‖ ^ (ε - 2)) ∧
        ∀ i, F.selfDualCurvature A i (q z) = 0) :
    ∃ δ > 0, ∃ A' : Space → Space →L[ℝ] ℍ[ℝ], ContDiffOn ℝ ∞ A' (ball 0 δ) ∧
      EqOn (formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A)) A'
        (ball 0 δ \ {0}) := by
  have hsub : ball (0 : Space) (R / 2) ⊆ ball 0 R := ball_subset_ball (half_le_self hR.le)
  have hsub' : ball (0 : Space) (R / 2) \ {0} ⊆ ball 0 R \ {0} := sdiff_subset_sdiff_left hsub
  have hRo : IsOpen (ball (0 : Space) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hreB {B : N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hB : ∀ x i, (B x i).re = 0) (y v : Space) :
      (formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k B) y v).re = 0 :=
    PropertyP.re_formPullback (fun i x =>
      (forall_re_localForm_iff (F := F) (A := B) (x := x)).2 (hB x) i) v
  have hdet (z : Space) (hz : z ∈ ball 0 R) :
      (coordMatrix (T.isLocalFrameOn_gaugeFrame k) r z).det ≠ 0 := by
    refine det_coordMatrix_ne_zero fun v w hvw => ?_
    refine ((hq z hz).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    exact ((hr.mfderiv_eq hz v).symm.trans hvw).trans (hr.mfderiv_eq hz w)
  have ha : ContDiffOn ℝ ∞ (formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A))
      (ball 0 R \ {0}) := fun z hz => by
    obtain ⟨B, hB, hBA⟩ := (h z hz).1
    exact (((contDiffOn_formPullback hr hB).contDiffAt
      (isOpen_ball.mem_nhds hz.1)).congr_of_eventuallyEq
        (formPullback_eventuallyEq hr hz.1 hBA)).contDiffWithinAt
  have hrad (z : Space) (hz : z ∈ ball 0 R \ {0}) :
      formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A) z z =
        formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A₀) z z := by
    obtain ⟨B, hB, hBA⟩ := (h z hz).1
    exact formPullback_radial_eq hr hD hz.1 (hq z hz.1) hA₀ hB hBA (by
      filter_upwards [hRo.mem_nhds hz] with y hy using (h y hy).2.1)
  have hcurv {z : Space} (hz : z ∈ ball 0 R) {B : N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
      (hBA : B =ᶠ[𝓝 (q z)] A) (i j : Fin 4) :
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k B) i j (r z) =
        PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j (r z) :=
    PropertyP.curvature_congr _ (localForm_eventuallyEq (by rwa [hr.coe_eq hz])) i j
  have hΦ (z : Space) (hz : z ∈ ball 0 R \ {0}) :
      dualForm (fun i j => PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j
        (r z)) = -(fun i j => PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
          (F.localForm k A) i j (r z)) ∧ ∀ i j, PropertyP.Local.formCurvature
            (formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A)) z (basisVec i)
              (basisVec j) = PropertyP.rotated (coordMatrix (T.isLocalFrameOn_gaugeFrame k) r z)ᵀ
                (fun i j => PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
                  (F.localForm k A) i j (r z)) i j := by
    obtain ⟨⟨B, hB, hBA⟩, -, -, -, h0⟩ := h z hz
    simp only [← hcurv hz.1 hBA]
    refine ⟨PropertyP.dualForm_eq_neg_of_selfDual (fun i j => PropertyP.curvature_swap _ _ j i _)
      ((selfDualCurvature_localForm_eq_zero_iff hB (r z)).2 fun i => ?_), fun i j => ?_⟩
    · rw [hr.coe_eq hz.1, selfDualCurvature]
      simp only [curvature_congr hBA]
      exact h0 i
    · have h1 := formPullback_eventuallyEq (F := F) hr hz.1 hBA
      rw [PropertyP.Local.formCurvature, h1.fderiv_eq, h1.self_of_nhds]
      exact PropertyP.curvature_formPullback hr.isOpen hr.contMDiffOn
        (fun i y => isSmoothAt_forms_iff.1 (hB.1.isSmoothAt y) i) hz.1 _ _
  -- the bounds
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ z ∈ ball (0 : Space) (R / 2), ∀ i (v : Space),
      |(T.isLocalFrameOn_gaugeFrame k).coeff i (r z) (mfderiv 𝓘(ℝ, Space) I r z v)| ≤ C * ‖v‖ := by
    have h1 (i : Fin 4) : ∃ C, 0 ≤ C ∧ ∀ z ∈ ball (0 : Space) (R / 2), ∀ v : Space,
        |(T.isLocalFrameOn_gaugeFrame k).coeff i (r z) (mfderiv 𝓘(ℝ, Space) I r z v)| ≤
          C * ‖v‖ := by
      have h2 := (PropertyP.contDiffOn_formPullback (he := T.isLocalFrameOn_gaugeFrame k)
        hr.isOpen hr.contMDiffOn (A := fun l _ => if l = i then (1 : ℍ[ℝ]) else 0)
          fun l => contMDiff_const).continuousOn.mono (closedBall_subset_ball (half_lt_self hR))
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) (R / 2)).exists_bound_of_continuousOn
        (E := Space →L[ℝ] ℍ[ℝ]) h2
      refine ⟨C, (ContinuousLinearMap.opNorm_nonneg _).trans
        (hC 0 (mem_closedBall_self (half_pos hR).le)), fun z hz v => ?_⟩
      have h3 := ContinuousLinearMap.le_of_opNorm_le _ (hC z (ball_subset_closedBall hz)) v
      rw [formPullback_apply] at h3
      simpa [norm_smul] using h3
    choose C hC0 hC using h1
    exact ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun z hz i v => (hC i z hz v).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i))
        (norm_nonneg v))⟩
  have hbound (z : Space) (hz : z ∈ ball 0 (R / 2) \ {0}) :
      ‖formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A) z -
        formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A₀) z‖ ≤
          (4 * C + 16) * |K| * ‖z‖ ^ (ε - 1) := by
    have h1 : ‖A (q z) - A₀ (q z)‖ ≤ |K| * ‖z‖ ^ (ε - 1) := (h z (hsub' hz)).2.2.1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [_root_.sub_apply, formPullback_sub_eq, formPullback_apply]
    have h2 (i : Fin 4) : ‖F.forms.read k (A - A₀) (r z) i‖ ≤ |K| * ‖z‖ ^ (ε - 1) := by
      refine (PiLp.norm_apply_le _ i).trans (((F.forms.turn k (r z)).norm_map _).trans_le ?_)
      rwa [hr.coe_eq (hsub hz.1)]
    refine (norm_sum_le_of_le _ fun i _ => (norm_smul_le _ _).trans (mul_le_mul
      (hC z hz.1 i v) (h2 i) (norm_nonneg _) (by positivity))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : 0 ≤ |K| * ‖z‖ ^ (ε - 1) * ‖v‖ := by positivity
    push_cast
    nlinarith
  have hboundΦ (z : Space) (hz : z ∈ ball 0 (R / 2) \ {0}) (i j : Fin 4) :
      ‖PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j (r z)‖ ≤
        (4 * C + 16) * |K| * ‖z‖ ^ (ε - 2) := by
    obtain ⟨⟨B, hB, hBA⟩, -, -, h1, -⟩ := h z (hsub' hz)
    rw [← hcurv (hsub hz.1) hBA, ← sum_turn_curvature (hB.1.isDiffAt _), hr.coe_eq (hsub hz.1)]
    simp only [curvature_congr hBA]
    have h2 (a b : Fin 4) : ‖(T.turn k (q z) i a * T.turn k (q z) j b) •
        F.turn k (q z) (F.curvature A a b (q z))‖ ≤ |K| * ‖z‖ ^ (ε - 2) := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (T.abs_turn_le_one k _ i a)
        (norm_nonneg _) (T.abs_turn_le_one k _ j b))).trans ((h1 a b).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => h2 a b).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : 0 ≤ |K| * ‖z‖ ^ (ε - 2) := by positivity
    push_cast
    nlinarith
  obtain ⟨δ, hδ, -, A', hA', hAA'⟩ := PropertyP.exists_contDiffOn_of_radial (half_pos hR)
    (fun i j => (contDiffOn_coordMatrix isOpen_ball hr.contMDiffOn i j).mono hsub)
    (fun z hz => hdet z (hsub hz)) (ha.mono hsub') (hreB hre)
    ((contDiffOn_formPullback hr hA₀).mono hsub) (hreB hA₀.2) (fun z hz => hrad z (hsub' hz))
    (fun z hz => hΦ z (hsub' hz)) hε hε1 hbound hboundΦ
  exact ⟨δ, hδ, A', hA', hAA'⟩

omit [BoundarylessManifold I N] in
/-- A form in the coordinates comes from one near the point. -/
private theorem exists_isSmoothAt_of_contDiffOn {R : ℝ} (hR : 0 < R) {r : Space → T.piece k}
    (hr : IsPieceMap (ball 0 R) q r) (hq : IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ q 0)
    (hre : ∀ x i, (A x i).re = 0) {δ : ℝ} (hδ : 0 < δ) {A' : Space → Space →L[ℝ] ℍ[ℝ]}
    (hA' : ContDiffOn ℝ ∞ A' (ball 0 δ)) (h : EqOn (formPullback (T.isLocalFrameOn_gaugeFrame k) r
      (F.localForm k A)) A' (ball 0 δ \ {0})) :
    ∃ A₁, (∀ i, (A₁ (q 0) i).re = 0) ∧ F.forms.IsSmoothAt A₁ (q 0) ∧ A₁ =ᶠ[𝓝[≠] q 0] A := by
  have hr0 : (r 0 : N) = q 0 := hr.coe_eq (mem_ball_self hR)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : T.piece k → Space, ψ = fun x : T.piece k => hq.localInverse (x : N) :=
    ⟨_, rfl⟩
  have hψ0 : ψ (r 0) = 0 := by
    rw [hψ]
    exact (congrArg hq.localInverse hr0).trans
      (hq.localInverse_left_inv hq.localInverse_mem_target)
  have hs : ∀ᶠ x : T.piece k in 𝓝 (r 0), (x : N) ∈ hq.localInverse.source :=
    continuous_subtype_val.continuousAt.eventually
      (hq.localInverse.open_source.mem_nhds (by rw [hr0]; exact hq.localInverse_mem_source))
  have hψs {x : T.piece k} (hx : (x : N) ∈ hq.localInverse.source) :
      ContMDiffAt I 𝓘(ℝ, Space) ∞ ψ x := by
    rw [hψ]
    exact (hq.localInverse_contMDiffOn.contMDiffAt (hq.localInverse.open_source.mem_nhds hx)).comp x
      contMDiff_subtype_val.contMDiffAt
  have hA0 : ∀ v, (A' 0 v).re = 0 := fun v => by
    have h1 : ContinuousAt (fun z => (A' z v).re) 0 := Quaternion.continuous_re.continuousAt.comp
      ((hA'.contDiffAt (ball_mem_nhds 0 hδ)).continuousAt.clm_apply continuousAt_const)
    have : (𝓝[≠] (0 : Space)).NeBot := Module.punctured_nhds_neBot ℝ _ 0
    refine tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_ : Tendsto _ (𝓝[≠] (0 : Space)) _)
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds (0 : Space) hδ) {0}] with z hz
    rw [← h hz]
    exact (PropertyP.re_formPullback (fun i x =>
      (forall_re_localForm_iff (F := F) (A := A) (x := x)).2 (hre x) i) v).symm
  have hball {c : ℝ} (hc : 0 < c) : ∀ᶠ x in 𝓝 (r 0), ψ x ∈ ball 0 c :=
    (hψs hs.self_of_nhds).continuousAt.eventually (by rw [hψ0]; exact ball_mem_nhds 0 hc)
  have hinv : r ∘ ψ =ᶠ[𝓝 (r 0)] id := by
    filter_upwards [hs, hball hR] with x hx hxR
    refine Subtype.ext ((hr.coe_eq hxR).trans ?_)
    rw [hψ]
    exact hq.localInverse_right_inv hx
  refine ⟨F.ofLocalForm k fun i x => A' (ψ x) (frameDeriv (T.gaugeFrame k) i ψ x), ?_, ?_, ?_⟩
  · rw [← hr0]
    refine (forall_re_localForm_iff (F := F) (x := r 0)).1 fun i => ?_
    rw [localForm_ofLocalForm, hψ0]
    exact hA0 _
  · rw [← hr0]
    refine isSmoothAt_forms_iff.2 fun i => ?_
    rw [localForm_ofLocalForm]
    have h1 : ContMDiffAt I 𝓘(ℝ, Space →L[ℝ] ℍ[ℝ]) ∞ (fun x => A' (ψ x)) (r 0) :=
      ((hA'.contDiffAt (ball_mem_nhds 0 hδ)).contMDiffAt.comp_of_eq (hψs hs.self_of_nhds) hψ0)
    exact h1.clm_apply (contMDiffAt_frameDeriv
      (((T.isLocalFrameOn_gaugeFrame k).contMDiffOn i).contMDiffAt univ_mem) (hψs hs.self_of_nhds))
  · have h1 : map Subtype.val (𝓝 (r 0)) = 𝓝 (q 0) := by
      rw [← hr0]
      exact (T.isOpen_source k).isOpenEmbedding_subtypeVal.map_nhds_eq (r 0)
    rw [EventuallyEq, eventually_nhdsWithin_iff, ← h1, eventually_map]
    filter_upwards [hs, hball hR, hball hδ, hinv.eventuallyEq_nhds] with x hx hxR hxδ hxi hx0
    have h2 : ψ x ≠ 0 := fun h => hx0 (by
      have h3 := congrArg Subtype.val hxi.self_of_nhds
      rw [Function.comp_apply, h, hr0] at h3
      exact h3.symm)
    refine Eq.trans ?_ (F.ofLocalForm_localForm (A := A) x)
    have h3 (i : Fin 4) : A' (ψ x) (frameDeriv (T.gaugeFrame k) i ψ x) = F.localForm k A i x := by
      rw [← h ⟨hxδ, h2⟩]
      exact formPullback_frameDeriv ((hr.contMDiffAt hxR).mdifferentiableAt (by simp))
        ((hψs hx).mdifferentiableAt (by simp)) hxi i
    rw [ofLocalForm, ofLocalForm, dif_pos x.2, dif_pos x.2]
    simp only [Subtype.coe_eta, h3]

/-- **Point singularities** of anti-self-dual connections. -/
theorem exists_isSmoothAt_eventuallyEq (hq : IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ q 0)
    (hre : ∀ x i, (A x i).re = 0) (hA₀ : F.IsConnection A₀) {D : Set N} (hD : Dense D) {ε K : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (h : ∀ᶠ z in 𝓝[≠] 0, (∃ B, F.IsConnection B ∧ B =ᶠ[𝓝 (q z)] A) ∧
      (q z ∈ D → T.value (A (q z) - A₀ (q z)) (q z) (mfderiv 𝓘(ℝ, Space) I q z z) = 0) ∧
      ‖A (q z) - A₀ (q z)‖ ≤ K * ‖z‖ ^ (ε - 1) ∧
      (∀ i j, ‖F.curvature A i j (q z)‖ ≤ K * ‖z‖ ^ (ε - 2)) ∧
        ∀ i, F.selfDualCurvature A i (q z) = 0) :
    ∃ A₁, (∀ i, (A₁ (q 0) i).re = 0) ∧ F.forms.IsSmoothAt A₁ (q 0) ∧ A₁ =ᶠ[𝓝[≠] q 0] A := by
  obtain ⟨Φ, h0Φ, hΦ⟩ := hq
  obtain ⟨k, hk⟩ : ∃ k, q 0 ∈ T.source k := ⟨_, T.mem_source_index _⟩
  have hqs : ContMDiffOn 𝓘(ℝ, Space) I ∞ q Φ.source := Φ.contMDiffOn_toFun.congr hΦ
  have ho : IsOpen (Φ.source ∩ q ⁻¹' T.source k) :=
    hqs.continuousOn.isOpen_inter_preimage Φ.open_source (T.isOpen_source k)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 ((ho.eventually_mem ⟨h0Φ, hk⟩).and
    (eventually_nhdsWithin_iff.1 h))
  obtain ⟨r, hr⟩ : ∃ r : Space → T.piece k, IsPieceMap (ball 0 R) q r := by
    classical
    have hrq {z : Space} (hz : z ∈ ball 0 R) :
        ((if hz : q z ∈ T.source k then ⟨q z, hz⟩ else ⟨q 0, hk⟩ : T.piece k) : N) = q z :=
      congrArg Subtype.val (dif_pos (hball hz).1.2)
    refine ⟨_, isOpen_ball, fun z hz => ?_, hrq⟩
    refine ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_).contMDiffWithinAt
    refine (hqs.contMDiffAt (Φ.open_source.mem_nhds (hball hz).1.1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hrq hy
  obtain ⟨δ, hδ, A', hA', hAA'⟩ := exists_contDiffOn hR hr (fun z hz => ⟨Φ, (hball hz).1.1, hΦ⟩) hre
    hA₀ hD hε hε1 fun z hz => (hball hz.1).2 hz.2
  exact exists_isSmoothAt_of_contDiffOn hR hr ⟨Φ, h0Φ, hΦ⟩ hre hδ hA' hAA'

end QuaternionBundle

end FurtherProofs.InstantonKnot
