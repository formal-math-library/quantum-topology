/-
The chart of a spun planar domain about the singularity of index two.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Kuperberg.SphereChartCombing
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ChartInclusion
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFun
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunFrame

/-!
# The round part of a spun disc with holes

Away from its holes the page is a round disc, so there the closed 3-manifold to which it spins is
the unit sphere of `ℝ⁴` and its frame that of the unit quaternions.  Stereographic coordinates about
the leftmost point of the page are a chart in which the first vector of the frame is the model field
of a framed diagram.

## Main definitions

* `FurtherProofs.KuperbergHennings.ofQuat`: the quaternions as the ambient space of the spun
  domains.
* `FurtherProofs.KuperbergHennings.IsPoleChart F χ`: the charts.

## Main results

* `FurtherProofs.KuperbergHennings.exists_isPoleChart`: there is such a chart.
* `FurtherProofs.KuperbergHennings.IsPoleChart.isIndexTwoChart`, `exists_pair`: it shows the
  singularity of index two of the combing, and the pair of zeros into which it splits.
* `FurtherProofs.KuperbergHennings.IsPoleChart.frame_single_zero`: the first vector of the frame.
* `FurtherProofs.KuperbergHennings.IsPoleChart.mem_image_unitDisc`: its zeros.
-/

open Module Filter Set Manifold Manifold.SpunDomain Kuperberg
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings

section General

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- The chart of `Kuperberg.exists_isZeroChart_one` lies in the given chart. -/
theorem exists_isZeroChart_comp (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ)
    {c : EuclideanSpace ℝ (Fin 3)} (hc : c 2 = 0) {G : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hG : ∀ x y, G (x, y) = ((F (χ (c + !₂[x, y, 0]))).symm
        (mfderiv (𝓡 3) I χ (c + !₂[x, y, 0]) (EuclideanSpace.single 0 (1 : ℝ))) 0,
      (F (χ (c + !₂[x, y, 0]))).symm
        (mfderiv (𝓡 3) I χ (c + !₂[x, y, 0]) (EuclideanSpace.single 1 (1 : ℝ))) 0))
    (hGc : Continuous G) (h0 : G 0 = 0) (hd : HasFDerivAt G L 0)
    (hdet : 0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1)
    (hiso : ∀ᶠ v in 𝓝 c, v 2 = 0 → IsCombingZero F h (χ v) → v = c) :
    ∃ A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsZeroChart o F h (fun v => χ (A v)) 1 ∧ A 0 = c := by
  choose D hD _ using hχ.2.2.1
  have hj : ∀ v ∈ univ, IsLocalDiffeomorphAt (𝓡 3) I ∞ χ v := fun v _ =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (BoundarylessManifold.isInteriorPoint)
      (.of_forall hχ.1) (by
        have h1 : ⇑(mfderiv (𝓡 3) I χ v) = D v := funext fun w => (hD v w).symm
        rw [h1]
        exact (D v).bijective)
  let F₀ : (v : EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) v := fun v => (F (χ v)).trans (D v).symm
  have hF₀ : ∀ v ∈ univ, ∀ w, F (χ v) w = mfderiv (𝓡 3) I χ v (F₀ v w) := fun v _ w => by
    rw [← hD]
    exact ((D v).apply_symm_apply _).symm
  have hs : ∀ v w, (F₀ v).symm w = (F (χ v)).symm (mfderiv (𝓡 3) I χ v w) := fun v w => by
    rw [← hD]
    rfl
  have hid : IsSurfaceChart (Manifold.Orientation.euclidean 3) (fun v => h (χ v)) id :=
    ⟨contMDiff_id, Function.injective_id, Manifold.Orientation.preservesAt_id _, hχ.2.2.2⟩
  have hproj : ∀ (v : EuclideanSpace ℝ (Fin 3)) i, (F₀ (id v)).symm (mfderiv (𝓡 3) (𝓡 3) id v
      (EuclideanSpace.single i (1 : ℝ))) =
        (F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single i (1 : ℝ))) := fun v i => by
    rw [mfderiv_id]
    exact hs v _
  obtain ⟨A, hA, hA0⟩ := exists_isZeroChart_one (F := F₀) hid hc hGc h0 hd hdet
    (fun x y => ⟨1, one_pos, by rw [hproj, hG, one_mul], by rw [hproj, hG, one_mul]⟩)
    (hiso.mono fun v hv hv2 hz => hv hv2
      ((isCombingZero_comp_iff isOpen_univ hj hF₀ hh (fun _ _ => rfl) (mem_univ v)).2 hz))
  exact ⟨A, isZeroChart_comp isOpen_univ hj hχ.2.1.injOn (fun v _ => hχ.2.2.1 v) hF₀ hh
    (fun _ _ => rfl) (fun _ => mem_univ _) hA, hA0⟩

end General

/-- The linear isometry of `ℝ⁴` onto `ℝ² × ℝ²` which takes the quaternion `x` to
`((x₃, x₁), (x₂, -x₀))`.  It preserves the orientation. -/
def ofQuat : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 3, x 1], !₂[x 2, -x 0])
      invFun := fun q => !₂[-q.2 1, q.1 1, q.2 0, q.1 0]
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
        ring
      map_smul' := fun r x => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun q => by refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp }

theorem ofQuat_apply (x : EuclideanSpace ℝ (Fin 4)) :
    ofQuat x = (!₂[x 3, x 1], !₂[x 2, -x 0]) :=
  rfl

/-- The squared lengths of the two parts of a quaternion. -/
theorem norm_sq_ofQuat (x : EuclideanSpace ℝ (Fin 4)) :
    ‖(ofQuat x).1‖ ^ 2 + ‖(ofQuat x).2‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, ofQuat_apply]
  simp
  ring

/-- The stereographic coordinates of a point of `ℝ² × ℝ²`. -/
def stereo (q : Ambient) : Space :=
  (2 * (1 - q.1 0))⁻¹ • !₂[q.2 0, q.1 1, q.2 1]

/-- The chart `Kuperberg.equatorChartMap` is the inverse of the stereographic projection. -/
theorem stereo_ofQuat_equatorChartMap (v : Space) : stereo (ofQuat (equatorChartMap v)) = v := by
  have hD := (equatorChartDen_pos v).ne'
  ext i
  fin_cases i <;>
    simp [stereo, ofQuat_apply, equatorChartMap_apply_zero, equatorChartMap_apply_one,
      equatorChartMap_apply_two, equatorChartMap_apply_three] <;>
    field_simp <;> ring

/-- The stereographic coordinates are smooth away from the centre of the projection. -/
theorem contDiffAt_stereo {q : Ambient} (hq : q.1 0 < 1) : ContDiffAt ℝ ∞ stereo q := by
  have h0 : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Ambient => q.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have h1 : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Ambient => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine ContDiffAt.smul (ContDiffAt.inv (contDiff_const.mul
    (contDiff_const.sub (h0 0))).contDiffAt ?_) (contDiff_euclidean.2 fun i => ?_).contDiffAt
  · exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hq.ne')
  · fin_cases i
    · exact h1 0
    · exact h0 1
    · exact h1 1

/-- The first coordinate of the points with stereographic coordinates in a ball. -/
theorem ofQuat_equatorChartMap_lt {v : Space} (hv : ‖v‖ < 51 / 50) :
    (ofQuat (equatorChartMap v)).1 0 < 13 / 20 := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < (51 / 50) ^ 2 := by
    have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    rw [← h2]
    exact pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
  change equatorChartMap v 3 < 13 / 20
  rw [equatorChartMap_apply_three, div_lt_iff₀ (equatorChartDen_pos v)]
  linarith

/-- Multiplication by a unit quaternion is injective. -/
theorem quatMul_injective {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    Function.Injective (quatMul x) := fun a b hab => by
  have h1 : quatMul x (a - b) = 0 := by
    change quatMulₗ x (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact hab
  have h2 := inner_quatMul_quatMul x (a - b) (a - b)
  rw [h1, inner_zero_left, hx, one_pow, one_mul, eq_comm, inner_self_eq_zero, sub_eq_zero] at h2
  exact h2

variable {f : Plane → ℝ}

/-- In the round part the function of the domain is that of the disc. -/
theorem eventuallyEq_of_round (hf : ∀ p : Plane, p 0 < 13 / 20 → f p = ‖p‖ ^ 2 - 1) {p : Plane}
    (hp : p 0 < 13 / 20) : f =ᶠ[𝓝 p] fun p => ‖p‖ ^ 2 - 1 :=
  eventually_of_mem (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.isOpen_preimage _
    isOpen_Iio).mem_nhds hp) fun p hp => hf p hp

/-- The partial derivatives in the round part. -/
theorem halfGrad_of_round (hf : ∀ p : Plane, p 0 < 13 / 20 → f p = ‖p‖ ^ 2 - 1) {p : Plane}
    (hp : p 0 < 13 / 20) (i : Fin 2) : halfGrad f p i = p i := by
  rw [halfGrad, (eventuallyEq_of_round hf hp).fderiv_eq, fderiv_sub_const,
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt.fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- In the round part the vectors of the frame are those of the frame of the unit quaternions. -/
theorem spunVec_of_round (hf : ∀ p : Plane, p 0 < 13 / 20 → f p = ‖p‖ ^ 2 - 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 < 13 / 20) (a : Space) :
    spunVec f (ofQuat x) a = ofQuat (quatMul x !₂[a 0, a 2, -a 1]) := by
  have h1 : ∀ i, halfGrad f !₂[x 3, x 1] i = (!₂[x 3, x 1] : Plane) i :=
    halfGrad_of_round hf (p := !₂[x 3, x 1]) hx
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [spunVec, h1, ofQuat_apply, quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two,
      quatMul_apply_three] <;> ring

/-! ### The chart -/

variable (h : IsDefining f)

/-- The last coordinate is a smooth function. -/
theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (height h) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ Plane Plane)).contMDiff.comp h.contMDiff_val

/-- The gradient in the round part. -/
theorem normal_of_round (hf : ∀ p : Plane, p 0 < 13 / 20 → f p = ‖p‖ ^ 2 - 1) {x : h.Carrier}
    (hx : (h.val x).1 0 < 13 / 20) : h.normal x = ((2 : ℝ) • (h.val x).1, (h.val x).2) := by
  rw [normal_eq, halfGrad_of_round hf hx, halfGrad_of_round hf hx]
  refine Prod.ext (PiLp.ext fun i => ?_) rfl
  fin_cases i <;> rfl

/-- Stereographic coordinates, squeezed outside a ball, are a chart of the spun domain. -/
theorem exists_poleChart (hf : ∀ p : Plane, p 0 < 13 / 20 → f p = ‖p‖ ^ 2 - 1) :
    ∃ χ : Space → h.Carrier, IsSurfaceChart h.orientation (height h) χ ∧
      (∀ v, (h.val (χ v)).1 0 < 13 / 20) ∧
      ∀ v, ‖v‖ ≤ 101 / 100 → h.val (χ v) = ofQuat (equatorChartMap v) := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψc, hψr⟩ := Manifold.exists_radialSqueeze (E := Space)
    (b := 51 / 50) (c := 101 / 100) (by norm_num) (by norm_num)
  let g : Space → Ambient := fun v => ofQuat (equatorChartMap (ψ v))
  have hg : ContDiff ℝ ∞ g := ofQuat.contDiff.comp (contDiff_equatorChartMap.comp hψ)
  have hlt : ∀ v, (g v).1 0 < 13 / 20 := fun v => ofQuat_equatorChartMap_lt (hψb v)
  have hgs : ∀ v, spinFun f (g v) = 0 := fun v => by
    have h1 := norm_sq_ofQuat (equatorChartMap (ψ v))
    rw [norm_equatorChartMap] at h1
    rw [spinFun, hf _ (hlt v)]
    linarith
  have hinv : ∀ v, σ (stereo (g v)) = v := fun v => by
    rw [stereo_ofQuat_equatorChartMap, hσψ]
  have hinj : ∀ v, Function.Injective (fderiv ℝ g v) := fun v => by
    have h1 : DifferentiableAt ℝ (fun q => σ (stereo q)) (g v) := by
      refine DifferentiableAt.comp (g := σ) (g v) ?_
        ((contDiffAt_stereo ((hlt v).trans (by norm_num))).differentiableAt (by simp))
      rw [stereo_ofQuat_equatorChartMap]
      exact (hσ.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (hψb v)))).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun w => σ (stereo (g w))) _ v :=
      h1.hasFDerivAt.comp v ((hg.differentiable (by simp)) v).hasFDerivAt
    have h3 := h2.unique ((hasFDerivAt_id v).congr_of_eventuallyEq (.of_forall hinv))
    intro x y hxy
    have h4 := congrArg (fun L : Space →L[ℝ] Space => L x) h3
    have h5 := congrArg (fun L : Space →L[ℝ] Space => L y) h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4 h5
    rw [← h4, ← h5, hxy]
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v => h.point (g v) (hgs v) :=
    h.contMDiff_of_comp_val hg.contMDiff
  have hbij : ∀ v, Function.Bijective
      (mfderiv (𝓡 3) (𝓡 3) (fun v => h.point (g v) (hgs v)) v) := fun v => by
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, Ambient) g v = _ :=
      mfderiv_comp (f := fun v => h.point (g v) (hgs v)) v
        (h.contMDiff_val.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
    have h2 : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun v => h.point (g v) (hgs v)) v) :=
      fun x y hxy => by
        refine hinj v ?_
        rw [mfderiv_eq_fderiv] at h1
        rw [h1]
        exact congrArg (fun z => mfderiv (𝓡 3) 𝓘(ℝ, Ambient) h.val (h.point (g v) (hgs v)) z) hxy
    let A : Space ≃ₗ[ℝ] Space := LinearEquiv.ofInjectiveEndo
      (mfderiv (𝓡 3) (𝓡 3) (fun v => h.point (g v) (hgs v)) v).toLinearMap h2
    exact ⟨h2, A.surjective⟩
  have hball : ∀ v, ‖v‖ ≤ 101 / 100 → g v = ofQuat (equatorChartMap v) := fun v hv => by
    change ofQuat (equatorChartMap (ψ v)) = _
    rw [hψc v hv]
  have h0 : (Manifold.Orientation.euclidean 3).PreservesAt h.orientation
      (fun v => h.point (g v) (hgs v)) 0 := by
    have hd : fderiv ℝ g 0 = (ofQuat : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient).comp
        (fderiv ℝ equatorChartMap 0) := by
      have e : g =ᶠ[𝓝 0] fun v => ofQuat (equatorChartMap v) := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : Space) (show (0 : ℝ) < 101 / 100 by
          norm_num)] with v hv
        exact hball v (mem_closedBall_zero_iff.1 hv)
      rw [e.fderiv_eq]
      exact (ofQuat.hasFDerivAt.comp 0 (differentiableAt_equatorChartMap 0).hasFDerivAt).fderiv
    refine preservesAt_euclidean h (hsm.mdifferentiableAt (by simp))
      (w := ![((2 : ℝ) • (g 0).1, (g 0).2), fderiv ℝ g 0 (EuclideanSpace.single 0 1),
        fderiv ℝ g 0 (EuclideanSpace.single 1 1), fderiv ℝ g 0 (EuclideanSpace.single 2 1)])
      (normal_of_round h hf (x := h.point (g 0) (hgs 0)) (hlt 0)).symm
      (fun i => by fin_cases i <;> rfl) ?_
    rw [hd, hball 0 (by rw [norm_zero]; norm_num)]
    simp [fderiv_equatorChartMap_single_zero, fderiv_equatorChartMap_single_one,
      fderiv_equatorChartMap_single_two, ofQuat_apply, equatorChartMap_apply_zero,
      equatorChartMap_apply_one, equatorChartMap_apply_two, equatorChartMap_apply_three,
      Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  refine ⟨fun v => h.point (g v) (hgs v), ⟨hsm, fun v w hvw => ?_, fun v => ?_, fun v => ?_⟩, hlt,
    hball⟩
  · rw [← hinv v, ← hinv w]
    exact congrArg (fun x => σ (stereo (h.val x))) hvw
  · exact h0.of_isPreconnected isPreconnected_univ (fun v _ => (hsm v).of_le (by simp))
      (fun v _ => hbij v) (mem_univ 0) (mem_univ v)
  · obtain ⟨r, hr, he⟩ := hψr v
    have e : height h (h.point (g v) (hgs v)) =
        4 * r / (4 * (ψ v 0 ^ 2 + ψ v 1 ^ 2 + ψ v 2 ^ 2) + 1) * v 2 := by
      change -equatorChartMap (ψ v) 0 = _
      rw [equatorChartMap_apply_zero, show -4 * ψ v 2 = -4 * (r * v 2) by rw [he]; rfl]
      ring
    rw [e, sign_mul, sign_pos (div_pos (by linarith) (equatorChartDen_pos _)), one_mul]

variable {h} {F : (x : h.Carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {χ : Space → h.Carrier}

/-- The map `χ` is a chart of the round part of a spun domain by stereographic coordinates on the
ball of radius `101 / 100`, and the frame field `F` is that of the unit quaternions there. -/
structure IsPoleChart (F : (x : h.Carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
    (χ : Space → h.Carrier) : Prop where
  isSurfaceChart : IsSurfaceChart h.orientation (height h) χ
  apply_lt : ∀ v, (h.val (χ v)).1 0 < 13 / 20
  val_eq : ∀ v, ‖v‖ ≤ 101 / 100 → h.val (χ v) = ofQuat (equatorChartMap v)
  frame_eq : ∀ v, ‖v‖ ≤ 101 / 100 → ∀ a,
    valDeriv h (χ v) (F (χ v) a) = ofQuat (quatMul (equatorChartMap v) !₂[a 0, a 2, -a 1])

/-- **There is such a chart** when the frame field is the frame of the spun domain in the round
part. -/
theorem exists_isPoleChart (hf : ∀ p : Plane, p 0 < 13 / 20 → f p = ‖p‖ ^ 2 - 1)
    (hF : ∀ x : h.Carrier, (h.val x).1 0 < 13 / 20 → F x = spunFrame h x) :
    ∃ χ, IsPoleChart F χ := by
  obtain ⟨χ, hχ, hlt, hval⟩ := exists_poleChart h hf
  refine ⟨χ, hχ, hlt, hval, fun v hv a => ?_⟩
  have h1 := hlt v
  rw [hF _ h1, valDeriv_spunFrame, hval v hv]
  rw [hval v hv] at h1
  exact spunVec_of_round hf h1 a

namespace IsPoleChart

/-- The differential of the chart. -/
theorem valDeriv_mfderiv (H : IsPoleChart F χ) {v : Space} (hv : ‖v‖ < 101 / 100) (w : Space) :
    valDeriv h (χ v) (mfderiv (𝓡 3) (𝓡 3) χ v w) = ofQuat (fderiv ℝ equatorChartMap v w) := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (fun v => h.val (χ v)) v = _ :=
    mfderiv_comp (f := χ) v (h.contMDiff_val.mdifferentiableAt (by simp))
      (H.isSurfaceChart.1.mdifferentiableAt (by simp))
  have e : (fun v => h.val (χ v)) =ᶠ[𝓝 v] fun v => ofQuat (equatorChartMap v) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with u hu
    exact H.val_eq u (le_of_lt hu)
  have h2 : fderiv ℝ (fun v => h.val (χ v)) v = _ := e.fderiv_eq.trans
    (ofQuat.hasFDerivAt.comp v (differentiableAt_equatorChartMap v).hasFDerivAt).fderiv
  rw [mfderiv_eq_fderiv, h2] at h1
  exact (congrArg (fun L : Space →L[ℝ] Ambient => L w) h1).symm

/-- The image of a vector under the differential of the chart has the same first coordinate in the
frame as in the chart of the 3-sphere. -/
theorem symm_mfderiv (H : IsPoleChart F χ) {v : Space} (hv : ‖v‖ < 101 / 100) (w : Space) :
    (F (χ v)).symm (mfderiv (𝓡 3) (𝓡 3) χ v w) 0 =
      (quatFrame (equatorChart v)).symm (mfderiv (𝓡 3) (𝓡 3) equatorChart v w) 0 := by
  set a := (F (χ v)).symm (mfderiv (𝓡 3) (𝓡 3) χ v w) with ha
  set b := (quatFrame (equatorChart v)).symm (mfderiv (𝓡 3) (𝓡 3) equatorChart v w) with hb
  have h1 := H.frame_eq v hv.le a
  rw [ha, LinearEquiv.apply_symm_apply, H.valDeriv_mfderiv hv] at h1
  have h2 := mvfderiv_coe_quatFrame (equatorChart v) b
  rw [hb, LinearEquiv.apply_symm_apply, mvfderiv_coe_mfderiv_equatorChart] at h2
  have h3 := quatMul_injective (norm_equatorChartMap v) (h2.symm.trans (ofQuat.injective h1))
  exact (congrArg (fun y : Space => y 0) h3).symm

/-- **The first vector of the frame** is the image of the model field. -/
theorem frame_single_zero (H : IsPoleChart F χ) {v : Space} (hv : ‖v‖ < 101 / 100) :
    F (χ v) (EuclideanSpace.single 0 1) =
      mfderiv (𝓡 3) (𝓡 3) χ v (IsPresentedFraming.modelCombing v) := by
  refine injective_valDeriv h (χ v) ?_
  rw [H.frame_eq v hv.le, H.valDeriv_mfderiv hv]
  have h1 := mvfderiv_coe_quatFrame (equatorChart v) (EuclideanSpace.single 0 1)
  rw [quatFrame_equatorChart_single_zero, mvfderiv_coe_mfderiv_equatorChart] at h1
  refine congrArg ofQuat (Eq.trans ?_ h1.symm)
  congr 1
  ext i
  fin_cases i <;> simp

/-- The projection of the first vector of the frame to the surface has index two around the unit
circle of the chart. -/
theorem hasCombingIndex (H : IsPoleChart F χ) : HasCombingIndex F χ 2 := by
  obtain ⟨a, ha, hper, hang⟩ := hasCombingIndex_quatFrame_equatorChart
  refine ⟨a, ha, hper, fun s => ?_⟩
  have hs : ‖(!₂[Real.cos s, Real.sin s, 0] : Space)‖ < 101 / 100 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
    norm_num
  rw [H.symm_mfderiv hs, H.symm_mfderiv hs]
  exact hang s

/-- The derivatives of the last coordinate along the vectors of the frame. -/
theorem frameGradient_eq (H : IsPoleChart F χ) {v : Space} (hv : ‖v‖ ≤ 101 / 100) :
    frameGradient F (height h) (χ v) =
      ![equatorChartMap v 1, -equatorChartMap v 3, equatorChartMap v 2] := by
  funext i
  have h1 := mfderiv_clm_comp_val h ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ Plane Plane)) (χ v) (F (χ v) (EuclideanSpace.single i 1))
  refine h1.trans ?_
  rw [H.frame_eq v hv]
  fin_cases i <;> simp [ofQuat_apply, quatMul_apply_zero] <;> rfl

/-- The zeros of the combing in the disc of the chart. -/
theorem isCombingZero_iff (H : IsPoleChart F χ) {v : Space} (hv : ‖v‖ ≤ 101 / 100) (hv2 : v 2 = 0) :
    IsCombingZero F (height h) (χ v) ↔ v = !₂[0, 1 / 2, 0] ∨ v = !₂[0, -(1 / 2), 0] := by
  rw [← isCombingZero_equatorChart_iff hv2]
  unfold IsCombingZero
  rw [H.frameGradient_eq hv, frameGradient_quatFrame_neg_proj_zero,
    frameGradient_quatFrame_neg_proj_zero]
  simp [coe_equatorChart]
  tauto

/-- The zeros of the combing in the disc of the chart have index one. -/
theorem exists_isZeroChart (H : IsPoleChart F χ) (hF : IsFraming h.orientation F) {e : ℝ}
    (he : e ^ 2 = 1 / 4) :
    ∃ A : Space → Space, IsZeroChart h.orientation F (height h) (fun v => χ (A v)) 1 ∧
      A 0 = !₂[0, e, 0] := by
  have hc : ‖(!₂[0, e, 0] : Space)‖ < 101 / 100 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
    simp [he]
    norm_num
  let P : ℝ × ℝ → Space := fun p => !₂[0, e, 0] + !₂[p.1, p.2, 0]
  have hP : Continuous P := by fun_prop
  have hP0 : P 0 = !₂[0, e, 0] := by ext i; fin_cases i <;> simp [P]
  let G : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((F (χ (P p))).symm (mfderiv (𝓡 3) (𝓡 3) χ (P p) (EuclideanSpace.single 0 (1 : ℝ))) 0,
      (F (χ (P p))).symm (mfderiv (𝓡 3) (𝓡 3) χ (P p) (EuclideanSpace.single 1 (1 : ℝ))) 0)
  have hG : Continuous G :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      ((continuous_frame_symm_mfderiv hF H.isSurfaceChart.1 _).comp hP)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        ((continuous_frame_symm_mfderiv hF H.isSurfaceChart.1 _).comp hP))
  -- near the zero the pair is a positive multiple of a pair of polynomials
  let κ : ℝ × ℝ → ℝ := fun p => 4 / (4 * (p.1 ^ 2 + (e + p.2) ^ 2) + 1) ^ 2
  have hGe : G =ᶠ[𝓝 0] fun p =>
      κ p • ((4 * (e + p.2) ^ 2 - 4 * p.1 ^ 2 - 1, -(8 * p.1 * (e + p.2))) : ℝ × ℝ) := by
    have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ‖P p‖ < 101 / 100 :=
      (isOpen_lt (continuous_norm.comp hP) continuous_const).mem_nhds (by
        show ‖P 0‖ < 101 / 100
        rwa [hP0])
    filter_upwards [h1] with p hp
    obtain ⟨hx, hy⟩ := quatFrame_symm_mfderiv_equatorChart (v := P p) (by simp [P])
    refine Prod.ext ?_ ?_
    · refine (H.symm_mfderiv hp _).trans (hx.trans ?_)
      simp [P, κ]
    · refine (H.symm_mfderiv hp _).trans (hy.trans ?_)
      simp [P, κ]
  have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have hy : HasFDerivAt (fun p : ℝ × ℝ => e + p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    hasFDerivAt_snd.const_add e
  have hX := (((hy.pow 2).const_mul 4).fun_sub ((hx.pow 2).const_mul 4)).sub_const 1
  have hY := ((hx.const_mul 8).fun_mul hy).neg
  have hκ : DifferentiableAt ℝ κ 0 := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ => 4 / (4 * (p.1 ^ 2 + (e + p.2) ^ 2) + 1) ^ 2) 0
    fun_prop (disch := positivity)
  have hD := (hκ.hasFDerivAt.fun_smul (hX.prodMk hY)).congr_of_eventuallyEq hGe
  have hG0 : G 0 = 0 := by
    rw [hGe.self_of_nhds]
    simp [he]
  have hκ0 : 0 < κ 0 := by positivity
  refine exists_isZeroChart_comp (contMDiff_height h) H.isSurfaceChart (c := !₂[0, e, 0]) rfl
    (fun _ _ => rfl) hG hG0 hD ?_ ?_
  · have he0 : 0 < e ^ 2 := by rw [he]; norm_num
    have h1 : 0 < 64 * κ 0 ^ 2 * e ^ 2 := by positivity
    simp [he]
    linarith
  · rw [Metric.eventually_nhds_iff]
    refine ⟨min (101 / 100 - ‖(!₂[0, e, 0] : Space)‖) (1 / 2), lt_min (sub_pos.2 hc) (by norm_num),
      fun v hv hv2 hz => ?_⟩
    have hcoord := (PiLp.norm_apply_le (v - !₂[0, e, 0]) 1).trans_lt
      ((dist_eq_norm v _).symm.trans_lt (hv.trans_le (min_le_right _ _)))
    have hnorm : ‖v‖ ≤ 101 / 100 := by
      have h1 := norm_le_insert' v !₂[0, e, 0]
      have h2 := (dist_eq_norm v _).symm.trans_lt (hv.trans_le (min_le_left _ _))
      linarith
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at hcoord
    have h2 : (e - 1 / 2) * (e + 1 / 2) = 0 := by linear_combination he
    rcases (H.isCombingZero_iff hnorm hv2).1 hz with rfl | rfl <;>
      rcases mul_eq_zero.1 h2 with h | h
    · rw [show e = 1 / 2 by linarith]
    · rw [show e = -(1 / 2) by linarith] at hcoord
      norm_num at hcoord
    · rw [show e = 1 / 2 by linarith] at hcoord
      norm_num at hcoord
    · rw [show e = -(1 / 2) by linarith]

/-- A point `(0, e, 0)` with `e² = 1 / 4` lies in the unit disc. -/
theorem mem_unitDisc {e : ℝ} (he : e ^ 2 = 1 / 4) : (!₂[0, e, 0] : Space) ∈ unitDisc := by
  refine ⟨rfl, ?_⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  simp [he]
  norm_num

/-- **The disc of the chart holds a pair of zeros of opposite types**, with charts in the range of
the chart. -/
theorem exists_pair (H : IsPoleChart F χ) (hF : IsFraming h.orientation F) :
    ∃ χu χl : Space → h.Carrier,
      IsZeroChart h.orientation F (height h) χu 1 ∧ IsZeroChart h.orientation F (height h) χl 1 ∧
      0 < frameGradient F (height h) (χu 0) 0 ∧ frameGradient F (height h) (χl 0) 0 < 0 ∧
      χ '' unitDisc ∩ {p | IsCombingZero F (height h) p} = {χu 0, χl 0} ∧
      ∀ v, χu v ∈ range χ ∧ χl v ∈ range χ := by
  obtain ⟨A, hA, hA0⟩ := H.exists_isZeroChart hF (e := 1 / 2) (by norm_num)
  obtain ⟨B, hB, hB0⟩ := H.exists_isZeroChart hF (e := -(1 / 2)) (by norm_num)
  have hle : ∀ {v : Space}, v ∈ unitDisc → ‖v‖ ≤ 101 / 100 := fun hv => hv.2.trans (by norm_num)
  refine ⟨_, _, hA, hB, ?_, ?_, ?_, fun v => ⟨⟨A v, rfl⟩, ⟨B v, rfl⟩⟩⟩
  · rw [hA0, H.frameGradient_eq (hle (mem_unitDisc (by norm_num)))]
    change 0 < equatorChartMap _ 1
    rw [equatorChartMap_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hB0, H.frameGradient_eq (hle (mem_unitDisc (by norm_num)))]
    change equatorChartMap _ 1 < 0
    rw [equatorChartMap_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hA0, hB0]
    ext p
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact (H.isCombingZero_iff (hle hv) hv.1).1 hz |>.imp (congrArg χ) (congrArg χ)
    · rintro (rfl | rfl)
      · exact ⟨⟨_, mem_unitDisc (by norm_num), rfl⟩,
          (H.isCombingZero_iff (hle (mem_unitDisc (by norm_num))) rfl).2 (Or.inl rfl)⟩
      · exact ⟨⟨_, mem_unitDisc (by norm_num), rfl⟩,
          (H.isCombingZero_iff (hle (mem_unitDisc (by norm_num))) rfl).2 (Or.inr rfl)⟩

/-- **The chart shows the singularity of index two** of the combing. -/
theorem isIndexTwoChart (H : IsPoleChart F χ) (hF : IsFraming h.orientation F) :
    IsIndexTwoChart h.orientation F (height h) χ := by
  obtain ⟨χu, χl, hu, hl, hup, hdown, heq, -⟩ := H.exists_pair hF
  exact isIndexTwoChart_of_hasCombingIndex hF H.isSurfaceChart H.hasCombingIndex
    ⟨χu, χl, hu, hl, hup, hdown, heq⟩

/-- **The zeros of the combing in the round part** lie in the disc of the chart. -/
theorem mem_image_unitDisc (H : IsPoleChart F χ)
    (hf : ∀ p : Plane, p 0 < 13 / 20 → f p = ‖p‖ ^ 2 - 1) {x : h.Carrier}
    (h1 : (h.val x).1 0 = 0) (h2 : (h.val x).2 = 0) : x ∈ χ '' unitDisc := by
  have h3 := h.spinFun_val x
  rw [spinFun, h2, hf _ (by rw [h1]; norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h3
  simp [h1] at h3
  set e := (h.val x).1 1 with he
  have h4 : (e / 2) ^ 2 = 1 / 4 := by linarith
  refine ⟨_, mem_unitDisc h4, h.isEmbedding_val.injective ?_⟩
  rw [H.val_eq _ ((mem_unitDisc h4).2.trans (by norm_num)), ofQuat_apply]
  have h5 : 4 * (e / 2) ^ 2 + 1 = 2 := by linarith
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two,
      equatorChartMap_apply_three, h1, h2, h5, ← he] <;>
    linarith

end IsPoleChart

/-! ### The disc with a cluster of holes -/

/-- To the left of its holes the disc with a cluster of holes is round. -/
theorem discFun_of_apply_lt (n : ℕ) (p : Plane) (hp : p 0 < 13 / 20) :
    discFun n (toPlane.symm p) = ‖p‖ ^ 2 - 1 := by
  rw [discFun_of_far, toPlane.symm.norm_map]
  have h1 := Complex.abs_re_le_norm (toPlane.symm p - 4 / 5)
  have h2 := toPlane_apply_zero (toPlane.symm p)
  rw [toPlane.apply_symm_apply] at h2
  have h3 : (toPlane.symm p - 4 / 5).re = p 0 - 4 / 5 := by
    rw [h2, Complex.sub_re]
    norm_num
  rw [h3, abs_of_neg (by linarith)] at h1
  linarith

/-- The holes and the slots are to the right of the round part. -/
theorem lt_re_shrink {n : ℕ} {q : ℂ} (hq : -1 ≤ q.re) : 13 / 20 < (shrink n q).re := by
  have h1 : (0 : ℝ) < 20 * (n + 1) := by positivity
  have h2 : -(1 / 40) ≤ (q.re - (n - 1) / 2) / (20 * (n + 1)) := by
    rw [le_div_iff₀ h1]
    linarith
  rw [re_shrink]
  linarith

end FurtherProofs.KuperbergHennings
