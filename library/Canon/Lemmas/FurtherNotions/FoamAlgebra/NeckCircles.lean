/-
The circles of the link of a neck, seen from its two split balls.
-/
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathFrames
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams
import Canon.Lemmas.Lasagna.Twist.Base.SphereShift
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Canon.Lemmas.Manifold.GermExtension

/-!
# The circles of a neck

The two circles of the link of a neck lie on the unit sphere of space, with radial framings.  The
link of a side of the neck, seen from the centre of its ball, is one of these circles with a longer
framing, and an isotopy which fixes the circles makes it the right one.
-/

open Set Function Filter Metric Knot Lasagna Manifold
open scoped ContDiff Topology Manifold InnerProductSpace

noncomputable section

namespace FurtherNotions.FoamAlgebra

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `ℝ⁴`. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : R4) 1

/-- **Radial vectors of the unit sphere are stretched** by an isotopy that fixes their points. -/
theorem exists_radialStretch {P O : Set R3} (hP : IsCompact P) (hP1 : ∀ x ∈ P, ‖x‖ = 1)
    (hO : IsOpen O) (hPO : P ⊆ O) {c : ℝ} (hc : 0 < c) :
    ∃ Θ : ℝ → R3 → R3, IsSupportedFamily O Θ ∧ (∀ t, ∀ x ∈ P, Θ t x = x) ∧
      ∀ x ∈ P, ∀ a : ℝ, fderiv ℝ (Θ 1) x (a • x) = (c * a) • x := by
  let f : ℝ → R3 → R3 := fun s x => (1 + s * (c - 1) * (1 / 2) * (‖x‖ ^ 2 - 1)) • x
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × R3 => ‖q.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
    have h2 : ContDiff ℝ ∞ fun q : ℝ × R3 => 1 + q.1 * (c - 1) * (1 / 2) * (‖q.2‖ ^ 2 - 1) := by
      fun_prop
    exact h2.smul contDiff_snd
  have hfP : ∀ s, ∀ x ∈ P, f s x = x := fun s x hx => by simp [f, hP1 x hx]
  have hd : ∀ s, ∀ x ∈ P, HasFDerivAt (f s) (ContinuousLinearMap.id ℝ R3 +
      (s * (c - 1)) • (innerSL ℝ x).smulRight x) x := fun s x hx => by
    have h1 : HasFDerivAt (fun y : R3 => 1 + s * (c - 1) * (1 / 2) * (‖y‖ ^ 2 - 1))
        ((s * (c - 1)) • innerSL ℝ x) x := by
      refine ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).const_mul
        (s * (c - 1) * (1 / 2))).const_add 1).congr_fderiv ?_
      ext v
      simp
      ring
    refine (h1.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext v
    simp [hP1 x hx, mul_assoc]
  have hbij : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P, Bijective (fderiv ℝ (f s) x) := fun s hs x hx => by
    rw [(hd s x hx).fderiv]
    set A := ContinuousLinearMap.id ℝ R3 + (s * (c - 1)) • (innerSL ℝ x).smulRight x with hA
    have hinj : Injective A := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv' : v + (s * (c - 1) * ⟪x, v⟫_ℝ) • x = 0 := by
        simpa [hA, smul_smul] using hv
      have h1 := congrArg (fun w => ⟪x, w⟫_ℝ) hv'
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hP1 x hx,
        inner_zero_right] at h1
      have h2 : ⟪x, v⟫_ℝ * (1 + s * (c - 1)) = 0 := by linear_combination h1
      have h3 : 0 < 1 + s * (c - 1) := by
        rcases hs.1.eq_or_lt with rfl | h0
        · simp
        · nlinarith [mul_pos h0 hc, hs.2]
      rwa [(mul_eq_zero.1 h2).resolve_right h3.ne', mul_zero, zero_smul, add_zero] at hv'
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (A : R3 →ₗ[ℝ] R3))).1 hinj⟩
  obtain ⟨Θ, τ, hΘ, -, -, hfix, -, -, hτ, -, hag⟩ := exists_supportedFamily_extending_fixing hP
    isOpen_univ (subset_univ _) hf.contDiffOn (fun y _ => by simp [f]) hO isOpen_empty
    (fun _ _ hy => hy.1.elim) (fun s _ x hx y hy e => by rwa [hfP s x hx, hfP s y hy] at e) hbij
    (fun s _ x hx => Or.inl (by rw [hfP s x hx]; exact hPO hx)) hP.isClosed
    (fun s _ x hx => hfP s x hx.1) (fun s _ x hx _ => hx)
  refine ⟨Θ, hΘ, hfix, fun x hx a => ?_⟩
  have he : Θ 1 =ᶠ[𝓝 x] f 1 := by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hag x hx] with y hy
    rw [hy, hτ]
  rw [he.fderiv_eq, (hd 1 x hx).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, one_mul,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, hP1 x hx]
  module

/-- The radial vectors of the unit sphere of space are normal to the sphere `x₃ = 0`. -/
private theorem fderiv_coe_stereoInv_self {x : R3} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : R3 => (stereoInv y : R4)) x x = EuclideanSpace.single 3 1 := by
  have h1 : HasDerivAt (fun s : ℝ => (stereoInv (x + s • x) : R4))
      (fderiv ℝ (fun y : R3 => (stereoInv y : R4)) x x) 0 := by
    have hl : HasDerivAt (fun s : ℝ => x + s • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
    exact (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hl (by simp)
  refine h1.unique ?_
  have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2
  have h3 : HasDerivAt (fun s : ℝ => 2 * (1 + s) / ((1 + s) ^ 2 + 1)) 0 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 2).div (h2.add_const 1)
      (by norm_num)).congr_deriv (by norm_num)
  have h4 : HasDerivAt (fun s : ℝ => ((1 + s) ^ 2 - 1) / ((1 + s) ^ 2 + 1)) 1 0 := by
    refine ((h2.sub_const 1).div (h2.add_const 1) (by norm_num)).congr_deriv (by norm_num)
  refine (((h3.smul_const (!₂[x 0, x 1, x 2, 0] : R4)).add
    (h4.smul_const (EuclideanSpace.single 3 1 : R4))).congr_deriv (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  have e : ‖x + s • x‖ ^ 2 = (1 + s) ^ 2 := by
    rw [show x + s • x = (1 + s) • x by module, norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs]
  refine (stereoInv_apply _).trans ?_
  rw [e]
  ext i
  fin_cases i <;> simp <;> ring

/-- The circles around the axis lie on the unit sphere of space. -/
private theorem norm_eq_one_of_curve {n : ℕ} {C : AxisCircles n} {x : R3} {i : Fin n} {t : ℝ}
    (h : stereoInv x = C.curve i t) : ‖x‖ = 1 := by
  have h3 := congrArg (fun q : S3 => (q : R4) 3) h
  have h0 : 0 < ‖x‖ ^ 2 + 1 := by positivity
  simp only [AxisCircles.curve, C.coe_sweep_zero, stereoInv_apply, AxisCircles.point] at h3
  have h4 : ‖x‖ ^ 2 - 1 = 0 := by
    simpa [h0.ne'] using h3
  nlinarith [norm_nonneg x]

/-- **Circles around the axis in space.**  They lie on the unit sphere, framed radially. -/
theorem isSphereImage_radial {n : ℕ} (C : AxisCircles n) {M : FramedLink R3 n}
    (hM : ∀ i t, stereoInv (M.toFun i t) = C.curve i t)
    (hf : ∀ i t, M.framing i t = C.field i • M.toFun i t) : IsSphereImage C.link M := by
  have hcurve : ∀ i, M.toLink.toSphere i = C.curve i := fun i => funext fun t => hM i t
  have hv : ∀ i t (a : ℝ), (⟨C.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C.curve i) t (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) S3) = tangentMap (𝓡 3) (𝓡 3) stereoInv
        ⟨M.toFun i t, a • deriv (M.toFun i) t⟩ := fun i t a => by
    rw [← hcurve]
    exact toSphere_velocity M.toLink i t a
  have hfr : ∀ i t, C.fieldVector i t = tangentMap (𝓡 3) (𝓡 3) stereoInv
      ⟨M.toFun i t, M.framing i t⟩ := fun i t => by
    apply DeathMovie.tangentMap_coe_injective
    rw [C.tangentMap_coe_fieldVector, DeathMovie.tangentMap_coe_stereoInv, hf, map_smul,
      fderiv_coe_stereoInv_self (norm_eq_one_of_curve (hM i t)), hM, AxisCircles.curve,
      C.coe_sweep_zero]
    rfl
  constructor
  · ext v
    exact ⟨fun ⟨i, t, a, ha, e⟩ => ⟨i, t, a, ha, e.trans (hv i t a)⟩,
      fun ⟨i, t, a, ha, e⟩ => ⟨i, t, a, ha, e.trans (hv i t a).symm⟩⟩
  · ext v
    exact ⟨fun ⟨i, t, e⟩ => ⟨i, t, e.trans (hfr i t)⟩,
      fun ⟨i, t, e⟩ => ⟨i, t, e.trans (hfr i t).symm⟩⟩

/-- Circles whose points and framing vectors are matched by a map have matched links. -/
theorem isMappedTo_of_coe {n : ℕ} (C C' : AxisCircles n) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {F : R4 → R4} (hF : ∀ q : S3, (g q : R4) = F q)
    (hd : ∀ i t, DifferentiableAt ℝ F (C.point i t)) (hp : ∀ i t, F (C.point i t) = C'.point i t)
    (hf : ∀ i t, fderiv ℝ F (C.point i t) (C.field i • EuclideanSpace.single 3 1) =
      C'.field i • EuclideanSpace.single 3 1) : C.link.IsMappedTo g C'.link := by
  have : Fact (Module.finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hg := fun x => g.mdifferentiable (by simp) x
  have hcurve : ∀ i, g ∘ C.curve i = C'.curve i := fun i => funext fun t => Subtype.ext <| by
    rw [comp_apply, hF, AxisCircles.curve, C.coe_sweep_zero, hp, AxisCircles.curve,
      C'.coe_sweep_zero]
  have hvel : ∀ (D : AxisCircles n) i t (a : ℝ),
      (⟨D.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D.curve i) t (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) S3) = tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (D.curve i) ⟨t, a⟩ := fun D i t a => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (map_smul _ a _).symm.trans (congrArg _ (mul_one a))
  have hvelA : ∀ i t (a : ℝ), tangentMap (𝓡 3) (𝓡 3) g
      ⟨C.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C.curve i) t (1 : ℝ)⟩ =
      ⟨C'.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C'.curve i) t (1 : ℝ)⟩ := fun i t a => by
    rw [hvel C, hvel C', ← tangentMap_comp_at _ (hg _)
      ((C.contMDiff_curve i).mdifferentiable (by simp) _), hcurve]
  have hfield : ∀ i t, tangentMap (𝓡 3) (𝓡 3) g (C.fieldVector i t) = C'.fieldVector i t :=
    fun i t => by
    apply DeathMovie.tangentMap_coe_injective
    have hc : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : S3 → R4) x :=
      fun x => (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) x
    have hpr : ((C.fieldVector i t).proj : R4) = C.point i t := C.coe_sweep_zero i t
    have hF' : MDifferentiableAt (𝓡 4) (𝓡 4) F ((C.fieldVector i t).proj : R4) :=
      hpr ▸ (hd i t).mdifferentiableAt
    rw [← tangentMap_comp_at _ (hc _) (hg _), show ((↑) : S3 → R4) ∘ g = F ∘ (↑) from funext hF,
      tangentMap_comp_at _ hF' (hc _), C.tangentMap_coe_fieldVector, C'.tangentMap_coe_fieldVector]
    refine Bundle.TotalSpace.ext (hp i t) (heq_of_eq ?_)
    exact (DFunLike.congr_fun mfderiv_eq_fderiv _).trans (hf i t)
  refine ⟨?_, ?_⟩ <;> ext v
  · exact ⟨fun ⟨_, ⟨i, t, a, ha, e⟩, e'⟩ => ⟨i, t, a, ha, e' ▸ e ▸ hvelA i t a⟩,
      fun ⟨i, t, a, ha, e⟩ => ⟨_, ⟨i, t, a, ha, rfl⟩, e ▸ hvelA i t a⟩⟩
  · exact ⟨fun ⟨_, ⟨i, t, e⟩, e'⟩ => ⟨i, t, e' ▸ e ▸ hfield i t⟩,
      fun ⟨i, t, e⟩ => ⟨_, ⟨i, t, rfl⟩, e ▸ hfield i t⟩⟩

/-- The circle of the link of the neck on the side `b`, with framing vectors of length `f`. -/
def neckCircle (b : Bool) (f : ℝ) (hf : f ≠ 0) : AxisCircles 1 where
  height _ := if b then 4 / 5 else -(4 / 5)
  radius _ := 3 / 5
  sense _ := if b then -1 else 1
  field _ := f
  radius_pos' _ := by norm_num
  sense_eq' _ := by cases b <;> simp
  field_ne' _ := hf
  sq_add_sq' _ := by cases b <;> norm_num
  height_injective' i j _ := Subsingleton.elim i j

/-- The direction from a centre changes a normal vector by its length alone. -/
private theorem fderiv_direction {c p w : R4} (hp : p - c ≠ 0) (hw : ⟪p - c, w⟫_ℝ = 0) :
    DifferentiableAt ℝ (fun q : R4 => ‖q - c‖⁻¹ • (q - c)) p ∧
      fderiv ℝ (fun q : R4 => ‖q - c‖⁻¹ • (q - c)) p w = ‖p - c‖⁻¹ • w := by
  have hs : DifferentiableAt ℝ (fun q : R4 => q - c) p := differentiableAt_id.sub_const c
  have hd : DifferentiableAt ℝ (fun q : R4 => ‖q - c‖⁻¹ • (q - c)) p :=
    ((hs.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul hs
  refine ⟨hd, ?_⟩
  have hl : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine h1.unique ?_
  have h2 : HasDerivAt (fun s : ℝ => p + s • w - c) w 0 := hl.sub_const c
  have h3 : HasDerivAt (fun s : ℝ => ‖p + s • w - c‖ ^ 2) 0 0 := by
    simpa [hw] using h2.norm_sq
  have h4 : HasDerivAt (fun s : ℝ => ‖p + s • w - c‖) 0 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      h3.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 (by simpa using hp)))
  refine ((h4.fun_inv (by simpa using hp)).fun_smul h2).congr_deriv ?_
  simp

/-- A circle of the link of the neck with a longer framing. -/
private abbrev longSide (b : Bool) : AxisCircles 1 :=
  neckCircle b (6 * √5 / 5 * FoldModel.fieldLength)
    (mul_ne_zero (by positivity) FoldModel.fieldLength_pos.ne')

/-- **The link of a side of the neck** is a circle of the link of the neck with a longer framing,
seen from the centre of its ball. -/
private theorem isMappedTo_sideLink (b : Bool) {h : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hh : ∀ q : S3, (h q : R4) = ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b)) :
    (longSide b).link.IsMappedTo h (FoldModel.sideLink b) := by
  set C := longSide b with hC
  obtain ⟨c0, c1, c2, c3⟩ := FoldModel.splitCentre_apply b
  have h5 := FoldModel.sq_sqrt_five
  have hn : ∀ i t, ‖C.point i t - splitCentre b‖⁻¹ = 2 * √5 / 3 := fun i t => by
    have h1 : ‖C.point i t - splitCentre b‖ ^ 2 = (3 * √5 / 10) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, c0, c1, c2, c3]
      cases b <;> simp [hC, neckCircle, AxisCircles.point, mul_pow] <;>
        linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq t - (9 / 100 : ℝ) * h5
    rw [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h1]
    field_simp
    linarith
  have h0 : ∀ i t, C.point i t - splitCentre b ≠ 0 := fun i t e => by
    have := hn i t
    rw [e, norm_zero, inv_zero] at this
    have : 0 < √5 := by positivity
    linarith
  have hw : ∀ i t, ⟪C.point i t - splitCentre b, C.field i • EuclideanSpace.single 3 1⟫_ℝ = 0 :=
    fun i t => by
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp [c3, AxisCircles.point]
  refine isMappedTo_of_coe C _ hh (fun i t => (fderiv_direction (h0 i t) (hw i t)).1)
    (fun i t => ?_) fun i t => ?_
  · rw [hn]
    ext j
    fin_cases j <;> cases b <;>
      simp [hC, neckCircle, AxisCircles.point, FoldModel.sideCircle, c0, c1, c2, c3] <;> ring
  · rw [(fderiv_direction (h0 i t) (hw i t)).2, hn, smul_smul]
    congr 1
    show 2 * √5 / 3 * (6 * √5 / 5 * FoldModel.fieldLength) = 4 * FoldModel.fieldLength
    linear_combination (4 / 5 * FoldModel.fieldLength) * h5

/-- The circles of the link of the neck. -/
abbrev neckSide (b : Bool) : AxisCircles 1 :=
  neckCircle b FoldModel.fieldLength FoldModel.fieldLength_pos.ne'

/-- The link of the neck consists of its two circles. -/
theorem neckLink_eq :
    FoldModel.neckLink.tangents = (neckSide false).link.tangents ∪ (neckSide true).link.tangents ∧
    FoldModel.neckLink.framing = (neckSide false).link.framing ∪ (neckSide true).link.framing := by
  have h0 : FoldModel.neckCircles.sweep 0 = (neckSide true).sweep 0 := funext fun q =>
    Subtype.ext (by simp [AxisCircles.sweep, AxisCircles.sweepFun, AxisCircles.point,
      FoldModel.neckCircles, neckCircle])
  have h1 : FoldModel.neckCircles.sweep 1 = (neckSide false).sweep 0 := funext fun q =>
    Subtype.ext (by simp [AxisCircles.sweep, AxisCircles.sweepFun, AxisCircles.point,
      FoldModel.neckCircles, neckCircle])
  have c0 : FoldModel.neckCircles.curve 0 = (neckSide true).curve 0 :=
    funext fun t => congrFun h0 (t, 0)
  have c1 : FoldModel.neckCircles.curve 1 = (neckSide false).curve 0 :=
    funext fun t => congrFun h1 (t, 0)
  have f0 : ∀ t, FoldModel.neckCircles.fieldVector 0 t = (neckSide true).fieldVector 0 t := fun t =>
    congrArg (fun s : ℝ × ℝ → S3 => tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) s ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩) h0
  have f1 : ∀ t, FoldModel.neckCircles.fieldVector 1 t = (neckSide false).fieldVector 0 t :=
    fun t => congrArg
      (fun s : ℝ × ℝ → S3 => tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) s ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩) h1
  constructor
  · ext v
    constructor
    · rintro ⟨i, t, a, ha, rfl⟩
      fin_cases i
      · exact Or.inr ⟨0, t, a, ha, by rw [← c0]; rfl⟩
      · exact Or.inl ⟨0, t, a, ha, by rw [← c1]; rfl⟩
    · rintro (⟨i, t, a, ha, rfl⟩ | ⟨i, t, a, ha, rfl⟩) <;> obtain rfl := Subsingleton.elim i 0
      · exact ⟨1, t, a, ha, by rw [← c1]⟩
      · exact ⟨0, t, a, ha, by rw [← c0]⟩
  · ext v
    constructor
    · rintro ⟨i, t, rfl⟩
      fin_cases i
      · exact Or.inr ⟨0, t, f0 t⟩
      · exact Or.inl ⟨0, t, f1 t⟩
    · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩) <;> obtain rfl := Subsingleton.elim i 0
      · exact ⟨1, t, (f1 t).symm⟩
      · exact ⟨0, t, (f0 t).symm⟩

/-- A circle of the neck as a link of space. -/
private theorem exists_spaceLink (b : Bool) : ∃ N : Link (𝓡 3) R3 1,
    ∀ i t, stereoInv (N i t) = (neckSide b).curve i t := by
  obtain ⟨N, hN⟩ := Link.exists_toSphere_eq (neckSide b).curves fun i t e => by
    have h3 := congrArg (fun q : S3 => (q : R4) 3) e
    have h4 : ((neckSide b).curves i t : R4) = (neckSide b).point i t :=
      (neckSide b).coe_sweep_zero i t
    simp only [h4] at h3
    simp [AxisCircles.point, spherePole] at h3
  exact ⟨N, fun i t => congrArg (fun L : Link (𝓡 3) S3 1 => L i t) hN.1⟩

/-- A link on the unit sphere with radial framing. -/
private theorem exists_radial {N : Link (𝓡 3) R3 1} (hN : ∀ i t, ‖N i t‖ = 1) {f : ℝ}
    (hf : f ≠ 0) : ∃ M : FramedLink R3 1, M.toLink = N ∧ ∀ i t, M.framing i t = f • N i t := by
  refine ⟨.withFraming N (fun i t => f • N i t) (fun i => (N.contDiff i).const_smul f)
    (fun i t => congrArg (f • ·) (N.periodic i t)) fun i t c e => ?_, rfl, fun _ _ => rfl⟩
  have h1 : HasDerivAt (fun s => ‖N i s‖ ^ 2) (2 * ⟪N i t, deriv (N i) t⟫_ℝ) t :=
    (((N.contDiff i).differentiable (by simp)) t).hasDerivAt.norm_sq
  have h2 : HasDerivAt (fun s => ‖N i s‖ ^ 2) 0 t := by
    simp only [hN]
    exact hasDerivAt_const _ _
  have h3 := congrArg (fun v => ⟪N i t, v⟫_ℝ) e
  simp only [inner_smul_right, real_inner_self_eq_norm_sq, hN] at h3
  have h4 := h1.unique h2
  refine hf ?_
  linear_combination h3 + c / 2 * h4

/-- **The framings of the sides are shortened** by an isotopy that fixes the link of the neck. -/
theorem exists_neckStretch : ∃ (M : Bool → FramedLink R3 1) (Θ : ℝ → R3 → R3),
    IsSupportedFamily {x | x 0 ≠ 0} Θ ∧
      (∀ t x, stereoInv x ∈ FoldModel.neckLink.carrier → Θ t x = x) ∧
      (∀ b, IsSphereImage (neckSide b).link (M b)) ∧
      (∀ b i t, (M b).toFun i t 0 = if b then 4 / 5 else -(4 / 5)) ∧
      ∀ {θ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}, (∀ x, θ (stereoInv x) = stereoInv (Θ 1 x)) →
        ∀ (b : Bool) {h : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}, (∀ q : S3, (h q : R4) =
          ‖(q : R4) - splitCentre b‖⁻¹ • ((q : R4) - splitCentre b)) →
          (FoldModel.sideLink b).IsMappedTo (h.symm.trans θ) (neckSide b).link := by
  choose N hN using exists_spaceLink
  have hN1 : ∀ b i t, ‖N b i t‖ = 1 := fun b i t => norm_eq_one_of_curve (hN b i t)
  choose M hMl hMf using fun b => exists_radial (hN1 b) FoldModel.fieldLength_pos.ne'
  have h5 : 0 < √5 := by positivity
  choose M' hMl' hMf' using fun b => exists_radial (hN1 b)
    (mul_ne_zero (by positivity : 6 * √5 / 5 ≠ 0) FoldModel.fieldLength_pos.ne')
  have hN0 : ∀ b i t, N b i t 0 = if b then 4 / 5 else -(4 / 5) := fun b i t => by
    have h := congrArg (fun q : S3 => (q : R4) 0) (hN b i t)
    simpa [stereoInv_of_norm_eq_one (hN1 b i t), AxisCircles.curve, AxisCircles.coe_sweep_zero,
      AxisCircles.point, neckCircle] using h
  let P : Set R3 := (N false).carrier ∪ (N true).carrier
  have hP : ∀ x, x ∈ P ↔ ∃ b i t, N b i t = x := fun x => by
    simp [P, Link.mem_carrier]
  obtain ⟨Θ, hΘ, hfix, hd⟩ := exists_radialStretch (P := P) (c := √5 / 6) (O := {x | x 0 ≠ 0})
    ((N false).isCompact_carrier.union (N true).isCompact_carrier)
    (fun x hx => by obtain ⟨b, i, t, rfl⟩ := (hP x).1 hx; exact hN1 b i t)
    (isOpen_ne_fun (by fun_prop) continuous_const)
    (fun x hx => by
      obtain ⟨b, i, t, rfl⟩ := (hP x).1 hx
      show N b i t 0 ≠ 0
      rw [hN0]
      cases b <;> norm_num) (by positivity)
  have hMN : ∀ b i t, (M b).toFun i t = N b i t := fun b i t =>
    congrArg (fun L : Link (𝓡 3) R3 1 => L i t) (hMl b)
  have hMN' : ∀ b i t, (M' b).toFun i t = N b i t := fun b i t =>
    congrArg (fun L : Link (𝓡 3) R3 1 => L i t) (hMl' b)
  have hNP : ∀ b i t, N b i t ∈ P := fun b i t => (hP _).2 ⟨b, i, t, rfl⟩
  have hM : ∀ b, IsSphereImage (neckSide b).link (M b) := fun b =>
    isSphereImage_radial _ (fun i t => by rw [hMN, hN]) fun i t => by
      rw [hMf, hMN]
      rfl
  refine ⟨M, Θ, hΘ, fun t x hx => hfix t x ?_, hM, fun b i t => by rw [hMN, hN0],
    fun {θ} hθ b {h} hh => isMappedTo_trans (isMappedTo_sideLink b hh).symm ?_⟩
  · obtain ⟨v, hv, e⟩ := hx
    rw [neckLink_eq.1] at hv
    have hb : ∀ b, v ∈ (neckSide b).link.tangents → x ∈ P := fun b ⟨i, t, a, _, ev⟩ => by
      rw [ev] at e
      exact stereoInv_injective ((hN b i t).trans e) ▸ hNP b i t
    exact hv.elim (hb false) (hb true)
  · refine isMappedTo_of_isSphereImage (M := M' b) (M' := M b) (θ := Θ 1)
      (fun i t => (hΘ.contDiff 1).differentiable (by simp) _)
      (fun i t => by rw [hMN, hMN', hfix 1 _ (hNP b i t)]) (fun i t => ?_)
      (fun i t => Eventually.of_forall hθ) (isSphereImage_radial _ (fun i t => ?_) fun i t => ?_)
      (hM b)
    · rw [hMf, hMf', hMN', hd _ (hNP b i t)]
      congr 1
      linear_combination (FoldModel.fieldLength / 5) * FoldModel.sq_sqrt_five
    · rw [hMN', hN]
      exact Subtype.ext (((neckSide b).coe_sweep_zero i t).trans
        ((longSide b).coe_sweep_zero i t).symm)
    · rw [hMf', hMN']
      rfl

end FurtherNotions.FoamAlgebra

end
