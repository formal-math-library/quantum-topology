/-
The arrival of the fans of the product of the 2-sphere and the circle at the surface.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.DiscShell

/-!
# The arrival of the fans at the surface and at the discs

The lines of the fan of a solid torus reach the surface along the normal, in the metric of the
frame, and the meridian disc transversally.

## Main results

* `Kuperberg.SphereCircle.inner_lineUnit_eq_zero`: the lines are normal to the surface.
* `Kuperberg.SphereCircle.fan_plane_transverse`: they are transversal to the disc.
* `Kuperberg.SphereCircle.isFan_fan`: the map `Kuperberg.SphereCircle.fan` is a fan of its solid
  torus, when the combing does not point back along its lines.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module
open Kuperberg.IsPresentedFraming
  (IsFan IsFanNear fanInversion fanVelocity planeVelocity)

namespace Kuperberg.SphereCircle

variable {σ a ρ : ℝ}

/-- The coordinates of a vector in the rotated basis. -/
theorem turn_symm_apply_eq_inner (p : Space) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (turn p).symm v i = inner ℝ (turn p (EuclideanSpace.single i 1)) v := by
  conv_rhs => rw [← (turn p).apply_symm_apply v, inner_turn]
  simp [EuclideanSpace.inner_single_left]

/-- The rotation, read backwards, depends continuously on the point and the vector. -/
theorem continuous_turn_symm :
    Continuous fun q : Space × EuclideanSpace ℝ (Fin 3) => (turn q.1).symm q.2 := by
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  exact (((continuous_turn.comp (continuous_fst.prodMk continuous_const)).inner
    continuous_snd)).congr fun q => (turn_symm_apply_eq_inner q.1 q.2 i).symm

/-- The unit vector along the line of the fan through the image of a point, in the frame. -/
noncomputable def lineUnit (σ a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (turn (fan σ a v)).symm
    ((‖liftFan σ a v - centre σ‖ ^ 2)⁻¹ • fanLine (centre σ) (liftFan σ a v))

/-- The first coordinate of the unit vector along the line of the fan gives the cosine. -/
theorem mul_lineUnit_zero (σ a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    σ * lineUnit σ a v 0 = lineCos σ a v := by
  rw [lineUnit, turn_symm_apply_zero, inner_smul_right, lineCos]
  ring

/-- The unit vector along the line of the fan is continuous. -/
theorem continuous_lineUnit (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) :
    Continuous (lineUnit σ a) := by
  have hs : Continuous fun v => liftFan σ a v - centre σ :=
    (continuous_liftFan hσ ha).sub continuous_const
  have hl : Continuous fun v => fanLine (centre σ) (liftFan σ a v) :=
    ((hs.norm.pow 2).smul continuous_const).sub
      ((continuous_const.mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hs)).smul hs)
  have hv : Continuous fun v => (‖liftFan σ a v - centre σ‖ ^ 2)⁻¹ •
      fanLine (centre σ) (liftFan σ a v) :=
    ((hs.norm.pow 2).inv₀ fun v =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (liftFan_ne_centre hσ ha v)))).smul hl
  exact Continuous.comp
    (g := fun q : Space × EuclideanSpace ℝ (Fin 3) => (turn q.1).symm q.2)
    (f := fun v => (fan σ a v, (‖liftFan σ a v - centre σ‖ ^ 2)⁻¹ •
      fanLine (centre σ) (liftFan σ a v)))
    continuous_turn_symm ((continuous_fan hσ ha).prodMk hv)

/-- In the open half space the velocity of the fan is a positive multiple of the unit vector
along its line. -/
theorem fanVelocity_fan (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < σ * v 2) :
    ∃ k : ℝ, 0 < k ∧ fanVelocity (I := model) frame (fan σ a) v = k • lineUnit σ a v ∧
      ‖fanVelocity (I := model) frame (fan σ a) v‖ = k := by
  obtain ⟨-, -, c, hc, hce⟩ := fderiv_liftFan hσ ha hv
  have hL := liftFan_ne_zero hσ ha v
  have hd : 0 < ‖liftFan σ a v - centre σ‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (liftFan_ne_centre hσ ha v))) 2
  have hn : ‖lineUnit σ a v‖ = 1 := by
    rw [lineUnit, norm_turn_symm, norm_smul, norm_fanLine, norm_inv, Real.norm_eq_abs,
      abs_of_pos hd, inv_mul_cancel₀ hd.ne']
  have hk : 0 < ‖liftFan σ a v‖⁻¹ * c * ‖liftFan σ a v - centre σ‖ ^ 2 :=
    mul_pos (mul_pos (inv_pos.2 (norm_pos_iff.2 hL)) hc) hd
  have h1 : (frame (fan σ a v)).symm
        (mfderiv (𝓡 3) model (fan σ a) v (EuclideanSpace.single 2 1)) =
        (turn (fan σ a v)).symm
          (‖liftFan σ a v‖⁻¹ • (c • fanLine (centre σ) (liftFan σ a v))) := by
    refine (congrArg (frame (fan σ a v)).symm
        (((contMDiffAt_fan hσ ha hv).2.2 (EuclideanSpace.single 2 1)).trans ?_)).trans
          (frame_symm_mfderiv (liftFan_ne_zero hσ ha v) _)
    rw [hce]
  have h2 : fanVelocity (I := model) frame (fan σ a) v =
        (turn (fan σ a v)).symm
          (‖liftFan σ a v‖⁻¹ • (c • fanLine (centre σ) (liftFan σ a v))) := h1
  have hF : fanVelocity (I := model) frame (fan σ a) v =
      (‖liftFan σ a v‖⁻¹ * c * ‖liftFan σ a v - centre σ‖ ^ 2) • lineUnit σ a v := by
    rw [h2, lineUnit, ← map_smul, smul_smul, smul_smul,
      mul_assoc _ _ (‖liftFan σ a v - centre σ‖ ^ 2)⁻¹, mul_inv_cancel₀ hd.ne', mul_one]
  exact ⟨_, hk, hF, by rw [hF, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hk]⟩

/-- Where the fan reaches the surface its lines are normal to it in the metric of the frame. -/
theorem inner_lineUnit_eq_zero (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {x : EuclideanSpace ℝ (Fin 3)} {c : ℝ → Space} (hc : ContMDiff 𝓘(ℝ, ℝ) model ∞ c)
    (hmem : ∀ t, height (c t) = 0) (hc0 : c 0 = fan σ a x) :
    inner ℝ (lineUnit σ a x)
      ((frame (fan σ a x)).symm (mfderiv 𝓘(ℝ, ℝ) model c 0 (1 : ℝ))) = 0 := by
  set u := liftFan σ a x with hu_def
  have hu : u ≠ 0 := liftFan_ne_zero hσ ha x
  have hu2 : u 2 = 0 := by
    have h := hmem 0
    rw [hc0, fan, height_proj hu] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hu))
  have hb0 : branch u (c 0) = u := by
    rw [hc0]
    exact (eventually_branch_proj hu).self_of_nhds
  have hbd : ContMDiffAt model (𝓡 3) ∞ (branch u) (c 0) := by
    rw [hc0]
    exact contMDiffAt_branch
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (branch u ∘ c) 0 := hbd.comp 0 hc.contMDiffAt
  have hγd : DifferentiableAt ℝ (branch u ∘ c) 0 := hγ.contDiffAt.differentiableAt (by simp)
  have hw : fderiv ℝ (branch u ∘ c) 0 1 2 = 0 := by
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp 0 hγd.hasFDerivAt
    have h3 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ branch u ∘ c) =
        fun _ => (0 : ℝ) := by
      funext t
      show branch u (c t) 2 = 0
      rw [branch, PiLp.smul_apply, show (((c t).1 : EuclideanSpace ℝ (Fin 3)) 2) = 0 from hmem t,
        smul_zero]
    rw [h3] at h2
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h2.unique (hasFDerivAt_const (0 : ℝ) 0))
  have hc' : (mfderiv 𝓘(ℝ, ℝ) model c 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) model proj u (fderiv ℝ (branch u ∘ c) 0 1) := by
    have e : c = proj ∘ (branch u ∘ c) := funext fun t => (proj_branch hu (c t)).symm
    conv_lhs => rw [e]
    rw [mfderiv_comp 0 (mdifferentiableAt_proj (by rw [Function.comp_apply, hb0]; exact hu))
      (hγ.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    show mfderiv (𝓡 3) model proj (branch u (c 0)) (fderiv ℝ (branch u ∘ c) 0 1) = _
    rw [hb0]
  have h1 : (frame (fan σ a x)).symm (mfderiv 𝓘(ℝ, ℝ) model c 0 (1 : ℝ)) =
      (turn (fan σ a x)).symm (‖u‖⁻¹ • fderiv ℝ (branch u ∘ c) 0 1) := by
    refine (congrArg (frame (fan σ a x)).symm hc').trans ?_
    exact frame_symm_mfderiv hu _
  rw [h1, lineUnit, ← hu_def, ← inner_turn (fan σ a x), LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, inner_smul_left, inner_smul_right, fanLine,
    show (u - centre σ) 2 = 0 by simp [hu2, centre], mul_zero, zero_smul, sub_zero,
    inner_smul_left, EuclideanSpace.inner_single_left, hw]
  simp

/-- The inclusion of the plane as the boundary of the half space. -/
def planePoint (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, 0]

/-- The inclusion of the plane is smooth. -/
theorem contDiff_planePoint : ContDiff ℝ ∞ planePoint :=
  contDiff_euclidean.2 fun j => by
    fin_cases j
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff, contDiff_const]

/-- The pushed point depends smoothly on the point of the plane over a disc. -/
theorem contDiffAt_pushed_planePoint (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < max (obstacle σ a (planePoint p₀)) (obstacle σ (64 * a) (planePoint p₀))) :
    ContDiffAt ℝ ∞ (fun q => pushed σ a (planePoint q)) p₀ := by
  have hp := isPushPair hσ ha
  have hz : ∀ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 →
      pushSq (obstacle σ a) (obstacle σ (64 * a)) w =
        max (max (obstacle σ a w) (obstacle σ (64 * a) w)) 0 := fun w hw =>
    (hp.le_pushSq w).2.2.2 hw
  obtain ⟨ob, hob, hob0, hev⟩ : ∃ ob : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ ob ∧
      0 < ob (planePoint p₀) ∧ ∀ w, 0 < ob w → w 2 = 0 →
        pushSq (obstacle σ a) (obstacle σ (64 * a)) w = ob w := by
    rcases lt_max_iff.1 hpos with h | h
    · refine ⟨_, hp.1, h, fun w hw hw2 => ?_⟩
      have h' := (hp.2.2.2.2 w).resolve_left (not_le.2 hw)
      rw [hz w hw2, max_eq_left (h'.trans hw.le), max_eq_left hw.le]
    · refine ⟨_, hp.2.1, h, fun w hw hw2 => ?_⟩
      have h' := (hp.2.2.2.2 w).resolve_right (not_le.2 hw)
      rw [hz w hw2, max_eq_right (h'.trans hw.le), max_eq_left hw.le]
  have hsqrt : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      (!₂[q 0, q 1, σ * √(ob (planePoint q))] : EuclideanSpace ℝ (Fin 3))) p₀ :=
    contDiffAt_euclidean.2 fun j => by
      fin_cases j
      exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt,
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt,
        contDiffAt_const.mul ((hob.comp contDiff_planePoint).contDiffAt.sqrt hob0.ne')]
  refine hsqrt.congr_of_eventuallyEq ?_
  filter_upwards [((hob.continuous.comp contDiff_planePoint.continuous).continuousAt).eventually
    (Ioi_mem_nhds hob0)] with q hq
  simp only [pushed, push]
  rw [hev _ hq (by simp [planePoint])]
  simp [planePoint]

/-- The differential of the fan on the plane over a disc: a vector goes to the image, under the
differentials of the inversion and of the covering map, of a vector with the same first two
coordinates. -/
theorem exists_mfderiv_fan_planePoint (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hsm : ContDiffAt ℝ ∞ (fun q => pushed σ a (planePoint q)) p₀)
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : HasFDerivAt (fanMap σ) L (pushed σ a (planePoint p₀))) :
    ContMDiffAt (𝓡 2) model 1 (fun q => fan σ a (planePoint q)) p₀ ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), ∃ b : EuclideanSpace ℝ (Fin 3), b 0 = w 0 ∧ b 1 = w 1 ∧
        (mfderiv (𝓡 2) model (fun q => fan σ a (planePoint q)) p₀ w : EuclideanSpace ℝ (Fin 3)) =
          mfderiv (𝓡 3) model proj (liftFan σ a (planePoint p₀)) (L b) := by
  have hw0 := (pushed_facts hσ ha (planePoint p₀)).1
  have hl : ContDiffAt ℝ ∞ (fun q => liftFan σ a (planePoint q)) p₀ :=
    ContDiffAt.comp (g := fanMap σ) p₀
      (contDiffAt_const.add ((((contDiff_norm_sq ℝ).contDiffAt.inv
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hw0))).smul swapNeg.contDiff.contDiffAt).const_smul _))
      hsm
  have hne : liftFan σ a (planePoint p₀) ≠ 0 := liftFan_ne_zero hσ ha _
  refine ⟨ContMDiffAt.comp (g := proj) (f := fun q => liftFan σ a (planePoint q)) p₀
    ((contMDiffAt_proj hne).of_le (by simp)) (hl.of_le (by simp)).contMDiffAt,
    fun w => ⟨fderiv ℝ (fun q => pushed σ a (planePoint q)) p₀ w, ?_, ?_, ?_⟩⟩
  iterate 2
    have hpd : DifferentiableAt ℝ (fun q => pushed σ a (planePoint q)) p₀ :=
      hsm.differentiableAt (by simp)
    first
      | exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T w)
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp p₀ hpd.hasFDerivAt).unique
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt)
      | exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T w)
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp p₀ hpd.hasFDerivAt).unique
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
  have hd := (hL.comp p₀ (hsm.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h : mfderiv (𝓡 2) model (fun q => fan σ a (planePoint q)) p₀ = _ :=
    mfderiv_comp (g := proj) (f := fun q => liftFan σ a (planePoint q)) p₀
      (mdifferentiableAt_proj hne) (hl.differentiableAt (by simp)).mdifferentiableAt
  rw [h, mfderiv_eq_fderiv]
  exact congrArg (mfderiv (𝓡 3) model proj (liftFan σ a (planePoint p₀)))
    (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T w) hd)

/-- Over a disc the fan is `C¹` on the plane and meets the disc transversally. -/
theorem fan_plane_transverse (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hS : ¬σ * height (fan σ a (planePoint p₀)) ≤ 0) :
    ContMDiffAt (𝓡 2) model 1 (fun q => fan σ a (planePoint q)) p₀ ∧
    ∀ (w : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      (frame (fan σ a (planePoint p₀))).symm
        (mfderiv (𝓡 2) model (fun q => fan σ a (planePoint q)) p₀ w) =
        r • lineUnit σ a (planePoint p₀) → w = 0 := by
  have hp := isPushPair hσ ha
  obtain ⟨hw0, -, -, -, hsq⟩ := pushed_facts hσ ha (planePoint p₀)
  have hpos : 0 < max (obstacle σ a (planePoint p₀)) (obstacle σ (64 * a) (planePoint p₀)) := by
    by_contra h
    rw [(hp.le_pushSq (planePoint p₀)).2.2.2 (by simp [planePoint]),
      max_eq_right (not_lt.1 h), sq_eq_zero_iff] at hsq
    refine hS ?_
    rw [fan, height_proj (liftFan_ne_zero hσ ha _), liftFan, fanMap_two, hsq]
    simp
  obtain ⟨L, hL, hLinj, hLe⟩ := hasFDerivAt_fanMap (σ := σ) hw0
  obtain ⟨hC, hD⟩ := exists_mfderiv_fan_planePoint hσ ha
    (contDiffAt_pushed_planePoint hσ ha hpos) hL
  refine ⟨hC, fun w r hw => ?_⟩
  obtain ⟨b, hb0, hb1, hb⟩ := hD w
  have hu := liftFan_ne_zero hσ ha (planePoint p₀)
  have h1 : (turn (fan σ a (planePoint p₀))).symm
      (‖liftFan σ a (planePoint p₀)‖⁻¹ • L b) = r • lineUnit σ a (planePoint p₀) :=
    (((congrArg (frame (fan σ a (planePoint p₀))).symm hb).trans
      (frame_symm_mfderiv hu _)).symm).trans hw
  rw [lineUnit, ← (turn (fan σ a (planePoint p₀))).symm.map_smul r, smul_smul] at h1
  have e1 := (turn (fan σ a (planePoint p₀))).symm.injective h1
  rw [inv_smul_eq_iff₀ (norm_ne_zero_iff.2 hu), smul_smul] at e1
  have hk : (2 : ℝ) * fanQ ≠ 0 := by norm_num [fanQ]
  have e2 : fanLine (centre σ) (liftFan σ a (planePoint p₀)) =
      (2 * fanQ) • L (EuclideanSpace.single 2 1) := by
    rw [hLe, smul_smul, mul_inv_cancel₀ hk, one_smul]
    rfl
  rw [e2, smul_smul, ← map_smul] at e1
  have eb := hLinj e1
  ext k
  fin_cases k
  · show w 0 = 0
    rw [← hb0, eb]
    simp
  · show w 1 = 0
    rw [← hb1, eb]
    simp

/-- Inside the solid torus the velocity of the fan is not a positive multiple of the first vector
of the frame, times the sign, where the cosine is less than one. -/
theorem fanVelocity_lt (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < σ * v 2) (hlt : lineCos σ a v < 1) :
    σ * fanVelocity (I := model) frame (fan σ a) v 0 <
      ‖fanVelocity (I := model) frame (fan σ a) v‖ := by
  obtain ⟨k, hk, hF, hn⟩ := fanVelocity_fan hσ ha hv
  rw [hn, hF, PiLp.smul_apply, smul_eq_mul, mul_left_comm, mul_lineUnit_zero]
  exact mul_lt_of_lt_one_right hk hlt

/-- The direction of the fan tends at every point of the plane to the unit vector along its
line. -/
theorem tendsto_fanVelocity (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun v => ‖fanVelocity (I := model) frame (fan σ a) v‖⁻¹ •
      fanVelocity (I := model) frame (fan σ a) v) (𝓝[{v | 0 < σ * v 2}] x)
      (𝓝 (lineUnit σ a x)) := by
  refine ((continuous_lineUnit hσ ha).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨k, hk, hF, hn⟩ := fanVelocity_fan hσ ha (v := v) hv
  rw [hn, hF, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- A point of the open half space goes off the base point of the circle. -/
theorem proj_liftFan_ne_circleAt (hσ : σ = 1 ∨ σ = -1) (hρ : ρ ^ 2 = 1)
    (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0) :
    proj (liftFan σ a v) ≠ circleAt a ρ 1 := by
  intro h
  have ha0 : 0 < a := by linarith [ha.1]
  have hL := liftFan_ne_zero hσ ha v
  have m3 := (liftFan_mem_open hσ ha hv).2.2
  have hh : height (proj (liftFan σ a v)) = 0 := by
    rw [h, height, (circleAt_eq ha0 hρ 1).1]
    simp [equator]
  rw [height_proj hL] at hh
  rw [(mul_eq_zero.1 hh).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hL)), mul_zero] at m3
  exact lt_irrefl 0 m3

/-- The transversality of a map at a point of the plane, in the coordinates of that point. -/
private theorem transverse_of_planePoint {f : EuclideanSpace ℝ (Fin 3) → Space}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hi : planePoint p₀ = x) (hp : !₂[x 0, x 1] = p₀)
    (h : ContMDiffAt (𝓡 2) model 1 (fun q => f (planePoint q)) p₀ ∧
      ∀ (w : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        (frame (f (planePoint p₀))).symm
          (mfderiv (𝓡 2) model (fun q => f (planePoint q)) p₀ w) = r • ν (planePoint p₀) → w = 0) :
    ContMDiffAt (𝓡 2) model 1 (fun p : EuclideanSpace ℝ (Fin 2) => f !₂[p 0, p 1, 0])
      !₂[x 0, x 1] ∧
      ∀ (w : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        planeVelocity (I := model) frame f x w = r • ν x → w = 0 := by
  unfold IsPresentedFraming.planeVelocity
  rw [hp]
  subst hi
  exact h

/-- The point of the plane with the first two coordinates of a point of the boundary plane. -/
private theorem planePoint_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    planePoint !₂[x 0, x 1] = x := by
  ext j
  fin_cases j <;> simp [planePoint, hx]

/-- The fan fills the interior of its solid torus without the disc. -/
theorem image_fan (hσ : σ = 1 ∨ σ = -1) (hρ : ρ ^ 2 = 1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8)) :
    fan σ a '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * height p} \ {p | σ * height p ≤ 0}) \ range (disc σ ρ a) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha0 : 0 < a := by linarith [ha.1]
  have hp := isPushPair hσ ha
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv2 : v 2 ≠ 0 := fun h => by simp [h] at hv
    obtain ⟨m1, m2, m3⟩ := liftFan_mem_open hσ ha hv2
    have hh : 0 < σ * height (fan σ a v) := by
      rw [fan, height_proj (liftFan_ne_zero hσ ha v), mul_left_comm]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 (liftFan_ne_zero hσ ha v))) m3
    exact ⟨⟨hh.le, not_le.2 hh⟩, proj_notMem_disc hσ2 hρ ha0 m1 m2⟩
  · rintro ⟨⟨hp1, hp2⟩, hp3⟩
    obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, proj u = p ∧ a ≤ ‖u‖ ∧ ‖u‖ < 64 * a := by
      have hr := radius_mem p
      rcases lt_or_ge (radius p) (64 * a) with h | h
      · exact ⟨lift p, proj_lift p, by rw [norm_lift]; linarith [ha.2, hr.1],
          by rw [norm_lift]; exact h⟩
      · refine ⟨((64 : ℝ) ^ (-1 : ℤ)) • lift p, ?_, ?_, ?_⟩
        · rw [proj_zpow_smul (lift_ne_zero p), proj_lift]
        all_goals rw [norm_smul, norm_lift, zpow_neg_one]; norm_num
        · linarith
        · linarith [ha.1, hr.2]
    have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
    have hpos : 0 < σ * u 2 := by
      have h : 0 < σ * height p := not_le.1 hp2
      rw [← hu1, height_proj hu0, mul_left_comm] at h
      exact (pos_iff_pos_of_mul_pos h).1 (inv_pos.2 (by linarith))
    have hlt : a < ‖u‖ := lt_of_le_of_ne hu2 fun h =>
      hp3 (hu1 ▸ proj_mem_disc hσ2 hρ ha0 (Or.inl h.symm) hpos.le)
    set w := flipInversion ((2 * fanQ)⁻¹ • (u - centre σ))
    have hU : fanMap σ w = u := by
      rw [fanMap, flipInversion_flipInversion, smul_smul, mul_inv_cancel₀ (by norm_num [fanQ]),
        one_smul, add_sub_cancel]
    have h3 : 2 * fanQ / ‖w‖ ^ 2 * w 2 = u 2 := by rw [← fanMap_two σ w, hU]
    have hw : w ≠ 0 := by
      intro h
      rw [h] at h3
      simp at h3
      rw [← h3, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have hw2 : 0 < σ * w 2 := by
      rw [← h3, mul_left_comm] at hpos
      exact (pos_iff_pos_of_mul_pos hpos).1 (div_pos (by norm_num [fanQ])
        (pow_pos (norm_pos_iff.2 hw) 2))
    obtain ⟨c1, c2, c3, c4⟩ := fanMap_compare hσ ha hw
    rw [hU] at c1 c2 c3 c4
    have h1 : obstacle σ a w < w 2 ^ 2 :=
      lt_of_le_of_ne (c1.2 hlt.le) fun h => hlt.ne' (c3.1 h)
    have h2 : obstacle σ (64 * a) w < w 2 ^ 2 :=
      lt_of_le_of_ne (c2.2 hu3.le) fun h => hu3.ne (c4.1 h)
    obtain ⟨v, hv, hvw⟩ := hp.exists_push_eq hσ2 hw2 (max_lt h1 h2)
    refine ⟨v, hv, ?_⟩
    show proj (fanMap σ (push σ _ _ v)) = p
    rw [hvw, hU, hu1]

/-- The map `Kuperberg.SphereCircle.fan` is a fan of its solid torus, with a chart which is the
inversion about the centre far from the origin, if the combing nowhere points back along its
lines away from the base point of the circle, and near this point satisfies the condition
`Kuperberg.IsPresentedFraming.IsFanNear`. -/
theorem isFan_fan (hσ : σ = 1 ∨ σ = -1) (hρ : ρ ^ 2 = 1) (ha : a ∈ Icc (7 / 64 : ℝ) (1 / 8))
    {e : EuclideanSpace ℝ (Fin 3) → Space}
    (he : ∀ v, 2 ≤ ‖v‖ → e (fanInversion v) = proj (fanMap σ v))
    (hline : ∀ u : EuclideanSpace ℝ (Fin 3), a ≤ ‖u‖ → ‖u‖ ≤ 64 * a → 0 ≤ σ * u 2 →
      u ≠ centre σ → proj u ≠ circleAt a ρ 1 → ∀ lam : ℝ, 0 < lam →
        combing (proj u) ≠ lam • σ • fanLine (centre σ) u)
    (hnear : IsFanNear (I := model) frame {p | 0 ≤ σ * height p} {p | σ * height p ≤ 0} σ (fan σ a)
      (circleAt a ρ 1)) :
    IsFan (I := model) frame {p | 0 ≤ σ * height p} {p | σ * height p ≤ 0}
      (fun _ : Fin 1 => circleAt a ρ) σ e (fan σ a) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha0 : 0 < a := by linarith [ha.1]
  have hp := isPushPair hσ ha
  obtain ⟨d1, d2, d3, d4⟩ := disc_facts hσ2 hρ ha0
  refine ⟨(continuous_fan hσ ha).continuousOn,
    fun v hv => (contMDiffAt_fan hσ ha hv).1.contMDiffWithinAt, injOn_fan hσ ha,
    fun v hv => (contMDiffAt_fan hσ ha hv).2.1,
    ⟨fun _ => disc σ ρ a, fun _ => ⟨d1, d2, d3, d4, isNeatAt_disc hσ2 hρ ha0⟩,
      fun j j' h => absurd (Subsingleton.elim j j') h, ?_, ?_⟩, fun v hv h2 => ?_,
    fun v hv => ?_, fun x hx2 hx => ?_, fun _ => hnear⟩
  · rw [iUnion_const]
    exact image_fan hσ hρ ha
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hw, -, o1, o2, hsq⟩ := pushed_facts hσ ha v
    obtain ⟨-, -, c3, c4⟩ := fanMap_compare hσ ha hw
    obtain ⟨-, -, m3⟩ := liftFan_mem hσ ha v
    rw [(hp.le_pushSq v).2.2.2 hv] at hsq
    rcases le_or_gt (max (obstacle σ a v) (obstacle σ (64 * a) v)) 0 with h0 | h0
    · left
      rw [max_eq_right h0] at hsq
      have hz : pushed σ a v 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hsq
      have : height (fan σ a v) = 0 := by
        rw [fan, height_proj (liftFan_ne_zero hσ ha v), liftFan, fanMap_two, hz, mul_zero, mul_zero]
      exact ⟨show (0 : ℝ) ≤ σ * height (fan σ a v) by rw [this, mul_zero],
        show σ * height (fan σ a v) ≤ 0 by rw [this, mul_zero]⟩
    · right
      rw [iUnion_const]
      rw [max_eq_left h0.le] at hsq
      refine proj_mem_disc hσ2 hρ ha0 ?_ m3
      rcases max_choice (obstacle σ a v) (obstacle σ (64 * a) v) with h | h <;> rw [h] at hsq
      · exact Or.inl (c3.1 (o1.trans hsq.symm))
      · exact Or.inr (c4.1 (o2.trans hsq.symm))
  · rw [he v h2, fan, liftFan, pushed, IsPushPair.push_eq_self hσ2 ?_ hv h2]
    intro w hw
    refine ⟨?_, ?_⟩ <;> by_contra h <;> rw [not_le] at h
    · linarith [((obstacle_inner hσ ha w).2 h).2]
    · linarith [((obstacle_outer hσ (mul_mem_outer ha) w).2.1 h).2]
  · have hv2 : v 2 ≠ 0 := fun h => by simp [h] at hv
    obtain ⟨m1, m2, m3⟩ := liftFan_mem_open hσ ha hv2
    exact fanVelocity_lt hσ ha hv (lineCos_lt_one hσ ha (hline _ m1.le m2.le m3.le
      (liftFan_ne_centre hσ ha v) (proj_liftFan_ne_circleAt hσ hρ ha hv2)))
  · obtain ⟨m1, m2, m3⟩ := liftFan_mem hσ ha x
    refine ⟨lineUnit σ a x, tendsto_fanVelocity hσ ha x, ?_, fun c hc hmem hc0 => ?_,
      fun hS => transverse_of_planePoint (f := fan σ a) (ν := lineUnit σ a) (planePoint_eq hx2) rfl
        (fan_plane_transverse hσ ha fun h => hS ((congrArg (fun y => σ * height (fan σ a y))
          (planePoint_eq hx2)).symm.trans_le h))⟩
    · rw [mul_lineUnit_zero]
      exact lineCos_lt_one hσ ha (hline _ m1 m2 m3 (liftFan_ne_centre hσ ha x) (hx 0))
    · refine inner_lineUnit_eq_zero hσ ha hc (fun t => ?_) hc0
      exact (mul_eq_zero.1 (le_antisymm (hmem t).2 (hmem t).1)).resolve_left
        (by rcases hσ with rfl | rfl <;> norm_num)

end Kuperberg.SphereCircle
