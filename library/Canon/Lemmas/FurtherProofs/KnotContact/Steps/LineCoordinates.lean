/-
Coordinates given by lines, and the structure for which they are holomorphic.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.MovingCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StructurePath
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineFamily

/-!
# Coordinates given by lines

A family of lines as in `LineFamily.IsContact` gives coordinates `ζ`, `z`, `t` of the points near a
chord: the line, the position on it and the length of the covector.  In these coordinates `p dq` is
`t α` with `α = dz - R(x) y dx - σ ds`, so `dp ∧ dq` is `dt ∧ α + t (R(x) dx ∧ dy + ds ∧ dσ)`.  So
there is a compatible structure that sends the radial direction to the Reeb field and for which `ζ`
is holomorphic.  It converges with all derivatives when the lines do.

## Main definitions

* `KnotContact.LineFamily.place`, `KnotContact.LineFamily.box`: the coordinates.
* `KnotContact.LineFamily.localStructure`: the structure.

## Main results

* `KnotContact.LineFamily.IsContact.pairing_fderiv_place`: the form `dp ∧ dq`.
* `KnotContact.LineFamily.IsContact.isCompatible_localStructure`
* `KnotContact.LineFamily.isSmoothLimit_localStructure`: limits of the structures.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact.LineFamily

variable {F : LineFamily} {r b : ℝ}

/-- The coordinates `ζ`, `z`, `t` of a point: the line, the position on it, and the length of the
covector. -/
abbrev Coordinates : Type := (ℂ × ℂ) × ℝ × ℝ

/-- The coordinates of the points near a chord of length `b`. -/
def box (r b : ℝ) : Set Coordinates :=
  ball 0 r ×ˢ Ioo (-r) (b + r) ×ˢ Ioi 0

theorem isOpen_box : IsOpen (box r b) :=
  isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioi)

variable (F) in
/-- The point with given coordinates. -/
def place (e : Coordinates) : Phase :=
  F.point e.1 e.2.1 e.2.2

/-- The points near a chord have such coordinates. -/
theorem place_image_box : F.place '' box r b = F.region r b := by
  ext y
  constructor
  · rintro ⟨e, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨e.1, h1, e.2.1, h2, e.2.2, h3, rfl⟩
  · rintro ⟨ζ, h1, z, h2, t, h3, rfl⟩
    exact ⟨(ζ, z, t), ⟨h1, h2, h3⟩, rfl⟩

variable (F) in
/-- The form `p dq` in the coordinates. -/
def form (e : Coordinates) : Coordinates →L[ℝ] ℝ :=
  (innerSL ℝ (F.place e).2).comp ((ContinuousLinearMap.fst ℝ Space Space).comp
    (fderiv ℝ F.place e))

/-- The rotation of the coordinates `ζ`. -/
def turn : Coordinates →L[ℝ] Coordinates :=
  (Complex.I • ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℝ × ℝ)).prod 0

/-- The structure for which the coordinates `ζ` are holomorphic, in the coordinates, at a covector
of length `t`, when `p dq` is the form `θ`. -/
def model (t : ℝ) (θ : Coordinates →L[ℝ] ℝ) : Coordinates →L[ℝ] Coordinates :=
  turn + (t⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ (ℂ × ℂ) (ℝ × ℝ)) -
    θ.comp turn)).smulRight (0, 1, 0) - θ.smulRight (0, 0, 1)

/-- It depends smoothly on the length and on the form. -/
theorem contDiffOn_model : ContDiffOn ℝ ∞
    (fun y : ℝ × (Coordinates →L[ℝ] ℝ) => model y.1 y.2) {y | y.1 ≠ 0} :=
  (contDiffOn_const.add ((((contDiff_fst.contDiffOn.inv fun _ hy => hy).smul (contDiff_const.sub
    (contDiff_snd.clm_comp contDiff_const)).contDiffOn).smulRight contDiffOn_const))).sub
      (contDiff_snd.contDiffOn.smulRight contDiffOn_const)

variable (F) in
/-- The structure for which the coordinates `ζ` are holomorphic. -/
def localStructure (e : Coordinates) : Phase →L[ℝ] Phase :=
  (fderiv ℝ F.place e).comp ((model e.2.2 (F.form e)).comp (fderiv ℝ F.place e).inverse)

/-- The points converge when the lines do. -/
theorem isSmoothLimit_place {G : ℕ → LineFamily}
    (h : IsSmoothLimit (ball 0 r) (fun n ζ => ((G n).base ζ, (G n).direction ζ))
      fun ζ => (F.base ζ, F.direction ζ)) :
    IsSmoothLimit (box r b) (fun n => (G n).place) F.place :=
  ((h.comp (IsSmoothLimit.const isOpen_box contDiff_fst.contDiffOn) (fun _ _ he => he.1)
    fun _ he => he.1).prodMk (IsSmoothLimit.const isOpen_box contDiff_id.contDiffOn)).comp_left
      (g := fun y : (Space × Space) × Coordinates =>
        (y.1.1 + y.2.2.1 • y.1.2, y.2.2.2 • y.1.2)) (by fun_prop)

namespace IsContact

variable (h : F.IsContact r b) {e : Coordinates}
include h

/-- The last coordinate is the length of the covector. -/
theorem norm_place (he : e ∈ box r b) : ‖(F.place e).2‖ = e.2.2 := by
  rw [place, point, norm_smul, h.norm_direction _ he.1, mul_one, Real.norm_of_nonneg he.2.2.le]

/-- Points near a chord have unique coordinates. -/
theorem injOn_place : InjOn F.place (box r b) := by
  rintro ⟨ζ, z, t⟩ he ⟨ζ', z', t'⟩ he' hee
  obtain rfl : t = t' := by
    have h1 := h.norm_place he
    rw [hee, h.norm_place he'] at h1
    exact h1.symm
  have h1 : F.base ζ + z • F.direction ζ = F.base ζ' + z' • F.direction ζ' := congrArg Prod.fst hee
  have h2 : F.direction ζ = F.direction ζ' := smul_right_injective _ (ne_of_gt he.2.2)
    (congrArg Prod.snd hee)
  have h3 := h.injOn (show (ζ, z) ∈ ball 0 r ×ˢ Ioo (-r) (b + r) from ⟨he.1, he.2.1⟩)
    (show (ζ', z') ∈ ball 0 r ×ˢ Ioo (-r) (b + r) from ⟨he'.1, he'.2.1⟩)
    (Prod.ext h1 (congrArg ((1 : ℝ) • ·) h2))
  rw [Prod.mk.injEq] at h3
  rw [h3.1, h3.2]

/-- The points depend smoothly on the coordinates. -/
theorem contDiffOn_place : ContDiffOn ℝ ∞ F.place (box r b) :=
  (isSmoothLimit_place (G := fun _ => F) (.const isOpen_ball h.contDiffOn)).contDiffOn_lim

/-- The derivative of the points in the coordinates. -/
theorem fderiv_place (he : e ∈ box r b) (u : Coordinates) : fderiv ℝ F.place e u =
    (fderiv ℝ F.base e.1 u.1 + (e.2.1 • fderiv ℝ F.direction e.1 u.1 + u.2.1 • F.direction e.1),
      e.2.2 • fderiv ℝ F.direction e.1 u.1 + u.2.2 • F.direction e.1) := by
  have h1 := (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds he.1)).differentiableAt (by simp)
  have h2 := h1.fst.hasFDerivAt.comp e hasFDerivAt_fst
  have h3 := h1.snd.hasFDerivAt.comp e hasFDerivAt_fst
  have h4 := hasFDerivAt_snd (𝕜 := ℝ) (p := e)
  have h5 := (h2.add (h4.fst.smul h3)).prodMk (h4.snd.smul h3)
  rw [show fderiv ℝ F.place e = _ from h5.fderiv]
  rfl

variable {ζ : ℂ × ℂ}

/-- The directions have length one. -/
theorem inner_fderiv_direction (hζ : ζ ∈ ball 0 r) (v : ℂ × ℂ) :
    ⟪F.direction ζ, fderiv ℝ F.direction ζ v⟫ = 0 := by
  have h1 := ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hζ)).differentiableAt (by simp)).snd
  have h2 := h1.hasFDerivAt.norm_sq
  have h3 : (fun ζ => ‖F.direction ζ‖ ^ 2) =ᶠ[𝓝 ζ] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hζ] with η hη
    rw [h.norm_direction η hη, one_pow]
  have h4 := congrArg (· v) (h2.unique ((hasFDerivAt_const (1 : ℝ) ζ).congr_of_eventuallyEq h3))
  simpa using h4

/-- The differential of the contact form. -/
theorem inner_sub_inner (hζ : ζ ∈ ball 0 r) (v w : ℂ × ℂ) :
    ⟪fderiv ℝ F.direction ζ v, fderiv ℝ F.base ζ w⟫ -
      ⟪fderiv ℝ F.direction ζ w, fderiv ℝ F.base ζ v⟫ =
        F.density ζ.1.re * (v.1.re * w.1.im - v.1.im * w.1.re) +
          (v.2.re * w.2.im - v.2.im * w.2.re) := by
  have h1 := h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hζ)
  have h2 : ContDiffAt ℝ ∞ F.base ζ := h1.fst
  have h3 : DifferentiableAt ℝ F.direction ζ := h1.snd.differentiableAt (by simp)
  have hs (v w : ℂ × ℂ) : ⟪F.direction ζ, fderiv ℝ (fderiv ℝ F.base) ζ v w⟫ +
      ⟪fderiv ℝ F.direction ζ v, fderiv ℝ F.base ζ w⟫ =
        -((deriv F.density ζ.1.re * v.1.re * ζ.1.im + F.density ζ.1.re * v.1.im) * w.1.re +
          v.2.im * w.2.re) := by
    have h4 := (h2.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h5 := h3.hasFDerivAt.inner ℝ (h4.hasFDerivAt.clm_apply (hasFDerivAt_const w ζ))
    have hx : ζ.1.re ∈ Ioo (-r) r := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt
      ((norm_fst_le ζ).trans_lt (mem_ball_zero_iff.1 hζ)))
    have h6 := ((h.contDiffOn_density.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by simp)).hasDerivAt.comp_hasFDerivAt ζ (Complex.reCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt
    have h7 := (((h6.mul (Complex.imCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt).mul_const w.1.re).add
      ((Complex.imCLM.comp (.snd ℝ ℂ ℂ)).hasFDerivAt.mul_const w.2.re)).neg
    have h8 := h5.unique (h7.congr_of_eventuallyEq ?_)
    · have h9 := congrArg (· v) h8
      simp at h9
      exact h9.trans (by ring)
    · filter_upwards [isOpen_ball.mem_nhds hζ] with η hη
      exact h.inner_fderiv η hη w
  have h4 := (h2.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)).eq v w
  have h5 := hs v w
  have h6 := hs w v
  rw [h4] at h5
  linear_combination h5 - h6

/-- The form `p dq` in the coordinates. -/
theorem form_apply (he : e ∈ box r b) (u : Coordinates) :
    F.form e u = e.2.2 * (u.2.1 - F.slope e.1 u.1) := by
  change ⟪(F.place e).2, (fderiv ℝ F.place e u).1⟫ = _
  rw [h.fderiv_place he, place, point]
  simp only [real_inner_smul_left, inner_add_right, real_inner_smul_right, h.inner_fderiv _ he.1,
    h.inner_fderiv_direction he.1, real_inner_self_eq_norm_sq, h.norm_direction _ he.1]
  ring

/-- The form `dp ∧ dq` in the coordinates. -/
theorem pairing_fderiv_place (he : e ∈ box r b) (u v : Coordinates) :
    liouvillePairing (fderiv ℝ F.place e u) (fderiv ℝ F.place e v) =
      e.2.2 * (F.density e.1.1.re * (u.1.1.re * v.1.1.im - u.1.1.im * v.1.1.re) +
        (u.1.2.re * v.1.2.im - u.1.2.im * v.1.2.re)) +
          u.2.2 * (v.2.1 - F.slope e.1 v.1) - v.2.2 * (u.2.1 - F.slope e.1 u.1) := by
  have h1 := h.inner_sub_inner he.1 u.1 v.1
  rw [h.fderiv_place he, h.fderiv_place he]
  simp only [liouvillePairing, real_inner_smul_left, inner_add_right, inner_add_left,
    real_inner_smul_right, h.inner_fderiv _ he.1, h.inner_fderiv_direction he.1,
    real_inner_self_eq_norm_sq, h.norm_direction _ he.1,
    real_inner_comm (F.direction e.1) (fderiv ℝ F.direction e.1 _),
    real_inner_comm (fderiv ℝ F.direction e.1 u.1) (fderiv ℝ F.direction e.1 v.1)]
  linear_combination e.2.2 * h1

/-- The structure in the coordinates. -/
theorem model_apply (he : e ∈ box r b) (u : Coordinates) :
    model e.2.2 (F.form e) u = (Complex.I • u.1, e.2.2⁻¹ * u.2.2 + F.slope e.1 (Complex.I • u.1),
      -(e.2.2 * (u.2.1 - F.slope e.1 u.1))) := by
  have h1 : e.2.2 ≠ 0 := ne_of_gt he.2.2
  simp [model, turn, h.form_apply he]
  field_simp

/-- The structure is tamed by `dp ∧ dq`. -/
theorem pairing_model_pos (he : e ∈ box r b) {u : Coordinates} (hu : u ≠ 0) : 0 <
    liouvillePairing (fderiv ℝ F.place e u) (fderiv ℝ F.place e (model e.2.2 (F.form e) u)) := by
  have ht : 0 < e.2.2 := he.2.2
  have hR : 0 < F.density e.1.1.re := h.density_pos _ (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt
    ((norm_fst_le e.1).trans_lt (mem_ball_zero_iff.1 he.1))))
  have h1 : liouvillePairing (fderiv ℝ F.place e u)
      (fderiv ℝ F.place e (model e.2.2 (F.form e) u)) =
        e.2.2 * (F.density e.1.1.re * Complex.normSq u.1.1 + Complex.normSq u.1.2) +
          e.2.2⁻¹ * u.2.2 ^ 2 + e.2.2 * (u.2.1 - F.slope e.1 u.1) ^ 2 := by
    rw [h.pairing_fderiv_place he, h.model_apply he]
    simp [Complex.normSq_apply]
    ring
  rw [h1]
  contrapose! hu
  have h2 := Complex.normSq_nonneg u.1.1
  have h3 := Complex.normSq_nonneg u.1.2
  have h4 : 0 ≤ e.2.2 * (F.density e.1.1.re * Complex.normSq u.1.1 + Complex.normSq u.1.2) := by
    positivity
  have h5 : 0 ≤ e.2.2⁻¹ * u.2.2 ^ 2 := by positivity
  have h6 : 0 ≤ e.2.2 * (u.2.1 - F.slope e.1 u.1) ^ 2 := by positivity
  have h7 := (mul_eq_zero.1 (le_antisymm (by linarith) h4)).resolve_left ht.ne'
  have h8 : u.1 = 0 := Prod.ext
    (Complex.normSq_eq_zero.1 ((mul_eq_zero.1 (by nlinarith)).resolve_left hR.ne'))
    (Complex.normSq_eq_zero.1 (by nlinarith))
  have h9 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (le_antisymm (by linarith) h5)).resolve_left (inv_ne_zero ht.ne'))
  have h10 := pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 (le_antisymm (by linarith) h6)).resolve_left ht.ne')
  exact Prod.ext h8 (Prod.ext (by simpa [h8, slope] using h10) h9)

/-- The coordinates are independent. -/
theorem isInvertible_fderiv_place (he : e ∈ box r b) : (fderiv ℝ F.place e).IsInvertible := by
  have h1 : Function.Injective (fderiv ℝ F.place e) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra h0
    have h2 := h.pairing_model_pos he h0
    simp [hu, liouvillePairing] at h2
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ F.place e).toLinearMap h1
    (by simp)).toContinuousLinearEquiv, rfl⟩

/-- The structure, read in the coordinates. -/
theorem localStructure_apply (he : e ∈ box r b) (u : Coordinates) :
    F.localStructure e (fderiv ℝ F.place e u) = fderiv ℝ F.place e (model e.2.2 (F.form e) u) := by
  simp only [localStructure, ContinuousLinearMap.comp_apply,
    (h.isInvertible_fderiv_place he).inverse_apply_self]

/-- The structure is compatible with `dp ∧ dq`. -/
theorem isCompatible_localStructure (he : e ∈ box r b) : IsCompatible (F.localStructure e) := by
  have ht : e.2.2 ≠ 0 := ne_of_gt he.2.2
  have hD (w : Phase) : ∃ u, fderiv ℝ F.place e u = w :=
    ⟨_, (h.isInvertible_fderiv_place he).self_apply_inverse w⟩
  have hJ := h.localStructure_apply he
  refine ⟨⟨fun w => ?_, fun w hw => ?_⟩, fun w w' => ?_⟩
  · obtain ⟨u, rfl⟩ := hD w
    rw [hJ, hJ, ← map_neg]
    congr 1
    have h1 : Complex.I • Complex.I • u.1 = -u.1 := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have h2 : F.slope e.1 (-u.1) = -F.slope e.1 u.1 := by
      simp [slope]
      ring
    simp only [h.model_apply he, h1, h2]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Prod.snd_neg, Prod.fst_neg]
      field_simp
      ring
    · simp [ht]
  · obtain ⟨u, rfl⟩ := hD w
    rw [hJ]
    exact h.pairing_model_pos he fun h0 => hw (by rw [h0, map_zero])
  · obtain ⟨u, rfl⟩ := hD w
    obtain ⟨u', rfl⟩ := hD w'
    rw [hJ, hJ, h.pairing_fderiv_place he, h.pairing_fderiv_place he, h.model_apply he,
      h.model_apply he]
    simp
    field_simp
    ring

/-- The structure sends the radial direction to the Reeb field. -/
theorem localStructure_radial (he : e ∈ box r b) :
    F.localStructure e (0, (F.place e).2) = (‖(F.place e).2‖⁻¹ • (F.place e).2, 0) := by
  have ht : e.2.2 ≠ 0 := ne_of_gt he.2.2
  have h1 : (0, (F.place e).2) = fderiv ℝ F.place e (0, 0, e.2.2) := by
    simp [h.fderiv_place he, place, point]
  rw [h1, h.localStructure_apply he, h.norm_place he, h.model_apply he, h.fderiv_place he]
  simp [place, point, slope, ht]

/-- The coordinates `ζ` are holomorphic. -/
theorem localStructure_lift (he : e ∈ box r b) (v : ℂ × ℂ) :
    F.localStructure e (F.lift e.1 e.2.1 e.2.2 v) = F.lift e.1 e.2.1 e.2.2 (Complex.I • v) := by
  have h1 (v : ℂ × ℂ) : F.lift e.1 e.2.1 e.2.2 v = fderiv ℝ F.place e (v, F.slope e.1 v, 0) := by
    simp [h.fderiv_place he, lift, add_assoc]
  rw [h1, h1, h.localStructure_apply he, h.model_apply he]
  simp

/-- The structure does not depend on the length of the covectors. -/
theorem localStructure_scale (he : e ∈ box r b) {c : ℝ} (hc : 0 < c) (w : Phase) :
    F.localStructure (e.1, e.2.1, c * e.2.2) (w.1, c • w.2) =
      ((F.localStructure e w).1, c • (F.localStructure e w).2) := by
  have ht : e.2.2 ≠ 0 := ne_of_gt he.2.2
  have hce : (e.1, e.2.1, c * e.2.2) ∈ box r b := ⟨he.1, he.2.1, mul_pos hc he.2.2⟩
  obtain ⟨u, rfl⟩ : ∃ u, fderiv ℝ F.place e u = w :=
    ⟨_, (h.isInvertible_fderiv_place he).self_apply_inverse w⟩
  have h1 (u : Coordinates) : ((fderiv ℝ F.place e u).1, c • (fderiv ℝ F.place e u).2) =
      fderiv ℝ F.place (e.1, e.2.1, c * e.2.2) (u.1, u.2.1, c * u.2.2) := by
    simp [h.fderiv_place he, h.fderiv_place hce, smul_smul]
  rw [h.localStructure_apply he, h1, h1, h.localStructure_apply hce, h.model_apply he,
    h.model_apply hce]
  congr 1
  simp
  constructor <;> field_simp

end IsContact

/-- The structures converge when the lines do. -/
theorem isSmoothLimit_localStructure {G : ℕ → LineFamily} (hG : ∀ n, (G n).IsContact r b)
    (hF : F.IsContact r b) (h : IsSmoothLimit (ball 0 r)
      (fun n ζ => ((G n).base ζ, (G n).direction ζ)) fun ζ => (F.base ζ, F.direction ζ)) :
    IsSmoothLimit (box r b) (fun n => (G n).localStructure) F.localStructure := by
  have h1 := isSmoothLimit_place (b := b) h
  have h2 := h1.fderiv
  have hc : ContDiff ℝ ∞ fun y : Phase => innerSL ℝ y.2 := (innerSL ℝ).contDiff.comp contDiff_snd
  have h3 : IsSmoothLimit (box r b) (fun n => (G n).form) F.form := (h1.comp_left hc).clm_comp
    (h2.comp_left (g := fun L => (ContinuousLinearMap.fst ℝ Space Space).comp L) (by fun_prop))
  have ht : ContDiffOn ℝ ∞ (fun e : Coordinates => e.2.2) (box r b) := by fun_prop
  have h4 := (IsSmoothLimit.const (isOpen_ne.preimage continuous_fst) contDiffOn_model).comp
    ((IsSmoothLimit.const isOpen_box ht).prodMk h3) (fun _ e he => ne_of_gt he.2.2)
      fun e he => ne_of_gt he.2.2
  exact h2.clm_comp (h4.clm_comp (h2.inverse (fun n e he => (hG n).isInvertible_fderiv_place he)
    fun e he => hF.isInvertible_fderiv_place he))

end KnotContact.LineFamily

end
