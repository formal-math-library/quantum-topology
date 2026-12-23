/-
Charts of four-space adapted to the ball and to a pushed-in surface.
-/
import Canon.Lemmas.GordonLitherland.Branched.CutBall
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Positive charts adapted to the ball

A ball chart is a smooth chart of `ℝ⁴` with positive Jacobian in which the closed unit ball is the
closed half-space `0 ≤ y₀` and the sphere is its boundary.  There is one at every point of the
ball; at a point of a pushed-in surface there is one whose last two coordinates are the height
above the surface and its equation.

## Main definitions

* `Knot.GordonLitherland.radialDom`, `Knot.GordonLitherland.radialCoords`: depth and direction.
* `Knot.GordonLitherland.IsBallChart`: a ball chart.

## Main results

* `Knot.GordonLitherland.exists_isBallChart`: ball charts at the points of the ball.
* `Knot.GordonLitherland.exists_isBallChart_branch`: ball charts at the pushed surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

/-- The points off the centre whose direction is not the pole. -/
def radialDom : Set E4 := {y | y 3 < ‖y‖}

/-- A point in the domain of the radial coordinates is not the centre. -/
theorem ne_zero_of_mem_radialDom {y : E4} (hy : y ∈ radialDom) : y ≠ 0 := by
  rintro rfl
  simp [radialDom] at hy

/-- A point on a ray through the image of `ℝ³` is in the domain of the radial coordinates. -/
theorem smul_stereoInv_mem_radialDom {ρ : ℝ} (hρ : 0 < ρ) (x : E3) :
    ρ • (stereoInv x : E4) ∈ radialDom := by
  show (ρ • (stereoInv x : E4)) 3 < _
  rw [norm_smul_stereoInv hρ.le, PiLp.smul_apply, smul_eq_mul]
  have h1 : (stereoInv x : E4) 3 < 1 :=
    lt_of_le_of_ne ((le_abs_self _).trans (PiLp.norm_apply_le (stereoInv x : E4) 3 |>.trans_eq
      (mem_sphere_zero_iff_norm.1 (stereoInv x).2))) (stereoInv_apply_three_ne_one x)
  nlinarith

/-- The ray through the direction of a point passes through the point. -/
theorem smul_stereoInv_radialPoint {y : E4} (hy : y ∈ radialDom) :
    ‖y‖ • (stereoInv (radialPoint y) : E4) = y := by
  have h0 := norm_ne_zero_iff.2 (ne_zero_of_mem_radialDom hy)
  have h3 : (‖y‖⁻¹ • y) 3 ≠ 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    intro h
    rw [inv_mul_eq_div, div_eq_one_iff_eq h0] at h
    exact (ne_of_lt (show y 3 < ‖y‖ from hy)) h
  rw [radialPoint, stereoInv_stereoProj (by rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ h0]) h3, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- The domain of the radial coordinates is open. -/
theorem isOpen_radialDom : IsOpen radialDom :=
  isOpen_lt (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_norm

/-- The direction of a point depends smoothly on it. -/
theorem contDiffOn_radialPoint : ContDiffOn ℝ ∞ radialPoint radialDom := fun y hy => by
  have h0 := ne_zero_of_mem_radialDom hy
  have h1 : ContDiffAt ℝ ∞ (fun y : E4 => ‖y‖⁻¹ • y) y :=
    (((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.2 h0))).smul contDiffAt_id
  have hc : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun y : E4 => (‖y‖⁻¹ • y) j) y := fun j =>
    (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp y h1
  have h3 : 1 - (‖y‖⁻¹ • y) 3 ≠ 0 := by
    rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div, sub_ne_zero, ne_comm, ne_eq,
      div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)]
    exact (show y 3 < ‖y‖ from hy).ne
  refine (((contDiffAt_const.sub (hc 3)).inv h3).smul ?_).contDiffWithinAt
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hc 2

/-- The depth and the direction of a point. -/
def radialCoords : OpenPartialHomeomorph E4 (ℝ × E3) where
  toFun y := (1 - ‖y‖, radialPoint y)
  invFun q := (1 - q.1) • (stereoInv q.2 : E4)
  source := radialDom
  target := {q | q.1 < 1}
  map_source' y hy := by
    show 1 - ‖y‖ < 1
    linarith [norm_pos_iff.2 (ne_zero_of_mem_radialDom hy)]
  map_target' q hq := smul_stereoInv_mem_radialDom (by linarith [show q.1 < 1 from hq]) _
  left_inv' y hy := by simpa using smul_stereoInv_radialPoint hy
  right_inv' q hq := by
    have h : 0 < 1 - q.1 := by linarith [show q.1 < 1 from hq]
    rw [norm_smul_stereoInv h.le, radialPoint_smul h, sub_sub_cancel]
  open_source := isOpen_radialDom
  open_target := isOpen_lt continuous_fst continuous_const
  continuousOn_toFun :=
    (continuous_const.sub continuous_norm).continuousOn.prodMk contDiffOn_radialPoint.continuousOn
  continuousOn_invFun := ((continuous_const.sub continuous_fst).smul
    (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_snd))).continuousOn

/-- The radial coordinates are smooth. -/
theorem contDiffOn_radialCoords : ContDiffOn ℝ ∞ radialCoords radialDom := fun y hy =>
  (contDiffWithinAt_const.sub ((contDiffAt_norm ℝ
    (ne_zero_of_mem_radialDom hy)).contDiffWithinAt)).prodMk (contDiffOn_radialPoint y hy)

/-- The inverse of the radial coordinates is smooth. -/
theorem contDiff_radialCoords_symm : ContDiff ℝ ∞ radialCoords.symm :=
  (contDiff_const.sub contDiff_fst).smul (contDiff_coe_stereoInv.comp contDiff_snd)

/-- The values of the radial coordinates. -/
theorem radialCoords_apply (y : E4) : radialCoords y = (1 - ‖y‖, radialPoint y) := rfl

/-- The domain of the radial coordinates. -/
theorem radialCoords_source : radialCoords.source = radialDom := rfl

/-- A **ball chart**: a smooth chart of four-space with positive Jacobian in which the closed ball
is the half-space `0 ≤ y₀` and the sphere its boundary. -/
structure IsBallChart (φ : OpenPartialHomeomorph E4 E4) : Prop where
  /-- The chart is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ φ φ.source
  /-- The inverse of the chart is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ φ.symm φ.target
  /-- The ball is the half-space. -/
  nonneg_iff : ∀ y ∈ φ.source, 0 ≤ φ y 0 ↔ ‖y‖ ≤ 1
  /-- The sphere is the boundary of the half-space. -/
  eq_zero_iff : ∀ y ∈ φ.source, φ y 0 = 0 ↔ ‖y‖ = 1
  /-- The chart preserves orientation. -/
  det_pos : ∀ y ∈ φ.source, 0 < (fderiv ℝ φ y).det

/-- The derivative of a diffeomorphism between open sets of four-space is invertible. -/
theorem det_fderiv_ne_zero {φ : OpenPartialHomeomorph E4 E4}
    (h₁ : ContDiffOn ℝ ∞ φ φ.source) (h₂ : ContDiffOn ℝ ∞ φ.symm φ.target) {y : E4}
    (hy : y ∈ φ.source) : (fderiv ℝ φ y).det ≠ 0 := fun h => by
  have hd := ((h₁.differentiableOn (by simp)).differentiableAt
    (φ.open_source.mem_nhds hy)).hasFDerivAt
  have hd' := ((h₂.differentiableOn (by simp)).differentiableAt
    (φ.open_target.mem_nhds (φ.map_source hy))).hasFDerivAt
  have he : (fderiv ℝ φ.symm (φ y)).comp (fderiv ℝ φ y) = ContinuousLinearMap.id ℝ E4 :=
    ((hd'.comp y hd).congr_of_eventuallyEq (eventually_of_mem (φ.open_source.mem_nhds hy)
      fun z hz => (φ.left_inv hz).symm)).unique (hasFDerivAt_id y)
  have := congrArg (fun D : E4 →L[ℝ] E4 => D.det) he
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at this h
  simp [h] at this

/-- The change of sign of the second coordinate. -/
def flipOne : E4 ≃L[ℝ] E4 :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun k : Fin 4 =>
    if k = 1 then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv

/-- The coordinates of the flipped vector. -/
theorem flipOne_apply (y : E4) (k : Fin 4) : flipOne y k = if k = 1 then -y k else y k := by
  simp only [flipOne, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs with h <;> simp [h]

/-- The flip reverses orientation. -/
theorem det_flipOne : (flipOne : E4 →L[ℝ] E4).det = -1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((flipOne : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) =
      Matrix.diagonal fun k : Fin 4 => if k = 1 then (-1 : ℝ) else 1 := by
    ext i j
    simp [LinearMap.toMatrix_apply, flipOne_apply, Matrix.diagonal]
    fin_cases i <;> fin_cases j <;> simp
  rw [this, Matrix.det_diagonal]
  simp

/-- A diffeomorphism in which the ball is the half-space gives, near each of its points, a ball
chart that differs from it at most in the sign of the second coordinate. -/
theorem exists_isBallChart_of {φ : OpenPartialHomeomorph E4 E4}
    (h₁ : ContDiffOn ℝ ∞ φ φ.source) (h₂ : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hs : ∀ y ∈ φ.source, (0 ≤ φ y 0 ↔ ‖y‖ ≤ 1) ∧ (φ y 0 = 0 ↔ ‖y‖ = 1)) {y₀ : E4}
    (hy₀ : y₀ ∈ φ.source) :
    ∃ φ' : OpenPartialHomeomorph E4 E4, IsBallChart φ' ∧ y₀ ∈ φ'.source ∧
      φ'.source ⊆ φ.source ∧ ∀ y, ∀ k : Fin 4, k ≠ 1 → φ' y k = φ y k := by
  obtain ⟨R, hR, hRdet⟩ : ∃ R : E4 ≃L[ℝ] E4, (∀ y, ∀ k : Fin 4, k ≠ 1 → R y k = y k) ∧
      0 < (R : E4 →L[ℝ] E4).det * (fderiv ℝ φ y₀).det := by
    rcases lt_or_gt_of_ne (det_fderiv_ne_zero h₁ h₂ hy₀) with h | h
    · exact ⟨flipOne, fun y k hk => by simp [flipOne_apply, hk],
        by rw [det_flipOne]; linarith⟩
    · exact ⟨ContinuousLinearEquiv.refl ℝ E4, fun y k _ => rfl,
        by simpa [ContinuousLinearMap.det] using h⟩
  set O : Set E4 := φ.source ∩
    (fun y => (R : E4 →L[ℝ] E4).det * (fderiv ℝ φ y).det) ⁻¹' Ioi 0 with hO
  have hOo : IsOpen O := (continuousOn_const.mul
    (ContinuousLinearMap.continuous_det.comp_continuousOn
    (h₁.continuousOn_fderiv_of_isOpen φ.open_source (by simp)))).isOpen_inter_preimage
    φ.open_source isOpen_Ioi
  refine ⟨(φ.restrOpen O hOo).trans R.toHomeomorph.toOpenPartialHomeomorph,
    ⟨?_, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩, ?_, fun y hy => ?_,
    fun y k hk => hR _ k hk⟩
  · exact R.contDiff.comp_contDiffOn (h₁.mono fun y hy => hy.1.1)
  · exact h₂.comp R.symm.contDiff.contDiffOn fun z hz => hz.2.1
  · have := (hs y hy.1.1).1
    rwa [← hR (φ y) 0 (by decide)] at this
  · have := (hs y hy.1.1).2
    rwa [← hR (φ y) 0 (by decide)] at this
  · have hd := ((h₁.differentiableOn (by simp)).differentiableAt
      (φ.open_source.mem_nhds hy.1.1)).hasFDerivAt
    show 0 < (fderiv ℝ (fun y => R (φ y)) y).det
    rw [(R.hasFDerivAt.comp y hd).fderiv (𝕜 := ℝ) (f := fun y => R (φ y))]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact hy.1.2.2
  · exact ⟨⟨hy₀, hy₀, hRdet⟩, mem_univ _⟩
  · exact hy.1.1

/-- The coordinates `(r, x₀, x₁, x₂)` of `(r, x)`. -/
def prodCoords : (ℝ × E3) ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1, q.2 0, q.2 1, q.2 2]
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp
      invFun := fun y => (y 0, !₂[y 1, y 2, y 3])
      left_inv := fun q => Prod.ext rfl (by ext i; fin_cases i <;> simp)
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- The depth `1 - ‖y‖` is nonnegative in the ball and zero on the sphere. -/
theorem depth_iffs (y : E4) : (0 ≤ 1 - ‖y‖ ↔ ‖y‖ ≤ 1) ∧ (1 - ‖y‖ = 0 ↔ ‖y‖ = 1) :=
  ⟨sub_nonneg, by rw [sub_eq_zero]; exact eq_comm⟩

/-- Every point of the ball has a ball chart. -/
theorem exists_isBallChart {y₀ : E4} (hy₀ : ‖y₀‖ ≤ 1) :
    ∃ φ : OpenPartialHomeomorph E4 E4, IsBallChart φ ∧ y₀ ∈ φ.source := by
  rcases hy₀.lt_or_eq with h | h
  · set c : E4 := EuclideanSpace.single 0 2
    have hlt : ∀ y : E4, ‖y‖ < 1 → 0 < (y + c) 0 := fun y hy => by
      have := (neg_abs_le (y 0)).trans' (neg_le_neg ((PiLp.norm_apply_le y 0).trans hy.le))
      simp [c]
      linarith
    obtain ⟨φ, h1, h2, -, -⟩ := exists_isBallChart_of
      (φ := (Homeomorph.addRight c).toOpenPartialHomeomorph.restrOpen (ball 0 1) isOpen_ball)
      (y₀ := y₀) ((contDiff_id.add contDiff_const).contDiffOn)
      ((contDiff_id.add contDiff_const).contDiffOn) (fun y hy => by
        have hy' : ‖y‖ < 1 := mem_ball_zero_iff.1 hy.2
        exact ⟨iff_of_true (hlt y hy').le hy'.le, iff_of_false (hlt y hy').ne' hy'.ne⟩)
      ⟨mem_univ _, mem_ball_zero_iff.2 h⟩
    exact ⟨φ, h1, h2⟩
  have hA : ∀ A : E4 ≃ₗᵢ[ℝ] E4, A y₀ ∈ radialDom →
      ∃ φ : OpenPartialHomeomorph E4 E4, IsBallChart φ ∧ y₀ ∈ φ.source := fun A hA => by
    obtain ⟨φ, h1, h2, -, -⟩ := exists_isBallChart_of
      (φ := A.toHomeomorph.toOpenPartialHomeomorph.trans
        (radialCoords.trans prodCoords.toHomeomorph.toOpenPartialHomeomorph))
      (y₀ := y₀)
      (prodCoords.contDiff.comp_contDiffOn (contDiffOn_radialCoords.comp
        A.contDiff.contDiffOn fun y hy => hy.2.1))
      (A.symm.contDiff.comp_contDiffOn (contDiff_radialCoords_symm.comp
        prodCoords.symm.contDiff).contDiffOn)
      (fun y _ => by
        show (0 ≤ 1 - ‖A y‖ ↔ _) ∧ (1 - ‖A y‖ = 0 ↔ _)
        rw [A.norm_map]
        exact depth_iffs y)
      ⟨mem_univ _, hA, mem_univ _⟩
    exact ⟨φ, h1, h2⟩
  rcases ((le_abs_self _).trans (PiLp.norm_apply_le y₀ 3)).lt_or_eq with h3 | h3
  · exact hA (LinearIsometryEquiv.refl ℝ E4) h3
  · refine hA (LinearIsometryEquiv.neg ℝ) ?_
    show (-y₀) 3 < ‖-y₀‖
    rw [norm_neg, PiLp.neg_apply, h3]
    linarith

/-- Coordinates of `(r, x)` at a point off the edge: a coordinate of the surface moved into the open
half-space, the other one, the height above the surface and its equation. -/
theorem exists_interiorCoords {ψ : OpenPartialHomeomorph E3 E3}
    (hsm : ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target) {f : E3 → ℝ}
    (hf : ContDiff ℝ ∞ f) {x₀ : E3} (hx₀ : x₀ ∈ ψ.source) (hpos : 0 < f x₀) :
    ∃ Γ : OpenPartialHomeomorph (ℝ × E3) E4, (f x₀, x₀) ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
      ∀ q ∈ Γ.source, q.2 ∈ ψ.source ∧ Γ q 2 = q.1 - f q.2 ∧ Γ q 3 = ψ q.2 0 ∧
        (q.1 < 1 → (0 ≤ Γ q 0 ↔ 0 ≤ q.1) ∧ (Γ q 0 = 0 ↔ q.1 = 0)) := by
  set c := 1 - ψ x₀ 1
  set Γ : OpenPartialHomeomorph (ℝ × E3) E4 :=
    { toFun := fun q => !₂[ψ q.2 1 + c, ψ q.2 2, q.1 - f q.2, ψ q.2 0]
      invFun := fun y => (y 2 + f (ψ.symm !₂[y 3, y 0 - c, y 1]), ψ.symm !₂[y 3, y 0 - c, y 1])
      source := {q | q.2 ∈ ψ.source}
      target := {y | !₂[y 3, y 0 - c, y 1] ∈ ψ.target}
      map_source' := fun q hq => by
        have e : (!₂[ψ q.2 0, ψ q.2 1 + c - c, ψ q.2 2] : E3) = ψ q.2 := by
          ext i; fin_cases i <;> simp
        show (!₂[ψ q.2 0, ψ q.2 1 + c - c, ψ q.2 2] : E3) ∈ ψ.target
        rw [e]
        exact ψ.map_source hq
      map_target' := fun y hy => ψ.map_target hy
      left_inv' := fun q hq => by
        have e : (!₂[ψ q.2 0, ψ q.2 1 + c - c, ψ q.2 2] : E3) = ψ q.2 := by
          ext i; fin_cases i <;> simp
        show (q.1 - f q.2 + f (ψ.symm !₂[ψ q.2 0, ψ q.2 1 + c - c, ψ q.2 2]),
          ψ.symm !₂[ψ q.2 0, ψ q.2 1 + c - c, ψ q.2 2]) = q
        rw [e, ψ.left_inv hq]
        simp
      right_inv' := fun y hy => by
        simp only [ψ.right_inv hy]
        ext i; fin_cases i <;> simp
      open_source := ψ.open_source.preimage continuous_snd
      open_target := ψ.open_target.preimage (by fun_prop)
      continuousOn_toFun := by
        have hc : ∀ j : Fin 3, ContinuousOn (fun q : ℝ × E3 => ψ q.2 j) {q | q.2 ∈ ψ.source} :=
          fun j => (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
            (ψ.continuousOn.comp continuous_snd.continuousOn fun q hq => hq)
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
        fin_cases i
        · exact (hc 1).add continuousOn_const
        · exact hc 2
        · exact continuous_fst.continuousOn.sub
            (hf.continuous.comp continuous_snd).continuousOn
        · exact hc 0
      continuousOn_invFun := by
        have h := ψ.continuousOn_symm.comp (s := {y : E4 | !₂[y 3, y 0 - c, y 1] ∈ ψ.target})
          (f := fun y : E4 => !₂[y 3, y 0 - c, y 1]) (by fun_prop) fun y hy => hy
        exact (((by fun_prop : Continuous fun y : E4 => y 2).continuousOn).add
          (hf.continuous.comp_continuousOn h)).prodMk h } with hΓ
  set O : Set (ℝ × E3) := {q | 0 < q.1} ∩ (Γ.source ∩ (fun q => ψ q.2 1 + c) ⁻¹' Ioi 0)
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    (((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
      (ψ.continuousOn.comp continuous_snd.continuousOn fun q hq => hq)).add
        continuousOn_const |>.isOpen_inter_preimage Γ.open_source isOpen_Ioi)
  refine ⟨Γ.restrOpen O hOo, ⟨hx₀, hpos, hx₀, show 0 < ψ x₀ 1 + c by simp [c]⟩, ?_, ?_,
    fun q hq => ⟨hq.1, rfl, rfl, fun _ => ?_⟩⟩
  · intro q hq
    have hc : ∀ j : Fin 3, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E3 => ψ q.2 j)
        (Γ.restrOpen O hOo).source q := fun j =>
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.comp_contDiffWithinAt
        ((hsm.1.comp contDiff_snd.contDiffOn fun q hq => hq.1) q hq)
    refine contDiffWithinAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hc 1).add contDiffWithinAt_const
    · exact hc 2
    · exact (contDiff_fst.sub (hf.comp contDiff_snd)).contDiffWithinAt
    · exact hc 0
  · have hl : ContDiff ℝ ∞ fun y : E4 => (!₂[y 3, y 0 - c, y 1] : E3) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).contDiff
      · exact (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.sub contDiff_const
      · exact (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).contDiff
    have h : ContDiffOn ℝ ∞ (fun y : E4 => ψ.symm !₂[y 3, y 0 - c, y 1])
        (Γ.restrOpen O hOo).target := hsm.2.comp hl.contDiffOn fun y hy => hy.1
    exact ((EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).contDiff.contDiffOn.add
      (hf.comp_contDiffOn h)).prodMk h
  · have h1 : 0 < ψ q.2 1 + c := hq.2.2.2
    have h2 : 0 < q.1 := hq.2.1
    exact ⟨iff_of_true h1.le h2.le, iff_of_false h1.ne' h2.ne'⟩

/-- The coordinates `(r, z₂, r - z₁, z₀)` of `(r, z)`. -/
def edgeCoords : (ℝ × E3) ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1, q.2 2, q.1 - q.2 1, q.2 0]
      map_add' := fun q q' => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c q => by ext i; fin_cases i <;> simp; ring
      invFun := fun y => (y 0, !₂[y 3, y 0 - y 2, y 1])
      left_inv := fun q => Prod.ext rfl (by ext i; fin_cases i <;> simp)
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- Coordinates of `(r, x)` in a chart of `ℝ³` whose second coordinate is the depth. -/
theorem exists_edgeCoords {ψ : OpenPartialHomeomorph E3 E3}
    (hsm : ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target) {f : E3 → ℝ}
    (hψf : ∀ x ∈ ψ.source, ψ x 1 = f x) {x₀ : E3} (hx₀ : x₀ ∈ ψ.source) :
    ∃ Γ : OpenPartialHomeomorph (ℝ × E3) E4, (f x₀, x₀) ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
      ∀ q ∈ Γ.source, q.2 ∈ ψ.source ∧ Γ q 2 = q.1 - f q.2 ∧ Γ q 3 = ψ q.2 0 ∧
        (q.1 < 1 → (0 ≤ Γ q 0 ↔ 0 ≤ q.1) ∧ (Γ q 0 = 0 ↔ q.1 = 0)) := by
  refine ⟨((OpenPartialHomeomorph.refl ℝ).prod ψ).trans
      edgeCoords.toHomeomorph.toOpenPartialHomeomorph,
    ⟨⟨mem_univ _, hx₀⟩, mem_univ _⟩, ?_, ?_, fun q hq => ?_⟩
  · exact edgeCoords.contDiff.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
      (hsm.1.comp contDiff_snd.contDiffOn fun q hq => hq.1.2))
  · exact (contDiffOn_id.prodMap hsm.2).comp edgeCoords.symm.contDiff.contDiffOn fun z hz => hz.2
  · refine ⟨hq.1.2, ?_, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    show q.1 - ψ q.2 1 = _
    rw [hψf q.2 hq.1.2]

/-- **The ball chart at a pushed surface.**  Let `ψ` be a chart of `ℝ³`, and let the depth `f` be
positive on its domain or be its second coordinate.  At a point of depth `r = f x`, `r < 1`, in the
direction `x` of the domain there is a ball chart with last coordinates `r - f x` and `ψ x 0`. -/
theorem exists_isBallChart_branch {ψ : OpenPartialHomeomorph E3 E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hψf : (∀ x ∈ ψ.source, ψ x 1 = f x) ∨ ∀ x ∈ ψ.source, 0 < f x) {x₀ : E3}
    (hx₀ : x₀ ∈ ψ.source) (hf₁ : f x₀ < 1) :
    ∃ φ : OpenPartialHomeomorph E4 E4, IsBallChart φ ∧ (1 - f x₀) • (stereoInv x₀ : E4) ∈ φ.source ∧
      φ.source ⊆ radialDom ∧ (∀ y ∈ φ.source, radialPoint y ∈ ψ.source) ∧
      ∀ y ∈ φ.source, φ y 2 = 1 - ‖y‖ - f (radialPoint y) ∧ φ y 3 = ψ (radialPoint y) 0 := by
  have hsm : ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := by
    have h1 := contMDiffOn_of_mem_maximalAtlas hψ
    have h2 := contMDiffOn_symm_of_mem_maximalAtlas hψ
    rw [contMDiffOn_iff_contDiffOn] at h1 h2
    exact ⟨h1, h2⟩
  -- the first coordinate is either the depth or a coordinate moved into the open half-space
  have hp₀ : (1 - f x₀) • (stereoInv x₀ : E4) ∈ radialDom :=
    smul_stereoInv_mem_radialDom (by linarith) x₀
  suffices h : ∃ Γ : OpenPartialHomeomorph (ℝ × E3) E4, (f x₀, x₀) ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
      ∀ q ∈ Γ.source, q.2 ∈ ψ.source ∧ Γ q 2 = q.1 - f q.2 ∧ Γ q 3 = ψ q.2 0 ∧
        (q.1 < 1 → (0 ≤ Γ q 0 ↔ 0 ≤ q.1) ∧ (Γ q 0 = 0 ↔ q.1 = 0)) by
    obtain ⟨Γ, hΓ₀, hΓ1, hΓ2, hΓ⟩ := h
    have hlt : ∀ y ∈ radialDom, 1 - ‖y‖ < 1 := fun y hy => by
      linarith [norm_pos_iff.2 (ne_zero_of_mem_radialDom hy)]
    have hsrc : ∀ y, y ∈ (radialCoords.trans Γ).source ↔
        y ∈ radialDom ∧ (1 - ‖y‖, radialPoint y) ∈ Γ.source := fun y => by
      rw [OpenPartialHomeomorph.trans_source, radialCoords_source, mem_inter_iff, mem_preimage,
        radialCoords_apply]
    have happ : ∀ y, (radialCoords.trans Γ) y = Γ (1 - ‖y‖, radialPoint y) := fun y => by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, radialCoords_apply]
    have h₁ : ContDiffOn ℝ ∞ (radialCoords.trans Γ) (radialCoords.trans Γ).source := by
      rw [OpenPartialHomeomorph.coe_trans]
      exact hΓ1.comp (contDiffOn_radialCoords.mono fun y hy => ((hsrc y).1 hy).1) fun y hy => hy.2
    have h₂ : ContDiffOn ℝ ∞ (radialCoords.trans Γ).symm (radialCoords.trans Γ).target := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
      exact contDiff_radialCoords_symm.comp_contDiffOn (hΓ2.mono fun z hz => hz.1)
    have hmem : (1 - f x₀) • (stereoInv x₀ : E4) ∈ (radialCoords.trans Γ).source := by
      rw [hsrc, norm_smul_stereoInv (by linarith), radialPoint_smul (by linarith), sub_sub_cancel]
      exact ⟨hp₀, hΓ₀⟩
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_isBallChart_of h₁ h₂ (fun y hy => by
      have h := (hΓ _ ((hsrc y).1 hy).2).2.2.2 (hlt y ((hsrc y).1 hy).1)
      rw [happ]
      exact ⟨h.1.trans (depth_iffs y).1, h.2.trans (depth_iffs y).2⟩) hmem
    refine ⟨φ, h1, h2, fun y hy => ((hsrc y).1 (h3 hy)).1,
      fun y hy => (hΓ _ ((hsrc y).1 (h3 hy)).2).1, fun y hy => ?_⟩
    rw [h4 y 2 (by decide), h4 y 3 (by decide), happ]
    exact ⟨(hΓ _ ((hsrc y).1 (h3 hy)).2).2.1, (hΓ _ ((hsrc y).1 (h3 hy)).2).2.2.1⟩
  rcases hψf with hψf | hψf
  · exact exists_edgeCoords hsm hψf hx₀
  · exact exists_interiorCoords hsm hf hx₀ (hψf x₀ hx₀)

end Knot.GordonLitherland
