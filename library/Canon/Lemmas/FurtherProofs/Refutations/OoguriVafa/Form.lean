/-
The plane circle has a Lagrangian that is Lagrangian for a family of Kähler forms.
-/
import Canon.Knot.SelfLinking
import Canon.Lemmas.Supplements.KnotLagrangian.TransferredConormal
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.CirclePotential
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalFrame
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalIsometry
import Canon.Lemmas.FurtherProofs.SkeinCount.SpherePoint
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereTurn
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusPoint

/-!
# A Lagrangian for a family of Kähler forms

The conormal of the plane circle, shifted by one, is a Lagrangian of this knot in the resolved
conifold for all the Kähler forms `coneForm + c κ` with small `c > 0`, where `κ` is the area form of
the line, corrected by a potential.

## Main results

* `FurtherProofs.OoguriVafa.exists_isKnotLagrangian_family`: the family of Kähler forms.
* `FurtherProofs.OoguriVafa.isKnotLagrangian_circleLagrangian`: the same for the plane circle, the
  form `κ` and the solid torus by name.
* `FurtherProofs.OoguriVafa.exists_circleForm_le`: away from the zero section `κ` is at most a
  multiple of the form of the cone.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Homfly Real Set SkeinCount
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The potential of the great circle, turned to the plane circle. -/
def turnedPotential (W : Fin 2 → Fin 2 → ℂ) : ℝ := circlePotential (turnBack W)

/-- The scaled potentials of the turned circle. -/
def turnedScaledPotential (p : ℝ × (Fin 2 → Fin 2 → ℂ)) : ℝ := scaledPotential (p.1, turnBack p.2)

/-- The potential is smooth. -/
theorem contDiff_turnedPotential : ContDiff ℝ ∞ turnedPotential :=
  contDiff_circlePotential.comp (turnBack.restrictScalars ℝ).contDiff

/-- The scaled potentials are smooth away from the zero matrix. -/
theorem contDiffOn_turnedScaledPotential :
    ContDiffOn ℝ ∞ turnedScaledPotential {p | p.2 ≠ 0} := fun p hp => by
  have h : ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → Fin 2 → ℂ) => (p.1, turnBack p.2) :=
    contDiff_fst.prodMk ((turnBack.restrictScalars ℝ).contDiff.comp contDiff_snd)
  exact ((contDiffAt_scaledPotential (.inr (turnBack_ne_zero hp))).comp p
    h.contDiffAt).contDiffWithinAt

/-- The scaled potentials. -/
theorem turnedPotential_smul {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) (W : Fin 2 → Fin 2 → ℂ) :
    turnedPotential (ν⁻¹ • W) = turnedScaledPotential (ν, W) := by
  rw [turnedPotential, turnedScaledPotential, ← circlePotential_smul hν]
  exact congrArg circlePotential ((turnBack.restrictScalars ℝ).map_smul _ _)

/-- The area form of the line, corrected by the potential of the plane circle. -/
def circleForm (x : Coord) : Coord [⋀^Fin 2]→L[ℝ] ℝ :=
  areaForm x + potentialForm turnedPotential x

/-- The standard form, corrected. -/
theorem coneForm_add_smul_circleForm (c : ℝ) (x : Coord) : coneForm + c • circleForm x =
    standardForm c x + c • potentialForm turnedPotential x := by
  rw [circleForm, standardForm, smul_add, add_assoc]

/-- The corrected forms are Kähler forms for small `c`. -/
theorem exists_isKahlerForm_circleForm :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc 0 c₀, IsKahlerForm fun x => coneForm + c • circleForm x := by
  obtain ⟨ε, hε, h⟩ := exists_isKahlerForm_add contDiff_turnedPotential
    contDiffOn_turnedScaledPotential fun ν hν W => turnedPotential_smul hν W
  refine ⟨ε / 2, by positivity, fun c hc => ?_⟩
  simp only [coneForm_add_smul_circleForm]
  exact h c ⟨hc.1, hc.2.trans_lt (half_lt_self hε)⟩

/-- The corrected forms are asymptotic to the form of the cone. -/
theorem isAsymptoticToConeForm_circleForm (c : ℝ) :
    IsAsymptoticToConeForm fun x => coneForm + c • circleForm x := by
  simp only [coneForm_add_smul_circleForm]
  exact isAsymptoticToConeForm_add contDiff_turnedPotential contDiffOn_turnedScaledPotential
    (fun ν hν W => turnedPotential_smul hν W) c c

/-- A tangent vector of the resolved conifold turns the line at most as fast as its matrix part
says, relative to the size of the matrix. -/
theorem sum_sq_fst_mul_le {x v : Coord} (hv : v ∈ resolvedConifoldTangent x) :
    (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) * ∑ i, ∑ j, Complex.normSq (x.2 i j) ≤
      4 * ∑ i, ∑ j, Complex.normSq (v.2 i j) := by
  have hn := ((mem_resolvedConifold_iff x.1 x.2).1 hv.1).1
  have key : ∀ j, (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) *
      (Complex.normSq (x.2 0 j) + Complex.normSq (x.2 1 j)) ≤
        4 * (Complex.normSq (v.2 0 j) + Complex.normSq (v.2 1 j)) := fun j => by
    have h0 := congrFun (congrFun hv.2.2 0) j
    have h1 := congrFun (congrFun hv.2.2 1) j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at h0 h1
    simp only [lineProjection, lineProjectionDeriv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have e0 : (v.1 2 : ℂ) * x.2 0 j + (v.1 0 - v.1 1 * Complex.I) * x.2 1 j =
        (1 - x.1 2) * v.2 0 j - (x.1 0 - x.1 1 * Complex.I) * v.2 1 j := by
      linear_combination 2 * h0
    have e1 : (v.1 0 + v.1 1 * Complex.I) * x.2 0 j - v.1 2 * x.2 1 j =
        (1 + x.1 2) * v.2 1 j - (x.1 0 + x.1 1 * Complex.I) * v.2 0 j := by
      linear_combination 2 * h1
    have e2 : (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) *
        (Complex.normSq (x.2 0 j) + Complex.normSq (x.2 1 j)) =
          Complex.normSq ((v.1 2 : ℂ) * x.2 0 j + (v.1 0 - v.1 1 * Complex.I) * x.2 1 j) +
            Complex.normSq ((v.1 0 + v.1 1 * Complex.I) * x.2 0 j - v.1 2 * x.2 1 j) := by
      simp [Complex.normSq_apply]
      ring
    have e3 : 4 * (Complex.normSq (v.2 0 j) + Complex.normSq (v.2 1 j)) =
        Complex.normSq ((1 - x.1 2) * v.2 0 j - (x.1 0 - x.1 1 * Complex.I) * v.2 1 j) +
          Complex.normSq ((1 + x.1 2) * v.2 1 j - (x.1 0 + x.1 1 * Complex.I) * v.2 0 j) +
          (Complex.normSq ((1 + x.1 2) * v.2 0 j + (x.1 0 - x.1 1 * Complex.I) * v.2 1 j) +
            Complex.normSq ((1 - x.1 2) * v.2 1 j + (x.1 0 + x.1 1 * Complex.I) * v.2 0 j)) := by
      simp only [Complex.normSq_apply]
      simp
      linear_combination (-2 * ((v.2 0 j).re ^ 2 + (v.2 0 j).im ^ 2 + (v.2 1 j).re ^ 2 +
        (v.2 1 j).im ^ 2)) * hn
    rw [e2, e0, e1, e3]
    exact le_add_of_nonneg_right (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have h := add_le_add (key 0) (key 1)
  simp only [Fin.sum_univ_two]
  linarith

/-- Away from the zero section the corrected area form is at most a multiple of the form of the
cone. -/
theorem exists_circleForm_le {r : ℝ} (hr : 0 < r) :
    ∃ K, ∀ x : Coord, r ≤ ‖x.2‖ → ∀ v ∈ resolvedConifoldTangent x,
      circleForm x ![v, complexStructure x v] ≤ K * coneForm ![v, complexStructure x v] := by
  obtain ⟨C, -, hC⟩ := exists_abs_potentialForm_le contDiff_turnedPotential
    contDiffOn_turnedScaledPotential fun ν hν W => turnedPotential_smul hν W
  refine ⟨8 / r ^ 2 + C, fun x hx v hv => ?_⟩
  have hn := ((mem_resolvedConifold_iff x.1 x.2).1 hv.1).1
  have hu := hv.2.1
  simp only [dotProduct, Fin.sum_univ_three] at hu
  have h1 : areaForm x ![v, complexStructure x v] = v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 := by
    simp [areaForm_apply, complexStructure, cross_apply]
    linear_combination (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) * hn -
      (x.1 0 * v.1 0 + x.1 1 * v.1 1 + x.1 2 * v.1 2) * hu
  have h2 : areaForm x ![v, complexStructure x v] ≤
      8 / r ^ 2 * coneForm ![v, complexStructure x v] := by
    have h3 := sum_sq_fst_mul_le hv
    have h4 : r ^ 2 ≤ ∑ i, ∑ j, Complex.normSq (x.2 i j) :=
      (pow_le_pow_left₀ hr.le hx 2).trans (norm_sq_le_sum_normSq _)
    rw [h1, coneForm_self, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h3.trans_eq ?_)
    ring
  rw [circleForm, ContinuousAlternatingMap.add_apply, add_mul]
  exact add_le_add h2 ((le_abs_self _).trans (hC x v))

/-- The frame along the great circle whose first normal is the radial framing. -/
theorem isKnotFrame_radial : IsKnotFrame greatCircle (fun t => !₂[-sin t, cos t, 0, 0])
    (fun _ => -EuclideanSpace.single 3 1) (fun _ => EuclideanSpace.single 2 1) where
  contDiff_curve := isKnotFrame_greatCircle.contDiff_curve
  contDiff_tangent := isKnotFrame_greatCircle.contDiff_tangent
  contDiff_normal₁ := contDiff_const
  contDiff_normal₂ := contDiff_const
  periodic_curve := isKnotFrame_greatCircle.periodic_curve
  periodic_tangent := isKnotFrame_greatCircle.periodic_tangent
  periodic_normal₁ _ := rfl
  periodic_normal₂ _ := rfl
  orthonormal t := by
    have h := orthonormal_greatCircle t
    simp only [orthonormal_vecCons_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true] at h ⊢
    simp [h, EuclideanSpace.inner_single_left]
  deriv_eq := isKnotFrame_greatCircle.deriv_eq
  deriv_ne_zero := isKnotFrame_greatCircle.deriv_ne_zero
  injective := isKnotFrame_greatCircle.injective

/-- The shifted conormal of the great circle in the coordinates of the radial framing. -/
def radialConormal : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  displacedTorus greatCircle (fun t => !₂[-sin t, cos t, 0, 0])
    (fun _ => -EuclideanSpace.single 3 1) (fun _ => EuclideanSpace.single 2 1) 1

/-- The coordinates of the radial framing are turned by a quarter. -/
theorem radialConormal_eq (x : ℝ × ℂ) :
    radialConormal x = circleConormal 1 (x.1, -(Complex.I * x.2)) := by
  rw [circleConormal_apply]
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [radialConormal, displacedTorus]

/-- The turn takes the corrected area form of the great circle to that of the plane circle. -/
theorem circleForm_conifoldTurn (x v w : Coord) :
    circleForm (conifoldTurn x) ![conifoldTurn v, conifoldTurn w] =
      areaForm x ![v, w] + potentialForm circlePotential x ![v, w] := by
  let L : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Fin 2 → Fin 2 → ℂ := turnBack.restrictScalars ℝ
  have hg := contDiff_circlePotential
  have h1 : fderiv ℝ turnedPotential = fun W => (fderiv ℝ circlePotential (L W)).comp L :=
    funext fun W => by
      rw [show turnedPotential = circlePotential ∘ L from rfl,
        fderiv_comp W (hg.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  have h2 (W a b) : fderiv ℝ (fderiv ℝ turnedPotential) W a b =
      fderiv ℝ (fderiv ℝ circlePotential) (L W) (L a) (L b) := by
    have h3 := (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      (L W)).hasFDerivAt.comp W L.hasFDerivAt).clm_comp (hasFDerivAt_const L W)
    rw [h1]
    refine (congrArg (· b) (DFunLike.congr_fun h3.fderiv a)).trans ?_
    simp
  have h3 (x : Coord) : L (conifoldTurn x).2 = x.2 := turnBack_conifoldTurn x
  have h4 (x : Coord) : L (Complex.I • (conifoldTurn x).2) = Complex.I • x.2 :=
    (turnBack.map_smul _ _).trans (congrArg _ (h3 x))
  rw [circleForm, ContinuousAlternatingMap.add_apply, areaForm_conifoldTurn,
    potentialForm_apply contDiff_turnedPotential, potentialForm_apply hg, h2, h2, h3, h3, h3, h4,
    h4]

/-- The shifted conormal of the plane circle. -/
def turnedConormal (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  covectorMap sphereTurn (radialConormal x)

/-- The corrected area form vanishes on the torus. -/
theorem circleForm_turnedConormal (x a b : ℝ × ℂ) : circleForm (conifoldMap (turnedConormal x))
    ![fderiv ℝ (fun y => conifoldMap (turnedConormal y)) x a,
      fderiv ℝ (fun y => conifoldMap (turnedConormal y)) x b] = 0 := by
  let R : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (-(ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have h : (fun y => conifoldMap (turnedConormal y)) = conifoldTurn ∘ circleTorus ∘ R :=
    funext fun y => by
      rw [turnedConormal, conifoldMap_sphereTurn, radialConormal_eq]
      rfl
  have hc : DifferentiableAt ℝ circleTorus (R x) := contDiff_circleTorus.differentiable (by simp) _
  have h1 : fderiv ℝ (conifoldTurn ∘ circleTorus ∘ R) x =
      conifoldTurn.comp ((fderiv ℝ circleTorus (R x)).comp R) := by
    rw [fderiv_comp x conifoldTurn.differentiableAt (hc.comp x R.differentiableAt),
      fderiv_comp x hc R.differentiableAt, R.fderiv, conifoldTurn.fderiv]
  rw [h, h1, show conifoldMap (turnedConormal x) = conifoldTurn (circleTorus (R x)) from
    congrFun h x]
  exact (circleForm_conifoldTurn _ _ _).trans
    (areaForm_add_potentialForm_circleTorus (R x) (R a) (R b))

/-- The shifted conormal of the plane circle is Lagrangian for the corrected forms, so it needs no
deformation. -/
theorem isConormalDeformation_turnedConormal {c : ℝ}
    (hη : IsKahlerForm fun x => coneForm + c • circleForm x) :
    IsConormalDeformation (fun x => coneForm + c • circleForm x)
      (fun t => sphereTurn (greatCircle t)) 1 (fun _ => 0) fun _ => turnedConormal := by
  refine Supplements.isConormalDeformation_const hη
    ((isShiftedConormal_displacedTorus isKnotFrame_radial (fun t => ?_) one_pos).isometry
      det_sphereTurn_pos) circleForm_turnedConormal
  rw [Module.Basis.det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, greatCircle, Module.Basis.toMatrix_apply,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl]
  linarith [cos_sq_add_sin_sq t]

/-- The squared length of a point of the plane circle. -/
theorem norm_sq_outwardUnknot (t : ℝ) : ‖Diagram.outwardUnknot.toFun 0 t‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [Diagram.outwardUnknot, Knot.unknot, Knot.Link.ofContDiff, Knot.unknotCurve]

/-- The plane circle goes to a great circle. -/
theorem spherePoint_outwardUnknot (t : ℝ) :
    spherePoint (Diagram.outwardUnknot.toFun 0 t) = sphereTurn (greatCircle t) := by
  rw [spherePoint_apply, norm_sq_outwardUnknot, sphereTurn_apply]
  ext i
  fin_cases i <;>
    simp [greatCircle, Diagram.outwardUnknot, Knot.unknot, Knot.Link.ofContDiff,
      Knot.unknotCurve] <;>
    ring

/-- The radial framing of the plane circle goes to the first axis. -/
theorem fderiv_spherePoint_outwardUnknot (t : ℝ) :
    fderiv ℝ spherePoint (Diagram.outwardUnknot.toFun 0 t) (Diagram.outwardUnknot.framing 0 t) =
      sphereTurn (-EuclideanSpace.single 3 1) := by
  obtain ⟨D, hD, h⟩ := hasFDerivAt_spherePoint (Diagram.outwardUnknot.toFun 0 t)
  have h1 : Diagram.outwardUnknot.framing 0 t = Diagram.outwardUnknot.toFun 0 t := rfl
  rw [hD.fderiv, h, h1, real_inner_self_eq_norm_sq, norm_sq_outwardUnknot, one_add_one_eq_two,
    div_self two_ne_zero, sphereTurn_apply]
  ext i
  fin_cases i <;>
    simp [Diagram.outwardUnknot, Knot.unknot, Knot.Link.ofContDiff, Knot.unknotCurve]

/-- The radial framing of the plane circle has self-linking number zero. -/
theorem isSelfLinkingNumber_outwardUnknot : Diagram.outwardUnknot.IsSelfLinkingNumber 0 :=
  Diagram.outwardUnknot.exists_pos_forall_link_pushoff 0 one_pos fun ε _ _ => by
    rw [Int.cast_zero, mul_zero]
    exact Diagram.outwardUnknot.linkingIntegral_pushoff_eq_zero_of_flat 0
      (fun t => by
        simp [Diagram.outwardUnknot, Knot.unknot, Knot.Link.ofContDiff, Knot.unknotCurve])
      (fun t => by simp [Diagram.outwardUnknot, Knot.unknotCurve]) ε

/-- The Lagrangian of the plane circle in the resolved conifold. -/
def circleLagrangian (m : SkeinCount.thickening Annulus.region) : Coord :=
  conifoldMap (turnedConormal (Function.surjInv torusPoint_surjective m))

/-- The torus is a Lagrangian of the plane circle for each of the corrected forms. -/
theorem isKnotLagrangian_circleLagrangian {c : ℝ}
    (hη : IsKahlerForm fun x => coneForm + c • circleForm x) :
    IsKnotLagrangian (fun x => coneForm + c • circleForm x)
      (fun t => spherePoint (Diagram.outwardUnknot.toFun 0 t))
      (fun t => fderiv ℝ spherePoint (Diagram.outwardUnknot.toFun 0 t)
        (Diagram.outwardUnknot.framing 0 t)) circleLagrangian := by
  refine ⟨hη, isAsymptoticToConeForm_circleForm c, 1, fun _ => 0, fun _ => turnedConormal, ?_,
    fun t => ⟨1, 0, one_pos, ?_⟩, fun x => ?_⟩
  · simp only [spherePoint_outwardUnknot]
    exact isConormalDeformation_turnedConormal hη
  · beta_reduce
    rw [fderiv_spherePoint_outwardUnknot, one_smul, zero_smul, add_zero]
    exact (congrArg sphereTurn (by simp)).trans (sphereTurn.map_sub _ _)
  · obtain ⟨k, hk⟩ := torusPoint_eq_iff.1 (Function.surjInv_eq torusPoint_surjective (torusPoint x))
    have h1 : Function.Periodic (fun t => turnedConormal
        (t, (Function.surjInv torusPoint_surjective (torusPoint x)).2)) (2 * π) := fun t =>
      congrArg (covectorMap sphereTurn) (isKnotFrame_radial.displacedTorus_periodic 1 t _)
    refine congrArg conifoldMap (Eq.trans ?_ (h1.int_mul k _))
    exact congrArg turnedConormal (hk.trans (Prod.ext rfl (add_zero _)))

/-- **A Lagrangian for a family of Kähler forms**: an unknot with framing zero and Kähler forms
`coneForm + c κ` for which one and the same solid torus is a Lagrangian of this knot. Away from the
zero section `κ` is at most a multiple of the form of the cone. -/
theorem exists_isKnotLagrangian_family :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (κ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ)
      (c₀ : ℝ) (ι : SkeinCount.thickening Annulus.region → Coord),
      K.toLink.IsUnknot ∧ K.IsSelfLinkingNumber 0 ∧ 0 < c₀ ∧ (∀ c ∈ Ioc 0 c₀,
        IsKnotLagrangian (fun x => coneForm + c • κ x) (fun t => spherePoint (K.toFun 0 t))
          (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) ι) ∧
      ∀ r > 0, ∃ C, ∀ x ∈ resolvedConifold, r ≤ ‖x.2‖ → ∀ v ∈ resolvedConifoldTangent x,
        κ x ![v, complexStructure x v] ≤ C * coneForm ![v, complexStructure x v] := by
  obtain ⟨c₀, hc₀, h⟩ := exists_isKahlerForm_circleForm
  refine ⟨Diagram.outwardUnknot, circleForm, c₀, circleLagrangian, .refl _,
    isSelfLinkingNumber_outwardUnknot, hc₀, fun c hc => isKnotLagrangian_circleLagrangian (h c hc),
    fun r hr => ?_⟩
  obtain ⟨C, hC⟩ := exists_circleForm_le hr
  exact ⟨C, fun x _ => hC x⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
