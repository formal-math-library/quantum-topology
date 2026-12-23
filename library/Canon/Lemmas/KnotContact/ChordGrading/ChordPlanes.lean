/-
The Maslov index along a path between the two ends of a Reeb chord.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Phase
import Canon.Lemmas.KnotContact.ChordGrading.DegreeExists
import Canon.Lemmas.KnotContact.ChordGrading.Evaluation
import Canon.Lemmas.KnotContact.ChordGrading.LiftPhase

/-!
# The planes at the two ends of a chord

The Maslov index of the tangent planes of the Lagrangian projection at the end and at the start of a
Reeb chord of a conormal torus, with the continuous phase of the lift, is one more than the Morse
index of the squared distance.

## Main results

* `KnotContact.sub_liftPhase_eq`: the phases of the planes along a path on the lift.
* `KnotContact.span_projection`: the tangent plane of the Lagrangian projection of the lift.
* `KnotContact.ChordGrading.eq_of_path`, `KnotContact.ChordGrading.exists_path`: the index along a
  path on the lift from the end of a chord to its start.
-/

open EmbeddedKahler Set
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot}

/-- The tangent plane of the Lagrangian projection at a point of the lift. -/
def liftPlane (K : SpaceKnot) (x : Phase) : Submodule ℝ (EuclideanSpace ℂ (Fin 3)) :=
  spherePlane x.2 (liftTangent K x) (liftCurvature K x) ⟪x.1, x.2⟫

/-- The squared phase of the plane. -/
theorem hasSquaredPhase_liftPlane {x : Phase} (hx : x ∈ unitConormal K) : HasSquaredPhase
    (AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det (realVector x.2))
    (liftPlane K x) (Circle.exp (2 * Real.pi * liftPhase K x)) := by
  obtain ⟨hT, hp, hpT⟩ := isUnitPair_liftTangent hx
  exact hasSquaredPhase_spherePlane hp hT hpT _ _

/-- The phases of the planes along a path on the lift are those of `liftPhase` up to a constant. -/
theorem sub_liftPhase_eq {x y : Phase} {γ : Path x y} {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (h : ∀ t, γ t ∈ unitConormal K ∧ HasSquaredPhase
      (AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det
        (realVector (γ t).2)) (liftPlane K (γ t)) (Circle.exp (2 * Real.pi * θ t))) :
    θ 0 - liftPhase K x = θ 1 - liftPhase K y := by
  have hc : Continuous fun t => θ t - liftPhase K (γ t) :=
    hθ.sub (continuousOn_liftPhase.comp_continuous γ.continuous fun t => (h t).1)
  have hZ : (range fun t => θ t - liftPhase K (γ t)).Countable := by
    refine (countable_range ((↑) : ℤ → ℝ)).mono ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (FurtherTheory.SymplecticKhovanov.phase_unique (h t).2
      (hasSquaredPhase_liftPlane (h t).1))
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linear_combination -hm
  have h01 := hZ.isTotallyDisconnected _ subset_rfl (isPreconnected_range hc) ⟨0, rfl⟩ ⟨1, rfl⟩
  simpa only [γ.source, γ.target] using h01

/-- **The tangent plane of the projected lift**, as a plane of complex vectors whose real parts are
the horizontal vectors of the cotangent bundle of the sphere. -/
theorem span_projection {x : Phase} (hx : x ∈ unitConormal K) {f : Phase → Phase}
    (hf : f = fun y => (y.2, y.1 - ⟪y.1, y.2⟫ • y.2)) :
    Submodule.span ℝ ((fun v => (WithLp.toLp 2 fun j => ⟨(fderiv ℝ f x v).1 j,
        ((fderiv ℝ f x v).2 - ⟪(fderiv ℝ f x v).2, x.2⟫ • x.2) j⟩ : EuclideanSpace ℂ (Fin 3))) ''
      tangentConeAt ℝ (unitConormal K) x) = liftPlane K x := by
  obtain ⟨-, hp, hpT⟩ := isUnitPair_liftTangent hx
  have h1 : ⟪liftTangent K x, x.2⟫ = 0 := (real_inner_comm _ _).trans hpT
  have h2 : ⟪cross (liftTangent K x) x.2, x.2⟫ = 0 :=
    (real_inner_comm _ _).trans (inner_self_cross _ _).2
  have d1 : HasFDerivAt (fun y : Phase => y.1) (.fst ℝ Space Space) x := hasFDerivAt_fst
  have d2 : HasFDerivAt (fun y : Phase => y.2) (.snd ℝ Space Space) x := hasFDerivAt_snd
  have d : HasFDerivAt f _ x := hf ▸ d2.prodMk (d1.sub ((d1.inner ℝ d2).smul d2))
  have key (b : ℝ) {w : Space} (hw : ⟪w, x.2⟫ = 0) :
      (WithLp.toLp 2 fun j => ⟨(fderiv ℝ f x (b • liftTangent K x, w)).1 j,
        ((fderiv ℝ f x (b • liftTangent K x, w)).2 -
          ⟪(fderiv ℝ f x (b • liftTangent K x, w)).2, x.2⟫ • x.2) j⟩ : EuclideanSpace ℂ (Fin 3)) =
        realVector w + Complex.I • realVector (b • liftTangent K x - ⟪x.1, x.2⟫ • w) := by
    have e : b • liftTangent K x - (⟪x.1, x.2⟫ • w + ⟪x.1, w⟫ • x.2) -
        ⟪b • liftTangent K x - (⟪x.1, x.2⟫ • w + ⟪x.1, w⟫ • x.2), x.2⟫ • x.2 =
          b • liftTangent K x - ⟪x.1, x.2⟫ • w := by
      simp [inner_sub_left, inner_add_left, real_inner_smul_left, h1, hw, hp]
      module
    rw [d.fderiv]
    ext j
    apply Complex.ext
    · simp [realVector]
    · simpa [realVector, real_inner_smul_left, h1] using congrArg (fun w : Space => w j) e
  have hw (b d : ℝ) : ⟪-(b * liftCurvature K x) • liftTangent K x +
      d • cross (liftTangent K x) x.2, x.2⟫ = 0 := by
    simp [inner_add_left, real_inner_smul_left, h1, h2]
  rw [← Submodule.span_eq (liftPlane K x)]
  congr 1
  ext ζ
  rw [SetLike.mem_coe, liftPlane, mem_spherePlane_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, d, rfl⟩ := (mem_tangentConeAt_iff hx).1 hv
    exact ⟨b, _, ⟨d, rfl⟩, key b (hw b d)⟩
  · rintro ⟨b, _, ⟨d, rfl⟩, rfl⟩
    exact ⟨_, (mem_tangentConeAt_iff hx).2 ⟨b, d, rfl⟩, key b (hw b d)⟩

namespace ReebChord

variable (c : ReebChord K)

/-- The Hessian of the squared distance by the curvatures of the knot at the ends of the chord. -/
theorem hessian_eq : c.hessian =
    !![‖deriv (K 0) (parameter K c.start.1)‖ ^ 2 * (1 - c.length * liftCurvature K c.start),
      -(‖deriv (K 0) (parameter K c.start.1)‖ * ‖deriv (K 0) (parameter K c.finish.1)‖ *
        ⟪liftTangent K c.start, liftTangent K c.finish⟫);
      -(‖deriv (K 0) (parameter K c.start.1)‖ * ‖deriv (K 0) (parameter K c.finish.1)‖ *
        ⟪liftTangent K c.start, liftTangent K c.finish⟫),
      ‖deriv (K 0) (parameter K c.finish.1)‖ ^ 2 * (1 + c.length * liftCurvature K c.finish)] := by
  have hd : c.start.1 - c.finish.1 = -(c.length • c.start.2) := by simp [finish, reebFlow]
  have hv := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 (parameter K c.start.1))
  have hw := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 (parameter K c.finish.1))
  have hf : c.finish.2 = c.start.2 := rfl
  have e0 : ⟪deriv (K 0) (parameter K c.start.1), deriv (K 0) (parameter K c.start.1)⟫ +
      ⟪c.start.1 - c.finish.1, deriv (deriv (K 0)) (parameter K c.start.1)⟫ =
        ‖deriv (K 0) (parameter K c.start.1)‖ ^ 2 * (1 - c.length * liftCurvature K c.start) := by
    rw [hd, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, liftCurvature]
    field_simp
    ring
  have e1 : -⟪deriv (K 0) (parameter K c.start.1), deriv (K 0) (parameter K c.finish.1)⟫ =
      -(‖deriv (K 0) (parameter K c.start.1)‖ * ‖deriv (K 0) (parameter K c.finish.1)‖ *
        ⟪liftTangent K c.start, liftTangent K c.finish⟫) := by
    rw [liftTangent, liftTangent, unitTangent, unitTangent, real_inner_smul_left,
      real_inner_smul_right]
    field_simp
  have e2 : ⟪deriv (K 0) (parameter K c.finish.1), deriv (K 0) (parameter K c.finish.1)⟫ -
      ⟪c.start.1 - c.finish.1, deriv (deriv (K 0)) (parameter K c.finish.1)⟫ =
        ‖deriv (K 0) (parameter K c.finish.1)‖ ^ 2 * (1 + c.length * liftCurvature K c.finish) := by
    rw [hd, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, liftCurvature, hf]
    field_simp
    ring
  simp only [hessian, e0, e1, e2]

/-- The degree by the curvatures of the knot at the ends of the chord. -/
theorem det_ne_zero_and_eq_degree_iff (k : ℤ) : c.hessian.det ≠ 0 ∧ k = c.degree ↔
    (1 - c.length * liftCurvature K c.start) * (1 + c.length * liftCurvature K c.finish) -
        ⟪liftTangent K c.start, liftTangent K c.finish⟫ ^ 2 ≠ 0 ∧
      k = if (1 - c.length * liftCurvature K c.start) * (1 + c.length * liftCurvature K c.finish) <
          ⟪liftTangent K c.start, liftTangent K c.finish⟫ ^ 2 then 1
        else if 1 - c.length * liftCurvature K c.start < 0 then 2 else 0 := by
  have hv := norm_pos_iff.2 (K.deriv_ne_zero 0 (parameter K c.start.1))
  have hw := norm_pos_iff.2 (K.deriv_ne_zero 0 (parameter K c.finish.1))
  have hH := c.hessian_eq
  set n := ‖deriv (K 0) (parameter K c.start.1)‖
  set m := ‖deriv (K 0) (parameter K c.finish.1)‖
  set a := 1 - c.length * liftCurvature K c.start
  set b := 1 + c.length * liftCurvature K c.finish
  set r := ⟪liftTangent K c.start, liftTangent K c.finish⟫
  have hdet : c.hessian.det = (n * m) ^ 2 * (a * b - r ^ 2) := by
    rw [hH, Matrix.det_fin_two_of]
    ring
  have htr : c.hessian.trace = n ^ 2 * a + m ^ 2 * b := by
    rw [hH, Matrix.trace_fin_two_of]
  have hnm : 0 < (n * m) ^ 2 := by positivity
  have h1 : c.hessian.det ≠ 0 ↔ a * b - r ^ 2 ≠ 0 := by
    rw [hdet, mul_ne_zero_iff]
    exact and_iff_right hnm.ne'
  have h2 : c.hessian.det < 0 ↔ a * b < r ^ 2 := by
    rw [hdet, ← sub_neg (a := a * b)]
    exact ⟨fun h => by_contra fun h' => h.not_ge (mul_nonneg hnm.le (not_lt.1 h')),
      mul_neg_of_pos_of_neg hnm⟩
  rw [h1]
  refine and_congr_right fun h0 => ?_
  have h3 (h4 : ¬a * b < r ^ 2) : c.hessian.trace < 0 ↔ a < 0 := by
    have h5 : 0 < a * b := (sq_nonneg r).trans_lt
      ((not_lt.1 h4).lt_of_ne fun h6 => h0 (sub_eq_zero.2 h6.symm))
    rw [htr]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h5 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact iff_of_false (not_lt.2 (by positivity)) ha.not_gt
    · exact iff_of_true (add_neg (mul_neg_of_pos_of_neg (pow_pos hv 2) ha)
        (mul_neg_of_pos_of_neg (pow_pos hw 2) hb)) ha
  rw [degree]
  by_cases h4 : a * b < r ^ 2
  · rw [if_pos h4, if_pos (h2.2 h4)]
    rfl
  · rw [if_neg h4, if_neg (h2.not.2 h4)]
    simp only [h3 h4]
    push_cast
    rfl

/-- The products of the unit tangents, the covector and the heights at the ends of a chord. -/
theorem ends_eq : ‖c.start.2‖ = 1 ∧ ‖liftTangent K c.start‖ = 1 ∧
    ⟪c.start.2, liftTangent K c.start⟫ = 0 ∧ ‖liftTangent K c.finish‖ = 1 ∧
    ⟪c.start.2, liftTangent K c.finish⟫ = 0 ∧
    ⟪c.finish.1, c.finish.2⟫ = ⟪c.start.1, c.start.2⟫ + c.length := by
  obtain ⟨hT, hp, hpT⟩ := isUnitPair_liftTangent c.start_mem
  have hf : c.finish ∈ unitConormal K := c.finish_mem
  obtain ⟨hT', -, hpT'⟩ := isUnitPair_liftTangent hf
  refine ⟨hp, hT, hpT, hT', hpT', ?_⟩
  rw [finish, reebFlow, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp]
  ring

end ReebChord

namespace ChordGrading

/-- The Maslov index of the planes at the ends of a chord. -/
theorem eq_degree_add_one (c : ReebChord K) {Y : Set (EuclideanSpace ℂ (Fin 3))}
    {y : EuclideanSpace ℂ (Fin 3)} {m : ℤ} (h : HasMaslovDegree Y y (liftPlane K c.finish)
      (liftPhase K c.finish) (liftPlane K c.start) (liftPhase K c.start) m) :
    c.hessian.det ≠ 0 ∧ m = c.degree + 1 := by
  obtain ⟨hp, hT, hpT, hT', hpT', hz⟩ := c.ends_eq
  rw [← sub_eq_iff_eq_add, c.det_ne_zero_and_eq_degree_iff]
  refine eq_of_hasMaslovDegree hp hT hpT hT' hpT' c.length_pos
    (Y := Y) (y := y) (z := ⟪c.start.1, c.start.2⟫) ?_
  rwa [← hz, sub_add_cancel]

/-- **The Maslov index along a path** on the lift from the end of a chord to its start. -/
theorem eq_of_path (c : ReebChord K) {γ : Path c.finish c.start} {θ : unitInterval → ℝ}
    (hθ : Continuous θ) (h : ∀ t, γ t ∈ unitConormal K ∧ HasSquaredPhase
      (AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det
        (realVector (γ t).2)) (liftPlane K (γ t)) (Circle.exp (2 * Real.pi * θ t)))
    {Y : Set (EuclideanSpace ℂ (Fin 3))} {y : EuclideanSpace ℂ (Fin 3)} {m : ℤ}
    (hM : HasMaslovDegree Y y (liftPlane K c.finish) (θ 0) (liftPlane K c.start) (θ 1) m) :
    c.hessian.det ≠ 0 ∧ m = c.degree + 1 := by
  have h01 := sub_liftPhase_eq hθ h
  obtain ⟨d, e, α, h1, h2, h3, h4, h5, h6⟩ := hM
  exact eq_degree_add_one c ⟨d, e, α, h1, h2, h3, h4, h5, by rw [h6]; linarith⟩

/-- **A nondegenerate chord has an index** along some path. -/
theorem exists_path (c : ReebChord K) (hc : c.hessian.det ≠ 0) :
    ∃ (γ : Path c.finish c.start) (θ : unitInterval → ℝ), Continuous θ ∧
      (∀ t, γ t ∈ unitConormal K ∧ HasSquaredPhase
        (AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det
          (realVector (γ t).2)) (liftPlane K (γ t)) (Circle.exp (2 * Real.pi * θ t))) ∧
      HasMaslovDegree {ζ : EuclideanSpace ℂ (Fin 3) | ∑ j, (c.start.2 j : ℂ) * ζ j = 0} 0
        (liftPlane K c.finish) (θ 0) (liftPlane K c.start) (θ 1) (c.degree + 1) := by
  have h := (isPathConnected_unitConormal K).joinedIn _ c.finish_mem _ c.start_mem
  refine ⟨h.somePath, fun t => liftPhase K (h.somePath t),
    continuousOn_liftPhase.comp_continuous h.somePath.continuous h.somePath_mem, fun t =>
      ⟨h.somePath_mem t, hasSquaredPhase_liftPlane (h.somePath_mem t)⟩, ?_⟩
  obtain ⟨hp, hT, hpT, hT', hpT', hz⟩ := c.ends_eq
  obtain ⟨m, hm⟩ := exists_hasMaslovDegree_spherePlane (z := ⟪c.start.1, c.start.2⟫) hp hT hpT hT'
    hpT' c.length_pos ((c.det_ne_zero_and_eq_degree_iff _).1 ⟨hc, rfl⟩).1
  rw [← hz] at hm
  beta_reduce
  rw [h.somePath.source, h.somePath.target, ← (eq_degree_add_one c hm).2]
  exact hm

end ChordGrading

end KnotContact

end
