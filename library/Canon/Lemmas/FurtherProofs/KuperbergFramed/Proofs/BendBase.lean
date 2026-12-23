/-
The base point of the first oval of a bend is a zero of index minus one of the combing.
-/
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Kuperberg.FramedZeroChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CurveChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendGradient

/-!
# The base point of a bend

## Main results

* `hasCombingIndex_neg_one`: a criterion for a zero of index `-1`.
* `exists_isBaseChart_bend`: a chart at the base point of the first oval of a bend.
-/

open Set Filter Metric Kuperberg Manifold
open Canon.BirthModel (Space height)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

section Index

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- A combing which makes acute angles with the mirror image of the position vector on the unit
circle has index `-1`. -/
theorem hasCombingIndex_neg_one (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ)
    (h : ∀ s : ℝ, 0 <
      (F (χ !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) I χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 (1 : ℝ))) 0 *
          Real.cos s -
      (F (χ !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) I χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 1 (1 : ℝ))) 0 *
          Real.sin s) : HasCombingIndex F χ (-1) := by
  let Q : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i v =>
    (F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single i (1 : ℝ))) 0
  let P : Fin 3 → ℝ → ℝ := fun i s => Q i !₂[Real.cos s, Real.sin s, 0]
  have hc : Continuous fun s : ℝ =>
      (!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [Real.continuous_cos, Real.continuous_sin, continuous_const]
  have hP : ∀ i, Continuous (P i) := fun i => ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
    (continuous_frame_symm_mfderiv hF hχ _)).comp hc
  have hper : ∀ i s, P i (s + 2 * π) = P i s := fun i s => by
    show Q i _ = Q i _
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpos : ∀ s, 0 < P 0 s * Real.cos s + P 1 s * -Real.sin s := fun s => by
    rw [mul_neg, ← sub_eq_add_neg]
    exact h s
  have e : ∀ s, 2 * π * (-s / (2 * π)) = -s := fun s => by field_simp
  refine ⟨fun s => -s / (2 * π) + Real.arctan ((P 1 s * Real.cos s - P 0 s * -Real.sin s) /
    (P 0 s * Real.cos s + P 1 s * -Real.sin s)) / (2 * π), ?_, fun s => ?_, fun s => ?_⟩
  · have h0 := hP 0
    have h1 := hP 1
    refine (by fun_prop : Continuous fun s : ℝ => -s / (2 * π)).add
      ((Real.continuous_arctan.comp (Continuous.div (by fun_prop) (by fun_prop)
        fun s => (hpos s).ne')).div_const _)
  · simp only [hper, Real.cos_add_two_pi, Real.sin_add_two_pi]
    field_simp
    push_cast
    ring
  · have h1 := isAngle_add_arctan_div (x := P 0 s) (y := P 1 s) (α := -s / (2 * π))
    rw [e, Real.cos_neg, Real.sin_neg] at h1
    exact h1 (hpos s)

end Index

/-- The square of the second coordinate near the base point. -/
def baseSq (v : Space) : ℝ :=
  (Real.arctan (v 1) / 8) ^ 2 + (1 + Real.arctan (v 0) / 8) -
    (1 + Real.arctan (v 0) / 8) ^ 3 / 3 + Real.arctan (v 2) / 8

/-- Coordinates near the base point of the first oval of a bend in which the surface is a plane. -/
def bendBase (s : ℝ) (v : Space) : Space :=
  !₂[1 + Real.arctan (v 0) / 8, -√(baseSq v), s * (Real.arctan (v 1) / 8)]

/-- The bound for the coordinates. -/
theorem abs_arctan_div_lt (t : ℝ) : |Real.arctan t / 8| < 1 / 5 := by
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  have h3 := Real.pi_lt_d2
  rw [abs_lt]
  constructor <;> linarith

/-- The square of the second coordinate is between `2 / 5` and `1`. -/
theorem baseSq_mem (v : Space) : baseSq v ∈ Ioo (2 / 5 : ℝ) 1 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_arctan_div_lt (v 0))
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_arctan_div_lt (v 1))
  obtain ⟨c1, c2⟩ := abs_lt.1 (abs_arctan_div_lt (v 2))
  rw [baseSq]
  set a := Real.arctan (v 0) / 8
  set b := Real.arctan (v 1) / 8
  set c := Real.arctan (v 2) / 8
  have h1 : b ^ 2 + (1 + a) - (1 + a) ^ 3 / 3 + c = 2 / 3 + b ^ 2 - a ^ 2 * (1 + a / 3) + c := by
    ring
  rw [h1]
  have h2 : a ^ 2 < 1 / 25 := by nlinarith
  have h3 : b ^ 2 < 1 / 25 := by nlinarith
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

variable {s : ℝ}

/-- The points near the base point. -/
theorem bendBase_mem (hs : s = 1 ∨ s = -1) (v : Space) :
    ‖bendBase s v‖ < 3 ∧ bendAngle (bendBase s v) = 0 ∧
      height 1 (-1) 0 (bendBase s v) = Real.arctan (v 2) / 8 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_arctan_div_lt (v 0))
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_arctan_div_lt (v 1))
  obtain ⟨h1, h2⟩ := baseSq_mem v
  have h3 := Real.sq_sqrt (show 0 ≤ baseSq v by linarith)
  have h4 := Real.sqrt_nonneg (baseSq v)
  have e0 : bendBase s v 0 = 1 + Real.arctan (v 0) / 8 := rfl
  have e1 : bendBase s v 1 = -√(baseSq v) := rfl
  have e2 : bendBase s v 2 = s * (Real.arctan (v 1) / 8) := rfl
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h5 : ‖bendBase s v‖ < 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, e0, e1, e2]
    simp only [Real.norm_eq_abs, sq_abs, neg_sq, mul_pow, hs2, h3]
    nlinarith
  refine ⟨h5, ?_, ?_⟩
  · rw [bendAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
    have h6 : 3 / 5 < √(baseSq v) := by nlinarith
    rw [e1, e2]
    rcases hs with rfl | rfl <;> linarith
  · rw [height_eq_of_norm_le h5.le, e0, e1, e2, neg_sq, h3, mul_pow, hs2, baseSq]
    ring

/-- The square of the second coordinate is smooth. -/
theorem contDiff_baseSq : ContDiff ℝ ∞ baseSq := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : Space => Real.arctan (v i) / 8 := fun i =>
    (Real.contDiff_arctan.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff).div_const _
  exact ((((h 1).pow 2).add (contDiff_const.add (h 0))).sub
    (((contDiff_const.add (h 0)).pow 3).div_const _)).add (h 2)

/-- The coordinates near the base point are smooth. -/
theorem contDiff_bendBase (s : ℝ) : ContDiff ℝ ∞ (bendBase s) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : Space => Real.arctan (v i) / 8 := fun i =>
    (Real.contDiff_arctan.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff).div_const _
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (h 0)
  · exact (contDiff_baseSq.sqrt fun v => by linarith [(baseSq_mem v).1]).neg
  · exact contDiff_const.mul (h 1)

/-- The coordinates near the base point have a differentiable inverse. -/
theorem exists_leftInverse_bendBase (hs : s = 1 ∨ s = -1) : ∃ σ : Space → Space,
    ∀ v, σ (bendBase s v) = v ∧ DifferentiableAt ℝ σ (bendBase s v) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let c : Space → Fin 3 → ℝ := fun p => ![8 * (p 0 - 1), 8 * (s * p 2), 8 * height 1 (-1) 0 p]
  have hc : ∀ v i, c (bendBase s v) i = Real.arctan (v i) := fun v i => by
    fin_cases i
    · show 8 * (1 + Real.arctan (v 0) / 8 - 1) = Real.arctan (v 0)
      ring
    · show 8 * (s * (s * (Real.arctan (v 1) / 8))) = Real.arctan (v 1)
      linear_combination Real.arctan (v 1) * hs2
    · show 8 * height 1 (-1) 0 (bendBase s v) = Real.arctan (v 2)
      rw [(bendBase_mem hs v).2.2]
      ring
  refine ⟨fun p => WithLp.toLp 2 fun i => Real.tan (c p i), fun v => ⟨?_, ?_⟩⟩
  · ext i
    show Real.tan (c (bendBase s v) i) = v i
    rw [hc, Real.tan_arctan]
  · refine (PiLp.hasFDerivAt_toLp 2 _).differentiableAt.comp _ (differentiableAt_pi.2 fun i => ?_)
    refine DifferentiableAt.comp (g := Real.tan) _ ?_ ?_
    · rw [hc]
      exact Real.differentiableAt_tan.2 (Real.cos_arctan_pos _).ne'
    · have h : ∀ i : Fin 3, DifferentiableAt ℝ (fun p : Space => p i) (bendBase s v) := fun i =>
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiableAt
      fin_cases i
      · exact ((h 0).sub_const 1).const_mul 8
      · exact ((h 2).const_mul s).const_mul 8
      · obtain ⟨L, hL, -⟩ := hasFDerivAt_height (bendBase_mem hs v).1
        exact hL.differentiableAt.const_mul 8

/-- The coordinates near the base point are a local diffeomorphism. -/
theorem isLocalDiffeomorph_bendBase (hs : s = 1 ∨ s = -1) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (bendBase s) := fun v => by
  obtain ⟨σ, hσ⟩ := exists_leftInverse_bendBase hs
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun w => (contDiff_bendBase s).contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have h1 := ((hσ v).2.hasFDerivAt.comp v
    ((contDiff_bendBase s).differentiable (by simp) v).hasFDerivAt).unique
      ((hasFDerivAt_id v).congr_of_eventuallyEq (.of_forall fun w => (hσ w).1))
  let L : Space →ₗ[ℝ] Space := (fderiv ℝ (bendBase s) v).toLinearMap
  have hi : Function.Injective L := fun x y hxy => by
    have h2 := congrArg (fun A : Space →L[ℝ] Space => A x) h1
    have h3 := congrArg (fun A : Space →L[ℝ] Space => A y) h1
    have h4 : fderiv ℝ (bendBase s) v x = fderiv ℝ (bendBase s) v y := hxy
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2 h3
    rw [← h2, ← h3, h4]
  have hs : Function.Surjective L := LinearMap.injective_iff_surjective.1 hi
  exact ⟨hi, hs⟩

/-- The derivative of the second coordinate near the base point. -/
theorem fderiv_bendBase_one (s : ℝ) (v u : Space) : fderiv ℝ (bendBase s) v u 1 =
    (Real.arctan (v 0) / 8 * (2 + Real.arctan (v 0) / 8) * (u 0 / (8 * (1 + v 0 ^ 2))) -
      Real.arctan (v 1) / 4 * (u 1 / (8 * (1 + v 1 ^ 2))) - u 2 / (8 * (1 + v 2 ^ 2))) /
        (2 * √(baseSq v)) := by
  have hl : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have e : v + (0 : ℝ) • u = v := by rw [zero_smul, add_zero]
  have ha : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => Real.arctan ((v + t • u) i) / 8)
      (1 / (1 + v i ^ 2) * u i / 8) 0 := fun i => by
    have h := ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hl).arctan.div_const 8
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, e]
    rfl
  have hB : HasDerivAt (fun t : ℝ => baseSq (v + t • u)) _ 0 :=
    ((((ha 1).pow 2).add ((ha 0).const_add 1)).sub ((((ha 0).const_add 1).pow 3).div_const 3)).add
      (ha 2)
  have hpos := (baseSq_mem v).1
  have hQ := (hB.sqrt (by rw [e]; linarith)).neg
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((contDiff_bendBase s).differentiable (by simp)
      (v + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
  have h2 := h1.unique hQ
  rw [e] at h2
  refine h2.trans ?_
  field_simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ}
  {ψ : OpenPartialHomeomorph M Space}

/-- **The base point of the first oval of a bend** is a zero of index `-1` of the combing. -/
theorem exists_isBaseChart_bend (hF : IsFraming o F)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 3, ∀ v : EuclideanSpace ℝ (Fin 3),
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (bendTurn (bendAngle y) v))
    (hb : IsBentSurface h h' ψ) :
    ∃ χ, IsBaseChart o F h' χ ∧ χ 0 = ψ.symm !₂[1, -√(2 / 3), 0] := by
  have hmem : ∀ {s : ℝ}, (s = 1 ∨ s = -1) → ∀ v, bendBase s v ∈ closedBall (0 : Space) 128 :=
    fun hs v => mem_closedBall_zero_iff.2 (by linarith [(bendBase_mem hs v).1])
  have hloc : ∀ {s : ℝ}, (s = 1 ∨ s = -1) →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ.symm ∘ bendBase s) := fun hs v =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (isLocalDiffeomorph_bendBase hs v)
      (isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas (hb.closedBall_subset (hmem hs v)))
  obtain ⟨s, S, hs, hS, hor⟩ := exists_reflection_preserves o (hloc (.inl rfl))
  have hχS : (ψ.symm ∘ bendBase 1) ∘ S = ψ.symm ∘ bendBase s := by
    funext v
    obtain ⟨e0, e1, e2⟩ := hS v
    have e3 : Real.arctan (s * v 1) = s * Real.arctan (v 1) := by
      rcases hs with rfl | rfl
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, neg_one_mul, Real.arctan_neg]
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have e4 : baseSq (S v) = baseSq v := by
      rw [baseSq, baseSq, e0, e1, e2, e3]
      linear_combination (Real.arctan (v 1) / 8) ^ 2 * hs2
    show ψ.symm (bendBase 1 (S v)) = ψ.symm (bendBase s v)
    rw [bendBase, bendBase, e0, e1, e3, e4]
    congr 3
    ring_nf
  rw [hχS] at hor
  have hχ := (hloc hs).contMDiff
  refine ⟨ψ.symm ∘ bendBase s, ⟨⟨hχ, fun v w e => ?_, hor, fun v => ?_⟩, fun v hv hz => ?_,
    hasCombingIndex_neg_one hF hχ fun t => ?_⟩, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_leftInverse_bendBase hs
    have h1 : bendBase s v = bendBase s w := ψ.symm.injOn (hb.closedBall_subset (hmem hs v))
      (hb.closedBall_subset (hmem hs w)) e
    rw [← (hσ v).1, ← (hσ w).1, h1]
  · rw [Function.comp_apply, hb.sign_bent _ (hmem hs v), (bendBase_mem hs v).2.2]
    rcases lt_trichotomy (v 2) 0 with h1 | h1 | h1
    · rw [sign_neg h1, sign_neg (div_neg_of_neg_of_pos (Real.arctan_lt_zero.2 h1) (by norm_num))]
    · rw [h1, Real.arctan_zero, zero_div]
    · rw [sign_pos h1, sign_pos (div_pos (Real.arctan_pos.2 h1) (by norm_num))]
  · obtain ⟨h1, h2, h3⟩ := bendBase_mem hs v
    rw [hv.1, Real.arctan_zero, zero_div] at h3
    obtain ⟨r, hr, -, hN1, hN2⟩ := exists_frameGradient_bend hFψ hb h1 h3
    have hz1 := hN1.symm.trans hz.1
    have hz2 := hN2.symm.trans hz.2
    rw [h2] at hz1
    have e0 : bendBase s v 0 = 1 + Real.arctan (v 0) / 8 := rfl
    have e2 : bendBase s v 2 = s * (Real.arctan (v 1) / 8) := rfl
    have ha := abs_lt.1 (abs_arctan_div_lt (v 0))
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have h4 : Real.arctan (v 1) = 0 := by
      rw [e2] at hz1
      simpa [hr.ne', hs0] using hz1
    have h5 : Real.arctan (v 0) = 0 := by
      have h6 := (mul_eq_zero.1 hz2).resolve_left hr.ne'
      rw [e0, show (1 + Real.arctan (v 0) / 8) ^ 2 - 1 =
        Real.arctan (v 0) / 8 * (2 + Real.arctan (v 0) / 8) by ring] at h6
      have h7 := (mul_eq_zero.1 h6).resolve_right (by linarith [ha.1])
      linarith
    ext i
    fin_cases i
    · exact Real.arctan_eq_zero_iff.1 h5
    · exact Real.arctan_eq_zero_iff.1 h4
    · exact hv.1
  · have key : ∀ v u : Space, (F ((ψ.symm ∘ bendBase s) v)).symm
        (mfderiv (𝓡 3) (𝓡 3) (ψ.symm ∘ bendBase s) v u) 0 = fderiv ℝ (bendBase s) v u 1 :=
      fun v u => by
        have h1 := mfderiv_comp_apply (g := ψ.symm) (f := bendBase s) v
          ((isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas
            (hb.closedBall_subset (hmem hs v))).mdifferentiableAt (by simp))
          ((contDiff_bendBase s).contMDiff.mdifferentiableAt (by simp)) u
        rw [h1, mfderiv_eq_fderiv]
        have h2 := frame_symm_bend hFψ (bendBase_mem hs v).1.le (fderiv ℝ (bendBase s) v u)
        rw [(bendBase_mem hs v).2.1] at h2
        refine (congrArg (fun w : Space => w 0) h2).trans ?_
        simp [bendTurnInv]
    rw [key, key, fderiv_bendBase_one, fderiv_bendBase_one]
    have h0 : ∀ x : ℝ, x ≠ 0 → 0 < Real.arctan x * x := fun x hx => by
      rcases hx.lt_or_gt with h | h
      · exact mul_pos_of_neg_of_neg (Real.arctan_lt_zero.2 h) h
      · exact mul_pos (Real.arctan_pos.2 h) h
    have h1 : ∀ x : ℝ, 0 ≤ Real.arctan x * x := fun x => by
      rcases eq_or_ne x 0 with rfl | h
      · rw [mul_zero]
      · exact (h0 x h).le
    have hB : 0 < √(baseSq !₂[Real.cos t, Real.sin t, 0]) :=
      Real.sqrt_pos.2 (by linarith [(baseSq_mem !₂[Real.cos t, Real.sin t, 0]).1])
    have ha := (abs_lt.1 (abs_arctan_div_lt (Real.cos t))).1
    have h2 : 0 < 2 + Real.arctan (Real.cos t) / 8 := by linarith
    have h3 : 0 < Real.arctan (Real.cos t) * Real.cos t *
          ((2 + Real.arctan (Real.cos t) / 8) / (64 * (1 + Real.cos t ^ 2))) +
        Real.arctan (Real.sin t) * Real.sin t * (1 / (32 * (1 + Real.sin t ^ 2))) := by
      rcases eq_or_ne (Real.cos t) 0 with h | h
      · have h4 : Real.sin t ≠ 0 := fun h4 => by
          have := Real.sin_sq_add_cos_sq t
          rw [h, h4] at this
          norm_num at this
        have h5 := h0 _ h4
        have h6 := h1 (Real.cos t)
        positivity
      · have h5 := h0 _ h
        have h6 := h1 (Real.sin t)
        positivity
    refine lt_of_lt_of_eq (div_pos h3 (mul_pos two_pos hB)) ?_
    simp
    field_simp
    ring
  · show ψ.symm (bendBase s 0) = _
    congr 1
    have h1 : baseSq 0 = 2 / 3 := by norm_num [baseSq]
    rw [bendBase, h1]
    simp

end FurtherProofs.KuperbergFramed
