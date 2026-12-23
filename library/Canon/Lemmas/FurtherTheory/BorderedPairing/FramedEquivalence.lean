/-
Equivalence of framed solid tori.
-/
import Canon.Lemmas.FurtherTheory.BorderedPairing.Framings
import Canon.Lemmas.FurtherTheory.BorderedPairing.Frames
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferentiable
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# Equivalence of framed solid tori

Two solid tori with parametrised boundaries are equivalent as bordered manifolds exactly when the
same curve of the surface bounds a disc in both.  So the Dehn twists along this disc change the
parametrisation, but not the bordered manifold, and exchanging the meridian and the longitude
changes both.

## Main results

* `BorderedFloer.SolidModel.degree_eq_zero`: a map of a disc to the punctured plane has degree zero
  on the boundary.
* `BorderedFloer.SolidModel.isBorderedEquivalent_framed_iff`: the equivalence of framed solid tori.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Module
open BorderedFloer.PointedMatchedCircle

noncomputable section

namespace BorderedFloer.SolidModel

/-- A continuous map of the disc to the punctured plane has degree zero on the boundary. -/
theorem degree_eq_zero {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.closedBall 0 1))
    (h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0) {c : ℤ}
    (h : ∀ t : ℝ, f (exp ((t : ℂ) * I)) = exp (((c * t : ℝ) : ℂ) * I)) : c = 0 := by
  let r : ℂ → ℂ := fun z => (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z
  have hpos : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have hr : Continuous r :=
    (continuous_ofReal.comp ((continuous_const.max continuous_norm).inv₀ fun z => (hpos z).ne')).mul
      continuous_id
  have hm : ∀ z, r z ∈ Metric.closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, norm_inv, Real.norm_of_nonneg (hpos z).le,
      inv_mul_le_one₀ (hpos z)]
    exact le_max_right _ _
  have hr1 : ∀ t : ℝ, r (exp ((t : ℂ) * I)) = exp ((t : ℂ) * I) := fun t => by
    simp [r, norm_exp_ofReal_mul_I]
  have hsc : IsSimplyConnected (univ : Set ℂ) := by
    have := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨F, hF, he⟩ := exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    (g := f ∘ r) (hf.comp_continuous hr hm).continuousOn
    (by rintro ⟨z, -, e⟩; exact h0 _ (hm z) e)
  have hF' : Continuous F := continuousOn_univ.1 hF
  have hval : ∀ t : ℝ, exp (F (exp ((t : ℂ) * I))) = exp (((c * t : ℝ) : ℂ) * I) := fun t => by
    rw [← h t, ← hr1 t]
    simpa [hr1] using he (mem_univ (exp ((t : ℂ) * I)))
  have key := sub_eq_sub_of_exp_eq (θ := fun t => (F (exp (((2 * π * t : ℝ) : ℂ) * I))).im)
    (θ' := fun t => c * (2 * π * t)) (by fun_prop) (by fun_prop) fun t _ => by
      rw [← hval]
      congr 1
      have hre : (F (exp (((2 * π * t : ℝ) : ℂ) * I))).re = 0 := by
        have := congrArg norm (hval (2 * π * t))
        rwa [norm_exp_ofReal_mul_I, norm_exp, Real.exp_eq_one_iff] at this
      generalize F (exp (((2 * π * t : ℝ) : ℂ) * I)) = w at hre ⊢
      apply Complex.ext <;> simp [hre]
  simp only [mul_one, mul_zero, ofReal_zero, zero_mul, exp_zero, sub_zero] at key
  rw [show exp (((2 * π : ℝ) : ℂ) * I) = 1 by push_cast; exact exp_two_pi_mul_I, sub_self] at key
  have : (c : ℝ) = 0 := by
    rcases mul_eq_zero.1 key.symm with h | h
    · exact h
    · exact absurd h (by positivity)
  exact_mod_cast this

/-- The pair of a point of the solid torus turned by a power of the circle coordinate. -/
theorem norm_twist (n : ℤ) (y : SolidModel) :
    ‖(coe y).1 * (coe y).2 ^ n‖ ≤ 1 ∧ ‖(coe y).2‖ = 1 := by
  rw [norm_mul, norm_zpow, norm_snd, one_zpow, mul_one]
  exact ⟨norm_fst y, rfl⟩

/-- The circle coordinate is not zero. -/
theorem snd_ne_zero (y : SolidModel) : (coe y).2 ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_snd]; exact one_pos)

/-- The Dehn twist along the disc, `n` times, as a homeomorphism. -/
def twist (n : ℤ) : SolidModel ≃ₜ SolidModel :=
  have hi : ∀ (m n : ℤ) (_ : m + n = 0) (y : SolidModel),
      point ((coe (point ((coe y).1 * (coe y).2 ^ n, (coe y).2))).1 *
        (coe (point ((coe y).1 * (coe y).2 ^ n, (coe y).2))).2 ^ m,
        (coe (point ((coe y).1 * (coe y).2 ^ n, (coe y).2))).2) = y := fun m n h y => by
    rw [coe_point (norm_twist n y)]
    dsimp only
    rw [mul_assoc, ← zpow_add₀ (snd_ne_zero y), add_comm n, h, zpow_zero, mul_one]
    exact point_coe y
  have hc : ∀ n : ℤ, Continuous fun y : SolidModel =>
      point ((coe y).1 * (coe y).2 ^ n, (coe y).2) := fun n =>
    continuousOn_univ.1 (continuousOn_point (Continuous.continuousOn
      ((continuous_coe.fst.mul (continuous_coe.snd.zpow₀ n fun y => Or.inl (snd_ne_zero y))).prodMk
        continuous_coe.snd)) fun y _ => norm_twist n y)
  { toFun := fun y => point ((coe y).1 * (coe y).2 ^ n, (coe y).2)
    invFun := fun y => point ((coe y).1 * (coe y).2 ^ (-n), (coe y).2)
    left_inv := hi _ _ (neg_add_cancel n)
    right_inv := hi _ _ (add_neg_cancel n)
    continuous_toFun := hc n
    continuous_invFun := hc (-n) }

/-- The pair of a twisted point. -/
theorem coe_twist (n : ℤ) (y : SolidModel) :
    coe (twist n y) = ((coe y).1 * (coe y).2 ^ n, (coe y).2) :=
  coe_point (norm_twist n y)

/-- Both complex coordinates conjugated. -/
def reflect : SolidModel ≃ₜ SolidModel :=
  have h : ∀ y : SolidModel, ‖conj (coe y).1‖ ≤ 1 ∧ ‖conj (coe y).2‖ = 1 := fun y => by
    rw [norm_conj, norm_conj]
    exact ⟨norm_fst y, norm_snd y⟩
  have hi : Function.Involutive fun y : SolidModel => point (conj (coe y).1, conj (coe y).2) :=
    fun y => isEmbedding_coe.injective (by
      rw [coe_point (h _), coe_point (h y), conj_conj, conj_conj])
  have hc : Continuous fun y : SolidModel => point (conj (coe y).1, conj (coe y).2) :=
    continuousOn_univ.1 (continuousOn_point ((continuous_conj.comp continuous_coe.fst).prodMk
      (continuous_conj.comp continuous_coe.snd)).continuousOn fun y _ => h y)
  { toFun := fun y => point (conj (coe y).1, conj (coe y).2)
    invFun := fun y => point (conj (coe y).1, conj (coe y).2)
    left_inv := hi
    right_inv := hi
    continuous_toFun := hc
    continuous_invFun := hc }

/-- The pair of a reflected point. -/
theorem coe_reflect (y : SolidModel) : coe (reflect y) = (conj (coe y).1, conj (coe y).2) :=
  coe_point (by rw [norm_conj, norm_conj]; exact ⟨norm_fst y, norm_snd y⟩)

/-- The twist preserves orientation. -/
theorem homeomorphPreserves_twist (n : ℤ) :
    orientation.HomeomorphPreserves orientation (twist n) := by
  have hd : ∀ v : ℂ, v ≠ 0 → HasStrictFDerivAt (fun v : ℂ => v ^ n)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((n : ℂ) * v ^ (n - 1))).restrictScalars ℝ)
      v :=
    fun v hv => (hasStrictDerivAt_zpow n v (Or.inl hv)).hasStrictFDerivAt.restrictScalars ℝ
  have hF : ∀ y : SolidModel, ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.1 * p.2 ^ n, p.2)) (coe y) :=
    fun y => by
      have hz : ContDiffAt ℝ ∞ (fun v : ℂ => v ^ n) (coe y).2 := by
        rcases n with m | m
        · simp only [Int.ofNat_eq_natCast, zpow_natCast]
          fun_prop
        · simp only [zpow_negSucc]
          exact ContDiffAt.inv (by fun_prop) (pow_ne_zero _ (snd_ne_zero y))
      exact (contDiffAt_fst.mul (hz.comp _ contDiffAt_snd)).prodMk contDiffAt_snd
  refine Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt (fun y _ =>
    (mfderiv_of_coe (hF y) (.of_forall fun z => coe_twist n z)).1.mdifferentiableAt (by simp))
    fun y _ => preservesAt_of_coe (hF y) (.of_forall fun z => coe_twist n z) ?_
  have hF' : HasFDerivAt (fun p : ℂ × ℂ => (p.1 * p.2 ^ n, p.2)) _ (coe y) :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).mul ((hd _ (snd_ne_zero y)).hasFDerivAt.comp _
      (hasFDerivAt_snd (𝕜 := ℝ)))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
  rw [hF'.fderiv, coe_twist]
  have hu : ((coe y).2 ^ n).re * ((coe y).2 ^ n).re +
      ((coe y).2 ^ n).im * ((coe y).2 ^ n).im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, norm_zpow, norm_snd, one_zpow, one_pow]
  have hv : (coe y).2.re * (coe y).2.re + (coe y).2.im * (coe y).2.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, norm_snd, one_pow]
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, tangentCoords, triple]
  rw [show (coe y).2.im * (coe y).2.im + (coe y).2.re * (coe y).2.re = 1 by linarith]
  linarith

/-- The reflection of both coordinates preserves orientation. -/
theorem homeomorphPreserves_reflect : orientation.HomeomorphPreserves orientation reflect := by
  let K : ℂ × ℂ →L[ℝ] ℂ × ℂ := (conjCLE : ℂ →L[ℝ] ℂ).prodMap (conjCLE : ℂ →L[ℝ] ℂ)
  have hf : ∀ z, coe (reflect z) = K (coe z) := fun z => coe_reflect z
  refine Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt (fun y _ =>
    (mfderiv_of_coe K.contDiff.contDiffAt (.of_forall hf)).1.mdifferentiableAt (by simp))
    fun y _ => preservesAt_of_coe K.contDiff.contDiffAt (.of_forall hf) ?_
  rw [K.fderiv, coe_reflect]
  have hv : (coe y).2.re * (coe y).2.re + (coe y).2.im * (coe y).2.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, norm_snd, one_pow]
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, tangentCoords, triple, K]
  linarith

/-- The twist on the boundary. -/
theorem twist_atAngles (n : ℤ) (z : ℂ) :
    twist n (atAngles 1 z) = atAngles 1 (plane !![1, n; 0, 1] z) := by
  refine isEmbedding_coe.injective ?_
  rw [coe_twist, coe_atAngles (by norm_num), coe_atAngles (by norm_num)]
  refine Prod.ext ?_ ?_
  · simp only [ofReal_one, one_mul, ← exp_int_mul, ← exp_add]
    congr 1
    simp [plane]
    ring
  · simp [plane]

/-- The reflection on the boundary. -/
theorem reflect_atAngles (z : ℂ) : reflect (atAngles 1 z) = atAngles 1 (-z) := by
  refine isEmbedding_coe.injective ?_
  rw [coe_reflect, coe_atAngles (by norm_num), coe_atAngles (by norm_num)]
  simp [← exp_conj]

/-- **Equivalence of framed solid tori.**  They are equivalent exactly when the second rows of the
matrices agree up to sign, that is, when the same curve of the surface bounds a disc. -/
theorem isBorderedEquivalent_framed_iff (Z : PointedMatchedCircle 1)
    {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1) (hB : B.det = 1) :
    IsBorderedEquivalent orientation (framed Z A) orientation (framed Z B) ↔
      B 1 = A 1 ∨ B 1 = -A 1 := by
  have hAu : IsUnit A.det := hA ▸ isUnit_one
  have hmul : B * A⁻¹ * A = B := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAu, mul_one]
  have hdet : (B * A⁻¹).det = 1 := by
    have := congrArg Matrix.det hmul
    rwa [Matrix.det_mul, hA, mul_one, hB] at this
  set C := B * A⁻¹ with hC
  constructor
  · rintro ⟨h, -, hh⟩
    have hbd : ∀ z, h (atAngles 1 z) = atAngles 1 (plane C z) := fun z => by
      have hz : atAngles 1 z ∈ range (framed Z A) := by
        rw [range_framed Z hAu, boundary_eq]
        exact norm_fst_atAngles zero_le_one le_rfl _
      obtain ⟨x, hx⟩ := hz
      rw [← hx, hh]
      induction x using Quot.ind with
      | mk x =>
        have e := atAngles_plane_congr C hx
        rw [← plane_mul, hmul] at e
        exact e
    have hc : C 1 0 = 0 := degree_eq_zero (f := fun w => (coe (h (point (w, 1)))).2)
      (continuous_coe.snd.comp_continuousOn (h.continuous.comp_continuousOn
        (continuousOn_point (by fun_prop) fun w hw => ⟨mem_closedBall_zero_iff.1 hw, by simp⟩)))
      (fun w _ => snd_ne_zero _) fun t => by
        have : point (exp ((t : ℂ) * I), 1) = atAngles 1 (t : ℂ) := by simp [atAngles]
        simp only [this, hbd, coe_atAngles (s := 1) (by norm_num)]
        simp [plane]
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have h11 : C 1 1 = 1 ∨ C 1 1 = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ hdet)
    rw [← hmul]
    refine h11.imp (fun h => ?_) fun h => ?_ <;>
      · funext j
        simp [Matrix.mul_apply, Fin.sum_univ_two, hc, h]
  · intro h
    have hrow : ∀ j, C 1 0 * A 0 j + C 1 1 * A 1 j = B 1 j := fun j => by
      rw [← hmul, Matrix.mul_apply, Fin.sum_univ_two]
    have hA' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two, hA]
    have h0 := hrow 0
    have h1 := hrow 1
    have hact : ∀ (D : Matrix (Fin 2) (Fin 2) ℤ) (g : SolidModel ≃ₜ SolidModel), C = D →
        (∀ z, g (atAngles 1 z) = atAngles 1 (plane D z)) →
          ∀ x, g (framed Z A x) = framed Z B x := by
      rintro _ g rfl hg x
      induction x using Quot.ind with
      | mk x => exact (hg _).trans (by rw [← plane_mul, hmul]; rfl)
    rcases h with h | h
    · rw [h] at h0 h1
      have hc0 : C 1 0 = 0 := by linear_combination A 1 1 * h0 - A 1 0 * h1 - C 1 0 * hA'
      have hc1 : C 1 1 = 1 := by linear_combination A 0 0 * h1 - A 0 1 * h0 + (1 - C 1 1) * hA'
      rw [Matrix.det_fin_two, hc0, hc1] at hdet
      exact ⟨twist (C 0 1), homeomorphPreserves_twist _, hact _ _ (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hc0, hc1]
        linarith) (twist_atAngles _)⟩
    · rw [h] at h0 h1
      simp only [Pi.neg_apply] at h0 h1
      have hc0 : C 1 0 = 0 := by linear_combination A 1 1 * h0 - A 1 0 * h1 - C 1 0 * hA'
      have hc1 : C 1 1 = -1 := by linear_combination A 0 0 * h1 - A 0 1 * h0 - (1 + C 1 1) * hA'
      rw [Matrix.det_fin_two, hc0, hc1] at hdet
      refine ⟨(twist (-C 0 1)).trans reflect,
        (homeomorphPreserves_twist _).trans_of_isInteriorPoint homeomorphPreserves_reflect
          fun y hy => ?_, hact (-!![1, -C 0 1; 0, 1]) _ ?_ fun z => ?_⟩
      · rw [isInteriorPoint_iff] at hy ⊢
        rwa [coe_twist, norm_mul, norm_zpow, norm_snd, one_zpow, mul_one]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [hc0, hc1]
        linarith
      · rw [Homeomorph.trans_apply, twist_atAngles, reflect_atAngles]
        congr 1
        apply Complex.ext
        · simp [plane]
          ring
        · simp [plane]

end BorderedFloer.SolidModel
