/-
Charts about the tops and the bottoms of the holes of a spun disc with a cluster of holes.
-/
import Canon.Lemmas.Kuperberg.FramedZeroChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookFrame
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunRotation

/-!
# Charts about the base points

Near a hole the function of the page is a multiple of a squared distance, so that the 3-manifold is
there a part of a stretched hyperboloid, and its points are given by three of their coordinates.

## Main definitions

* `FurtherProofs.KuperbergHennings.holeVal`: these points, by the coordinates.

## Main results

* `FurtherProofs.KuperbergHennings.isSurfaceChart_point`: charts which straighten the middle
  surface of a spun domain.
* `FurtherProofs.KuperbergHennings.exists_isBaseChart`: at the top and at the bottom of a hole the
  combing of the middle surface has a zero of index `-1`.
-/

open scoped Manifold ContDiff Topology Real
open Module Set Filter Kuperberg Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- A smooth map to `ℝ² × ℝ²` with a differentiable left inverse, whose image lies in a spun domain
and whose last coordinate has the sign of the third coordinate, is a chart which straightens the
middle surface, if it preserves the orientation at the origin. -/
theorem isSurfaceChart_point {f : Plane → ℝ} (h : IsDefining f) {g : Space → Ambient}
    (hg : ContDiff ℝ ∞ g) (hgs : ∀ v, spinFun f (g v) = 0) {τ : Ambient → Space}
    (hτ : ∀ v, DifferentiableAt ℝ τ (g v)) (hinv : ∀ v, τ (g v) = v)
    (h0 : (Manifold.Orientation.euclidean 3).PreservesAt h.orientation
      (fun v => h.point (g v) (hgs v)) 0)
    (hsign : ∀ v, SignType.sign ((g v).2 1) = SignType.sign (v 2)) :
    IsSurfaceChart h.orientation (height h) fun v => h.point (g v) (hgs v) := by
  have hinj : ∀ v, Function.Injective (fderiv ℝ g v) := fun v => by
    have h2 : HasFDerivAt (fun w => τ (g w)) _ v :=
      (hτ v).hasFDerivAt.comp v ((hg.differentiable (by simp)) v).hasFDerivAt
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
    have h1 : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun v => h.point (g v) (hgs v)) v) :=
      fun x y hxy => by
        refine hinj v ?_
        have h2 := valDeriv_mfderiv_of_hasFDerivAt h (hsm.mdifferentiableAt (by simp) (x := v))
          ((hg.differentiable (by simp)) v).hasFDerivAt
        exact (h2 x).symm.trans ((congrArg _ hxy).trans (h2 y))
    let A : Space ≃ₗ[ℝ] Space := LinearEquiv.ofInjectiveEndo
      (mfderiv (𝓡 3) (𝓡 3) (fun v => h.point (g v) (hgs v)) v).toLinearMap h1
    exact ⟨h1, A.surjective⟩
  refine ⟨hsm, fun v w hvw => ?_, fun v => ?_, hsign⟩
  · rw [← hinv v, ← hinv w]
    exact congrArg (fun x => τ (h.val x)) hvw
  · exact h0.of_isPreconnected isPreconnected_univ (fun v _ => (hsm v).of_le (by simp))
      (fun v _ => hbij v) (mem_univ 0) (mem_univ v)

/-- The first coordinate in a turned framing of a tangent vector of the middle surface. -/
theorem gradTurn_spunFrame_symm_apply_zero {f : Plane → ℝ} (h : IsDefining f) (s : h.Carrier → ℝ)
    {x : h.Carrier} (hx : (h.val x).2 1 = 0) {V : TangentSpace (𝓡 3) x} {x' y' u' : ℝ}
    (hV : valDeriv h x V = (!₂[x', y'], !₂[u', 0])) :
    (gradTurn (spunFrame h) (height h) s x).symm V 0 =
      (turnFactor (spunFrame h) (height h) s x ^ 2)⁻¹ *
        ((1 - s x ^ 2 * ∑ i, frameGradient (spunFrame h) (height h) x i ^ 2) *
          ((halfGrad f (h.val x).1 0 * u' - (h.val x).2 0 * x') /
            ∑ i, frameGradient (spunFrame h) (height h) x i ^ 2) - 2 * s x * y') := by
  have h1 : (valDeriv h x V).2 1 = 0 := by rw [hV]; rfl
  rw [gradTurn_symm_apply_zero ((mfderiv_height h x V).trans h1), spunFrame_symm_cross h hx h1,
    spunFrame_symm_apply_zero h hx h1, hV, mul_neg, ← sub_eq_add_neg]
  rfl

variable {n : ℕ}

/-- Twice the factor of the quadratic function near a hole, as a function of the number of holes. -/
def holeFactor (n : ℕ) : ℝ :=
  9 / 25 * (400 * (n + 1)) ^ 2

theorem lt_holeFactor (n : ℕ) : 1 < holeFactor n := by
  have : (0 : ℝ) ≤ n := by positivity
  unfold holeFactor
  nlinarith

/-- The square of the vertical distance from the centre of a hole in the chart. -/
def holeHeightSq (n : ℕ) (w : Space) : ℝ :=
  holeFactor n * (9 + w 1 ^ 2 + w 2 ^ 2) - w 0 ^ 2

theorem holeHeightSq_pos {w : Space} (hw : ‖w‖ < 51 / 50) : 0 < holeHeightSq n w := by
  have h1 := lt_holeFactor n
  have h2 : w 0 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  have h3 : ‖w‖ ^ 2 < 2 := by nlinarith [norm_nonneg w]
  unfold holeHeightSq
  nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]

/-- The chart about the top of the hole `k`, for `ε = 1`, and about its bottom, for `ε = -1`. -/
def holeVal (k : Fin n) (ε : ℝ) (w : Space) : Ambient :=
  (!₂[(shrink n k.val).re + ε * (w 0 / (5 * holeFactor n)),
      ε * (√(holeHeightSq n w) / (5 * holeFactor n))], !₂[w 1 / 5, w 2 / 5])

theorem contDiff_holeHeightSq (n : ℕ) : ContDiff ℝ ∞ (holeHeightSq n) := by
  have h0 : ∀ i, ContDiff ℝ ∞ fun w : Space => w i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul ((contDiff_const.add ((h0 1).pow 2)).add ((h0 2).pow 2))).sub
    ((h0 0).pow 2)

theorem contDiffAt_holeVal (k : Fin n) (ε : ℝ) {w : Space} (hw : ‖w‖ < 51 / 50) :
    ContDiffAt ℝ ∞ (holeVal k ε) w := by
  have h0 : ∀ i, ContDiff ℝ ∞ fun w : Space => w i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  refine ContDiffAt.prodMk (contDiffAt_euclidean.2 fun i => ?_) (contDiffAt_euclidean.2 fun i => ?_)
  · fin_cases i
    · exact (contDiff_const.add (contDiff_const.mul ((h0 0).div_const _))).contDiffAt
    · exact contDiffAt_const.mul (((contDiff_holeHeightSq n).contDiffAt.sqrt
        (holeHeightSq_pos hw).ne').div_const _)
  · fin_cases i
    · exact ((h0 1).div_const _).contDiffAt
    · exact ((h0 2).div_const _).contDiffAt

/-- The derivative of the chart. -/
theorem fderiv_holeVal (k : Fin n) (ε : ℝ) {w : Space} (hw : ‖w‖ < 51 / 50) (a : Space) :
    fderiv ℝ (holeVal k ε) w a = (!₂[ε * (a 0 / (5 * holeFactor n)),
      ε * ((holeFactor n * (w 1 * a 1 + w 2 * a 2) - w 0 * a 0) / √(holeHeightSq n w) /
        (5 * holeFactor n))], !₂[a 1 / 5, a 2 / 5]) := by
  have h1 : HasDerivAt (fun t : ℝ => w + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add w
  have e : w + (0 : ℝ) • a = w := by rw [zero_smul, add_zero]
  have h2 : HasFDerivAt (holeVal k ε) (fderiv ℝ (holeVal k ε) w) (w + (0 : ℝ) • a) := by
    rw [e]
    exact ((contDiffAt_holeVal k ε hw).differentiableAt (by simp)).hasFDerivAt
  refine (h2.comp_hasDerivAt (0 : ℝ) h1).unique ?_
  have h3 : ∀ i, HasDerivAt (fun t : ℝ => (w + t • a) i) (a i) 0 := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => holeHeightSq n (w + t • a))
      (2 * (holeFactor n * (w 1 * a 1 + w 2 * a 2) - w 0 * a 0)) 0 := by
    refine (((((h3 1).pow 2).const_add 9).add ((h3 2).pow 2)).const_mul (holeFactor n)).sub
      ((h3 0).pow 2) |>.congr_deriv ?_
    simp only [e]
    ring
  have h5 := h4.sqrt (by rw [e]; exact (holeHeightSq_pos hw).ne')
  rw [e, mul_div_mul_left _ _ two_ne_zero] at h5
  exact (hasDerivAt_plane ((((h3 0).div_const _).const_mul ε).const_add _)
    ((h5.div_const _).const_mul ε)).prodMk
      (hasDerivAt_plane ((h3 1).div_const _) ((h3 2).div_const _))

/-- The distance of the points of the chart from the centre of the hole. -/
theorem norm_sq_holeVal (k : Fin n) {ε : ℝ} (hε : ε ^ 2 = 1) {w : Space} (hw : ‖w‖ < 51 / 50) :
    ‖toPlane.symm (holeVal k ε w).1 - shrink n k.val‖ ^ 2 =
      (9 + w 1 ^ 2 + w 2 ^ 2) / (25 * holeFactor n) := by
  have h1 := lt_holeFactor n
  have h2 := Real.sq_sqrt (holeHeightSq_pos (n := n) hw).le
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    re_toPlane_symm, im_toPlane_symm, show (shrink n (k.val : ℂ)).im = 0 by simp [im_shrink]]
  have e0 : (holeVal k ε w).1 0 = (shrink n k.val).re + ε * (w 0 / (5 * holeFactor n)) := rfl
  have e1 : (holeVal k ε w).1 1 = ε * (√(holeHeightSq n w) / (5 * holeFactor n)) := rfl
  rw [e0, e1, eq_div_iff (by positivity)]
  have h3 : (ε * (w 0 / (5 * holeFactor n))) ^ 2 + (ε * (√(holeHeightSq n w) /
      (5 * holeFactor n))) ^ 2 = (w 0 ^ 2 + holeHeightSq n w) / (5 * holeFactor n) ^ 2 := by
    rw [mul_pow, mul_pow, hε, div_pow, div_pow, h2]
    ring
  have h4 : w 0 ^ 2 + holeHeightSq n w = holeFactor n * (9 + w 1 ^ 2 + w 2 ^ 2) := by
    rw [holeHeightSq]
    ring
  rw [h4] at h3
  have h5 : holeFactor n ≠ 0 := by positivity
  calc _ = ((ε * (w 0 / (5 * holeFactor n))) ^ 2 + (ε * (√(holeHeightSq n w) /
      (5 * holeFactor n))) ^ 2) * (25 * holeFactor n) := by ring
    _ = _ := by
      rw [h3]
      field_simp
      ring

/-- The points of the chart are near the hole. -/
theorem norm_expand_holeVal_lt (k : Fin n) {ε : ℝ} (hε : ε ^ 2 = 1) {w : Space}
    (hw : ‖w‖ < 51 / 50) : ‖expand n (toPlane.symm (holeVal k ε w).1) - k.val‖ < 3 / 50 := by
  have h1 := norm_sq_holeVal k hε hw
  have h2 : w 1 ^ 2 + w 2 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w 0)]
  have h3 : ‖w‖ ^ 2 < 2 := by nlinarith [norm_nonneg w]
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [norm_expand_sub_slot, mul_pow, h1, holeFactor]
  have h4 : (0 : ℝ) < n + 1 := by positivity
  have h5 : (20 * ((n : ℝ) + 1)) ^ 2 * ((9 + w 1 ^ 2 + w 2 ^ 2) /
      (25 * (9 / 25 * (400 * ((n : ℝ) + 1)) ^ 2))) = (9 + w 1 ^ 2 + w 2 ^ 2) / 3600 := by
    field_simp
    ring
  rw [h5]
  linarith

/-- The points of the chart lie in the spun domain. -/
theorem spinFun_holeVal (k : Fin n) {ε : ℝ} (hε : ε ^ 2 = 1) {w : Space} (hw : ‖w‖ < 51 / 50) :
    spinFun (fun p => discFun n (toPlane.symm p)) (holeVal k ε w) = 0 := by
  have h1 := lt_holeFactor n
  have h2 : ‖(holeVal k ε w).2‖ ^ 2 = (w 1 ^ 2 + w 2 ^ 2) / 25 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, holeVal]
    simp
    ring
  rw [spinFun, discFun_of_hole (norm_expand_holeVal_lt k hε hw).le, mul_pow,
    norm_sq_holeVal k hε hw, h2]
  have h3 : 9 / 25 * ((400 * ((n : ℝ) + 1)) ^ 2 *
      ((9 + w 1 ^ 2 + w 2 ^ 2) / (25 * holeFactor n))) = (9 + w 1 ^ 2 + w 2 ^ 2) / 25 := by
    rw [holeFactor]
    have h4 : (0 : ℝ) < n + 1 := by positivity
    field_simp
  linarith

/-- Near the top and the bottom of a hole the framing is turned in opposite directions. -/
theorem mul_turnFun_holeVal_neg (k : Fin n) {ε : ℝ} (hε : ε ^ 2 = 1) {w : Space}
    (hw : ‖w‖ < 51 / 50) : ε * turnFun n (toPlane.symm (holeVal k ε w).1) < 0 := by
  have hC := lt_holeFactor n
  have h1 := norm_expand_holeVal_lt k hε hw
  have h2 : 0 < ∑ j : Fin n, max 0 (3 - 800 *
      ‖expand n (toPlane.symm (holeVal k ε w).1) - j.val‖ ^ 2) := by
    refine Finset.sum_pos' (fun j _ => le_max_left _ _)
      ⟨k, Finset.mem_univ k, lt_max_of_lt_right ?_⟩
    nlinarith [norm_nonneg (expand n (toPlane.symm (holeVal k ε w).1) - k.val)]
  have h3 : (toPlane.symm (holeVal k ε w).1).im =
      ε * (√(holeHeightSq n w) / (5 * holeFactor n)) := im_toPlane_symm _
  have h4 := Real.sqrt_pos.2 (holeHeightSq_pos (n := n) hw)
  rw [turnFun, h3]
  have h5 : 0 < ε ^ 2 * (25 / 9) * (√(holeHeightSq n w) / (5 * holeFactor n)) *
      ∑ j : Fin n, max 0 (3 - 800 * ‖expand n (toPlane.symm (holeVal k ε w).1) - j.val‖ ^ 2) := by
    rw [hε]
    positivity
  linarith

/-- Stretching a plane vector changes its angles by less than a quarter turn. -/
theorem isAngle_stretch {P Q a k : ℝ} (hk : 0 < k) (h : IsAngle P Q a) :
    IsAngle (k * P) Q (a + Real.arctan ((1 - k) * (Real.sin (2 * π * a) * Real.cos (2 * π * a)) /
      (k * Real.cos (2 * π * a) ^ 2 + Real.sin (2 * π * a) ^ 2)) / (2 * π)) := by
  obtain ⟨ρ, hρ, hP, hQ⟩ := h.exists_pos_mul
  have h1 : 0 < k * Real.cos (2 * π * a) ^ 2 + Real.sin (2 * π * a) ^ 2 := by
    by_cases h2 : Real.sin (2 * π * a) = 0
    · have h3 := Real.sin_sq_add_cos_sq (2 * π * a)
      rw [h2] at h3 ⊢
      nlinarith
    · positivity
  have h2 := isAngle_add_arctan_div (x := k * P) (y := Q) (α := a) (by
    rw [hP, hQ]
    nlinarith [mul_pos hρ h1])
  convert h2 using 4
  rw [hP, hQ]
  rw [← mul_div_mul_left _ _ hρ.ne']
  congr 1 <;> ring

/-- A closed curve of plane vectors `-(η + i δ) e^{-is}` with `η > 0`, stretched along the first
axis, turns once in the negative direction. -/
theorem exists_angle_stretch {η δ : ℝ → ℝ} (hη : Continuous η) (hδ : Continuous δ)
    (hη0 : ∀ s, 0 < η s) (hηp : Function.Periodic η (2 * π)) (hδp : Function.Periodic δ (2 * π))
    {k : ℝ} (hk : 0 < k) : ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s - 1) ∧
      ∀ s, IsAngle (k * -(η s * Real.cos s + δ s * Real.sin s))
        (η s * Real.sin s - δ s * Real.cos s) (a s) := by
  let a₀ : ℝ → ℝ := fun s => Complex.arg ⟨η s, δ s⟩ / (2 * π) + -s / (2 * π) + 1 / 2
  have h1 : Continuous a₀ := by
    have h2 : Continuous fun s => (⟨η s, δ s⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (hη.prodMk hδ)
    have h3 : Continuous fun s => Complex.arg ⟨η s, δ s⟩ := continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (Or.inl (hη0 s))).comp h2.continuousAt
    fun_prop
  have hp : ∀ s, a₀ (s + 2 * π) = a₀ s - 1 := fun s => by
    simp only [a₀, hηp s, hδp s]
    field_simp
    ring
  have h2 : ∀ s, 0 < k * Real.cos (2 * π * a₀ s) ^ 2 + Real.sin (2 * π * a₀ s) ^ 2 := fun s => by
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * a₀ s), mul_pos hk hk,
      sq_nonneg (Real.sin (2 * π * a₀ s)), sq_nonneg (Real.cos (2 * π * a₀ s))]
  refine ⟨_, ?_, fun s => ?_, fun s => isAngle_stretch hk (a := a₀ s) ?_⟩
  · exact h1.add ((Real.continuous_arctan.comp (Continuous.div (by fun_prop) (by fun_prop)
      fun s => (h2 s).ne')).div_const _)
  · have e : 2 * π * (a₀ s - 1) = 2 * π * a₀ s - 2 * π := by ring
    simp only [hp, e, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
    ring
  · have h3 := ((isAngle_arg (x := η s) (y := δ s) (Or.inl (hη0 s).ne')).rotate (-s)).neg_neg
    rw [Real.cos_neg, Real.sin_neg] at h3
    convert h3 using 1 <;> ring

/-- **At the top and at the bottom of a hole** the combing of the middle surface has a zero of index
`-1`. -/
theorem exists_isBaseChart (k : Fin n) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ χ, IsBaseChart (isDefining_discFun n).orientation (bookFrame n)
        (height (isDefining_discFun n)) χ ∧
      (isDefining_discFun n).val (χ 0) =
        (!₂[(shrink n k.val).re, ε / (400 * (n + 1))], 0) ∧
      ∀ v, ‖expand n (toPlane.symm ((isDefining_discFun n).val (χ v)).1) - k.val‖ < 3 / 50 := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hC := lt_holeFactor n
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψc, hψr⟩ := Manifold.exists_radialSqueeze (E := Space)
    (b := 51 / 50) (c := 101 / 100) (by norm_num) (by norm_num)
  let h := isDefining_discFun n
  let g : Space → Ambient := fun v => holeVal k ε (ψ v)
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun v =>
    (contDiffAt_holeVal k ε (hψb v)).comp v hψ.contDiffAt
  have hgs : ∀ v, spinFun (fun p => discFun n (toPlane.symm p)) (g v) = 0 := fun v =>
    spinFun_holeVal k hε2 (hψb v)
  let e : Ambient → Space := fun q =>
    !₂[5 * holeFactor n * ε * (q.1 0 - (shrink n k.val).re), 5 * q.2 0, 5 * q.2 1]
  have he : ContDiff ℝ ∞ e := by
    have h1 : ∀ i, ContDiff ℝ ∞ fun q : Ambient => q.1 i := fun i =>
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have h2 : ∀ i, ContDiff ℝ ∞ fun q : Ambient => q.2 i := fun i =>
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul ((h1 0).sub contDiff_const)
    · exact contDiff_const.mul (h2 0)
    · exact contDiff_const.mul (h2 1)
  have heg : ∀ w, e (holeVal k ε w) = w := fun w => by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp [e, holeVal]
      field_simp
      rw [hε2, one_mul]
    · simp [e, holeVal]
      ring
    · simp [e, holeVal]
      ring
  have hball : ∀ v, ‖v‖ ≤ 101 / 100 → g v = holeVal k ε v := fun v hv => by
    simp only [g, hψc v hv]
  have hfd : ∀ v : Space, ‖v‖ < 101 / 100 →
      fderiv ℝ g v = fderiv ℝ (holeVal k ε) v := fun v hv => by
    have h1 : g =ᶠ[𝓝 v] holeVal k ε := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with u hu
      exact hball u (le_of_lt hu)
    exact h1.fderiv_eq
  have hg0 : g 0 = (!₂[(shrink n k.val).re, ε / (400 * (n + 1))], 0) := by
    rw [hball 0 (by norm_num)]
    have h1 : √(holeHeightSq n 0) = 9 / 5 * (400 * (n + 1)) := by
      rw [holeHeightSq, holeFactor, show (9 / 25 * (400 * ((n : ℝ) + 1)) ^ 2 *
        (9 + (0 : Space) 1 ^ 2 + (0 : Space) 2 ^ 2) - (0 : Space) 0 ^ 2) =
          (9 / 5 * (400 * (n + 1))) ^ 2 by simp; ring]
      exact Real.sqrt_sq (by positivity)
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
    · simp [holeVal]
    · have h2 : (0 : ℝ) < n + 1 := by positivity
      simp only [holeVal, h1, holeFactor]
      simp
      field_simp
      norm_num
    · simp [holeVal]
    · simp [holeVal]
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v => h.point (g v) (hgs v) :=
    h.contMDiff_of_comp_val hg.contMDiff
  have hS : IsSurfaceChart h.orientation (height h) fun v => h.point (g v) (hgs v) := by
    refine isSurfaceChart_point h hg hgs (τ := fun q => σ (e q)) (fun v => ?_) (fun v => ?_) ?_
      fun v => ?_
    · refine DifferentiableAt.comp (g := σ) (g v) ?_ (he.differentiable (by simp) _)
      simp only [g, heg]
      exact (hσ.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (hψb v)))).differentiableAt (by simp)
    · simp only [g, heg, hσψ]
    · have h1 := halfGrad_discFun_of_hole (p := (g 0).1) (norm_expand_holeVal_lt k hε2 (hψb 0))
      have h2 : h.normal (h.point (g 0) (hgs 0)) =
          (!₂[0, -(2 * holeFactor n * (ε / (400 * (n + 1))))], 0) := by
        rw [normal_eq, h.val_point, h1.1, h1.2, hg0]
        refine Prod.ext (PiLp.ext fun i => ?_) rfl
        fin_cases i
        · simp
        · simp [holeFactor]
          ring
      refine preservesAt_euclidean h (hsm.mdifferentiableAt (by simp))
        (w := ![(!₂[0, -(2 * holeFactor n * (ε / (400 * (n + 1))))], 0),
          (!₂[ε / (5 * holeFactor n), 0], !₂[0, 0]), (!₂[0, 0], !₂[1 / 5, 0]),
          (!₂[0, 0], !₂[0, 1 / 5])]) h2.symm
        (fun i => ?_) ?_
      · change _ = fderiv ℝ g 0 _
        rw [hfd 0 (by norm_num), fderiv_holeVal k ε (by norm_num)]
        fin_cases i <;> simp [div_eq_mul_inv]
      · have h3 : (0 : ℝ) < n + 1 := by positivity
        refine lt_of_lt_of_eq (b := ε ^ 2 * (1 / (5 * holeFactor n) *
          (2 * holeFactor n * (1 / (400 * (n + 1))) * (1 / 25)))) (by rw [hε2]; positivity) ?_
        simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
        field_simp
        ring
    · obtain ⟨r, hr, h1⟩ := hψr v
      have h2 : (g v).2 1 = r / 5 * v 2 := by
        simp [g, holeVal, h1]
        ring
      rw [h2, sign_mul, sign_pos (by positivity), one_mul]
  refine ⟨fun v => h.point (g v) (hgs v), ⟨hS, ?_, ?_⟩, hg0,
    fun v => norm_expand_holeVal_lt k hε2 (hψb v)⟩
  · intro v hv hz
    have hz' := (isCombingZero_gradTurn_iff _ _ _ _).1 hz
    rw [IsCombingZero, frameGradient_spunFrame] at hz'
    have hv1 : ‖v‖ < 51 / 50 := hv.2.trans_lt (by norm_num)
    have h1 := (halfGrad_discFun_of_hole (norm_expand_holeVal_lt k hε2 hv1)).1
    have h2 : h.val (h.point (g v) (hgs v)) = holeVal k ε v := hball v (hv.2.trans (by norm_num))
    rw [h2] at hz'
    have h3 : halfGrad (fun p => discFun n (toPlane.symm p)) (holeVal k ε v).1 0 = 0 :=
      neg_eq_zero.1 hz'.1
    rw [h1] at h3
    have h4 : v 0 = 0 := by
      have h5 : (holeVal k ε v).1 0 - (shrink n k.val).re = ε * (v 0 / (5 * holeFactor n)) :=
        add_sub_cancel_left _ _
      rw [h5] at h3
      have h6 : (0 : ℝ) < n + 1 := by positivity
      have h7 : ε ≠ 0 := fun h0 => by simp [h0] at hε2
      have h8 : holeFactor n ≠ 0 := by positivity
      simpa [h6.ne', h7, h8] using h3
    have h5 : v 1 = 0 := by
      have h6 : v 1 / 5 = 0 := hz'.2
      linarith
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact h4
    · exact h5
    · exact hv.1
  · let w : ℝ → Space := fun s => !₂[Real.cos s, Real.sin s, 0]
    have hw : ∀ s, ‖w s‖ = 1 := fun s => by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [w]
    have hwc : Continuous w := by
      refine (contDiff_euclidean (n := 0).2 fun i => ?_).continuous
      fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
      · exact contDiff_const
    let χ : Space → h.Carrier := fun v => h.point (g v) (hgs v)
    have hχ : Continuous fun s => χ (w s) := hsm.continuous.comp hwc
    let S : ℝ → ℝ := fun s => turnFun n (toPlane.symm (h.val (χ (w s))).1)
    let m : ℝ → ℝ := fun s => ∑ i, frameGradient (spunFrame h) (height h) (χ (w s)) i ^ 2
    let T : ℝ → ℝ := fun s => √(holeHeightSq n (w s))
    let δ : ℝ → ℝ := fun s => ε * (1 - S s ^ 2 * m s) / (25 * m s)
    let η : ℝ → ℝ := fun s => -(2 * (ε * S s)) / (5 * T s)
    have hval : ∀ s, h.val (χ (w s)) = holeVal k ε (w s) := fun s =>
      hball _ (by rw [hw]; norm_num)
    have hlev : ∀ s, (h.val (χ (w s))).2 1 = 0 := fun s => by
      rw [hval]
      simp [holeVal, w]
    have hm0 : ∀ s, 0 < m s := fun s => by
      simp only [m]
      rw [sum_frameGradient_eq_spunNormSq h (hlev s)]
      exact spunNormSq_pos h _
    have hT0 : ∀ s, 0 < T s := fun s =>
      Real.sqrt_pos.2 (holeHeightSq_pos (by rw [hw]; norm_num))
    have hη0 : ∀ s, 0 < η s := fun s => by
      have h1 := mul_turnFun_holeVal_neg k hε2 (w := w s) (by rw [hw]; norm_num)
      rw [← hval] at h1
      exact div_pos (by simp only [S]; linarith) (by linarith [hT0 s])
    have hSc : Continuous S := (continuous_turnFun_val n).comp hχ
    have hmc : Continuous m := continuous_finsetSum _ fun i _ =>
      ((continuous_frameGradient_spunFrame h i).comp hχ).pow 2
    have hTc : Continuous T := ((contDiff_holeHeightSq n).continuous.comp hwc).sqrt
    have hδc : Continuous δ := (continuous_const.mul (continuous_const.sub
      ((hSc.pow 2).mul hmc))).div (continuous_const.mul hmc) fun s => by linarith [hm0 s]
    have hηc : Continuous η := (continuous_const.mul (continuous_const.mul hSc)).neg.div
      (continuous_const.mul hTc) fun s => by linarith [hT0 s]
    have hwp : ∀ s, w (s + 2 * π) = w s := fun s => by
      simp only [w, Real.cos_add_two_pi, Real.sin_add_two_pi]
    obtain ⟨a, hac, hap, ha⟩ := exists_angle_stretch hηc hδc hη0
      (fun s => by simp only [η, S, T, hwp]) (fun s => by simp only [δ, S, m, hwp])
      (inv_pos.2 (zero_lt_one.trans hC))
    refine ⟨a, hac, fun s => by rw [hap]; push_cast; ring, fun s => ?_⟩
    have hws : ‖w s‖ < 51 / 50 := by rw [hw]; norm_num
    have hV : ∀ b : Space, valDeriv h (χ (w s)) (mfderiv (𝓡 3) (𝓡 3) χ (w s) b) =
        fderiv ℝ (holeVal k ε) (w s) b := fun b => by
      rw [← hfd _ (by rw [hw]; norm_num)]
      exact valDeriv_mfderiv_of_hasFDerivAt h (hsm.mdifferentiableAt (by simp))
        ((hg.differentiable (by simp)) _).hasFDerivAt b
    have hA : halfGrad (fun p => discFun n (toPlane.symm p)) (h.val (χ (w s))).1 0 =
        -(ε * Real.cos s / 5) := by
      rw [hval, (halfGrad_discFun_of_hole (norm_expand_holeVal_lt k hε2 hws)).1]
      have h1 : (holeVal k ε (w s)).1 0 - (shrink n k.val).re =
          ε * (Real.cos s / (5 * holeFactor n)) := add_sub_cancel_left _ _
      rw [h1, ← holeFactor]
      field_simp
    have hu : (h.val (χ (w s))).2 0 = Real.sin s / 5 := by
      rw [hval]
      rfl
    have h0 := gradTurn_spunFrame_symm_apply_zero h
      (fun x => turnFun n (toPlane.symm (h.val x).1)) (hlev s)
      (V := mfderiv (𝓡 3) (𝓡 3) χ (w s) (EuclideanSpace.single 0 1))
      (x' := ε / (5 * holeFactor n)) (y' := -(ε * Real.cos s) / (5 * holeFactor n * T s)) (u' := 0)
      ((hV _).trans (by
        rw [fderiv_holeVal k ε hws]
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
        · simp [div_eq_mul_inv]
        · simp [w, T]
          ring
        · simp
        · simp))
    have h1 := gradTurn_spunFrame_symm_apply_zero h
      (fun x => turnFun n (toPlane.symm (h.val x).1)) (hlev s)
      (V := mfderiv (𝓡 3) (𝓡 3) χ (w s) (EuclideanSpace.single 1 1))
      (x' := 0) (y' := ε * Real.sin s / (5 * T s)) (u' := 1 / 5)
      ((hV _).trans (by
        rw [fderiv_holeVal k ε hws]
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
        · simp
        · simp [w, T]
          field_simp
        · simp
        · simp))
    rw [hA, hu] at h0 h1
    convert isAngle_mul (inv_pos.2 (pow_pos (turnFactor_pos (spunFrame h) (height h)
      (fun x => turnFun n (toPlane.symm (h.val x).1)) (χ (w s))) 2)) (ha s) using 1
    · refine h0.trans (congrArg _ ?_)
      change (1 - S s ^ 2 * m s) * ((-(ε * Real.cos s / 5) * 0 - Real.sin s / 5 *
        (ε / (5 * holeFactor n))) / m s) - 2 * S s * (-(ε * Real.cos s) /
          (5 * holeFactor n * T s)) = _
      simp only [η, δ]
      have := (hm0 s).ne'
      have := (hT0 s).ne'
      field_simp
      ring
    · refine h1.trans (congrArg _ ?_)
      change (1 - S s ^ 2 * m s) * ((-(ε * Real.cos s / 5) * (1 / 5) - Real.sin s / 5 * 0) / m s) -
        2 * S s * (ε * Real.sin s / (5 * T s)) = _
      simp only [η, δ]
      have := (hm0 s).ne'
      have := (hT0 s).ne'
      field_simp
      ring

end FurtherProofs.KuperbergHennings
