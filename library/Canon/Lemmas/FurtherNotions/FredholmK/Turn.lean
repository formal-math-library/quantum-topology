import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Turning a Hilbert space to a frame

A finite family of vectors of a Hilbert space gives a map from coordinates. Weighted by the sine and
the cosine of an angle, it joins the projection of a sum to the one summand to a map from the other.

## Main definitions

* `FurtherNotions.comb`: the combinations of the vectors of a family.
* `FurtherNotions.turnMap`: the turned map.

## Main results

* `FurtherNotions.norm_sq_le_compress`: an operator moved along a contraction that captures it is
  bounded below.
-/

noncomputable section

open scoped InnerProductSpace InnerProduct

namespace FurtherNotions

variable {n E F : Type*} [Fintype n] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The combinations of the vectors of a family. -/
def comb (u : n → E) : EuclideanSpace ℂ n →L[ℂ] E := ∑ j, (EuclideanSpace.proj j).smulRight (u j)

omit [CompleteSpace E] in
lemma comb_apply (u : n → E) (z : EuclideanSpace ℂ n) : comb u z = ∑ j, z j • u j := by
  simp [comb]

omit [CompleteSpace E] in
lemma continuous_comb : Continuous (comb : (n → E) → (EuclideanSpace ℂ n →L[ℂ] E)) :=
  continuous_finsetSum _ fun j _ => (ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ n) E
    (EuclideanSpace.proj j)).continuous.comp (continuous_apply j)

lemma adjoint_comb_apply (u : n → E) (w : E) (j : n) : (((comb u)†) w) j = ⟪u j, w⟫_ℂ := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (comb u) (EuclideanSpace.single j 1) w
  simpa [comb_apply, EuclideanSpace.inner_single_left] using h

/-- The projection to the first summand and the combinations of vectors with coefficients in the
second, weighted by the cosine and the sine of an angle. -/
def turnMap (u : n → E) (θ : ℝ) : WithLp 2 (E × EuclideanSpace ℂ n) →L[ℂ] E :=
  (Real.cos θ : ℂ) • WithLp.fstL 2 ℂ E (EuclideanSpace ℂ n) +
    (Real.sin θ : ℂ) • (comb u).comp (WithLp.sndL 2 ℂ E (EuclideanSpace ℂ n))

omit [CompleteSpace E] in
lemma turnMap_apply (u : n → E) (θ : ℝ) (z : WithLp 2 (E × EuclideanSpace ℂ n)) :
    turnMap u θ z = (Real.cos θ : ℂ) • z.fst + (Real.sin θ : ℂ) • comb u z.snd := rfl

lemma adjoint_turnMap_apply (u : n → E) (θ : ℝ) (w : E) : ((turnMap u θ)†) w =
    WithLp.toLp 2 ((Real.cos θ : ℂ) • w, (Real.sin θ : ℂ) • ((comb u)†) w) := by
  refine ext_inner_right ℂ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, turnMap_apply, WithLp.prod_inner_apply,
    inner_add_right, inner_smul_right, inner_smul_right]
  simp only [inner_smul_left, Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [CompleteSpace E] in
lemma continuous_turnMap {X : Type*} [TopologicalSpace X] {u : X → n → E} {θ : X → ℝ}
    (hu : Continuous u) (hθ : Continuous θ) : Continuous fun x => turnMap (u x) (θ x) := by
  have := continuous_comb.comp hu
  unfold turnMap
  fun_prop

/-- The squared norm after the adjoint. -/
lemma norm_adjoint_turnMap_sq (u : n → E) (θ : ℝ) (w : E) : ‖((turnMap u θ)†) w‖ ^ 2 =
    Real.cos θ ^ 2 * ‖w‖ ^ 2 + Real.sin θ ^ 2 * ∑ j, ‖⟪u j, w⟫_ℂ‖ ^ 2 := by
  rw [adjoint_turnMap_apply, WithLp.prod_norm_sq_eq_of_L2]
  show ‖(Real.cos θ : ℂ) • w‖ ^ 2 + ‖(Real.sin θ : ℂ) • ((comb u)†) w‖ ^ 2 = _
  rw [norm_smul, norm_smul, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
  simp only [adjoint_comb_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The sum of an isometric operator and one that is moved along a contraction which captures it
is bounded below.** -/
lemma norm_sq_le_compress {Γ : E →L[ℂ] E} {W : E →L[ℂ] F} {k : F →L[ℂ] F} (hΓ : ∀ z, ‖Γ z‖ = ‖z‖)
    (hW : ∀ w, ‖(W†) w‖ ≤ ‖w‖) (hk : ∀ w, ‖k w‖ ^ 2 ≤ ‖(W†) (k w)‖ ^ 2 + 1 / 2 * ‖w‖ ^ 2)
    (h : ∀ z, 2 * (⟪W (Γ z), k (W z)⟫_ℂ).re = -‖k (W z)‖ ^ 2) (z : E) :
    ‖z‖ ^ 2 ≤ 2 * ‖Γ z + (W†) (k (W z))‖ ^ 2 := by
  have h₁ := norm_add_sq (𝕜 := ℂ) (Γ z) ((W†) (k (W z)))
  rw [ContinuousLinearMap.adjoint_inner_right, hΓ] at h₁
  have h₂ : ‖W z‖ ≤ ‖z‖ := by
    have hn : ‖W‖ ≤ 1 := by
      rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint W]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using hW w
    simpa using W.le_of_opNorm_le hn z
  have h₃ := hk (W z)
  have h₄ : RCLike.re ⟪W (Γ z), k (W z)⟫_ℂ = (⟪W (Γ z), k (W z)⟫_ℂ).re := rfl
  have h₅ := h z
  rw [h₁, h₄]
  nlinarith [norm_nonneg (W z)]

end FurtherNotions

end
