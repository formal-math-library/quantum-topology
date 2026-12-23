/-
One-parameter loops in groups of matrices: sums, and the loop of an sl₂-triple.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.JonesRep.LieClosure
import Canon.Lemmas.Lie.MatrixGroup.ExpDerivative
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homotopy.Path

/-!
# One-parameter loops

The one-parameter loop of a sum of commuting elements is the pointwise product of the loops, so
sums of elements with null-homotopic loops have such loops.  For an `sl₂`-triple the loop
`t ↦ exp (2 π t J)`, with `J = i h`, is the product `exp (π t J) * exp (π t J)`; turning the
second factor to `-J` through the elements `cos θ J + sin θ (e - f)`, all of whose exponentials
at `π` are the same, contracts it.

## Main definitions

* `Gauge.HasNullLoop G X`: the loop `t ↦ exp (t X)` lies in `G` and is null-homotopic in it.

## Main results

* `Gauge.HasNullLoop.zero`, `Gauge.HasNullLoop.add`, `Gauge.HasNullLoop.zsmul`
* `Gauge.hasNullLoop_sl2`
-/

open NormedSpace Topology Set
open scoped Matrix.Norms.L2Operator unitInterval

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}

/-- An eigenvector of `ad X` is rescaled by conjugation with `exp X`. -/
theorem exp_mul_of_mul_eq {X Y : Matrix n n ℂ} {a : ℂ} (h : X * Y = Y * (X + a • 1)) :
    exp X * Y = Complex.exp a • (Y * exp X) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have h' : SemiconjBy Y (X + a • 1) X := h.symm
  have h1 : exp X * Y = Y * exp (X + a • 1) :=
    ((exp_series_hasSum_exp' (𝕂 := ℂ) X).mul_right Y).unique
      (((exp_series_hasSum_exp' (𝕂 := ℂ) (X + a • 1)).mul_left Y).congr_fun fun i => by
        rw [smul_mul_assoc, mul_smul_comm, (h'.pow_right i).eq])
  have h2 := algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) a
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] at h2
  rw [h1, exp_add_of_commute ((Commute.one_right X).smul_right a), ← h2, mul_smul_comm, mul_one,
    mul_smul_comm]

/-- The loop `t ↦ exp (t X)` lies in `G` and can be contracted in it, with its ends fixed. -/
def HasNullLoop (G : Submonoid (Matrix n n ℂ)) (X : Matrix n n ℂ) : Prop :=
  ∃ H : I × I → G, Continuous H ∧ (∀ t, (H (0, t) : Matrix n n ℂ) = exp ((t : ℝ) • X)) ∧
    (∀ t, H (1, t) = 1) ∧ ∀ s, H (s, 0) = 1 ∧ H (s, 1) = 1

namespace HasNullLoop

/-- The constant loop is null. -/
theorem zero : HasNullLoop G 0 :=
  ⟨fun _ => 1, continuous_const, fun t => by simp, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Sums of commuting elements. -/
theorem add {X Y : Matrix n n ℂ} (hX : HasNullLoop G X) (hY : HasNullLoop G Y)
    (hc : Commute X Y) : HasNullLoop G (X + Y) := by
  obtain ⟨H, hH, hH0, hH1, hHe⟩ := hX
  obtain ⟨K, hK, hK0, hK1, hKe⟩ := hY
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  refine ⟨fun p => H p * K p, hH.mul hK, fun t => ?_, fun t => ?_, fun s => ?_⟩
  · show (H (0, t) : Matrix n n ℂ) * K (0, t) = _
    rw [hH0, hK0, smul_add, exp_add_of_commute ((hc.smul_left _).smul_right _)]
  · show H (1, t) * K (1, t) = 1
    rw [hH1, hK1, one_mul]
  · exact ⟨show H (s, 0) * K (s, 0) = 1 by rw [(hHe s).1, (hKe s).1, one_mul],
      show H (s, 1) * K (s, 1) = 1 by rw [(hHe s).2, (hKe s).2, one_mul]⟩

/-- The inverse loop, in a group of determinant `1`. -/
theorem neg {X : Matrix n n ℂ} (hX : HasNullLoop G X) (hdet : ∀ g ∈ G, g.det = 1)
    (hadj : ∀ g ∈ G, g.adjugate ∈ G) : HasNullLoop G (-X) := by
  obtain ⟨H, hH, hH0, hH1, hHe⟩ := hX
  refine ⟨fun p => ⟨(H p : Matrix n n ℂ).adjugate, hadj _ (H p).2⟩,
    ((continuous_subtype_val.comp hH).matrix_adjugate).subtype_mk _, fun t => ?_, fun t => ?_,
    fun s => ?_⟩
  · show (H (0, t) : Matrix n n ℂ).adjugate = _
    have h1 : (H (0, t) : Matrix n n ℂ).adjugate * (H (0, t) : Matrix n n ℂ) = 1 := by
      rw [Matrix.adjugate_mul, hdet _ (H (0, t)).2, one_smul]
    rw [hH0] at h1 ⊢
    exact left_inv_eq_right_inv h1 (by rw [smul_neg, exp_mul_exp_neg])
  · exact Subtype.ext (by simp [hH1])
  · exact ⟨Subtype.ext (by simp [(hHe s).1]), Subtype.ext (by simp [(hHe s).2])⟩

/-- Integer multiples. -/
theorem zsmul {X : Matrix n n ℂ} (hX : HasNullLoop G X) (hdet : ∀ g ∈ G, g.det = 1)
    (hadj : ∀ g ∈ G, g.adjugate ∈ G) (m : ℤ) : HasNullLoop G (m • X) := by
  induction m using Int.induction_on with
  | zero => simpa using zero
  | succ m ih =>
    rw [add_smul, one_smul]
    exact ih.add hX ((Commute.refl X).smul_left _)
  | pred m ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact ih.add (hX.neg hdet hadj) ((Commute.refl X).smul_left _).neg_right

end HasNullLoop

/-- **The loop of an `sl₂`-triple is null.**  For `J = i h`, `U = e - f`, `W = i (e + f) / 2` in
the Lie algebra of `G`, with the bracket relations of these elements and `exp (2 π J) = 1`. -/
theorem hasNullLoop_sl2 {J U W : Matrix n n ℂ} (hJ : J ∈ lieAlgebra G)
    (hW : W ∈ lieAlgebra G) (h1 : W * J - J * W = U)
    (h2 : W * U - U * W = -J) (hcomm : Commute (exp (Real.pi • J)) W)
    (hper : exp ((2 * Real.pi) • J) = 1) : HasNullLoop G ((2 * Real.pi) • J) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let Jθ : ℝ → Matrix n n ℂ := fun θ => Real.cos θ • J + Real.sin θ • U
  have hJθ : ∀ θ, exp (θ • W) * J * exp ((-θ) • W) = Jθ θ := fun θ => by
    set f : ℝ → Matrix n n ℂ := fun u => exp ((-u) • W) * Jθ u * exp (u • W) with hf
    have hfd : ∀ u, HasDerivAt f 0 u := fun u => by
      have d1 : HasDerivAt (fun u : ℝ => exp ((-u) • W)) (exp (u • -W) * -W) u := by
        simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-W) u
      have d2 : HasDerivAt Jθ ((-Real.sin u) • J + Real.cos u • U) u :=
        ((Real.hasDerivAt_cos u).smul_const J).add ((Real.hasDerivAt_sin u).smul_const U)
      refine ((d1.mul d2).mul (hasDerivAt_exp_smul_const' W u)).congr_deriv ?_
      have h3 : W * Jθ u - Jθ u * W = (-Real.sin u) • J + Real.cos u • U := by
        simp only [Jθ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        rw [show Real.cos u • (W * J) + Real.sin u • (W * U) -
          (Real.cos u • (J * W) + Real.sin u • (U * W)) =
          Real.cos u • (W * J - J * W) + Real.sin u • (W * U - U * W) by module, h1, h2]
        module
      rw [← h3]
      simp only [Pi.mul_apply, smul_neg, neg_smul]
      noncomm_ring
    have h := is_const_of_deriv_eq_zero (fun u => (hfd u).differentiableAt)
      (fun u => (hfd u).deriv) θ 0
    simp only [hf, zero_smul, neg_zero, exp_zero, one_mul, mul_one] at h
    rw [show Jθ 0 = J by simp [Jθ]] at h
    rw [← h]
    simp [mul_assoc, ← mul_assoc (exp (θ • W)), exp_mul_exp_neg, neg_smul]
  have hexp : ∀ θ t : ℝ, exp (t • Jθ θ) = exp (θ • W) * exp (t • J) * exp ((-θ) • W) := fun θ t => by
    let u : (Matrix n n ℂ)ˣ := ⟨exp (θ • W), exp ((-θ) • W),
      by rw [neg_smul, exp_mul_exp_neg], by rw [neg_smul, exp_neg_mul_exp]⟩
    rw [← hJθ, show t • (exp (θ • W) * J * exp ((-θ) • W)) =
      exp (θ • W) * (t • J) * exp ((-θ) • W) by rw [mul_smul_comm, smul_mul_assoc]]
    exact exp_units_conj u (t • J)
  have hmem : ∀ θ t : ℝ, exp (t • Jθ θ) ∈ G := fun θ t => by
    rw [hexp]
    exact mul_mem (mul_mem (hW θ) (hJ t)) (hW (-θ))
  let H : I × I → G := fun p => ⟨exp (((p.2 : ℝ) * Real.pi) • J) *
    exp (((p.2 : ℝ) * Real.pi) • Jθ ((p.1 : ℝ) * Real.pi)), mul_mem (hJ _) (hmem _ _)⟩
  have hdouble : ∀ t : ℝ, exp (t • J) * exp (t • J) = exp ((2 * t) • J) := fun t => by
    rw [← exp_add_of_commute (Commute.refl _), ← add_smul, two_mul]
  refine ⟨H, ?_, fun t => ?_, fun t => ?_, fun s => ⟨?_, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    have hJθc : Continuous Jθ := by fun_prop
    fun_prop
  · show exp _ * exp _ = _
    simp only [Set.Icc.coe_zero, zero_mul]
    rw [show Jθ 0 = J by simp [Jθ], hdouble, smul_smul]
    ring_nf
  · refine Subtype.ext ?_
    show exp _ * exp _ = 1
    simp only [Set.Icc.coe_one, one_mul]
    rw [show Jθ Real.pi = -J by simp [Jθ], smul_neg, exp_mul_exp_neg]
  · exact Subtype.ext (by simp [H])
  · refine Subtype.ext ?_
    show exp _ * exp _ = 1
    simp only [Set.Icc.coe_one, one_mul]
    rw [hexp, ((hcomm.smul_right ((s : ℝ) * Real.pi)).exp_right).symm.eq, mul_assoc (exp _),
      neg_smul, exp_mul_exp_neg, mul_one, hdouble, hper]

end Gauge
