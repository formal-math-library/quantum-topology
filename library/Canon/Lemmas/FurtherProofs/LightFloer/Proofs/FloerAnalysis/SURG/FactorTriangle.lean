/-
Lemmas of `FactorTriangle`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.HS.ImmersedChart
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion

/-!
# Products of triangle factors

The lemmas of `FloerAnalysis.SURG.Proofs.FactorTriangle` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.HasFactorTurns'`
* `FloerAnalysis.HasNoDisc'`
* `FloerAnalysis.IsTriangleFactor'`
* `FloerAnalysis.HasFactorTurns'.mem`
-/

open scoped Manifold ContDiff Topology Real ENNReal

open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
  SymmetricProductSpace

noncomputable section

namespace FloerAnalysis

section Factor

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- *No disc in `K` from `p`* with the right half of the circle on `A` and the left one on `B`:
a holomorphic one with `p` at `-i` or at `i` is constant. -/
def HasNoDisc' (A B K : Set S) (p : S) : Prop :=
  ∀ (f : ℂ → S) (z₀ : ℂ), z₀ = -Complex.I ∨ z₀ = Complex.I →
    ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) K →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) → f z₀ = p →
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A) → (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → f z ∈ B) →
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = p

/-- *A triangle factor*: the map `Ψ` is the only holomorphic triangle in its image with the sides
on `A`, `B`, `C` and its vertices, and the image has no disc at a vertex with the two sides
there. -/
structure IsTriangleFactor' (A B C : Set S) (Ψ : ℂ → S) : Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn Ψ (closedBall 0 1)
  /-- It is holomorphic inside. -/
  mdifferentiableAt : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ z
  /-- It is the only triangle in its image. -/
  eqOn : ∀ f : ℂ → S, ContinuousOn f (closedBall 0 1) →
    MapsTo f (closedBall 0 1) (Ψ '' closedBall 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) →
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A) →
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ B) →
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ C) →
    (∀ z : ℂ, z = -Complex.I ∨ z = -1 ∨ z = Complex.I → f z = Ψ z) →
    EqOn f Ψ (closedBall 0 1)
  /-- No disc at the first vertex. -/
  noDisc_x : HasNoDisc' A B (Ψ '' closedBall 0 1) (Ψ (-Complex.I))
  /-- No disc at the second vertex. -/
  noDisc_y : HasNoDisc' B C (Ψ '' closedBall 0 1) (Ψ (-1))
  /-- No disc at the third vertex. -/
  noDisc_v : HasNoDisc' A C (Ψ '' closedBall 0 1) (Ψ Complex.I)

/-- The sides of `Ψ` lie on `α`, `β`, `γ` and in an immersed chart their directions have
continuous arguments with shifts at the vertices that add up as for straight sides. -/
def HasFactorTurns' (α β γ : Circle → S) (Ψ : ℂ → S) : Prop :=
  ∃ (h : ℂ → S) (O : Set ℂ) (χ : ℂ → OpenPartialHomeomorph S ℂ) (w : ℂ → ℂ)
    (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ) (mx my : ℤ),
    IsImmersedChart h O χ ∧ ContinuousOn w (closedBall 0 1) ∧ MapsTo w (closedBall 0 1) O ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, h (w z) = Ψ z) ∧
    ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
    ContinuousOn Lb (Icc π (3 * π / 2)) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2),
      α (σa t) = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) α (σa t)) =
        Complex.exp ((2 * La t : ℝ) * Complex.I)) ∧
    (∀ t ∈ Icc (π / 2) π,
      γ (σc t) = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) γ (σc t)) =
        Complex.exp ((2 * Lc t : ℝ) * Complex.I)) ∧
    (∀ t ∈ Icc π (3 * π / 2),
      β (σb t) = Ψ (Complex.exp (t * Complex.I)) ∧
      turn (chartVelocity (χ (w (Complex.exp (t * Complex.I)))) β (σb t)) =
        Complex.exp ((2 * Lb t : ℝ) * Complex.I)) ∧
    Lb (3 * π / 2) - La (-(π / 2)) + mx * π ∈ Ioo 0 π ∧
    Lc π - Lb π + my * π ∈ Ioo 0 π ∧
    Lc (π / 2) - La (π / 2) + ((mx + my : ℤ) : ℝ) * π ∈ Ioo 0 π

/-- The sides are on the curves. -/
theorem HasFactorTurns'.mem {α β γ : Circle → S} {Ψ : ℂ → S} (h : HasFactorTurns' α β γ Ψ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → Ψ z ∈ range α) ∧ (z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ range β) ∧
      (z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ range γ) := by
  obtain ⟨_, _, _, _, σa, σb, σc, _, _, _, _, _, _, _, _, _, _, _, _, ha, hc, hb, -, -, -⟩ := h
  have hπ := Real.pi_pos
  have hend : z.re ≤ 0 → z.im = 0 → z = Complex.exp ((π : ℝ) * Complex.I) := fun hre h0 => by
    have hn := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, h0] at hn
    rw [Complex.exp_pi_mul_I]
    exact Complex.ext (by simp; nlinarith) (by simp [h0])
  refine ⟨fun hre => ?_, fun hre him => ?_, fun hre him => ?_⟩
  · refine ⟨σa z.arg, (ha _ (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre))).1.trans ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    rw [this]
  all_goals
    obtain ⟨t, ht, het⟩ := HS.mem_arc_of_re_nonpos hz hre
    have het' : Complex.exp (t * Complex.I) = z := het
    have hs : z.im = Real.sin t := by rw [← het', Complex.exp_ofReal_mul_I_im]
  · rcases le_or_gt π t with h1 | h1
    · exact ⟨σb t, (hb t ⟨h1, ht.2⟩).1.trans (congrArg Ψ het')⟩
    · have h0 : z.im = 0 := le_antisymm him
        (hs ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) h1.le)
      exact ⟨σb π, (hb π ⟨le_rfl, by linarith⟩).1.trans (congrArg Ψ (hend hre h0).symm)⟩
  · rcases le_or_gt t π with h1 | h1
    · exact ⟨σc t, (hc t ⟨ht.1, h1⟩).1.trans (congrArg Ψ het')⟩
    · have h0 : z.im = 0 := by
        refine le_antisymm ?_ him
        rw [hs, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith)
      exact ⟨σc π, (hc π ⟨by linarith, le_rfl⟩).1.trans (congrArg Ψ (hend hre h0).symm)⟩

end Factor

end FloerAnalysis

end
