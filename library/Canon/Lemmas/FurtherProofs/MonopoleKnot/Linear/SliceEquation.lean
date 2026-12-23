/-
The derivative of the Seiberg-Witten equations with gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance

/-!
# The derivative of the equations with gauge fixing

For each metric the Seiberg-Witten equations are quadratic in the pair.  If the metric depends on a
parameter, the derivative of the equations with gauge fixing is the linearised equations, the
derivative in the direction of the metrics and that of the perturbation.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.linearisation_smul`: the Leibniz rule.
* `FurtherProofs.MonopoleKnot.theory_equation_add_smul`: the equations along a line of pairs.
* `FurtherProofs.MonopoleKnot.hasDerivAt_sliceEquation`: the derivative.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v : M → PairSpace} {x : M}

/-- **The Leibniz rule** for the linearised equations. -/
theorem SpincBundle.linearisation_smul (u : M → PairSpace) {χ : M → ℝ}
    (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) (hv : S.pairs.IsDiffAt v x) :
    S.linearisation u (fun y => χ y • v y) x =
      χ x • S.linearisation u v x + ∑ k, frameDeriv T.frame k χ x • pairSymbol k (v x) := by
  simp only [linearisation, MetricBundle.deriv_smul hχ hv, map_add, map_smul,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

omit [FiniteDimensional ℝ E] in
theorem stretchPair_smul (G : T.Stretch) (χ : M → ℝ) (v : M → PairSpace) :
    stretchPair G (fun y => χ y • v y) = fun y => χ y • stretchPair G v y := by
  funext y
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  show G.components (fun y => (χ y • v y).fst) y i = χ y * G.components (fun y => (v y).fst) y i
  simp [G.components_apply, Finset.mul_sum, mul_left_comm]

omit [FiniteDimensional ℝ E] in
theorem stretchPair_add (G : T.Stretch) (u v : M → PairSpace) :
    stretchPair G (fun y => u y + v y) = fun y => stretchPair G u y + stretchPair G v y := by
  funext y
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  show G.components (fun y => (u y + v y).fst) y i =
    G.components (fun y => (u y).fst) y i + G.components (fun y => (v y).fst) y i
  simp [G.components_apply, Finset.sum_add_distrib, mul_add]

/-- The gauge fixing is homogeneous. -/
theorem theory_fixing_smul (G : T.Stretch) (u : M → PairSpace) (hv : S.pairs.IsSmooth v) (s : ℝ)
    (x : M) : S.theory.fixing G u (s • v) x = s • S.theory.fixing G u v x := by
  have h1 := MetricBundle.isDiffAt_prod.1 ((isSmooth_stretchPair G hv).isDiffAt x)
  have h2 : S.theory.fixing G u (s • v) x = SpincBundle.fixing (T.stretch G) (stretchPair G u)
      (fun y => s • stretchPair G v y) x :=
    congrArg (fun w => SpincBundle.fixing (T.stretch G) (stretchPair G u) w x)
      (stretchPair_smul G (fun _ => s) v)
  let F := MetricBundle.trivial (T.stretch G) ℝ
  have h3 : F.divergence (fun y => (s • stretchPair G v y).fst) x =
      s • F.divergence (fun y => (stretchPair G v y).fst) x := by
    rw [MetricBundle.divergence, MetricBundle.divergence, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun b : PiLp 2 fun _ : Fin 4 => ℝ => b i)
      (MetricBundle.deriv_const_smul h1.1 s)
  rw [h2]
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (smul_zero s).symm)
  refine Fin.cases ?_ (fun i => (smul_zero s).symm) i
  refine (congrArg₂ (· + ·) h3 (real_inner_smul_right _ _ s)).trans (smul_add s _ _).symm

/-- **The equations along a line of pairs.** -/
theorem theory_equation_add_smul (G : T.Stretch) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) (s : ℝ) (x : M) :
    S.theory.equation G (u + s • v) x = S.theory.equation G u x +
      (s • ((S.stretch G).linearisation (stretchPair G u) (stretchPair G v) x -
        S.theory.fixing G u v x) +
        s ^ 2 • (1 / 2 : ℝ) • pairProduct (stretchPair G v x) (stretchPair G v x)) := by
  have h1 := (isSmooth_stretchPair G hu).isDiffAt x
  have h2 := (isSmooth_stretchPair G hv).isDiffAt x
  have h3 := SpincBundle.equation_add h1 (MetricBundle.IsDiffAt.smul
    (mdifferentiableAt_const (c := s)) h2)
  have h4 := SpincBundle.linearisation_smul (stretchPair G u) (mdifferentiableAt_const (c := s)) h2
  have h5 : stretchPair G (u + s • v) = fun y => stretchPair G u y + s • stretchPair G v y :=
    (stretchPair_add G u fun y => s • v y).trans
      (congrArg (fun w y => stretchPair G u y + w y) (stretchPair_smul G (fun _ => s) v))
  have h6 := theory_fixing_smul (S := S) G u hv s x
  have h7 : S.theory.equation G (u + s • v) x = _ :=
    (congrArg (fun w => (S.stretch G).equation w x) h5).trans (eq_sub_of_add_eq h3)
  have h8 (a b c d : PairSpace) : a + b + c - d = a + (b - d + c) := by abel
  simp only [frameDeriv_fun_const, zero_smul, Finset.sum_const_zero, add_zero] at h4
  rw [h7, h4, ← stretchPair_smul G (fun _ => s)]
  refine (h8 _ _ _ _).trans (congrArg _ (congrArg₂ (· + ·) ?_ ?_))
  · rw [smul_sub, ← h6]
    rfl
  · rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul s s, ← sq, smul_comm _ (s ^ 2)]

/-- The derivative of a quadratic function whose coefficients depend on the variable. -/
private theorem hasDerivAt_quadratic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b c : ℝ → W} {q : W} (ha : HasDerivAt a q 0)
    (h : ∀ s : ℝ, DifferentiableAt ℝ (fun t => a t + (s • b t + s ^ 2 • c t)) 0) :
    HasDerivAt (fun t => a t + (t • b t + t ^ 2 • c t)) (q + b 0) 0 := by
  have hb : DifferentiableAt ℝ b 0 := (((h 1).sub (h (-1))).const_smul
    (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun t => by simp; module)
  have hc : DifferentiableAt ℝ c 0 := ((((h 1).add (h (-1))).const_smul (1 / 2 : ℝ)).sub
    ha.differentiableAt).congr_of_eventuallyEq (.of_forall fun t => by simp; module)
  refine (ha.add (((hasDerivAt_id (0 : ℝ)).smul hb.hasDerivAt).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul hc.hasDerivAt))).congr_deriv ?_
  simp

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Problem S.theory Λ Φ}
  {z : Λ × (M → PairSpace)}

/-- **The derivative of the equations with gauge fixing.** -/
theorem hasDerivAt_sliceEquation (hz : S.pairs.IsSmooth z.2) (hv : S.pairs.IsSmooth v) {l : Λ}
    (hG : ∀ w, S.pairs.IsSmooth w →
      DifferentiableAt ℝ (fun s : ℝ => S.theory.equation (P.metric (z.1 + s • l)) w x) 0)
    {q p : PairSpace}
    (hq : HasDerivAt (fun s : ℝ => S.theory.equation (P.metric (z.1 + s • l)) z.2 x) q 0)
    (hp : HasDerivAt (fun s : ℝ => P.term (z.1 + s • l) (z.2 + s • v) x) p 0) :
    HasDerivAt (fun s : ℝ => P.sliceEquation z (s • (l, v)) x)
      (q + (S.stretch (P.metric z.1)).linearisation (stretchPair (P.metric z.1) z.2)
        (stretchPair (P.metric z.1) v) x + p) 0 := by
  have h1 := hasDerivAt_quadratic hq fun s => (hG (z.2 + s • v)
    (hz.add (hv.const_smul s))).congr_of_eventuallyEq (.of_forall fun t =>
      (theory_equation_add_smul (P.metric (z.1 + t • l)) hz hv s x).symm)
  have h2 := (h1.add hp).add ((hasDerivAt_id (0 : ℝ)).smul_const
    (S.theory.fixing (P.metric z.1) z.2 v x))
  refine (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · exact congrArg₂ (· + ·) (congrArg (· + _) (theory_equation_add_smul _ hz hv t x))
      (theory_fixing_smul _ _ hv t x)
  · rw [zero_smul, add_zero, one_smul]
    abel

/-- The derivative in the direction of a pair. -/
theorem hasDerivAt_sliceEquation_zero (hz : S.pairs.IsSmooth z.2) (hv : S.pairs.IsSmooth v)
    {p : PairSpace} (hp : HasDerivAt (fun s : ℝ => P.term z.1 (z.2 + s • v) x) p 0) :
    HasDerivAt (fun s : ℝ => P.sliceEquation z (s • ((0 : Λ), v)) x)
      ((S.stretch (P.metric z.1)).linearisation (stretchPair (P.metric z.1) z.2)
        (stretchPair (P.metric z.1) v) x + p) 0 := by
  have h1 (s : ℝ) : z.1 + s • (0 : Λ) = z.1 := by rw [smul_zero, add_zero]
  have h2 := hasDerivAt_sliceEquation (P := P) (x := x) (l := 0) (q := 0) (p := p) hz hv
  simp only [h1, zero_add] at h2
  exact h2 (fun _ _ => differentiableAt_const _) (hasDerivAt_const _ _) hp

end FurtherProofs.MonopoleKnot
