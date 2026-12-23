/-
The field of the equation of a path of frames and gradients as smooth maps of an order.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameContinuity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PointwiseOrders
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PointwisePath
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FieldMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathNonlinearMap

/-!
# The field of a moving equation

On the fields of a frame `e` the pairs of the frame of the time `t` are read by the isometry
`frameFields e (F t)`.  There the equation of a path of frames and gradients, with gauge fixing,
is `u' = T_t u + Φ_t u` for the moving Hessian `T_t` at the trivial connection: `Φ_t` has a linear
part from the velocities of the frame and of the density, the brackets of second order and the
gradient, all moved by pointwise multipliers.  On every order from the second it is differentiable
in the field, jointly continuous with its derivative, and Lipschitz with its derivative on balls
uniformly in the time, when the path of frames is constant near both ends.

## Main definitions

* `FarTopology.InstantonClosed.pairMultiplier`: a number and a matrix as a map of values.
* `FarTopology.InstantonClosed.driftTerm`: the multiplier of the velocities.
* `FarTopology.InstantonClosed.movingTerm`: the field `Φ_t` on smooth fields.

## Main results

* `FarTopology.InstantonClosed.toPair_formPart_frameHessian_add_movingTerm`: the equation.
* `FarTopology.InstantonClosed.toPair_frameHessian_add_linearTerm`: the linearised equation.
* `FarTopology.InstantonClosed.exists_movingFieldMap`: the maps on the scale.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Calculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A linear part, brackets and a map between multipliers. -/
def lowerOrderField (L R K K' : ℝ → X →L[ℝ] X) (Q : X →L[ℝ] X →L[ℝ] X) (Ψ : ℝ → X → X) (t : ℝ)
    (x : X) : X :=
  L t x + R t (Q x x) + K t (Ψ t (K' t x))

variable (L R K K' : ℝ → X →L[ℝ] X) (Q : X →L[ℝ] X →L[ℝ] X) {Ψ : ℝ → X → X}

/-- The derivative of the field. -/
theorem hasFDerivAt_lowerOrderField {t : ℝ} (hΨ : Differentiable ℝ (Ψ t)) (x : X) :
    HasFDerivAt (lowerOrderField L R K K' Q Ψ t) (L t + (R t).comp (Q x + Q.flip x) +
      (K t).comp ((fderiv ℝ (Ψ t) (K' t x)).comp (K' t))) x := by
  have h1 : HasFDerivAt (fun y => Q y y) (Q x + Q.flip x) x :=
    (Q.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  exact ((L t).hasFDerivAt.add ((R t).hasFDerivAt.comp x h1)).add
    ((K t).hasFDerivAt.comp x ((hΨ (K' t x)).hasFDerivAt.comp x (K' t).hasFDerivAt))

variable {L R K K' Q}

/-- The field and its derivative are continuous in time and point. -/
theorem continuous_lowerOrderField (hL : Continuous L) (hR : Continuous R) (hK : Continuous K)
    (hK' : Continuous K') (hΨd : ∀ t, Differentiable ℝ (Ψ t))
    (hΨc : Continuous (Function.uncurry Ψ))
    (hΨD : Continuous (Function.uncurry fun t => fderiv ℝ (Ψ t))) :
    Continuous (Function.uncurry (lowerOrderField L R K K' Q Ψ)) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ (lowerOrderField L R K K' Q Ψ t)) := by
  have hQ : Continuous fun p : ℝ × X => Q p.2 p.2 :=
    (Q.continuous.comp continuous_snd).clm_apply continuous_snd
  have hin : Continuous fun p : ℝ × X => (p.1, K' p.1 p.2) :=
    continuous_fst.prodMk ((hK'.comp continuous_fst).clm_apply continuous_snd)
  refine ⟨(((hL.comp continuous_fst).clm_apply continuous_snd).add
    ((hR.comp continuous_fst).clm_apply hQ)).add
      ((hK.comp continuous_fst).clm_apply (hΨc.comp hin)), ?_⟩
  show Continuous fun p : ℝ × X => fderiv ℝ (lowerOrderField L R K K' Q Ψ p.1) p.2
  simp only [fun t x => (hasFDerivAt_lowerOrderField L R K K' Q (hΨd t) x).fderiv]
  exact ((hL.comp continuous_fst).add ((hR.comp continuous_fst).clm_comp
    ((Q.continuous.comp continuous_snd).add (Q.flip.continuous.comp continuous_snd)))).add
      ((hK.comp continuous_fst).clm_comp ((hΨD.comp hin).clm_comp (hK'.comp continuous_fst)))

/-- **The field and its derivative are Lipschitz on balls** with one constant for all multipliers
of one bound, uniformly in the time. -/
theorem exists_lipschitz_lowerOrderField_of_bound {C : ℝ} (hC0 : 0 ≤ C)
    (hΨd : ∀ t, Differentiable ℝ (Ψ t))
    (hΨb : ∀ r, ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖) (r : ℝ) :
    ∃ k, 0 ≤ k ∧ ∀ L R K K' : ℝ → X →L[ℝ] X,
      (∀ t, ‖L t‖ ≤ C ∧ ‖R t‖ ≤ C ∧ ‖K t‖ ≤ C ∧ ‖K' t‖ ≤ C) → ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖lowerOrderField L R K K' Q Ψ t x - lowerOrderField L R K K' Q Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (lowerOrderField L R K K' Q Ψ t) x -
            fderiv ℝ (lowerOrderField L R K K' Q Ψ t) y‖ ≤
          k * ‖x - y‖ := by
  obtain ⟨k, hk⟩ := hΨb (C * r)
  refine ⟨C + C * (2 * ‖Q‖ * |r|) + C * (|k| * C) + C * (2 * ‖Q‖) + C * (|k| * C * C),
    by positivity, fun L R K K' hC t x y hx hy => ?_⟩
  obtain ⟨hL, hR, hK, hK'⟩ := hC t
  have hx' : ‖x‖ ≤ |r| := hx.trans (le_abs_self r)
  have hy' : ‖y‖ ≤ |r| := hy.trans (le_abs_self r)
  have hKx : ∀ z, ‖z‖ ≤ r → ‖K' t z‖ ≤ C * r := fun z hz =>
    ((K' t).le_of_opNorm_le hK' z).trans (mul_le_mul_of_nonneg_left hz hC0)
  obtain ⟨h0, h1⟩ := hk t _ _ (hKx x hx) (hKx y hy)
  have hd : ‖K' t x - K' t y‖ ≤ C * ‖x - y‖ := by
    rw [← map_sub]
    exact (K' t).le_of_opNorm_le hK' _
  have hk' : ∀ {a : ℝ}, a ≤ k * ‖K' t x - K' t y‖ → a ≤ |k| * C * ‖x - y‖ := fun ha =>
    (ha.trans (mul_le_mul (le_abs_self k) hd (norm_nonneg _) (abs_nonneg k))).trans_eq
      (mul_assoc _ _ _).symm
  have hn := norm_nonneg (x - y)
  constructor
  · have hQ : ‖Q x x - Q y y‖ ≤ 2 * ‖Q‖ * |r| * ‖x - y‖ := by
      rw [show Q x x - Q y y = Q (x - y) x + Q y (x - y) by simp [map_sub]]
      refine (norm_add_le _ _).trans ((add_le_add (Q.le_opNorm₂ _ _) (Q.le_opNorm₂ _ _)).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left hx' (mul_nonneg Q.opNorm_nonneg hn),
        mul_le_mul_of_nonneg_left hy' (mul_nonneg Q.opNorm_nonneg hn)]
    rw [show lowerOrderField L R K K' Q Ψ t x - lowerOrderField L R K K' Q Ψ t y = L t (x - y) +
      R t (Q x x - Q y y) + K t (Ψ t (K' t x) - Ψ t (K' t y)) by
        simp only [lowerOrderField, map_sub]; abel]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add ((L t).le_of_opNorm_le hL _)
      (((R t).le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left hQ hC0)))
      (((K t).le_of_opNorm_le hK _).trans (mul_le_mul_of_nonneg_left (hk' h0) hC0))).trans ?_)
    nlinarith [mul_nonneg hn (mul_nonneg hC0 Q.opNorm_nonneg),
      mul_nonneg hn (mul_nonneg hC0 (mul_nonneg (abs_nonneg k) (mul_nonneg hC0 hC0)))]
  · rw [(hasFDerivAt_lowerOrderField L R K K' Q (hΨd t) x).fderiv,
      (hasFDerivAt_lowerOrderField L R K K' Q (hΨd t) y).fderiv]
    rw [show L t + (R t).comp (Q x + Q.flip x) +
          (K t).comp ((fderiv ℝ (Ψ t) (K' t x)).comp (K' t)) -
        (L t + (R t).comp (Q y + Q.flip y) +
          (K t).comp ((fderiv ℝ (Ψ t) (K' t y)).comp (K' t))) =
        (R t).comp (Q (x - y) + Q.flip (x - y)) +
          (K t).comp ((fderiv ℝ (Ψ t) (K' t x) - fderiv ℝ (Ψ t) (K' t y)).comp (K' t)) by
      simp only [map_sub, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.sub_comp]
      abel]
    refine (norm_add_le _ _).trans ((add_le_add
      (((R t).opNorm_comp_le _).trans (mul_le_mul hR ((norm_add_le _ _).trans (add_le_add
        (Q.le_opNorm _) (Q.flip.le_opNorm _))) (norm_nonneg _) hC0))
      (((K t).opNorm_comp_le _).trans (mul_le_mul hK ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hk' h1) hK' (norm_nonneg _) (by positivity))) (norm_nonneg _) hC0))).trans ?_)
    rw [Q.opNorm_flip]
    nlinarith [mul_nonneg hn hC0, mul_nonneg hn (mul_nonneg hC0 (mul_nonneg (abs_nonneg k) hC0)),
      mul_nonneg hn (mul_nonneg hC0 (mul_nonneg Q.opNorm_nonneg (abs_nonneg r)))]

/-- **The field and its derivative are Lipschitz on balls**, uniformly in the time. -/
theorem exists_lipschitz_lowerOrderField {C : ℝ}
    (hC : ∀ t, ‖L t‖ ≤ C ∧ ‖R t‖ ≤ C ∧ ‖K t‖ ≤ C ∧ ‖K' t‖ ≤ C)
    (hΨd : ∀ t, Differentiable ℝ (Ψ t))
    (hΨb : ∀ r, ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖) (r : ℝ) :
    ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖lowerOrderField L R K K' Q Ψ t x - lowerOrderField L R K K' Q Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (lowerOrderField L R K K' Q Ψ t) x -
            fderiv ℝ (lowerOrderField L R K K' Q Ψ t) y‖ ≤
          k * ‖x - y‖ := by
  obtain ⟨k, hk0, hk⟩ :=
    exists_lipschitz_lowerOrderField_of_bound (Q := Q) ((norm_nonneg _).trans (hC 0).1) hΨd hΨb r
  exact ⟨k, hk0, hk L R K K' hC⟩

/-- The brackets of second order in the field. -/
def secondBracket (B : X →L[ℝ] X →L[ℝ] X) (f : X →L[ℝ] X) : X →L[ℝ] X →L[ℝ] X :=
  (((B.comp f).flip).comp (1 - (1 / 2 : ℝ) • f)).flip

/-- The brackets of the gauge fixing. -/
def gaugeBracket (B : X →L[ℝ] X →L[ℝ] X) (f : X →L[ℝ] X) : X →L[ℝ] X →L[ℝ] X :=
  (ContinuousLinearMap.compL ℝ X X X (1 - f)).comp B

/-- The field on a subspace, with its derivative and the brackets of the gauge fixing. -/
theorem lowerOrderField_values {S : Type*} [AddCommGroup S] [Module ℝ S] (E : S →ₗ[ℝ] X)
    {B : X →L[ℝ] X →L[ℝ] X} {f : X →L[ℝ] X} {q : S →ₗ[ℝ] S →ₗ[ℝ] S} {p : S →ₗ[ℝ] S}
    (hB : ∀ u v, B (E u) (E v) = E (q u v)) (hf : ∀ u, f (E u) = E (p u)) {t : ℝ}
    {l ρ k k' : S →ₗ[ℝ] S} (hL : ∀ u, L t (E u) = E (l u)) (hR : ∀ u, R t (E u) = E (ρ u))
    (hK : ∀ u, K t (E u) = E (k u)) (hK' : ∀ u, K' t (E u) = E (k' u))
    (hΨ : Differentiable ℝ (Ψ t)) :
    (∀ u w, Ψ t (E (k' u)) = E w → lowerOrderField L R K K' (secondBracket B f) Ψ t (E u) =
      E (l u + ρ (q (p u) (u - (1 / 2 : ℝ) • p u)) + k w)) ∧
    ∀ u v w, fderiv ℝ (Ψ t) (E (k' u)) (E (k' v)) = E w →
      fderiv ℝ (lowerOrderField L R K K' (secondBracket B f) Ψ t) (E u) (E v) +
          R t (gaugeBracket B f (E u) (E v)) =
        E (l v + ρ (q (p u) (v - (1 / 2 : ℝ) • p v) + q (p v) (u - (1 / 2 : ℝ) • p u) +
          (q u v - p (q u v))) + k w) := by
  have hQ : ∀ u v, secondBracket B f (E u) (E v) = E (q (p u) (v - (1 / 2 : ℝ) • p v)) :=
    fun u v => by
    show B (f (E u)) (E v - (1 / 2 : ℝ) • f (E v)) = _
    rw [hf, hf, ← map_smul E, ← map_sub E, hB]
  have hΛ : ∀ u v, gaugeBracket B f (E u) (E v) = E (q u v - p (q u v)) := fun u v => by
    show B (E u) (E v) - f (B (E u) (E v)) = _
    rw [hB, hf, map_sub]
  refine ⟨fun u w hw => ?_, fun u v w hw => ?_⟩
  · show L t (E u) + R t (secondBracket B f (E u) (E u)) + K t (Ψ t (K' t (E u))) = _
    rw [hL, hQ, hR, hK', hw, hK, map_add E, map_add E]
  · rw [(hasFDerivAt_lowerOrderField L R K K' (secondBracket B f) hΨ _).fderiv]
    show L t (E v) + R t (secondBracket B f (E u) (E v) + secondBracket B f (E v) (E u)) +
      K t (fderiv ℝ (Ψ t) (K' t (E u)) (K' t (E v))) + R t (gaugeBracket B f (E u) (E v)) = _
    rw [hL, hQ, hQ, hK', hK', hw, hK, hΛ, ← map_add E, hR, hR]
    simp only [map_add]
    abel

/-- The field of lifted multipliers and brackets: continuity, Lipschitz constants and values. -/
theorem exists_lowerOrderField_of_lifts {S : Type*} [AddCommGroup S] [Module ℝ S] (E : S →ₗ[ℝ] X)
    {B : X →L[ℝ] X →L[ℝ] X} {f : X →L[ℝ] X} {q : S →ₗ[ℝ] S →ₗ[ℝ] S} {p : S →ₗ[ℝ] S}
    (hB : ∀ u v, B (E u) (E v) = E (q u v)) (hf : ∀ u, f (E u) = E (p u))
    (hLc : Continuous L) (hRc : Continuous R) (hKc : Continuous K) (hK'c : Continuous K') {C : ℝ}
    (hC : ∀ t, ‖L t‖ ≤ C ∧ ‖R t‖ ≤ C ∧ ‖K t‖ ≤ C ∧ ‖K' t‖ ≤ C) {l ρ k k' : ℝ → S →ₗ[ℝ] S}
    (hL : ∀ t u, L t (E u) = E (l t u)) (hR : ∀ t u, R t (E u) = E (ρ t u))
    (hK : ∀ t u, K t (E u) = E (k t u)) (hK' : ∀ t u, K' t (E u) = E (k' t u))
    (hΨd : ∀ t, Differentiable ℝ (Ψ t)) (hΨc : Continuous (Function.uncurry Ψ))
    (hΨD : Continuous (Function.uncurry fun t => fderiv ℝ (Ψ t)))
    (hΨb : ∀ r, ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖) :
    ∃ (Φ : ℝ → X → X) (Λ : ℝ → X →L[ℝ] X →L[ℝ] X),
      (∀ t, Differentiable ℝ (Φ t)) ∧ Continuous (Function.uncurry Φ) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)) ∧ Continuous Λ ∧
      (∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖) ∧
      (∀ t u w, Ψ t (E (k' t u)) = E w →
        Φ t (E u) = E (l t u + ρ t (q (p u) (u - (1 / 2 : ℝ) • p u)) + k t w)) ∧
      (∀ s t, L s = L t → R s = R t → K s = K t → K' s = K' t → Ψ s = Ψ t →
        Φ s = Φ t ∧ Λ s = Λ t) ∧
      ∀ t u v w, fderiv ℝ (Ψ t) (E (k' t u)) (E (k' t v)) = E w →
        fderiv ℝ (Φ t) (E u) (E v) + Λ t (E u) (E v) =
          E (l t v + ρ t (q (p u) (v - (1 / 2 : ℝ) • p v) + q (p v) (u - (1 / 2 : ℝ) • p u) +
            (q u v - p (q u v))) + k t w) := by
  have hval := fun t => lowerOrderField_values (L := L) (R := R) (K := K) (K' := K') (Ψ := Ψ) E hB
    hf
    (t := t) (hL t) (hR t) (hK t) (hK' t) (hΨd t)
  obtain ⟨hΦc, hΦD⟩ := continuous_lowerOrderField (Q := secondBracket B f) hLc hRc hKc hK'c hΨd
    hΨc hΨD
  refine ⟨lowerOrderField L R K K' (secondBracket B f) Ψ,
    fun t => (ContinuousLinearMap.compL ℝ X X X (R t)).comp (gaugeBracket B f),
    fun t x => (hasFDerivAt_lowerOrderField L R K K' _ (hΨd t) x).differentiableAt, hΦc, hΦD,
    ((ContinuousLinearMap.compL ℝ X X X).continuous.comp hRc).clm_comp continuous_const,
    fun r => ?_, fun t => (hval t).1,
    fun s t h1 h2 h3 h4 h5 => ⟨funext fun x => by simp only [lowerOrderField, h1, h2, h3, h4, h5],
      by simp only [h2]⟩,
    fun t u v w hw => (hval t).2 u v w hw⟩
  obtain ⟨c, hc0, hc⟩ := exists_lipschitz_lowerOrderField (Q := secondBracket B f) hC hΨd hΨb r
  have hle := le_add_of_nonneg_right (a := c)
    (mul_nonneg (abs_nonneg C) (gaugeBracket B f).opNorm_nonneg)
  refine ⟨c + |C| * ‖gaugeBracket B f‖, hc0.trans hle, fun t x y hx hy => ?_⟩
  obtain ⟨h1, h2⟩ := hc t x y hx hy
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)), ?_⟩
  show ‖(R t).comp (gaugeBracket B f x) - (R t).comp (gaugeBracket B f y)‖ ≤ _
  rw [← ContinuousLinearMap.comp_sub, ← map_sub, add_mul, mul_assoc]
  exact (((R t).opNorm_comp_le _).trans (mul_le_mul ((hC t).2.1.trans (le_abs_self _))
    ((gaugeBracket B f).le_opNorm _) (norm_nonneg _) (abs_nonneg _))).trans
      (le_add_of_nonneg_left (mul_nonneg hc0 (norm_nonneg _)))

end Calculus

/-- A number on the function part and a matrix on the form part of four imaginary quaternions. -/
def pairMultiplier :
    ℝ × (Fin 3 → Fin 3 → ℝ) →L[ℝ] imaginaryValues →L[ℝ] imaginaryValues :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun p v => (⟨WithLp.toLp 2 (Fin.cons (p.1 • v.1 0) fun a : Fin 3 =>
        ∑ b, p.2 a b • v.1 b.succ),
      fun k => Fin.cases (by simp [v.2 0])
        (fun a => by simp [Fin.sum_univ_three, v.2 1, v.2 2, v.2 3]) k⟩ : imaginaryValues))
      (fun p q v => Subtype.ext <| PiLp.ext <| Fin.cases (by simp [add_smul])
        fun a => by simp [add_smul, Finset.sum_add_distrib])
      (fun c p v => Subtype.ext <| PiLp.ext <| Fin.cases (by simp [smul_smul])
        fun a => by simp [smul_smul, Finset.smul_sum])
      (fun p v w => Subtype.ext <| PiLp.ext <| Fin.cases (by simp)
        fun a => by simp [Finset.sum_add_distrib])
      (fun c p v => Subtype.ext <| PiLp.ext <| Fin.cases (by simp [smul_comm c])
        fun a => by simp [Finset.smul_sum, smul_comm c])

/-- The value of the multiplier. -/
@[simp]
theorem coe_pairMultiplier (p : ℝ × (Fin 3 → Fin 3 → ℝ)) (v : imaginaryValues) :
    (pairMultiplier p v : PairValue) =
      WithLp.toLp 2 (Fin.cons (p.1 • v.1 0) fun a : Fin 3 => ∑ b, p.2 a b • v.1 b.succ) :=
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (F : ℝ → OrientedFrame o)

variable (e) in
/-- The inverse root of the ratio of the volumes as a multiplier. -/
def inverseRoot (t : ℝ) (x : M) : imaginaryValues →L[ℝ] imaginaryValues :=
  (rootDensity e (F t) x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues

variable (e) in
/-- The multiplier of the velocities of the density and of the frame. -/
def driftTerm (t : ℝ) (x : M) : imaginaryValues →L[ℝ] imaginaryValues :=
  (deriv (fun s => rootDensity e (F s) x) t / rootDensity e (F t) x) •
      ContinuousLinearMap.id ℝ imaginaryValues +
    pairMultiplier ((pathVelocity e F t x).trace, fun a b => pathVelocity e F t x a b)

variable (e) in
/-- From the fields of `e` to the components of `e` at which the gradient is taken. -/
def intoGradient (t : ℝ) (x : M) : imaginaryValues →L[ℝ] imaginaryValues :=
  pairMultiplier (0, fun a b => (rootDensity e (F t) x)⁻¹ * (F t).transition e x a b)

variable (e) in
/-- From the gradient in the components of `e` to the fields of `e`. -/
def fromGradient (t : ℝ) (x : M) : imaginaryValues →L[ℝ] imaginaryValues :=
  pairMultiplier (0, fun a b => rootDensity e (F t) x * cofactorField e (F t) x a b)

variable (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

include hF

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] hF in
/-- A smooth number and matrix give a smooth multiplier. -/
theorem isSmoothFamily_pairMultiplier {c : ℝ → M → ℝ} {T : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hc : IsSmoothFamily c) (hT : ∀ a b, IsSmoothFamily fun t x => T t x a b) :
    IsSmoothFamily fun t x => pairMultiplier (c t x, T t x) :=
  pairMultiplier.contMDiff.comp (hc.prodMk_space
    (contMDiff_pi_space.2 fun a => contMDiff_pi_space.2 fun b => hT a b))

omit [MeasurableSpace M] [BorelSpace M] in
/-- The multipliers are smooth families. -/
theorem isSmoothFamily_multipliers :
    IsSmoothFamily (driftTerm e F) ∧ IsSmoothFamily (inverseRoot e F) ∧
      IsSmoothFamily (intoGradient e F) ∧ IsSmoothFamily (fromGradient e F) := by
  have hr := isSmoothFamily_rootDensity F hF
  have hri : IsSmoothFamily fun t x => (rootDensity e (F t) x)⁻¹ :=
    hr.inv₀ fun p => (rootDensity_pos e (F p.1) p.2).ne'
  have hS := isSmoothFramePath_of_smooth hF
  have hz : IsSmoothFamily fun (_ : ℝ) (_ : M) => (0 : ℝ) := contMDiff_const
  have hV : ∀ a b, IsSmoothFamily fun t x => pathVelocity e F t x a b := fun a b =>
    (contMDiff_finsetSum fun c _ => (contMDiff_timeDeriv (hF a c)).mul
      (hS.smooth_symm c b)).congr fun p => by
      simp only [pathVelocity, congrFun (inv_transition e (F p.1)) p.2]
      exact (Matrix.mul_apply).trans rfl
  have htr : IsSmoothFamily fun t x => (pathVelocity e F t x).trace :=
    (((hV 0 0).add (hV 1 1)).add (hV 2 2)).congr fun p => Matrix.trace_fin_three _
  refine ⟨ContMDiff.add (((contMDiff_timeDeriv hr).div₀ hr
      fun p => (rootDensity_pos e (F p.1) p.2).ne').smul contMDiff_const)
      (isSmoothFamily_pairMultiplier htr hV),
    hri.smul contMDiff_const,
    isSmoothFamily_pairMultiplier hz fun a b => hri.mul (hS.smooth_symm a b),
    isSmoothFamily_pairMultiplier hz fun a b => hr.mul (hS.smooth_cofactor a b)⟩

omit [MeasurableSpace M] [BorelSpace M] hF in
/-- Where the frame does not move there is no drift. -/
theorem driftTerm_eq_zero {t : ℝ} (h : ∀ᶠ s in 𝓝 t, F s = F t) : driftTerm e F t = 0 := by
  funext x
  have hr : deriv (fun s => rootDensity e (F s) x) t = 0 :=
    (EventuallyEq.deriv_eq (f := fun _ => rootDensity e (F t) x)
      (h.mono fun s hs => by simp [hs])).trans (deriv_const _ _)
  have hV : pathVelocity e F t x = 0 := by
    have hd : (Matrix.of fun a b : Fin 3 => deriv (fun s => e.transition (F s) x a b) t) = 0 := by
      ext a b
      exact (EventuallyEq.deriv_eq (f := fun _ => e.transition (F t) x a b)
        (h.mono fun s hs => by simp [hs])).trans (deriv_const _ _)
    rw [pathVelocity, hd, zero_mul]
  rw [driftTerm, hr, hV]
  simp [show (fun _ _ : Fin 3 => (0 : ℝ)) = 0 from rfl, Prod.mk_zero_zero]

omit [MeasurableSpace M] [BorelSpace M] in
/-- There is no drift on a closed ray on which the frame is constant. -/
theorem driftTerm_eq_zero_of_ray {R : ℝ} :
    ((∀ t, R ≤ t → F t = F R) → ∀ t, R ≤ t → driftTerm e F t = 0) ∧
      ((∀ t, t ≤ R → F t = F R) → ∀ t, t ≤ R → driftTerm e F t = 0) := by
  have hc : ∀ x, Continuous fun t => driftTerm e F t x := fun x =>
    (contDiff_time (isSmoothFamily_multipliers F hF).1 x).continuous
  constructor <;> intro h t ht <;> funext x
  · exact Set.EqOn.closure (f := fun s => driftTerm e F s x) (g := fun _ => 0)
      (fun s (hs : s ∈ Ioi R) => by
        show driftTerm e F s x = 0
        rw [driftTerm_eq_zero F ((eventually_gt_nhds hs).mono fun u hu =>
          (h u hu.le).trans (h s hs.le).symm)]
        rfl) (hc x) continuous_const (by rw [closure_Ioi]; exact ht)
  · exact Set.EqOn.closure (f := fun s => driftTerm e F s x) (g := fun _ => 0)
      (fun s (hs : s ∈ Iio R) => by
        show driftTerm e F s x = 0
        rw [driftTerm_eq_zero F ((eventually_lt_nhds hs).mono fun u hu =>
          (h u hu.le).trans (h s hs.le).symm)]
        rfl) (hc x) continuous_const (by rw [closure_Iio]; exact ht)

variable {G : ℝ → Form M → Form M} (hG : ∀ t b, IsConnection b → IsConnection (G t b))

omit hF in
variable (e) in
/-- The field of the equation of a path of frames and gradients less the moving Hessian. -/
def movingTerm (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hG : ∀ t b, IsConnection b → IsConnection (G t b)) (t : ℝ) (u : PairFields e) :
    PairFields e :=
  mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u +
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
      (bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u)) +
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t)
      (formField e (G t
        (toPair (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) u)).2)
        (hG t _ (isSmoothPair_toPair (e := e) _).2.2))

variable [CompactSpace M]

/-- The form of a pair entering the gradient. -/
theorem toPair_intoGradient (t : ℝ) (w : PairFields (F t)) :
    (toPair (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
      (frameFields e (F t) w))).2 =
      matForm (fun x => (e.transition (F t) x)⁻¹) (toPair w).2 := by
  funext a x
  have hr := (rootDensity_pos e (F t) x).ne'
  rw [inv_transition]
  have hv : ∀ {f : OrientedFrame o} (u : PairFields f) (c : Fin 3), (toPair u).2 c x =
      (u x).1 c.succ := fun _ _ => rfl
  simp only [hv, matForm, mulField_apply, frameFields_apply, intoGradient,
    coe_pairMultiplier, Fin.cons_succ, Submodule.coe_smul, PiLp.smul_apply, smul_smul]
  exact Finset.sum_congr rfl fun b _ => by field_simp

/-- **The equation of a path of frames and gradients** on the fields of `e`: at a connection the
form part of the moving Hessian and the field make the velocity of the density and the field of
the equation. -/
theorem toPair_formPart_frameHessian_add_movingTerm (t : ℝ) {A : Form M} (hA : IsConnection A) :
    toPair (formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) A hA))) +
        movingTerm e F hF hG t (frameFields e (F t) (formField (F t) A hA))) =
      (0, fun a x => deriv (fun s => rootDensity e (F s) x) t • A a x +
        rootDensity e (F t) x • pathField e F G t A a x) := by
  set w := formField (F t) A hA with hwdef
  set q := extendedHessianEnd (e := F t) isConnection_trivial w
  have hw : ∀ x, (w x).1 0 = 0 ∧ ∀ a : Fin 3, (w x).1 a.succ = A a x := fun x =>
    ⟨congrFun (congrArg Prod.fst (toPair_formField (e := F t) hA)) x,
      fun a => congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := F t) hA)) a) x⟩
  have hq : ∀ a x, (q x).1 a.succ = starCovCurl (F t) 0 A a x := fun a x => by
    show (toPair q).2 a x = _
    rw [toPair_extendedHessianEnd, toPair_formField]
    simp [extendedHessian, covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def,
      mfderiv_const, Ring.lie_def]
    exact add_zero (0 : ℍ[ℝ])
  have hstar : ∀ a x, starCurvature (F t) A a x =
      starCovCurl (F t) 0 A a x + ⁅A (a + 1) x, A (a + 2) x⁆ := fun a x => by
    simp only [starCurvature, starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero,
      sub_zero, add_zero]
  rw [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show ((formPart (frameFields e (F t) q) + movingTerm e F hF hG t
      (frameFields e (F t) w)) x).1 0 = 0
    simp [movingTerm, driftTerm, inverseRoot, fromGradient, bracketValue, (hw x).1,
      Ring.lie_def]
  · show ((formPart (frameFields e (F t) q) + movingTerm e F hF hG t
      (frameFields e (F t) w)) x).1 a.succ = _
    have hgr : ∀ b, (formField e (G t (toPair (mulField _ (contMDiff_slice
        (isSmoothFamily_multipliers F hF).2.2.1 t) (frameFields e (F t) w))).2)
        (hG t _ (isSmoothPair_toPair (e := e) _).2.2) x).1 b.succ =
          G t (matForm (fun x => (e.transition (F t) x)⁻¹) A) b x := fun b => by
      refine (congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := e)
        (hG t _ (isSmoothPair_toPair (e := e) _).2.2))) b) x).trans ?_
      show G t _ b x = _
      rw [toPair_intoGradient F hF t w, hwdef, toPair_formField]
    have hr := (rootDensity_pos e (F t) x).ne'
    simp only [movingTerm, FrameFields.coe_add, Pi.add_apply, mulField_apply,
      Submodule.coe_add, PiLp.add_apply, driftTerm, fromGradient, _root_.add_apply,
      coe_pairMultiplier, Fin.cons_succ, hgr, frameFields_apply, formPart_apply, coe_formValue,
      Submodule.coe_smul,
      PiLp.smul_apply, hq, (hw x).2, inverseRoot, _root_.smul_apply, ContinuousLinearMap.id_apply,
      bracketMap_apply, coe_hessianBracket, pathField, pathGradient, hstar, matForm]
    simp [bracketValue, (hw x).1, (hw x).2, Ring.lie_def, Finset.smul_sum, smul_smul,
      cofactorField, mul_comm]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    match_scalars <;> field_simp <;> ring

/-- **The linearised equation** on the fields of `e`: at a connection the moving Hessian, the
drift, the brackets with the connection and the moved derivative of the gradient make the velocity
of the density and the linearised operator of the path. -/
theorem toPair_frameHessian_add_linearTerm (t : ℝ) {A : Form M} (hA : IsConnection A)
    (w : PairFields (F t)) {W : Form M} (hW : IsConnection W)
    (hd : ∀ a x, HasDerivAt (fun s : ℝ =>
      G t (matForm (fun y => (e.transition (F t) y)⁻¹) (A + s • (toPair w).2)) a x) (W a x) 0) :
    toPair (frameHessian e (F t) (frameFields e (F t) w) +
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t)
            (frameFields e (F t) w) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap (frameFields e (F t) (formField (F t) A hA)) (frameFields e (F t) w)) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t)
            (formField e W hW))) =
      ((fun x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).1 x +
          rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).1 x),
        fun a x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).2 a x +
          rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).2 a x) := by
  set u := formField (F t) A hA
  set q := extendedHessianEnd (e := F t) isConnection_trivial w + bracketMap u w with hqdef
  have hq : toPair q = extendedHessian (F t) A (toPair w) := by
    rw [hqdef, ← extendedHessianEnd_add isConnection_trivial hA, toPair_extendedHessianEnd]
    exact congrArg (fun B => extendedHessian (F t) B (toPair w)) (zero_add A)
  have hder : ∀ a x, deriv (fun s : ℝ => pathGradient e F G t (A + s • (toPair w).2) a x) 0 =
      ∑ b, cofactorField e (F t) x a b • W b x := fun a x => by
    refine HasDerivAt.deriv ?_
    exact HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (hd b x).const_smul (cofactorField e (F t) x a b)
  have hWx : ∀ b x, (formField e W hW x).1 b.succ = W b x ∧ (formField e W hW x).1 0 = 0 :=
    fun b x => ⟨congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := e) hW)) b) x,
      congrFun (congrArg Prod.fst (toPair_formField (e := e) hW)) x⟩
  rw [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · have h0 : (extendedHessian (F t) A (toPair w)).1 x =
        (extendedHessianEnd (e := F t) isConnection_trivial w x).1 0 +
          (hessianBracket (u x) (w x) : PairValue) 0 :=
      (congrFun (congrArg Prod.fst hq) x).symm
    have hr := (rootDensity_pos e (F t) x).ne'
    show ((frameFields e (F t) (extendedHessianEnd isConnection_trivial w) + _) x).1 0 = _
    simp only [FrameFields.coe_add, Pi.add_apply, mulField_apply, Submodule.coe_add,
      PiLp.add_apply, driftTerm, fromGradient, inverseRoot, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, coe_pairMultiplier, Fin.cons_zero,
      (hWx 0 x).2, bracketMap_apply, frameFields_apply, Submodule.coe_smul,
      PiLp.smul_apply, pathOperatorAt, Prod.fst_add, h0, smul_add, smul_zero, add_zero,
      show (toPair w).1 x = (w x).1 0 from rfl, smul_smul]
    simp only [map_smul, _root_.smul_apply, Submodule.coe_smul, PiLp.smul_apply, smul_smul]
    match_scalars <;> field_simp
  · have h0 : (extendedHessian (F t) A (toPair w)).2 a x =
        (extendedHessianEnd (e := F t) isConnection_trivial w x).1 a.succ +
          (hessianBracket (u x) (w x) : PairValue) a.succ :=
      (congrFun (congrFun (congrArg Prod.snd hq) a) x).symm
    have hr := (rootDensity_pos e (F t) x).ne'
    show ((frameFields e (F t) (extendedHessianEnd isConnection_trivial w) + _) x).1 a.succ = _
    simp only [FrameFields.coe_add, Pi.add_apply, mulField_apply, Submodule.coe_add,
      PiLp.add_apply, driftTerm, fromGradient, inverseRoot, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, coe_pairMultiplier, Fin.cons_succ,
      (hWx _ x).1, bracketMap_apply, frameFields_apply, Submodule.coe_smul,
      PiLp.smul_apply, pathOperatorAt, Prod.snd_add, h0, smul_add, matForm, hder,
      show ∀ b, (toPair w).2 b x = (w x).1 b.succ from fun _ => rfl, Finset.smul_sum, smul_smul]
    simp only [map_smul, _root_.smul_apply, Submodule.coe_smul, PiLp.smul_apply, smul_smul,
      Fin.sum_univ_three]
    match_scalars <;> field_simp

variable [T2Space M] [ConnectedSpace M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] hF in
/-- The multipliers of a time are those of its frame. -/
theorem frameMultipliers_congr {s t : ℝ} (h : F s = F t) :
    inverseRoot e F s = inverseRoot e F t ∧ intoGradient e F s = intoGradient e F t ∧
      fromGradient e F s = fromGradient e F t := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩ <;>
    simp only [inverseRoot, intoGradient, fromGradient, h]

omit hF in
/-- The lifts of a family of multipliers that is constant on both rays. -/
theorem exists_multiplier_lifts {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    {Z : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues} (hZ : IsSmoothFamily Z)
    (hl : ∀ t, t ≤ -R → Z t = Z (-R)) (hr : ∀ t, R ≤ t → Z t = Z R) :
    ∃ L : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e), Continuous L ∧
      (∀ t (u : PairFields e),
        L t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice hZ t) u)) ∧
      (∃ C, ∀ t, ‖L t‖ ≤ C) ∧ (∀ t, R ≤ t → L t = L R) ∧ ∀ t, t ≤ -R → L t = L (-R) := by
  obtain ⟨L, hc, hL, he, hb⟩ := exists_continuous_pointwise_lifts (e := e)
    (isConnection_trivial (M := M)) hZ hn
  exact ⟨L, hc, hL, hb R hl hr, fun t ht => he t R (hr t ht), fun t ht => he t (-R) (hl t ht)⟩

include hF in
/-- The lifts of the four multipliers of the equation, with one bound. -/
theorem exists_equationLifts {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R) :
    ∃ (L P K K' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (C : ℝ),
      Continuous L ∧ Continuous P ∧ Continuous K ∧ Continuous K' ∧
      (∀ t, ‖L t‖ ≤ C ∧ ‖P t‖ ≤ C ∧ ‖K t‖ ≤ C ∧ ‖K' t‖ ≤ C) ∧
      (∀ t (u : PairFields e),
        L t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) u) ∧
          P t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t) u) ∧
          K t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) u) ∧
          K' t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) u)) ∧
      (∀ t, R ≤ t → L t = L R ∧ P t = P R ∧ K t = K R ∧ K' t = K' R) ∧
      ∀ t, t ≤ -R → L t = L (-R) ∧ P t = P (-R) ∧ K t = K (-R) ∧ K' t = K' (-R) := by
  obtain ⟨hZ, hρ, hI, hJ⟩ := isSmoothFamily_multipliers F hF
  obtain ⟨L, hLc, hL, ⟨C₁, hC₁⟩, hLr, hLl⟩ := exists_multiplier_lifts hn hZ
    (fun t ht => (driftTerm_eq_zero_of_ray F hF).2 hl t ht |>.trans
      ((driftTerm_eq_zero_of_ray F hF).2 hl _ le_rfl).symm)
    (fun t ht => (driftTerm_eq_zero_of_ray F hF).1 hr t ht |>.trans
      ((driftTerm_eq_zero_of_ray F hF).1 hr _ le_rfl).symm)
  have hml : ∀ t, t ≤ -R → inverseRoot e F t = inverseRoot e F (-R) ∧
      intoGradient e F t = intoGradient e F (-R) ∧ fromGradient e F t = fromGradient e F (-R) :=
    fun t ht => frameMultipliers_congr F (hl t ht)
  have hmr : ∀ t, R ≤ t → inverseRoot e F t = inverseRoot e F R ∧
      intoGradient e F t = intoGradient e F R ∧ fromGradient e F t = fromGradient e F R :=
    fun t ht => frameMultipliers_congr F (hr t ht)
  obtain ⟨P, hPc, hP, ⟨C₂, hC₂⟩, hPr, hPl⟩ := exists_multiplier_lifts (R := R) hn hρ
    (fun t ht => (hml t ht).1) fun t ht => (hmr t ht).1
  obtain ⟨K', hK'c, hK', ⟨C₃, hC₃⟩, hK'r, hK'l⟩ := exists_multiplier_lifts (R := R) hn hI
    (fun t ht => (hml t ht).2.1) fun t ht => (hmr t ht).2.1
  obtain ⟨K, hKc, hK, ⟨C₄, hC₄⟩, hKr, hKl⟩ := exists_multiplier_lifts (R := R) hn hJ
    (fun t ht => (hml t ht).2.2) fun t ht => (hmr t ht).2.2
  exact ⟨L, P, K, K', max (max C₁ C₂) (max C₄ C₃), hLc, hPc, hKc, hK'c,
    fun t => ⟨(hC₁ t).trans (le_max_of_le_left (le_max_left _ _)),
      (hC₂ t).trans (le_max_of_le_left (le_max_right _ _)),
      (hC₄ t).trans (le_max_of_le_right (le_max_left _ _)),
      (hC₃ t).trans (le_max_of_le_right (le_max_right _ _))⟩,
    fun t u => ⟨hL t u, hP t u, hK t u, hK' t u⟩,
    fun t ht => ⟨hLr t ht, hPr t ht, hKr t ht, hK'r t ht⟩,
    fun t ht => ⟨hLl t ht, hPl t ht, hKl t ht, hK'l t ht⟩⟩

/-- **The field of a moving equation on an order of the scale.**  For a path of frames constant
before `-R` and after `R`, and a path of gradients given on the order by maps whose values and
derivatives are jointly continuous and Lipschitz on balls uniformly in the time, so are the field
and the brackets of the moving gauge fixing; both are constant on a ray on which the gradient is.
At a form the derivative and the brackets give the linearised equation. -/
theorem exists_movingFieldMap {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΨd : ∀ t, Differentiable ℝ (Ψ t)) (hΨc : Continuous (Function.uncurry Ψ))
    (hΨD : Continuous (Function.uncurry fun t => fderiv ℝ (Ψ t)))
    (hΨb : ∀ r, ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖)
    (hΨ : ∀ t (u : PairFields e),
      Ψ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (formField e (G t (toPair u).2) (hG t _ (isSmoothPair_toPair u).2.2))) :
    ∃ (Φ : ℝ → Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t, Differentiable ℝ (Φ t)) ∧ Continuous (Function.uncurry Φ) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)) ∧ Continuous Λ ∧
      (∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖) ∧
      (∀ t u, Φ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingTerm e F hF hG t u)) ∧
      (∀ t, R ≤ t → Ψ t = Ψ R → Φ t = Φ R ∧ Λ t = Λ R) ∧
      (∀ t, t ≤ -R → Ψ t = Ψ (-R) → Φ t = Φ (-R) ∧ Λ t = Λ (-R)) ∧
      ∀ t (b : Form M) (hb : IsConnection b) (v w : PairFields e),
        fderiv ℝ (Ψ t)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
                (formField e b hb)))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
              (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) v)) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n w →
        fderiv ℝ (Φ t)
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (formField e b hb))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) +
            Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (formField e b hb))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) v +
              mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
                (bracketMap (formField e b hb) v) +
              mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) w) := by
  obtain ⟨L, P, K, K', C, hLc, hPc, hKc, hK'c, hC, hv, hright, hleft⟩ :=
    exists_equationLifts F hF hn hl hr
  obtain ⟨Φ, Λ, hΦd, hΦc, hΦD, hΛc, hΦb, hval, hcongr, hder⟩ := exists_lowerOrderField_of_lifts
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n)
    (B := SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap isConnection_trivial hn))
    (f := SolvableOperator.scaleMap (isJetBounded_formPart.isScaleBounded isConnection_trivial hn))
    (q := bracketMap) (p := formPart)
    (fun u v => SolvableOperator.scaleMap₂_embed _ u v)
    (fun u => SolvableOperator.scaleMap_embed _ u) hLc hPc hKc hK'c hC
    (fun t u => (hv t u).1) (fun t u => (hv t u).2.1) (fun t u => (hv t u).2.2.1)
    (fun t u => (hv t u).2.2.2) hΨd hΨc hΨD hΨb
  refine ⟨Φ, Λ, hΦd, hΦc, hΦD, hΛc, hΦb, fun t u => hval t u _ (hΨ t _),
    fun t ht hΨt => (hright t ht).elim fun h1 h => hcongr t R h1 h.1 h.2.1 h.2.2 hΨt,
    fun t ht hΨt => (hleft t ht).elim fun h1 h => hcongr t (-R) h1 h.1 h.2.1 h.2.2 hΨt,
    fun t b hb v w hw => (hder t (formField e b hb) v w hw).trans ?_⟩
  rw [formPart_formField, bracketMap_gaugePart_add hb v]

end FarTopology.InstantonClosed

end
