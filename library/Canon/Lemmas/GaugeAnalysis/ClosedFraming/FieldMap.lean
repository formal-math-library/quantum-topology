/-
The field of the flow equation as a smooth map of an order of the scale.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Linearise
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NonlinearMap

/-!
# The field of the flow equation

Near a connection `β` the flow equation with gauge fixing reads `u' = T u + Φ u` on fields, `T`
the extended Hessian at `β`: the part `Φ` has no row of gauge fixing and is the curvature at `β`,
the brackets of second order and the gradient.  On every order of the scale from the second it is
smooth with derivatives bounded on bounded sets, and its derivative at a form together with the
brackets of the gauge fixing moved along with the form is the Hessian there less `T`.

## Main definitions

* `FarTopology.InstantonClosed.formPart`: the form part of a field.
* `FarTopology.InstantonClosed.fieldTerm`: the part `Φ` on smooth fields.

## Main results

* `FarTopology.InstantonClosed.toPair_extendedHessianEnd_add_fieldTerm`: the flow equation.
* `FarTopology.InstantonClosed.exists_fieldMap`: the smooth map on the scale.
* `FarTopology.InstantonClosed.exists_lipschitzOnWith_of_bound`: its Lipschitz constants.
-/

open Set Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Calculus

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The derivatives of the identity are bounded on bounded sets. -/
theorem norm_iteratedFDeriv_id_le (k : ℕ) {R : ℝ} {x : X} (hx : ‖x‖ ≤ R) :
    ‖iteratedFDeriv ℝ k id x‖ ≤ |R| + 1 := by
  rcases k with _ | _ | k
  · rw [norm_iteratedFDeriv_zero]
    exact (hx.trans (le_abs_self R)).trans (le_add_of_nonneg_right zero_le_one)
  · rw [norm_iteratedFDeriv_one, fderiv_id]
    exact (ContinuousLinearMap.norm_id_le).trans (le_add_of_nonneg_left (abs_nonneg R))
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (id : X → X) =
      fun _ => ContinuousLinearMap.id ℝ X from funext fun _ => fderiv_id,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    positivity

/-- A quadratic map is smooth with derivatives bounded on bounded sets. -/
theorem contDiff_quadratic (W : X →L[ℝ] X →L[ℝ] Y) :
    ContDiff ℝ ∞ (fun x => W x x) ∧
      (∀ x y, fderiv ℝ (fun x => W x x) x y = W x y + W y x) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (fun x => W x x) x‖ ≤ C := by
  refine ⟨W.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id), fun x y => ?_,
    fun k R => ?_⟩
  · have h : HasFDerivAt (fun x => W x x) _ x :=
      W.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
    rw [h.fderiv]
    simp
  · refine ⟨‖W‖ * ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * (|R| + 1) * (|R| + 1),
      fun x hx => ?_⟩
    refine (W.norm_iteratedFDeriv_le_of_bilinear (f := id) (g := id) contDiff_id contDiff_id x
      (n := k) le_top).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_id_le l hx) (Nat.cast_nonneg _))
        (norm_iteratedFDeriv_id_le _ hx) (norm_nonneg _) (by positivity)) (norm_nonneg W)

/-- A sum of maps with derivatives bounded on bounded sets has such derivatives. -/
theorem exists_bound_iteratedFDeriv_add {f g : X → Y} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k f x‖ ≤ C)
    (hgb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k g x‖ ≤ C) (k : ℕ) (R : ℝ) :
    ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfb k R
  obtain ⟨D, hD⟩ := hgb k R
  refine ⟨C + D, fun x hx => ?_⟩
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    (hg.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))

/-- The derivatives of a constant are bounded. -/
theorem exists_bound_iteratedFDeriv_const (y : Y) (k : ℕ) (R : ℝ) :
    ∃ C, ∀ x : X, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (fun _ : X => y) x‖ ≤ C := by
  refine ⟨‖y‖, fun x _ => ?_⟩
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    exact norm_nonneg y

/-- A field of brackets of second order, a constant and a smooth map, read on a subspace. -/
theorem exists_quadraticField {S : Type*} [AddCommGroup S] [Module ℝ S] (E : S →ₗ[ℝ] X)
    {B : X →L[ℝ] X →L[ℝ] X} {F : X →L[ℝ] X} {q : S →ₗ[ℝ] S →ₗ[ℝ] S} {f : S →ₗ[ℝ] S}
    (hB : ∀ u v, B (E u) (E v) = E (q u v)) (hF : ∀ u, F (E u) = E (f u)) (c : S) {Ψ : X → X}
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Ψ x‖ ≤ C) {g : S → S}
    (hg : ∀ u, Ψ (E u) = E (g u)) {g' : S → S → S}
    (hg' : ∀ u v, fderiv ℝ Ψ (E u) (E v) = E (g' u v)) :
    ∃ (Φ : X → X) (Λ : X →L[ℝ] X →L[ℝ] X), ContDiff ℝ ∞ Φ ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C) ∧
      (∀ u, Φ (E u) = E (q (f u) (u - (1 / 2 : ℝ) • f u) + (c + g u))) ∧
      (∀ u v, Λ (E u) (E v) = E (q u v - f (q u v))) ∧
      ∀ u v, fderiv ℝ Φ (E u) (E v) + Λ (E u) (E v) =
        E (q (f u) (v - (1 / 2 : ℝ) • f v) + q (f v) (u - (1 / 2 : ℝ) • f u) + g' u v +
          (q u v - f (q u v))) := by
  obtain ⟨hQ, hQd, hQb⟩ :=
    contDiff_quadratic (((B.comp F).flip).comp (1 - (1 / 2 : ℝ) • F)).flip
  have h1 : ContDiff ℝ ∞ ((fun _ : X => E c) + Ψ) := contDiff_const.add hΨ
  have hBF : ∀ u w, B (F (E u)) (E w - (1 / 2 : ℝ) • F (E w)) =
      E (q (f u) (w - (1 / 2 : ℝ) • f w)) := fun u w => by
    rw [hF, hF, ← map_smul E, ← map_sub E, hB]
  have hΛ : ∀ u v, ((ContinuousLinearMap.compL ℝ X X X (1 - F)).comp B) (E u) (E v) =
      E (q u v - f (q u v)) := fun u v => by
    show B (E u) (E v) - F (B (E u) (E v)) = _
    rw [hB, hF, map_sub]
  refine ⟨_, _, hQ.add h1, exists_bound_iteratedFDeriv_add hQ h1 hQb
    (exists_bound_iteratedFDeriv_add contDiff_const hΨ (exists_bound_iteratedFDeriv_const (E c))
      hb), fun u => ?_, hΛ, fun u v => ?_⟩
  · show B (F (E u)) (E u - (1 / 2 : ℝ) • F (E u)) + (E c + Ψ (E u)) = _
    rw [hBF, hg, map_add E, map_add E]
  · rw [fderiv_fun_add (hQ.differentiable (by simp) _) (h1.differentiable (by simp) _),
      fderiv_add (differentiableAt_const _) (hΨ.differentiable (by simp) _), fderiv_const_apply,
      zero_add, add_apply, hQd, hΛ, hg']
    show B (F (E u)) (E v - (1 / 2 : ℝ) • F (E v)) +
      B (F (E v)) (E u - (1 / 2 : ℝ) • F (E u)) + _ + _ = _
    simp only [hBF, map_add]

/-- **A smooth map with derivatives bounded on bounded sets is Lipschitz on balls**, and so is
its derivative. -/
theorem exists_lipschitzOnWith_of_bound {Φ : X → Y} (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K Φ (Metric.closedBall 0 R) ∧
      LipschitzOnWith K (fderiv ℝ Φ) (Metric.closedBall 0 R) := by
  obtain ⟨C, hC⟩ := hb 1 R
  obtain ⟨D, hD⟩ := hb 2 R
  refine ⟨(max C D).toNNReal, ?_, ?_⟩
  · refine (convex_closedBall (0 : X) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hΦ.differentiable (by simp) x) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    rw [← norm_iteratedFDeriv_one]
    exact (hC x (mem_closedBall_zero_iff.1 hx)).trans (le_max_left C D)
  · have hd : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (by simp)
    refine (convex_closedBall (0 : X) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hd.differentiable (by simp) x) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hD x (mem_closedBall_zero_iff.1 hx)).trans (le_max_right C D)

end Calculus

/-- The form part of four imaginary quaternions. -/
def formValue : imaginaryValues →L[ℝ] imaginaryValues :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨WithLp.toLp 2 (Fin.cons 0 fun a : Fin 3 => v.1 a.succ),
        fun k => Fin.cases Quaternion.re_zero (fun a => v.2 a.succ) k⟩
      map_add' := fun v w => Subtype.ext <| PiLp.ext <| Fin.cases (by simp) fun a => by simp
      map_smul' := fun c v => Subtype.ext <| PiLp.ext <| Fin.cases (by simp) fun a => by simp }

/-- The value of the form part. -/
@[simp]
theorem coe_formValue (v : imaginaryValues) :
    (formValue v : PairValue) = WithLp.toLp 2 (Fin.cons 0 fun a : Fin 3 => v.1 a.succ) := rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The form part of a field. -/
def formPart : End ℝ (PairFields e) where
  toFun u := FrameFields.mk e.isFrame (fun x => formValue (u x))
    (formValue.contMDiff.comp u.contMDiff)
  map_add' u v := FrameFields.ext' <| funext fun x => by simp
  map_smul' c u := FrameFields.ext' <| funext fun x => by simp

omit [MeasurableSpace M] [BorelSpace M] in
/-- The form part is taken point by point. -/
@[simp]
theorem formPart_apply (u : PairFields e) (x : M) : formPart u x = formValue (u x) := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the form part. -/
theorem toPair_formPart (u : PairFields e) : toPair (formPart u) = (0, (toPair u).2) :=
  Prod.ext (funext fun x => by show (formPart u x).1 0 = 0; simp)
    (funext fun a => funext fun x => by show (formPart u x).1 a.succ = (u x).1 a.succ; simp)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field of a form is its own form part. -/
theorem formPart_formField {b : Form M} (hb : IsConnection b) :
    formPart (formField e b hb) = formField e b hb :=
  toPair_injective <| by rw [toPair_formPart, toPair_formField]

variable [CompactSpace M]

/-- The form part has order zero. -/
theorem isJetBounded_formPart : IsJetBounded (formPart (e := e)) :=
  isJetBounded_of_pointwise (Z := fun _ => formValue) contMDiff_const fun _ _ => rfl

variable (P : PerturbationFamily e) (π : P.Element) {β : Form M} (hβ : IsConnection β)

/-- The terms of the flow equation other than the extended Hessian at `β`. -/
def fieldTerm (u : PairFields e) : PairFields e :=
  bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u) +
    formField e (starCurvature e β + P.gradient π (β + (toPair u).2))
      ((isConnection_starCurvature hβ).add
        (P.isConnection_gradient π (isConnection_add_snd_toPair hβ u)))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The brackets of second order. -/
theorem toPair_bracketMap_formPart (u : PairFields e) :
    toPair (bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u)) = (0, fun a x =>
      ⁅(toPair u).2 (a + 1) x, (toPair u).2 (a + 2) x⁆ +
        ⁅(toPair u).2 a x, (toPair u).1 x⁆) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show (bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u) x).1 0 = 0
    simp [bracketValue, Ring.lie_def]
  · show (bracketMap (formPart u) (u - (1 / 2 : ℝ) • formPart u) x).1 a.succ =
      ⁅(u x).1 (a + 1).succ, (u x).1 (a + 2).succ⁆ + ⁅(u x).1 a.succ, (u x).1 0⁆
    simp [bracketValue, Ring.lie_def]
    module

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- At a form the derivative of the brackets of second order and the brackets of the moving gauge
fixing make the brackets. -/
theorem bracketMap_gaugePart_add {b : Form M} (hb : IsConnection b) (v : PairFields e) :
    bracketMap (formField e b hb) (v - (1 / 2 : ℝ) • formPart v) +
        bracketMap (formPart v) (formField e b hb - (1 / 2 : ℝ) • formField e b hb) +
      (bracketMap (formField e b hb) v - formPart (bracketMap (formField e b hb) v)) =
      bracketMap (formField e b hb) v := by
  suffices h : bracketMap (formField e b hb) (v - (1 / 2 : ℝ) • formPart v) +
      bracketMap (formPart v) (formField e b hb - (1 / 2 : ℝ) • formField e b hb) =
        formPart (bracketMap (formField e b hb) v) by
    rw [h]; abel
  refine FrameFields.ext' (funext fun x => ?_)
  have h0 : (formField e b hb x).1 0 = 0 :=
    congrFun (congrArg Prod.fst (toPair_formField (e := e) hb)) x
  simp only [FrameFields.coe_add, FrameFields.coe_sub, FrameFields.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, bracketMap_apply, formPart_apply]
  refine Subtype.ext (PiLp.ext fun k => Fin.cases ?_ (fun a => ?_) k)
  · simp [bracketValue, Fin.sum_univ_three, Ring.lie_def]
    module
  · simp [bracketValue, Ring.lie_def, h0]
    module

omit [CompactSpace M] in
/-- The field of the gradient of the trivial perturbation. -/
theorem formField_gradient_zero {A : Form M} (hA : IsConnection (P.gradient 0 A)) :
    formField e (P.gradient 0 A) hA = 0 := toPair_injective <| by
  rw [toPair_formField, map_zero]
  exact Prod.ext rfl
    (funext fun a => funext fun y => (tsum_congr fun i => zero_smul ℝ _).trans tsum_zero)

omit [CompactSpace M] in
/-- **The flow equation on fields**: the extended Hessian at `β` and the field term give the
vector field and the gauge direction at the sum. -/
theorem toPair_extendedHessianEnd_add_fieldTerm (u : PairFields e) :
    toPair (extendedHessianEnd hβ u + fieldTerm P π hβ u) =
      ((extendedHessian e β (toPair u)).1, vectorField P π (β + (toPair u).2) +
        covDeriv e (β + (toPair u).2) (toPair u).1) := by
  rw [map_add, fieldTerm, map_add, toPair_extendedHessianEnd, toPair_bracketMap_formPart,
    toPair_formField]
  refine Prod.ext (by simp) (funext fun a => funext fun x => ?_)
  simp only [Prod.snd_add, Pi.add_apply]
  rw [vectorField_add_covDeriv P π hβ (isSmoothPair_toPair u)]
  simp only [vectorField, hessian, cylinderRemainder, gradientRemainder, Prod.snd_add,
    Pi.add_apply, Pi.sub_apply]
  abel

/-- The derivative of the field term at a form and the brackets of the moving gauge fixing give
the Hessian there less the extended Hessian at `β`. -/
theorem fieldTerm_deriv_add {b : Form M} (hb : IsConnection b) (v : PairFields e) :
    bracketMap (formField e b hb) (v - (1 / 2 : ℝ) • formPart v) +
          bracketMap (formPart v) (formField e b hb - (1 / 2 : ℝ) • formField e b hb) +
        gradientDerivEnd P π (hβ.add hb) v +
      (bracketMap (formField e b hb) v - formPart (bracketMap (formField e b hb) v)) =
    hessianEnd P π (hβ.add hb) v - extendedHessianEnd hβ v := by
  rw [hessianEnd, LinearMap.add_apply, extendedHessianEnd_add hβ hb v]
  refine (add_right_comm _ _ _).trans ?_
  rw [bracketMap_gaugePart_add hb v]
  abel

variable [T2Space M] [ConnectedSpace M]

/-- **The field of the flow equation on an order of the scale.**  It is smooth with derivatives
bounded on bounded sets, and at a form its derivative and the brackets of the moving gauge fixing
give the Hessian there less the extended Hessian at `β`. -/
theorem exists_fieldMap {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Φ : Completion (PairFields e) → Completion (PairFields e))
      (Λ : Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ContDiff ℝ ∞ Φ ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C) ∧
      (∀ u, Φ ((solvableOperator_extendedHessianEnd hβ).embed n u) =
        (solvableOperator_extendedHessianEnd hβ).embed n (fieldTerm P π hβ u)) ∧
      (∀ u v, Λ ((solvableOperator_extendedHessianEnd hβ).embed n u)
          ((solvableOperator_extendedHessianEnd hβ).embed n v) =
        (solvableOperator_extendedHessianEnd hβ).embed n
          (bracketMap u v - formPart (bracketMap u v))) ∧
      ∀ (b : Form M) (hb : IsConnection b) (v : PairFields e),
        fderiv ℝ Φ ((solvableOperator_extendedHessianEnd hβ).embed n (formField e b hb))
            ((solvableOperator_extendedHessianEnd hβ).embed n v) +
          Λ ((solvableOperator_extendedHessianEnd hβ).embed n (formField e b hb))
            ((solvableOperator_extendedHessianEnd hβ).embed n v) =
        (solvableOperator_extendedHessianEnd hβ).embed n
          (hessianEnd P π (hβ.add hb) v - extendedHessianEnd hβ v) := by
  obtain ⟨G, hGc, hGb, hG0, hGd⟩ := exists_contDiff_gradientMap P hβ hn
  have hΨd : ∀ x y, fderiv ℝ (fun x => G (π, x)) x y = fderiv ℝ G (π, x) (0, y) := fun x y => by
    rw [show fderiv ℝ (fun x => G (π, x)) x = _ from
      ((hGc.differentiable (by simp) (π, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right π x)).fderiv]
    rfl
  obtain ⟨Φ, Λ, hΦc, hΦb, hΦ, hΛ, hd⟩ := exists_quadraticField
    ((solvableOperator_extendedHessianEnd hβ).embed n)
    (B := SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap hβ hn))
    (F := SolvableOperator.scaleMap ((isJetBounded_formPart (e := e)).isScaleBounded hβ hn))
    (fun u v => SolvableOperator.scaleMap₂_embed _ u v)
    (fun u => SolvableOperator.scaleMap_embed _ u)
    (formField e (starCurvature e β) (isConnection_starCurvature hβ))
    (hGc.comp (contDiff_prodMk_right π)) (exists_bound_iteratedFDeriv_slice hGc hGb π) (hG0 π)
    (fun u v => (hΨd _ _).trans (hGd π 0 u v))
  refine ⟨Φ, Λ, hΦc, hΦb, fun u => ?_, hΛ, fun b hb v => ?_⟩
  · refine (hΦ u).trans (congrArg _ ?_)
    exact congrArg _ (toPair_injective (by simp [toPair_formField]))
  · refine (hd _ v).trans (congrArg _ ?_)
    have h2 : β + (toPair (formField e b hb)).2 = β + b := by rw [toPair_formField]
    rw [formPart_formField, formField_gradient_zero, zero_add,
      (hessianEnd_apply_congr P π (hβ.add hb) (isConnection_add_snd_toPair hβ _) h2 v).2,
      fieldTerm_deriv_add P π hβ hb v]

end FarTopology.InstantonClosed

end
