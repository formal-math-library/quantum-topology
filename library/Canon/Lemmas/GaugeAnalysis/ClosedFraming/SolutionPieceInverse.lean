/-
The inverse of the linearised equation of a solution as a piece for gluing.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameOrders
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyOperator
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingOrder
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingScale
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingFieldMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingSolution

/-!
# The inverse at a solution of interpolating data

In an order of the scale the linearised equation of a solution is that of the moving Hessian with
the lifted term of order zero.  Along frames constant outside a bounded interval bounded solutions gain the
order, so where the equation in order zero is uniquely solvable its bounded solution in the order
depends on the right hand side by a bounded operator, the operator of solutions that gluing takes.

## Main results

* `FarTopology.InstantonClosed.exists_solutionOperator_movingOrderHessian`: the operator.
* `FarTopology.InstantonClosed.exists_solutionOperator_homotopy`: the operator along interpolating
  data, from unique solvability in order zero.
* `FarTopology.InstantonClosed.inclusion_pow_apply_of_embed`: the lift of a term of order zero.
* `FarTopology.InstantonClosed.linearTerm_eq_neg_homotopyTerm`: the linearised field of gluing is
  the term beside the moving Hessian.
-/

open Set UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The operator of solutions in an order**, from unique solvability in order zero and the gain
of the order. -/
theorem exists_solutionOperator_movingOrderHessian (F : ℝ → OrientedFrame o)
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {n : ℕ}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (B' t x) =
      B t (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e F) B f v)
    (hlift : ∀ f' v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e F) B (fun t =>
        ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
          (f' t)) v →
        ∃ v' : ℝ →ᵇ Completion (PairFields e), ∀ t,
          ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
            (v' t) = v t) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      ∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e F n) B' f v ↔ v = R f := by
  have h : movingHessian e F = fun t => toCompletion ∘ₗ (-(frameHessian e (F t))) :=
    funext fun t => by rw [movingHessian, LinearMap.comp_neg]
  rw [h] at h0 hlift
  exact exists_movingSolutionOperator (continuous_movingOrderHessian e F hF n) B' fun f =>
    existsUnique_isWeakPath_order _ hB h0 hlift f

/-- **The lift of a term of order zero.**  A path of an order which is the endomorphisms on the
fields lifts their extensions. -/
theorem inclusion_pow_apply_of_embed {n : ℕ} {K : ℝ → Module.End ℝ (PairFields e)}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) = (K t u : Completion _))
    (hB' : ∀ t (u : PairFields e),
      B' t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n (K t u))
    (t : ℝ) (x : Completion (PairFields e)) :
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) (B' t x) =
      B t (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x) :=
  ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).denseRange_embed
    n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => by
      rw [hB', inclusion_pow_embed_self, inclusion_pow_embed_self, hB]

/-- **Solutions gain the order**: along frames constant outside a bounded interval a bounded
solution in order zero whose right hand side and term lift to an order lifts to that order. -/
theorem exists_lift_of_constant_ends (F : ℝ → OrientedFrame o)
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
    (hFc : ∀ t, F t = F (max (-a) (min a t))) {n : ℕ}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (B' t x) =
      B t (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    {f' v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeakPath toCompletion (movingHessian e F) B (fun t =>
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) (f' t))
      v) :
    ∃ v' : ℝ →ᵇ Completion (PairFields e), ∀ t,
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) (v' t) =
        v t := by
  obtain ⟨As, -, -, hAs⟩ := exists_orderPaths F hF hFc
  have hp : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFc t, min_eq_left ht, max_eq_right (by linarith)]
  have hm : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFc t, max_eq_left ((min_le_right _ _).trans ht)]
  refine exists_lift_movingHessian F hp hm (hAs 0) (p := 0) (q := n) (Or.inl rfl)
    (Or.inr ⟨⟨_, hAs _⟩, _, hAs _⟩) hB (f := f') (y := v) fun φ t => ?_
  simp only [pow_zero, one_apply_eq_self, Pi.zero_apply, _root_.zero_apply, inner_zero_left,
    sub_zero, inner_sub_left]
  exact (hv φ t).congr_deriv (sub_right_comm _ _ _)

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [T2Space M] in
/-- **The linearised field of gluing** along interpolating data is minus the term which stands
beside the moving Hessian in their linearised equation. -/
theorem linearTerm_eq_neg_homotopyTerm (t : ℝ) {A : Form M} (hA : IsConnection A)
    (v : PairFields e) {W : Form M} (hW : IsConnection W)
    (hd : ∀ a x, HasDerivAt (fun s : ℝ =>
      H.baseGradient t (matForm (fun y => (e.transition (H.frame t) y)⁻¹)
        (A + s • (toPair ((frameFields e (H.frame t)).symm v)).2)) a x) (W a x) 0) :
    mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).1 t) v +
        mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
          (bracketMap (frameFields e (H.frame t) (formField (H.frame t) A hA)) v) +
        mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.2.2 t)
          (formField e W hW) =
      -homotopyTerm H t hA v := by
  obtain ⟨w, rfl⟩ := (frameFields e (H.frame t)).surjective v
  rw [LinearIsometryEquiv.symm_apply_apply] at hd
  refine eq_neg_of_add_eq_zero_left ((add_right_inj (frameHessian e (H.frame t)
    (frameFields e (H.frame t) w) - homotopyTerm H t hA (frameFields e (H.frame t) w))).1 ?_)
  rw [add_zero, ← add_assoc, sub_add_eq_add_sub, sub_add_cancel]
  refine toPair_injective ((toPair_frameHessian_add_linearTerm H.frame H.smooth_frame t hA w hW
    hd).trans ?_)
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  all_goals simp only [(hasDerivAt_rootDensity H t x).deriv]
  · show _ = ((frameHessian e (H.frame t) (frameFields e (H.frame t) w) -
      homotopyTerm H t hA (frameFields e (H.frame t) w)) x).1 0
    rw [frameHessian_sub_homotopyTerm]
    have h : (operatorEnd H t hA w x).1 0 = (H.operatorAt t A (toPair w)).1 x :=
      congrFun (congrArg Prod.fst (toPair_operatorEnd H t hA w)) x
    simp only [Submodule.coe_sub, Submodule.coe_smul, PiLp.sub_apply, PiLp.smul_apply, h]
    show _ = rootDensity e (H.frame t) x • (pathOperatorAt e H.frame H.baseGradient t A
      (toPair w)).1 x - ((H.frameVelocity t x).trace / 2) • rootDensity e (H.frame t) x •
        (toPair w).1 x
    module
  · show _ = ((frameHessian e (H.frame t) (frameFields e (H.frame t) w) -
      homotopyTerm H t hA (frameFields e (H.frame t) w)) x).1 a.succ
    rw [frameHessian_sub_homotopyTerm]
    have h : (operatorEnd H t hA w x).1 a.succ = (H.operatorAt t A (toPair w)).2 a x :=
      congrFun (congrFun (congrArg Prod.snd (toPair_operatorEnd H t hA w)) a) x
    simp only [Submodule.coe_sub, Submodule.coe_smul, PiLp.sub_apply, PiLp.smul_apply, h]
    show _ = rootDensity e (H.frame t) x • (pathOperatorAt e H.frame H.baseGradient t A
      (toPair w)).2 a x - ((H.frameVelocity t x).trace / 2) • rootDensity e (H.frame t) x •
        (toPair w).2 a x
    module

/-- **The inverse at a solution of interpolating data**: in every order, from unique solvability in
order zero. -/
theorem exists_solutionOperator_homotopy {n : ℕ}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (B' t x) =
      B t (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    (h0 : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e H.frame) B f v) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      ∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e H.frame n) B' f v ↔ v = R f := by
  have hFc : ∀ t, H.frame t = H.frame (max (-1) (min 1 t)) := fun t => by
    rcases le_total t 0 with ht | ht
    · rw [H.frame_left t ht, H.frame_left _ (max_le (by norm_num) ((min_le_right _ _).trans ht))]
    rcases le_total 1 t with ht' | ht'
    · rw [H.frame_right t ht',
        H.frame_right _ (le_max_of_le_right (le_min le_rfl ht'))]
    · rw [min_eq_right ht', max_eq_right (by linarith)]
  exact exists_solutionOperator_movingOrderHessian H.frame H.smooth_frame hB h0 fun f' v hv =>
    exists_lift_of_constant_ends H.frame H.smooth_frame zero_le_one hFc hB hv

end FarTopology.InstantonClosed

end
