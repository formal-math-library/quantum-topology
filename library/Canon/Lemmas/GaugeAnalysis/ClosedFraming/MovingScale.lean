/-
Gain of orders along a moving Hessian: at each time the scale of the moved frame has the orders of
that of the base frame.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameOrders

/-!
# The scales along a path of frames

At each time the moving Hessian is diagonal in an eigenbasis of the frame of that time, in which
the inclusion of that frame's orders is diagonal as well.  Moved to the base frame this inclusion
has the orders of the inclusion of the base frame, as the isometry of the fields of two frames is
an isomorphism of every order.  So bounded solutions of the moving equation gain orders.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_transportScale`: the scale moved by an isometry.
* `FarTopology.InstantonClosed.Cylinder.exists_eigenScale_movingHessian`: the scale at a time.
* `FarTopology.InstantonClosed.Cylinder.exists_lift_movingHessian`: the gain of orders along a
  path of frames constant outside a bounded interval.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Transport

variable {S S' : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] {T : End ℝ S} {T' : End ℝ S'}

/-- **A transported scale.**  If an isometry of the smooth vectors is an isomorphism of every order
of the scales of two solvable operators, the scale of the first is diagonal in an eigenbasis of the
transported operator and has the orders of the scale of the second. -/
theorem exists_transportScale (hS : SolvableOperator T) (hT : SolvableOperator T')
    (U : S ≃ₗᵢ[ℝ] S') {A : S' →ₗ[ℝ] Completion S'}
    (hA : ∀ v, A (U v) = -toCompletion (U (T v)))
    (horder : ∀ n, ∃ V : Completion S ≃L[ℝ] Completion S',
      ∀ x, (hT.inclusion ^ n) (V x) = completionCongr U ((hS.inclusion ^ n) x)) :
    ∃ (κ : Type) (b : HilbertBasis κ ℝ (Completion S')) (ev : κ → S') (lam ρ : κ → ℝ)
      (R : Completion S' →L[ℝ] Completion S') (c : ℝ),
      (∀ k, toCompletion (ev k) = b k) ∧ (∀ k, A (ev k) = lam k • b k) ∧
      (∀ N, ∃ G : Finset κ, ∀ k ∉ G, N ≤ |lam k|) ∧
      (∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) ∧ (∀ k, ρ k ≠ 0) ∧
      (∀ k, |ρ k|⁻¹ ≤ c * (1 + |lam k|)) ∧
      ∀ n, ∃ L L' : Completion S' →L[ℝ] Completion S',
        (∀ x, (R ^ n) (L x) = (hT.inclusion ^ n) x) ∧
        ∀ x, (hT.inclusion ^ n) (L' x) = (R ^ n) x := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, hρ⟩ := exists_scaleBasis hS
  set W := completionCongr U with hW
  set R : Completion S' →L[ℝ] Completion S' :=
    (W.toContinuousLinearEquiv : Completion S →L[ℝ] Completion S') ∘L hS.inclusion ∘L
      (W.symm.toContinuousLinearEquiv : Completion S' →L[ℝ] Completion S) with hR
  have hRW : ∀ n x, (R ^ n) x = W ((hS.inclusion ^ n) (W.symm x)) := fun n => by
    induction n with
    | zero => exact fun x => (W.apply_symm_apply x).symm
    | succ n ih =>
      intro x
      rw [pow_succ' R, mul_apply_eq_comp, ih, pow_succ' hS.inclusion, mul_apply_eq_comp]
      simp [hR]
  have hne : ∀ k, lam k - hS.shiftConst ≠ 0 := fun k h0 => b.orthonormal.ne_zero k (by
    rw [← hb, show ev k = 0 from hS.shiftEquiv.injective (by
      rw [hS.shiftEquiv_apply, heig, ← sub_smul, h0, zero_smul, map_zero])]
    rfl)
  refine ⟨ι, mapBasis W b, fun k => U (ev k), fun k => -lam k,
    fun k => (lam k - hS.shiftConst)⁻¹, R, 1 + |hS.shiftConst|, fun k => ?_, fun k => ?_,
    fun N => by simpa using hfin N, fun k x => ?_, fun k => inv_ne_zero (hne k), fun k => ?_,
    fun n => ?_⟩
  · rw [mapBasis_apply, ← hb, hW, completionCongr_coe, toCompletion_apply]
  · rw [mapBasis_apply, ← hb, hW, completionCongr_coe, hA, heig, map_smul, map_smul,
      toCompletion_apply, neg_smul]
  · conv_rhs => rw [← W.apply_symm_apply x, mapBasis_apply, W.inner_map_map]
    rw [hR, mapBasis_apply]
    exact (W.inner_map_map _ _).trans (hρ k _)
  · rw [abs_inv, inv_inv, abs_neg]
    nlinarith [abs_sub (lam k) hS.shiftConst, mul_nonneg (abs_nonneg hS.shiftConst)
      (abs_nonneg (lam k))]
  · obtain ⟨V, hkey⟩ := horder n
    refine ⟨(W.toContinuousLinearEquiv : Completion S →L[ℝ] Completion S') ∘L
        (V.symm : Completion S' →L[ℝ] Completion S),
      (V : Completion S →L[ℝ] Completion S') ∘L
        (W.symm.toContinuousLinearEquiv : Completion S' →L[ℝ] Completion S),
      fun x => ?_, fun x => ?_⟩
    · show (R ^ n) (W (V.symm x)) = _
      rw [hRW, W.symm_apply_apply, ← hkey, V.apply_symm_apply]
    · show (hT.inclusion ^ n) (V (W.symm x)) = _
      rw [hkey, hRW]

end Transport

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (F : ℝ → OrientedFrame o)

/-- **The scale at a time.**  An eigenbasis of the moving Hessian with a diagonal operator which
has the orders of the inclusion of the base frame and gains at most one order. -/
theorem exists_eigenScale_movingHessian (s : ℝ) :
    ∃ (κ : Type) (b : HilbertBasis κ ℝ (Completion (PairFields e))) (ev : κ → PairFields e)
      (lam ρ : κ → ℝ) (R : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (c : ℝ),
      (∀ k, toCompletion (ev k) = b k) ∧ (∀ k, movingHessian e F s (ev k) = lam k • b k) ∧
      (∀ M', ∃ G : Finset κ, ∀ k ∉ G, M' ≤ |lam k|) ∧
      (∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) ∧ (∀ k, ρ k ≠ 0) ∧
      (∀ k, |ρ k|⁻¹ ≤ c * (1 + |lam k|)) ∧
      ∀ n, ∃ L L' : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        (∀ x, (R ^ n) (L x) = ((trivialScale e).inclusion ^ n) x) ∧
        ∀ x, ((trivialScale e).inclusion ^ n) (L' x) = (R ^ n) x :=
  exists_transportScale (trivialScale (F s)) (trivialScale e) (frameFields e (F s))
    (fun v => by
      rw [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, frameHessian_apply,
        LinearIsometryEquiv.symm_apply_apply])
    fun n => let ⟨V, _, hV⟩ := exists_orderCongr e (F s) n; ⟨V, hV⟩

/-- **Gain of orders along a path of frames** constant outside a bounded interval, given its
operators between the orders (`exists_orderPaths`): a bounded solution in the order `p` whose
right hand side and term of order zero lie in the order `p + q` lies in that order. -/
theorem exists_lift_movingHessian {a : ℝ} (hp' : ∀ t, a ≤ t → F t = F a)
    (hm' : ∀ t, t ≤ -a → F t = F (-a))
    {A₁ : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hA₁ : IsOrderPath toCompletion (movingHessian e F) (trivialScale e).inclusion 0 A₁) {p q : ℕ}
    (hp : p = 0 ∨
      (∃ As, IsOrderPath toCompletion (movingHessian e F) (trivialScale e).inclusion (p - 1) As) ∧
        ∃ As, IsOrderPath toCompletion (movingHessian e F) (trivialScale e).inclusion p As)
    (hpq : p + q = 0 ∨
      (∃ As, IsOrderPath toCompletion (movingHessian e F) (trivialScale e).inclusion
        (p + q - 1) As) ∧
        ∃ As, IsOrderPath toCompletion (movingHessian e F) (trivialScale e).inclusion (p + q) As)
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, ((trivialScale e).inclusion ^ q) (B' t x) =
      B t (((trivialScale e).inclusion ^ q) x))
    {f y : ℝ →ᵇ Completion (PairFields e)}
    (hy : IsWeakPath toCompletion (movingHessian e F) 0
      (fun t =>
        ((trivialScale e).inclusion ^ p) (((trivialScale e).inclusion ^ q) (f t) - B t (y t)))
      fun t => ((trivialScale e).inclusion ^ p) (y t)) :
    ∃ y' : ℝ →ᵇ Completion (PairFields e), ∀ t, ((trivialScale e).inclusion ^ q) (y' t) = y t :=
  exists_lift_moving_order (i := toCompletion) (A := movingHessian e F) (a := a)
    (Ap := movingHessian e F a) (Am := movingHessian e F (-a))
    Completion.denseRange_coe (inner_movingHessian F) hA₁.1
    (fun t x φ => by simpa using hA₁.2 t x φ)
    (fun t ht => by simp only [movingHessian, hp' t ht])
    (fun t ht => by simp only [movingHessian, hm' t ht])
    (exists_eigenScale_movingHessian F) hp hpq ((trivialScale e).injective_inclusion_pow p) hB hy

end FarTopology.InstantonClosed.Cylinder

end
