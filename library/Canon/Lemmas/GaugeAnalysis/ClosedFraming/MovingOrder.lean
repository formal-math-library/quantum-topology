/-
The moving Hessian read in the orders of the scale of the base frame.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameContinuity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel

/-!
# The moving Hessian in the orders of the scale

In the order `n` of the scale of a solvable operator `T` the vector `x` stands for the field with
image `x` under `n` shifts, so an operator `D` becomes `shift⁻ⁿ ∘ D ∘ shiftⁿ` on test vectors.  A
path solves the equation of these operators exactly if its image in order zero solves that of the
operators themselves, so unique solvability passes from order zero to the order `n` as soon as
solutions gain the order.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.orderOperator hT n D`: the operator in the order `n`.
* `FarTopology.InstantonClosed.Cylinder.movingOrderHessian e F n`: the moving Hessian there.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isWeakPath_orderOperator_iff`: the transfer.
* `FarTopology.InstantonClosed.Cylinder.existsUnique_isWeakPath_order`: unique solvability.
* `FarTopology.InstantonClosed.Cylinder.movingOrderHessian_of_eq`: the constant frame.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- **An operator in the order `n`**, on test vectors. -/
def orderOperator (n : ℕ) (D : End ℝ S) : S →ₗ[ℝ] Completion S :=
  toCompletion ∘ₗ (hT.shiftEquiv ^ n).symm.toLinearMap ∘ₗ D ∘ₗ (hT.shiftEquiv ^ n).toLinearMap

/-- The values of the operator. -/
theorem orderOperator_apply (n : ℕ) (D : End ℝ S) (φ : S) :
    orderOperator hT n D φ =
      (((hT.shiftEquiv ^ n).symm (D ((hT.shiftEquiv ^ n) φ)) : S) : Completion S) := rfl

/-- In the order zero it is the operator. -/
theorem orderOperator_zero (D : End ℝ S) : orderOperator hT 0 D = toCompletion ∘ₗ D := rfl

/-- The operator is an image of that in order zero. -/
theorem orderOperator_eq_inclusion (n : ℕ) (D : End ℝ S) (φ : S) :
    orderOperator hT n D φ =
      (hT.inclusion ^ n) (toCompletion (D ((hT.shiftEquiv ^ n) φ))) := by
  conv_rhs => rw [← (hT.shiftEquiv ^ n).apply_symm_apply (D ((hT.shiftEquiv ^ n) φ))]
  exact (inclusion_pow_embed_self hT n _).symm

/-- An operator commuting with the shift does not change. -/
theorem orderOperator_of_commute (n : ℕ) {D : End ℝ S}
    (hD : ∀ φ, D (hT.shiftEquiv φ) = hT.shiftEquiv (D φ)) :
    orderOperator hT n D = toCompletion ∘ₗ D := by
  have hn : ∀ (m : ℕ) φ, D ((hT.shiftEquiv ^ m) φ) = (hT.shiftEquiv ^ m) (D φ) := fun m => by
    induction m with
    | zero => exact fun φ => rfl
    | succ m ih => exact fun φ => by rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        hD, ih]
  exact LinearMap.ext fun φ => by
    rw [orderOperator_apply, hn, LinearEquiv.symm_apply_apply]
    rfl

/-- **The equation in an order.**  A path solves it exactly if its image solves the equation in
order zero with the image of the term of order zero. -/
theorem isWeakPath_orderOperator_iff {n : ℕ} {D : ℝ → End ℝ S}
    {B B' : ℝ → Completion S →L[ℝ] Completion S}
    (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))
    {f v : ℝ → Completion S} :
    IsWeakPath toCompletion (fun t => orderOperator hT n (D t)) B' f v ↔
      IsWeakPath toCompletion (fun t => toCompletion ∘ₗ D t) B
        (fun t => (hT.inclusion ^ n) (f t)) fun t => (hT.inclusion ^ n) (v t) := by
  have hi : ∀ (x : Completion S) (φ : S),
      ⟪(hT.inclusion ^ n) x, toCompletion φ⟫ =
        ⟪x, toCompletion ((hT.shiftEquiv ^ n).symm φ)⟫ := fun x φ => by
    rw [inner_inclusion_pow hT, toCompletion_apply, toCompletion_apply]
    refine congrArg (fun y : Completion S => ⟪x, y⟫) ?_
    conv_lhs => rw [← (hT.shiftEquiv ^ n).apply_symm_apply φ]
    exact inclusion_pow_embed_self hT n _
  refine ⟨fun h φ t => ?_, fun h ψ t => ?_⟩
  · have h' := h ((hT.shiftEquiv ^ n).symm φ) t
    simp only [← hi, orderOperator_apply, LinearEquiv.apply_symm_apply, ← toCompletion_apply,
      hB] at h'
    exact h'
  · have h' := h ((hT.shiftEquiv ^ n) ψ) t
    simp only [LinearMap.comp_apply, ← hB, hi, LinearEquiv.symm_apply_apply] at h'
    exact h'

/-- **Unique solvability in an order.**  It follows from that in order zero if solutions gain the
order. -/
theorem existsUnique_isWeakPath_order {n : ℕ} {D : ℝ → End ℝ S}
    {B B' : ℝ → Completion S →L[ℝ] Completion S}
    (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))
    (h0 : ∀ f : ℝ →ᵇ Completion S,
      ∃! v : ℝ →ᵇ Completion S, IsWeakPath toCompletion (fun t => toCompletion ∘ₗ D t) B f v)
    (hlift : ∀ f' v : ℝ →ᵇ Completion S, IsWeakPath toCompletion (fun t => toCompletion ∘ₗ D t) B
      (fun t => (hT.inclusion ^ n) (f' t)) v →
        ∃ v' : ℝ →ᵇ Completion S, ∀ t, (hT.inclusion ^ n) (v' t) = v t)
    (f : ℝ →ᵇ Completion S) :
    ∃! v : ℝ →ᵇ Completion S,
      IsWeakPath toCompletion (fun t => orderOperator hT n (D t)) B' f v := by
  set R : (ℝ →ᵇ Completion S) →L[ℝ] (ℝ →ᵇ Completion S) :=
    mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))
  have hR : ∀ (g : ℝ →ᵇ Completion S) t, R g t = (hT.inclusion ^ n) (g t) := fun g t => rfl
  obtain ⟨v, hv, huniq⟩ := h0 (R f)
  have hv' : IsWeakPath toCompletion (fun t => toCompletion ∘ₗ D t) B
      (fun t => (hT.inclusion ^ n) (f t)) v := hv
  obtain ⟨v', he⟩ := hlift f v hv'
  refine ⟨v', (isWeakPath_orderOperator_iff hT hB).2 (by simpa only [he] using hv'), fun w hw => ?_⟩
  have hw' : IsWeakPath toCompletion (fun t => toCompletion ∘ₗ D t) B (R f) (R w) :=
    (isWeakPath_orderOperator_iff hT hB).1 hw
  exact BoundedContinuousFunction.ext fun t => hT.injective_inclusion_pow n
    (((hR w t).symm.trans (DFunLike.congr_fun (huniq (R w) hw') t)).trans (he t).symm)

end Scale

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The moving Hessian in the order `n`** of the scale of the trivial connection in the base
frame. -/
def movingOrderHessian (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (n : ℕ) (t : ℝ) :
    PairFields e →ₗ[ℝ] Completion (PairFields e) :=
  orderOperator (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) n
    (-(frameHessian e (F t)))

/-- In the order zero it is the moving Hessian. -/
theorem movingOrderHessian_zero (e : OrientedFrame o) (F : ℝ → OrientedFrame o) :
    movingOrderHessian e F 0 = movingHessian e F :=
  funext fun t => by
    rw [movingOrderHessian, orderOperator_zero, movingHessian, LinearMap.comp_neg]

/-- Along a smooth path of frames it is continuous on each test vector. -/
theorem continuous_movingOrderHessian (e : OrientedFrame o) (F : ℝ → OrientedFrame o)
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (n : ℕ) (φ : PairFields e) :
    Continuous fun t => movingOrderHessian e F n t φ := by
  simp only [movingOrderHessian, orderOperator_eq_inclusion]
  exact ((solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).inclusion ^ n).continuous.comp (by
      simpa [movingHessian, Completion.coe_neg] using continuous_apply_of_relative (i := toCompletion)
        (eventually_norm_movingHessian_sub_le F hF)
        (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).shiftEquiv ^ n) φ))

/-- **At the base frame** it is the extended Hessian of the trivial connection in every order. -/
theorem movingOrderHessian_of_eq (e : OrientedFrame o) {F : ℝ → OrientedFrame o} (n : ℕ) {t : ℝ}
    (ht : F t = e) : movingOrderHessian e F n t =
      -(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial) := by
  rw [movingOrderHessian, ht, frameHessian_self, orderOperator_of_commute, LinearMap.comp_neg]
  intro φ
  simp only [SolvableOperator.shiftEquiv_apply, LinearMap.neg_apply, map_sub, map_neg, map_smul,
    smul_neg]
  abel

end FarTopology.InstantonClosed.Cylinder

end
