/-
A moving equation on the sections of the orientations read in a high order and a weight.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ContinuousFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingOrder
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SolutionPieceInverse

/-!
# Readings of moving operators

Along frames that rest early and late a section of the orientations is read through the fields of
the first frame in an order of the scale, times `exp φ` for the exponent `φ` of rate `γ` early and
`0` late, as a bounded path.  An operator carried by the fields to a moving equation is there the
weak equation of the moving Hessian in the order with the lifted term less `φ'`: bounded solutions
for data of sections come from sections, and the right hand sides have finite codimension, when
the ends have a gap around zero late and one of weights beside zero early.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.movingReading`: the reading.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.movingReading_eq_iff`: the equation.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_movingReading_eq`: the solutions.
* `FarTopology.InstantonClosed.Cylinder.finiteDimensional_pathRightHandSides_order`: the right
  hand sides.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The quotient by a space which with a space of finite dimension fills everything is finite. -/
theorem finiteDimensional_quotient_of_forall {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R V : Submodule ℝ E) [FiniteDimensional ℝ V] (h : ∀ f, ∃ g ∈ R, f - g ∈ V) :
    FiniteDimensional ℝ (E ⧸ R) := by
  refine Module.Finite.of_surjective (R.mkQ ∘ₗ V.subtype) fun q => ?_
  obtain ⟨f, rfl⟩ := R.mkQ_surjective q
  obtain ⟨g, hg, hfg⟩ := h f
  exact ⟨⟨f - g, hfg⟩, (Submodule.Quotient.eq R).2 (by simpa using neg_mem hg)⟩

/-- A space above a preimage of one of finite codimension has finite codimension. -/
theorem finiteDimensional_quotient_of_comap_le {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (L : E' →ₗ[ℝ] E) {R : Submodule ℝ E} {R' : Submodule ℝ E'}
    [FiniteDimensional ℝ (E ⧸ R)] (h : R.comap L ≤ R') : FiniteDimensional ℝ (E' ⧸ R') := by
  have : FiniteDimensional ℝ (E' ⧸ R.comap L) :=
    FiniteDimensional.of_injective ((R.comap L).mapQ R L le_rfl)
      (LinearMap.ker_eq_bot.1 (by rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]))
  exact Module.Finite.of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

/-- A bounded path times the inverse weight, moved by an operator, is weighted bounded. -/
theorem mem_weightedBounded_exp_neg_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : ℝ → ℝ} (hφ : Continuous φ) (T : H →L[ℝ] H) (w : ℝ →ᵇ H) :
    (fun t => Real.exp (-φ t) • T (w t)) ∈ weightedBounded φ :=
  ⟨hφ.neg.rexp.smul (T.continuous.comp w.continuous), ‖T‖ * ‖w‖, fun t => by
    show ‖Real.exp (φ t) • Real.exp (-φ t) • T (w t)‖ ≤ _
    rw [exp_smul_exp_neg_smul]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (norm_nonneg _))⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a) {γ : ℝ} (hγ : 0 < γ)

include hF hFl hFr hγ in
/-- The fields of a section are bounded in every order with the weight of rate `γ` early. -/
theorem isBddFieldPath_pathPairFields (u : orientationSubmodule e) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) fun t =>
      Real.exp (weightExponent γ 0 t) •
        pathPairFields e F ⟨u, orientationSubmodule_le_smoothPaths u.2⟩ t := by
  obtain ⟨r, hr, hb⟩ : ∃ r > 0, ∀ η > 0, IsBddPairPath e fun t =>
      Real.exp (weightExponent η r t) • (u : PairPath M) t := by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact u.2
  exact (isBddPairPath_iff_pathPairFields hF hFl hFr _ _).1
    (isBddPairPath_exp_smul_of_le le_rfl hr.le (hb γ hγ))

/-- **The reading** of a section: its fields in the order `n` times the weight. -/
def movingReading (n : ℕ) :
    orientationSubmodule e →ₗ[ℝ] ℝ →ᵇ Completion (PairFields e) where
  toFun u := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
      (Real.exp (weightExponent γ 0 t) •
        pathPairFields e F ⟨u, orientationSubmodule_le_smoothPaths u.2⟩ t))
    (isBddFieldPath_pathPairFields hF hFl hFr hγ u n 0).continuous
    (isBddFieldPath_pathPairFields hF hFl hFr hγ u n 0).exists_bound.choose
    (isBddFieldPath_pathPairFields hF hFl hFr hγ u n 0).exists_bound.choose_spec
  map_add' u v := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.coe_add, Pi.add_apply, ← map_add, ← smul_add]
    rw [show (⟨((u + v : orientationSubmodule e) : PairPath M), _⟩ : smoothPaths M) =
      ⟨u, orientationSubmodule_le_smoothPaths u.2⟩ + ⟨v, orientationSubmodule_le_smoothPaths v.2⟩
      from rfl, map_add, Pi.add_apply]
  map_smul' c u := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, RingHom.id_apply,
      BoundedContinuousFunction.coe_smul]
    rw [show (⟨((c • u : orientationSubmodule e) : PairPath M), _⟩ : smoothPaths M) =
      c • ⟨u, orientationSubmodule_le_smoothPaths u.2⟩ from rfl]
    simp only [map_smul, Pi.smul_apply, smul_comm c]

/-- The values of the reading. -/
theorem movingReading_apply (n : ℕ) (u : orientationSubmodule e) (t : ℝ) :
    movingReading hF hFl hFr hγ n u t = Real.exp (weightExponent γ 0 t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F ⟨u, orientationSubmodule_le_smoothPaths u.2⟩ t) :=
  map_smul ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n) _ _

/-- The fields in order zero from the reading. -/
theorem inclusion_pow_movingReading (n : ℕ) (u : orientationSubmodule e) (t : ℝ) :
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
        (movingReading hF hFl hFr hγ n u t) = Real.exp (weightExponent γ 0 t) •
      (pathPairFields e F ⟨u, orientationSubmodule_le_smoothPaths u.2⟩ t :
        Completion (PairFields e)) := by
  rw [movingReading_apply, map_smul, inclusion_pow_embed_self]

/-- The reading is injective. -/
theorem injective_movingReading (n : ℕ) : Function.Injective (movingReading hF hFl hFr hγ n) :=
  fun u v h => Submodule.inclusion_injective orientationSubmodule_le_smoothPaths
    (injective_pathPairFields (e := e) (F := F) (funext fun t => Completion.coe_injective _ <| by
      have h' := inclusion_pow_movingReading hF hFl hFr hγ n u t
      rw [h, inclusion_pow_movingReading] at h'
      exact smul_right_injective (Completion (PairFields e)) (Real.exp_ne_zero _) h'.symm))

variable {K : ℝ → End ℝ (PairFields e)}
  {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {n : ℕ}
  (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B' t x) =
    (B t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))

include hB' in
/-- The weighted equation in the order is that in order zero without the weight. -/
theorem isWeakPath_movingReading_iff {f : orientationSubmodule e}
    {w : ℝ → Completion (PairFields e)} :
    IsWeakPath toCompletion (movingOrderHessian e F n) B'
        (movingReading hF hFl hFr hγ n f) w ↔
      IsWeakPath toCompletion (movingHessian e F) B
        (fun t => (pathPairFields e F ⟨f, orientationSubmodule_le_smoothPaths f.2⟩ t :
          Completion (PairFields e)))
        fun t => Real.exp (-weightExponent γ 0 t) •
          ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
            (w t) := by
  have hd : ∀ t, HasDerivAt (weightExponent γ 0) (deriv (weightExponent γ 0) t) t := fun t =>
    ((contDiff_weightExponent γ 0).differentiable (by simp) t).hasDerivAt
  have hm : movingHessian e F = fun t => toCompletion ∘ₗ (-(frameHessian e (F t))) :=
    funext fun t => by rw [movingHessian, LinearMap.comp_neg]
  refine (isWeakPath_orderOperator_iff _ hB').trans ?_
  rw [← hm]
  simp only [inclusion_pow_movingReading]
  refine ⟨fun h => IsWeakPath.of_expSmul hd ?_, fun h => ?_⟩
  · simp only [exp_smul_exp_neg_smul]
    exact h
  · have h' := h.expSmul hd
    simp only [exp_smul_exp_neg_smul] at h'
    exact h'

variable {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
  (hK : IsZeroOrderPath isConnection_trivial K B)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μ κ C : ℝ} (hκ : 0 < κ)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hp : IsEndGap toCompletion (movingHessian e F a) Bp μ)
  (hm : IsEndGap toCompletion (movingHessian e F (-a))
    (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)

include hB' hD hK hκ hKp hKm hp hm in
/-- **Bounded solutions come from sections.** -/
theorem IsMovingOperator.exists_movingReading_eq (f : orientationSubmodule e)
    (w : ℝ →ᵇ Completion (PairFields e))
    (h : IsWeakPath toCompletion (movingOrderHessian e F n) B'
      (movingReading hF hFl hFr hγ n f) w) :
    ∃ u : orientationSubmodule e, D u = f ∧ movingReading hF hFl hFr hγ n u = w := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have hx := (isWeakPath_movingReading_iff hF hFl hFr hγ hB').1 h
  have hxw := mem_weightedBounded_exp_neg_smul (contDiff_weightExponent γ 0).continuous
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) w
  obtain ⟨r, hr, hb⟩ : ∃ r > 0, ∀ η > 0, IsBddPairPath e fun t =>
      Real.exp (weightExponent η r t) • (f : PairPath M) t := by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact f.2
  obtain ⟨r', hr', hxr⟩ := exists_orientation_decay_path (Ap := movingHessian e F a)
    (Am := movingHessian e F (-a)) (Bp := Bp) (gp := 0) (μp := μ) (d := γ) (b := 0) hκ
    B.continuous (fun t ht => by rw [movingHessian, movingHessian, hFr t ht])
    (fun t ht => by rw [movingHessian, movingHessian, hFl t ht]) hx hKp hKm
    (by rwa [zero_smul, sub_zero]) hm ⟨hp.pos.le, neg_neg_of_pos hp.pos⟩
    ⟨hγ, by linarith⟩ (by simpa using hp.pos) hxw hr
    fun η hη => coe_pathPairFields_mem_weightedBounded hF hFl hFr (hb η hη)
  obtain ⟨u, hDu, hux⟩ := hD.exists_orientation_eq hF hFl hFr hAs hAj
    (fun s => exists_eigenScale_movingHessian F s) hK f hr' hxr hx
  refine ⟨u, hDu, BoundedContinuousFunction.ext fun t =>
    (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).injective_inclusion_pow n ?_⟩
  rw [inclusion_pow_movingReading, hux t]
  exact exp_smul_exp_neg_smul _ _

include hB' hD hK hκ hKp hKm hp hm in
/-- **The equation.**  The operator on sections is the weak equation of the readings. -/
theorem IsMovingOperator.movingReading_eq_iff (u f : orientationSubmodule e) :
    D u = f ↔ IsWeakPath toCompletion (movingOrderHessian e F n) B'
      (movingReading hF hFl hFr hγ n f) (movingReading hF hFl hFr hγ n u) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
    obtain ⟨r, hr, hb⟩ : ∃ r > 0, ∀ η > 0, IsBddPairPath e fun t =>
        Real.exp (weightExponent η r t) • (u : PairPath M) t := by
      rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
      exact u.2
    obtain ⟨g, hg, -, hweak⟩ := hD.exists_value hF hFl hFr hAs hAj hK
      (u := ⟨u, orientationSubmodule_le_smoothPaths u.2⟩) (hb 1 one_pos)
    rw [show g = ⟨(f : PairPath M), orientationSubmodule_le_smoothPaths f.2⟩ from
      Subtype.ext (hg.symm.trans h)] at hweak
    refine (isWeakPath_movingReading_iff hF hFl hFr hγ hB').2 ?_
    simp only [inclusion_pow_movingReading, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul]
    exact hweak
  · obtain ⟨v, hv, hvu⟩ :=
      hD.exists_movingReading_eq hF hFl hFr hγ hB' hK hκ hKp hKm hp hm f _ h
    rwa [← injective_movingReading hF hFl hFr hγ n hvu]

include hF hFl hFr hγ hκ hKp hKm hp hm in
omit [ConnectedSpace M] in
/-- The right hand sides of the equation with the term less the derivative of the exponent have
finite codimension. -/
private theorem finiteDimensional_pathRightHandSides
    {Bw : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hBw : ∀ t, Bw t =
      B t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e))) :
    FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (movingHessian e F) Bw) := by
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hγ)
  rw [zero_smul, add_zero] at hGp hGm
  obtain ⟨B₁, hB₁, hlp, hlm⟩ := exists_weightedTerm
    ((contDiff_weightExponent γ 0).continuous_deriv (by simp))
    (tendsto_deriv_weightExponent_atTop γ 0) (tendsto_deriv_weightExponent_atBot γ 0) B.continuous
    (tendsto_atTop_of_norm_sub_le hκ hKp) (tendsto_atBot_of_norm_sub_le hκ hKm)
  obtain rfl : B₁ = Bw := BoundedContinuousFunction.ext fun t => (hB₁ t).trans (hBw t).symm
  simp only [zero_smul, sub_zero] at hlp
  obtain ⟨V, hV, hVmem⟩ := exists_finiteDimensional_cokernel_moving hGp hGm
    (fun t (ht : a ≤ t) => show movingHessian e F t = movingHessian e F a by
      rw [movingHessian, movingHessian, hFr t ht])
    (fun t (ht : t ≤ -a) => show movingHessian e F t = movingHessian e F (-a) by
      rw [movingHessian, movingHessian, hFl t ht])
    hlp hlm (hwin := fun t₀ _ => exists_window_movingHessian F hF t₀)
  have := finiteDimensional_quotient_of_forall
    (pathRightHandSides toCompletion (movingHessian e F) B₁) V fun f => by
    obtain ⟨v, g, hv, hfg⟩ := hVmem f
    exact ⟨g, mem_pathRightHandSides.2 ⟨v, hv⟩, hfg⟩
  exact this

include hF hFl hFr hγ hB' hκ hKp hKm hp hm in
omit [ConnectedSpace M] in
/-- **The right hand sides in the order have finite codimension.** -/
theorem finiteDimensional_pathRightHandSides_order (ha : 0 ≤ a)
    {Bw : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hBw : ∀ t, Bw t =
      B t - deriv (weightExponent γ 0) t • ContinuousLinearMap.id ℝ (Completion (PairFields e))) :
    FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (movingOrderHessian e F n) B') := by
  have hB'' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B' t x) = Bw t (((solvableOperator_extendedHessianEnd
        (e := e) isConnection_trivial).inclusion ^ n) x) := fun t x => by rw [hB', hBw]
  have hFc : ∀ t, F t = F (max (-a) (min a t)) := fun t => by
    rcases le_total t (-a) with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), hFl t h]
    rcases le_total a t with h' | h'
    · rw [min_eq_left h', max_eq_right (by linarith), hFr t h']
    · rw [min_eq_right h', max_eq_right h]
  have := finiteDimensional_pathRightHandSides hF hFl hFr hγ hκ hKp hKm hp hm hBw
  refine finiteDimensional_quotient_of_comap_le
    (R := pathRightHandSides toCompletion (movingHessian e F) Bw)
    (mulOp (BoundedContinuousFunction.const ℝ
      ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ n))).toLinearMap fun w hw => ?_
  obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 (Submodule.mem_comap.1 hw)
  obtain ⟨v', hv'⟩ := exists_lift_of_constant_ends F hF ha hFc hB'' (f' := w) hv
  refine mem_pathRightHandSides.2 ⟨v', (isWeakPath_orderOperator_iff _ hB'').2 ?_⟩
  rw [show (fun t => toCompletion ∘ₗ (-(frameHessian e (F t)))) = movingHessian e F from
    funext fun t => by rw [movingHessian, LinearMap.comp_neg]]
  simp only [hv']
  exact hv

end FarTopology.InstantonClosed.Cylinder

end
