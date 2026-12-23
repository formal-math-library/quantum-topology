/-
Operators and borders on paths of pairs, read in the linear exponential weight.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyMoving
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingOrder
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd

/-!
# Readings in a linear weight

Along a path of frames that rests early and late the fields of a path of pairs in the base frame,
read in an order of the scale and times `exp (d t)`, form a bounded path.  An operator which the
fields carry to a moving equation is a weak equation of the moving Hessian in the order, whose term
is the lifted one less `d` and does not see where the origin of the time is.  A border is read by
its vectors times the weight and by evaluations.  A frame at rest gives `d/dt - T + K(t)`.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsRestingPath`: frames which rest early and late.
* `FarTopology.InstantonClosed.Cylinder.IsSlowPath`: ends with gaps beside zero.
* `FarTopology.InstantonClosed.Cylinder.IsReadOperator`: an operator read in the weight.
* `FarTopology.InstantonClosed.Cylinder.IsBorderReading`: a border read in the weight.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isMovingOperator_const`: frames at rest.
* `FarTopology.InstantonClosed.Cylinder.isReadOperator_const`: readings of frames at rest.
* `FarTopology.InstantonClosed.Cylinder.IsBorderReading.tail_le`: the vectors are small far out.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A smooth path of frames which rests before `-a` and after `a`. -/
structure IsRestingPath (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (a : ℝ) : Prop where
  /-- The path is smooth. -/
  smooth : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j
  /-- It rests early. -/
  left : ∀ t, t ≤ -a → F t = F (-a)
  /-- It rests late. -/
  right : ∀ t, a ≤ t → F t = F a

variable [T2Space M]

/-- The term `B` converges exponentially to ends which both have the gap of weights between zero
and `2 d` with their moving Hessians. -/
def IsSlowPath (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (a d : ℝ)
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) : Prop :=
  ∃ (Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (κ C : ℝ), 0 < κ ∧
    (∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t)) ∧
    (∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t)) ∧
    IsEndGap toCompletion (movingHessian e F a)
      (Bp - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d ∧
    IsEndGap toCompletion (movingHessian e F (-a))
      (Bm - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) d

/-- In the order `n` and the weight `exp (d t)` the term of the operator `D` is `B'`: the fields
along the resting frames `F` carry `D` to the moving equation with a slow path `K` of order zero,
and `B'` is the lift of `K` less `d`. -/
def IsReadOperator (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (n : ℕ) (d : ℝ)
    (D : PairPath M → PairPath M)
    (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) : Prop :=
  ∃ (a : ℝ) (K : ℝ → End ℝ (PairFields e))
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
    IsRestingPath e F a ∧ IsZeroOrderPath isConnection_trivial K B ∧ IsMovingOperator e F K D ∧
    IsSlowPath e F a d B ∧
    ∀ t x, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
        (B' t x) = (B t - d • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x)

/-- In the order `n` and the weight `exp (d t)` along the frames `F` the border `b` has the vectors
`Ψ`, which vanish far out, and the functions `Q`, which are evaluations. -/
structure IsBorderReading (e : OrientedFrame o) (F : ℝ → OrientedFrame o) (n : ℕ) (d : ℝ)
    (b : Border (PairPath M) (PairPath M))
    (Ψ : (Fin b.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)))
    (Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin b.n → ℝ)) : Prop where
  /-- The vectors are sections of the orientations. -/
  vec_mem : ∀ j, b.ψ j ∈ orientationSubmodule e
  /-- The vectors are bounded with the weight. -/
  vec_weighted : ∀ j, b.ψ j ∈ weightedPaths e d d
  /-- The functions are admitted. -/
  forms : ∀ i, (fun u => b.Q u i) ∈ evalForms M
  /-- The vectors in the weight. -/
  vec : ∀ (p : Fin b.m → ℝ) (u : smoothPaths M), (u : PairPath M) = ∑ j, p j • b.ψ j → ∀ t,
    Ψ p t = Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F u t)
  /-- They vanish far out. -/
  tail : ∀ p, Tendsto (Ψ p) (cocompact ℝ) (𝓝 0)
  /-- The functions in the weight. -/
  eval : ∀ i, ∃ (t : ℝ) (ℓ : Completion (PairFields e) →L[ℝ] ℝ), (∀ v, Q v i = ℓ (v t)) ∧
    ∀ u : smoothPaths M, b.Q u i = ℓ (Real.exp (d * t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F u t))

variable {e : OrientedFrame o}

omit [T2Space M] in
/-- At rest the fields are those of the base frame. -/
theorem pathPairFields_const (u : smoothPaths M) (t : ℝ) :
    pathPairFields e (fun _ => e) u t = smoothField e u t :=
  frameFields_self e _

omit [T2Space M] in
/-- At rest the moving Hessian is the extended Hessian of the trivial connection. -/
theorem movingHessian_const (e : OrientedFrame o) (t : ℝ) :
    movingHessian e (fun _ => e) t =
      -((toCompletion (S := PairFields e)) ∘ₗ extendedHessianEnd (e := e) isConnection_trivial) :=
    by
  simp only [movingHessian, frameHessian_self]

/-- **A frame at rest.**  An operator `d/dt - T + K(t)` is a moving operator of the constant
frames. -/
theorem isMovingOperator_const {K : ℝ → End ℝ (PairFields e)} {D : PairPath M → PairPath M}
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) -
        extendedHessianEnd isConnection_trivial (smoothField e u t))) :
    IsMovingOperator e (fun _ => e) K D := fun u t => by
  set du : smoothPaths M := ⟨timeDeriv (u : PairPath M), timeDeriv_mem_smoothPaths u.2⟩
  refine ⟨smoothField e du t + (K t (smoothField e u t) -
    extendedHessianEnd isConnection_trivial (smoothField e u t)), ?_, fun φ => ?_⟩
  · rw [hD, map_add, toPair_smoothField]
  · simp only [pathPairFields_const, frameHessian_self, frameFields_self]
    rw [show smoothField e du t + (K t (smoothField e u t) -
        extendedHessianEnd isConnection_trivial (smoothField e u t)) +
        (extendedHessianEnd isConnection_trivial (smoothField e u t) - K t (smoothField e u t)) =
      smoothField e du t by abel]
    have hf : IsSmoothFamily fun s x => ⟪smoothField e u s x, φ x⟫ :=
      (contDiff_inner (𝕜 := ℝ)).comp_contMDiff
        ((isSmoothFamily_smoothField (fun _ => e) u).prodMk_space
          (φ.contMDiff.comp contMDiff_snd))
    have h := hasDerivAt_integral_family (e := e)
      (fun s => (contMDiff_slice hf s).continuous) (contMDiff_timeDeriv hf).continuous
      (fun s x => ((contDiff_time hf x).differentiable (by simp) s).hasDerivAt) t
    simp only [((hasDerivAt_smoothField e u _ _).inner ℝ (hasDerivAt_const _ (φ _))).deriv,
      inner_zero_right, zero_add, ← FrameFields.inner_def] at h
    exact h

/-- **Readings at rest.**  An operator `d/dt - T + K(t)` with a slow term is read along the
constant frames. -/
theorem isReadOperator_const {n : ℕ} {d : ℝ} {K : ℝ → End ℝ (PairFields e)}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {D : PairPath M → PairPath M} (hK : IsZeroOrderPath isConnection_trivial K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) -
        extendedHessianEnd isConnection_trivial (smoothField e u t)))
    (hB : IsSlowPath e (fun _ => e) 0 d B)
    (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
        ^ n) (B' t x) = (B t - d • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x)) :
    IsReadOperator e (fun _ => e) n d D B' := by
  refine ⟨0, K, B, ⟨fun i j => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, hK,
    isMovingOperator_const hD, hB, hB'⟩
  exact (contMDiff_transition e e i j).comp contMDiff_snd

variable {F : ℝ → OrientedFrame o} {n : ℕ} {d : ℝ} {b : Border (PairPath M) (PairPath M)}
  {Ψ : (Fin b.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin b.n → ℝ)}

/-- **The vectors are small far out**, uniformly. -/
theorem IsBorderReading.tail_le (h : IsBorderReading e F n d b Ψ Q) {η : ℝ} (hη : 0 < η) :
    ∃ T, ∀ p t, T ≤ |t| → ‖Ψ p t‖ ≤ η * ‖p‖ := by
  have hj : ∀ j : Fin b.m, ∀ᶠ t in cocompact ℝ,
      ‖Ψ (Pi.single j 1) t‖ ≤ η / (b.m + 1) := fun j =>
    ((h.tail (Pi.single j 1)).norm.eventually
      (ge_mem_nhds (show ‖(0 : Completion (PairFields e))‖ < η / (b.m + 1) by
        rw [norm_zero]; positivity)))
  have hev := eventually_all.2 hj
  rw [cocompact_eq_atBot_atTop, eventually_sup] at hev
  obtain ⟨⟨T₀, hT₀⟩, ⟨T₁, hT₁⟩⟩ :=
    And.intro (eventually_atBot.1 hev.1) (eventually_atTop.1 hev.2)
  refine ⟨max |T₀| |T₁|, fun p t ht => ?_⟩
  have hb : ∀ j, ‖Ψ (Pi.single j 1) t‖ ≤ η / (b.m + 1) := fun j => by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      exact hT₁ t ((le_abs_self T₁).trans ((le_max_right _ _).trans ht)) j
    · rw [abs_of_nonpos h0] at ht
      exact hT₀ t (by linarith [neg_abs_le T₀, (le_max_left _ _).trans ht]) j
  have hp : Ψ p t = ∑ j, p j • Ψ (Pi.single j 1) t := by
    conv_lhs => rw [pi_eq_sum_univ' p, map_sum, BoundedContinuousFunction.coe_sum,
      Finset.sum_apply]
    simp only [map_smul, BoundedContinuousFunction.coe_smul]
  rw [hp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_smul_le _ _).trans
    (mul_le_mul (norm_le_pi_norm p j) (hb j) (norm_nonneg _) (norm_nonneg p))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_comm η, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg p]

end FarTopology.InstantonClosed.Cylinder

end
