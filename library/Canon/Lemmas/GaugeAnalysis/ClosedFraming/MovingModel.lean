/-
Weighted paths of pairs along resting frames as bounded paths of an order.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LinearReading
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingReading
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SolutionPieceInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedDense

/-!
# Weighted paths along resting frames in an order

Along frames that rest early and late a weighted path of pairs is, through its fields and times
the weight, a bounded path of each order of the scale.  A moving operator is there the weak
equation of the moving Hessian in the order with the lifted term less the rate of the weight.  If
the ends have end operators and the bordered operator is uniquely solvable on weighted paths for
data in every weight, the bordered equation in the order is uniquely solvable for all bounded
data.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.weightedReading h c b n`: the bounded paths of order `n`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.isWeakPath_weightedReading`: the equation.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_weightedReading_eq`: regularity.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.existsUnique_weightedReading`: unique
  solvability for all bounded data.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- A weak equation is one of the values of its data and of its solution. -/
theorem IsWeakPath.congr_values {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}
    {f f' v v' : ℝ → H} (h : IsWeakPath i A B f v) (hf : ∀ t, f' t = f t)
    (hv : ∀ t, v' t = v t) : IsWeakPath i A B f' v' := by
  rwa [funext hf, funext hv]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o} {a : ℝ}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Frames which rest outside an interval are clamped to a symmetric one. -/
theorem IsRestingPath.eq_clamp (h : IsRestingPath e F a) (t : ℝ) :
    F t = F (max (-|a|) (min |a| t)) := by
  rcases le_total t (-|a|) with h1 | h1
  · rw [max_eq_left ((min_le_right _ _).trans h1), h.left t (by linarith [le_abs_self a]),
      h.left (-|a|) (by linarith [le_abs_self a])]
  rcases le_total |a| t with h2 | h2
  · rw [min_eq_left h2, max_eq_right (by linarith [abs_nonneg a]),
      h.right t ((le_abs_self a).trans h2), h.right |a| (le_abs_self a)]
  · rw [min_eq_right h2, max_eq_right h1]

variable [T2Space M]

/-- The equation of the moving Hessian in an order is that of the images in order zero. -/
theorem isWeakPath_movingOrderHessian_iff {n : ℕ}
    {B B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ n) (B' t x) =
      B t (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    {f v : ℝ → Completion (PairFields e)} :
    IsWeakPath toCompletion (movingOrderHessian e F n) B' f v ↔
      IsWeakPath toCompletion (movingHessian e F) B
        (fun t => ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (f t))
        fun t => ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (v t) := by
  have hmov : (fun t => toCompletion ∘ₗ (-(frameHessian e (F t)))) = movingHessian e F :=
    funext fun t => LinearMap.comp_neg (frameHessian e (F t)) toCompletion
  exact hmov ▸ isWeakPath_orderOperator_iff _ hB'

/-- **The weighted equation in an order**: with the term less the rate of the weight a path solves
in the order exactly when the path behind its image solves in order zero without the weight. -/
theorem isWeakPath_order_weight_iff {n : ℕ} {φ r : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (r t) t)
    {B B' : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ n) (B' t x) =
      (B t - r t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
        (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    {f v g x : ℝ → Completion (PairFields e)}
    (hf : ∀ t, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
      (f t) = Real.exp (φ t) • g t)
    (hv : ∀ t, ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
      (v t) = Real.exp (φ t) • x t) :
    IsWeakPath toCompletion (movingOrderHessian e F n) B' f v ↔
      IsWeakPath toCompletion (movingHessian e F) B g x := by
  refine (isWeakPath_movingOrderHessian_iff hB').trans ?_
  simp only [hf, hv]
  exact ⟨fun h => IsWeakPath.of_expSmul hφ h, fun h => h.expSmul hφ⟩

variable [ConnectedSpace M] (h : IsRestingPath e F a) {c b : ℝ}

variable (c b) in
/-- **The reading** of a weighted path: its fields in the order `n` times the weight. -/
def weightedReading (n : ℕ) : weightedPaths e c b →ₗ[ℝ] (ℝ →ᵇ Completion (PairFields e)) where
  toFun u := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
      (Real.exp (weightExponent c b t) • pathPairFields e F (weightedSmooth u) t))
    ((isBddPairPath_iff_pathPairFields h.smooth h.left h.right _ (weightedSmooth u)).1
      u.2 n 0).continuous
    ((isBddPairPath_iff_pathPairFields h.smooth h.left h.right _ (weightedSmooth u)).1
      u.2 n 0).exists_bound.choose
    ((isBddPairPath_iff_pathPairFields h.smooth h.left h.right _ (weightedSmooth u)).1
      u.2 n 0).exists_bound.choose_spec
  map_add' u v := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      BoundedContinuousFunction.coe_add, Pi.add_apply, ← map_add, ← smul_add]
    rw [show weightedSmooth (u + v) = weightedSmooth u + weightedSmooth v from rfl, map_add,
      Pi.add_apply]
  map_smul' r u := BoundedContinuousFunction.ext fun t => by
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, RingHom.id_apply,
      BoundedContinuousFunction.coe_smul]
    rw [show weightedSmooth (r • u) = r • weightedSmooth u from rfl]
    simp only [map_smul, Pi.smul_apply, smul_comm r]

/-- The values of the reading. -/
theorem weightedReading_apply (n : ℕ) (u : weightedPaths e c b) (t : ℝ) :
    weightedReading h c b n u t = Real.exp (weightExponent c b t) •
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F (weightedSmooth u) t) :=
  map_smul ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n) _ _

/-- The fields in order zero from the reading. -/
theorem inclusion_pow_weightedReading (n : ℕ) (u : weightedPaths e c b) (t : ℝ) :
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
        (weightedReading h c b n u t) = Real.exp (weightExponent c b t) •
      (pathPairFields e F (weightedSmooth u) t : Completion (PairFields e)) := by
  rw [weightedReading_apply, map_smul, inclusion_pow_embed_self]

/-- The reading is injective. -/
theorem injective_weightedReading (n : ℕ) : Function.Injective (weightedReading h c b n) :=
  fun u v he => by
    have hs : weightedSmooth u = weightedSmooth v := injective_pathPairFields (e := e) (F := F)
      (funext fun t => Completion.coe_injective _ <| by
        have h' := inclusion_pow_weightedReading h n u t
        rw [he, inclusion_pow_weightedReading] at h'
        exact smul_right_injective (Completion (PairFields e)) (Real.exp_ne_zero _) h'.symm)
    exact Subtype.ext (congrArg (fun w : smoothPaths M => (w : PairPath M)) hs)

include h in
/-- A smooth multiple of compact support of a vector is read from a path with every weight. -/
theorem exists_weightedReading_smul (n : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : HasCompactSupport χ) (s : PairFields e) :
    ∃ f : weightedPaths e c b, (∀ t, weightedReading h c b n f t =
      χ t • (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n s) ∧
      ∀ c' b', (f : PairPath M) ∈ weightedPaths e c' b' := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set q : ℝ → PairFields e := fun t => Real.exp (-weightExponent c b t) • χ t • s
  have hb : ∀ c' b', IsBddFieldPath hT
      fun t => Real.exp (weightExponent c' b' t) • q t := fun c' b' m j => by
    simp only [q, smul_smul, map_smul]
    exact (isBddSmooth_of_hasCompactSupport ((contDiff_weightExponent c' b').exp.mul
      ((contDiff_weightExponent c b).neg.exp.mul hχ)) hsupp.mul_left.mul_left j).map
        ((1 : ℝ →L[ℝ] ℝ).smulRight (hT.embed m s))
  obtain ⟨u, hu, hub⟩ := exists_pathPairFields_eq h.smooth h.left h.right (hb c b)
  refine ⟨⟨(u : PairPath M), hub⟩, fun t => ?_, fun c' b' => ?_⟩
  · rw [weightedReading_apply]
    show _ • hT.embed n (pathPairFields e F u t) = _
    rw [hu, ← map_smul, ← map_smul]
    simp [q, smul_smul, ← mul_assoc, ← Real.exp_add]
  · obtain ⟨u', hu', hub'⟩ := exists_pathPairFields_eq h.smooth h.left h.right (hb c' b')
    rwa [injective_pathPairFields (e := e) (F := F) (hu'.trans hu.symm)] at hub'

namespace IsMovingOperator

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {n : ℕ}
  {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
  (hK : IsZeroOrderPath isConnection_trivial K B)
  (hB' : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B' t x) =
    (B t - deriv (weightExponent c b) t • ContinuousLinearMap.id ℝ (Completion (PairFields e)))
      (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))

include hD hK hB'

/-- **The equation in an order.** -/
theorem isWeakPath_weightedReading {u f : weightedPaths e c b}
    (hu : D u = (f : PairPath M)) :
    IsWeakPath toCompletion (movingOrderHessian e F n) B'
      (weightedReading h c b n f) (weightedReading h c b n u) := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders h.smooth h.left h.right
  obtain ⟨w, hw, -, hweak⟩ :=
    hD.exists_value h.smooth h.left h.right hAs hAj hK (u := weightedSmooth u) u.2
  rw [show w = weightedSmooth f from Subtype.ext (hw.symm.trans hu)] at hweak
  exact (isWeakPath_order_weight_iff
    (fun t => ((contDiff_weightExponent c b).differentiable (by simp) t).hasDerivAt) hB'
    (inclusion_pow_weightedReading h n f) (inclusion_pow_weightedReading h n u)).2 hweak

/-- **Regularity.**  A bounded solution with the data of a weighted path is one. -/
theorem exists_weightedReading_eq (f : weightedPaths e c b)
    {v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeakPath toCompletion (movingOrderHessian e F n) B' (weightedReading h c b n f) v) :
    ∃ u : weightedPaths e c b, D u = (f : PairPath M) ∧ weightedReading h c b n u = v := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders h.smooth h.left h.right
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨u, hu, hDu, hux⟩ := hD.exists_weightedSolution h.smooth h.left h.right hAs hAj
    (fun s => exists_eigenScale_movingHessian F s) hK (g := weightedSmooth f) f.2
    (mem_weightedBounded_exp_neg_smul (contDiff_weightExponent c b).continuous
      (hT.inclusion ^ n) v)
    ((isWeakPath_order_weight_iff
      (fun t => ((contDiff_weightExponent c b).differentiable (by simp) t).hasDerivAt) hB'
      (inclusion_pow_weightedReading h n f) fun t => (exp_smul_exp_neg_smul _ _).symm).1 hv)
  refine ⟨⟨u, hu⟩, hDu, BoundedContinuousFunction.ext fun t => hT.injective_inclusion_pow n ?_⟩
  rw [inclusion_pow_weightedReading]
  show _ • ((pathPairFields e F u t : PairFields e) : Completion (PairFields e)) = _
  rw [hux]
  exact exp_smul_exp_neg_smul _ _

variable {μ ν : ℕ} {ψ : Fin μ → weightedPaths e c b} {Qf : PairPath M → Fin ν → ℝ}
  {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin ν → ℝ)}
  (hQ : ∀ u : weightedPaths e c b, Q (weightedReading h c b n u) = Qf u)
  {N : Matrix (Fin ν) (Fin μ) ℝ} {Ψ : (Fin μ → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  (hΨ : ∀ p, Ψ p = weightedReading h c b n (∑ j, p j • ψ j))
  {Mc : (Fin μ → ℝ) →L[ℝ] (Fin ν → ℝ)} (hM : ∀ p, Mc p = N.mulVec p)

include hQ hΨ hM

/-- A solution of the bordered operator solves the bordered equation in the order. -/
theorem isWeakPath_extend (u f : weightedPaths e c b) (p : Fin μ → ℝ) (y : Fin ν → ℝ)
    (hx : Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) =
      ((f : PairPath M), y)) :
    IsWeakPath toCompletion (movingOrderHessian e F n) B'
        ⇑(weightedReading h c b n f - Ψ p) (weightedReading h c b n u) ∧
      Q (weightedReading h c b n u) + Mc p = y := by
  refine ⟨?_, by rw [hQ, hM]; exact congrArg Prod.snd hx⟩
  rw [hΨ, ← map_sub]
  refine hD.isWeakPath_weightedReading h hK hB' ?_
  have h1 : D (u : PairPath M) + ∑ j, p j • (ψ j : PairPath M) = f := congrArg Prod.fst hx
  simp [← h1]

/-- A homogeneous solution in the order is trivial if only the trivial weighted one is
homogeneous. -/
theorem eq_zero_of_isWeakPath
    (hinj : ∀ (u : weightedPaths e c b) (p : Fin μ → ℝ),
      Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) = 0 → u = 0 ∧ p = 0)
    {v : ℝ →ᵇ Completion (PairFields e)} {p : Fin μ → ℝ}
    (hv : IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(-Ψ p) v)
    (hy : Q v + Mc p = 0) : v = 0 ∧ p = 0 := by
  rw [hΨ, ← map_neg] at hv
  obtain ⟨u, hDu, rfl⟩ := hD.exists_weightedReading_eq h hK hB' _ hv
  obtain ⟨rfl, hp⟩ := hinj u p (Prod.ext (by simp [Border.extend, hDu]) (by
    show Qf u + N.mulVec p = 0
    rw [← hQ, ← hM, hy]))
  exact ⟨map_zero _, hp⟩

/-- **Solutions up to the border.**  If the ends have end operators after the weight and data in
every weight have weighted solutions, each bounded datum of the equation has a solution in the
order. -/
theorem exists_solution_weightedReading
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Gp Gm : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hp : IsEndOperator toCompletion (movingHessian e F a) Bp Gp)
    (hm : IsEndOperator toCompletion (movingHessian e F (-a)) Bm Gm)
    (hBp : ∀ η > 0, ∃ s, ∀ t, s ≤ t →
      ‖B t - deriv (weightExponent c b) t •
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) - Bp‖ ≤ η)
    (hBm : ∀ η > 0, ∃ s, ∀ t, t ≤ -s →
      ‖B t - deriv (weightExponent c b) t •
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) - Bm‖ ≤ η)
    (hsolve : ∀ f : weightedPaths e c b, (∀ c' b', (f : PairPath M) ∈ weightedPaths e c' b') →
      ∀ y, ∃ (u : weightedPaths e c b) (p : Fin μ → ℝ),
        Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) =
          ((f : PairPath M), y))
    (g : ℝ →ᵇ Completion (PairFields e)) :
    ∃ (v : ℝ →ᵇ Completion (PairFields e)) (p : Fin μ → ℝ),
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(g - Ψ p) v := by
  have hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨RR, hRR⟩ : ∃ RR : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ]
      (ℝ →ᵇ Completion (PairFields e)), ∀ g t, RR g t = (hT.inclusion ^ n) (g t) :=
    ⟨mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n)), fun g t => rfl⟩
  obtain ⟨B₀, hB₀⟩ := exists_sub_rate B c b
  have hlift : ∀ t x, (hT.inclusion ^ n) (B' t x) = B₀ t ((hT.inclusion ^ n) x) := fun t x =>
    (hB' t x).trans (congrArg (fun L : Completion (PairFields e) →L[ℝ] Completion (PairFields e) =>
      L ((hT.inclusion ^ n) x)) (hB₀ t).symm)
  -- smooth data of compact support with values in the fields are images from the order
  have hAp : ∀ t, a ≤ t → movingHessian e F t = movingHessian e F a := fun t ht => by
    rw [movingHessian, movingHessian, h.right t ht]
  have hAm : ∀ t, t ≤ -a → movingHessian e F t = movingHessian e F (-a) := fun t ht => by
    rw [movingHessian, movingHessian, h.left t ht]
  have hAc : ∀ φ, Continuous fun t => movingHessian e F t φ := fun φ => by
    simpa [movingOrderHessian_zero] using continuous_movingOrderHessian e F h.smooth 0 φ
  have hBp' : ∀ η > 0, ∃ s, ∀ t, s ≤ t → ‖B₀ t - Bp‖ ≤ η := by simpa only [hB₀] using hBp
  have hBm' : ∀ η > 0, ∃ s, ∀ t, t ≤ -s → ‖B₀ t - Bm‖ ≤ η := by simpa only [hB₀] using hBm
  obtain ⟨⟨v, p⟩, hv, -⟩ := exists_solution_of_dense_path (i := toCompletion)
    (A := movingHessian e F) (B := B₀) (Y := Fin 0 → ℝ) (Q := 0) (M := 0)
    (Ψ := RR ∘L Ψ) hp hm (c := a) hAp hAm
    (fun t₀ _ => exists_window_movingHessian F h.smooth t₀) hBp' hBm' hAc
    (D := range fun s : PairFields e => (s : Completion (PairFields e)))
    Completion.denseRange_coe (by
      rintro χ _ g y ⟨s, rfl⟩ hχ hsupp hg
      obtain ⟨f, hf, hfw⟩ := exists_weightedReading_smul h (c := c) (b := b) n hχ hsupp s
      obtain ⟨u, p, hu⟩ := hsolve f hfw 0
      refine ⟨(RR (weightedReading h c b n u), p), ?_, Subsingleton.elim _ _⟩
      refine ((isWeakPath_movingOrderHessian_iff hlift).1
        (hD.isWeakPath_extend h hK hB' hQ hΨ hM u f p 0 hu).1).congr_values (fun t => ?_)
          fun t => hRR _ t
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        hRR, hg, hf, map_sub, map_smul]
      rw [inclusion_pow_embed_self hT n s]) (RR g, 0)
  -- a solution of the image lifts to the order
  obtain ⟨v', hv'⟩ := exists_lift_of_constant_ends F h.smooth (abs_nonneg a) h.eq_clamp hlift
    (f' := g - Ψ p) (v := v) (hv.congr_values (fun t => by simp [hRR]) fun t => rfl)
  have h1 : IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(g - Ψ p) v' := by
    exact (isWeakPath_movingOrderHessian_iff hlift).2
      (hv.congr_values (fun t => by simp [hRR]) hv')
  exact ⟨v', p, h1⟩

/-- **Unique solvability for all bounded data.**  If the ends have end operators after the weight,
data in every weight and all data of the border have weighted solutions and only the trivial one
is homogeneous, the bordered equation in the order has exactly one solution for all data. -/
theorem existsUnique_weightedReading
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {Gp Gm : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hp : IsEndOperator toCompletion (movingHessian e F a) Bp Gp)
    (hm : IsEndOperator toCompletion (movingHessian e F (-a)) Bm Gm)
    (hBp : ∀ η > 0, ∃ s, ∀ t, s ≤ t →
      ‖B t - deriv (weightExponent c b) t •
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) - Bp‖ ≤ η)
    (hBm : ∀ η > 0, ∃ s, ∀ t, t ≤ -s →
      ‖B t - deriv (weightExponent c b) t •
        ContinuousLinearMap.id ℝ (Completion (PairFields e)) - Bm‖ ≤ η)
    (hsolve : ∀ f : weightedPaths e c b, (∀ c' b', (f : PairPath M) ∈ weightedPaths e c' b') →
      ∀ y, ∃ (u : weightedPaths e c b) (p : Fin μ → ℝ),
        Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) =
          ((f : PairPath M), y))
    (hinj : ∀ (u : weightedPaths e c b) (p : Fin μ → ℝ),
      Border.extend D (fun j => (ψ j : PairPath M)) Qf N ((u : PairPath M), p) = 0 → u = 0 ∧ p = 0)
    (w : (ℝ →ᵇ Completion (PairFields e)) × (Fin ν → ℝ)) :
    ∃! x : (ℝ →ᵇ Completion (PairFields e)) × (Fin μ → ℝ),
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(w.1 - Ψ x.2) x.1 ∧
        Q x.1 + Mc x.2 = w.2 := by
  obtain ⟨y, hy⟩ : ∃ x : (ℝ →ᵇ Completion (PairFields e)) × (Fin μ → ℝ),
      IsWeakPath toCompletion (movingOrderHessian e F n) B' ⇑(w.1 - Ψ x.2) x.1 ∧
        Q x.1 + Mc x.2 = w.2 := by
    obtain ⟨v', p, h1⟩ :=
      hD.exists_solution_weightedReading h hK hB' hQ hΨ hM hp hm hBp hBm hsolve w.1
    obtain ⟨u₀, p₀, h0⟩ := hsolve 0 (fun _ _ => zero_mem _) (w.2 - (Q v' + Mc p))
    obtain ⟨hw0, hy0⟩ := hD.isWeakPath_extend h hK hB' hQ hΨ hM u₀ 0 p₀ _ h0
    refine ⟨(v' + weightedReading h c b n u₀, p + p₀),
      (h1.add hw0).congr_values (fun t => ?_) fun t => rfl, ?_⟩
    · simp only [map_add, map_zero, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
        BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.coe_zero,
        Pi.zero_apply]
      abel
    · show Q (v' + _) + Mc (p + p₀) = w.2
      rw [map_add, map_add, add_add_add_comm, hy0, add_sub_cancel]
  refine ⟨y, hy, fun x hx => ?_⟩
  -- the difference of two solutions is homogeneous
  obtain ⟨hv0, hp0⟩ := hD.eq_zero_of_isWeakPath h hK hB' hQ hΨ hM hinj
    (v := x.1 - y.1) (p := x.2 - y.2)
    ((hx.1.sub hy.1).congr_values (fun t => by
      simp only [map_sub, BoundedContinuousFunction.coe_neg, BoundedContinuousFunction.coe_sub,
        Pi.neg_apply, Pi.sub_apply]
      abel) fun t => rfl)
    (by rw [map_sub, map_sub, sub_add_sub_comm, hx.2, hy.2, sub_self])
  exact Prod.ext (sub_eq_zero.1 hv0) (sub_eq_zero.1 hp0)

end IsMovingOperator

end FarTopology.InstantonClosed.Cylinder

end
