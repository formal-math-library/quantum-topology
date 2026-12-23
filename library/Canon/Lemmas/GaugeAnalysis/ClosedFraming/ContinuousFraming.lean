/-
Framings of families of operators on sections that are continuous in the parameter.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ModelFraming

/-!
# Continuous framings on sections

In a high order of the scale the evaluations at the points are bounded functionals and the
equation of the cylinder is the same equation with the lifted term of order zero.  Its right hand
sides have finite codimension there, so a border which frames the operator on a space of sections
has a bounded inverse on the closure of the fields of the sections.  If the lifts depend
continuously on a parameter, in the supremum over the time, the border therefore frames the
operators of the nearby parameters and its solutions depend continuously on the parameter.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_mem_nhds_isContinuousFraming`: a
  framing frames continuously nearby.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_isContinuousFraming`: near each
  parameter one border frames continuously.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T) {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)

/-- The weight and its opposite cancel. -/
theorem exp_smul_exp_neg_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (r : ℝ) (x : E) :
    Real.exp r • Real.exp (-r) • x = x := by
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

include hT hφ in
/-- The lifted term of order zero, with a weight, has right hand sides of finite codimension if
those of the term itself have it in the weighted space. -/
theorem finiteDimensional_rightHandSides_lift {n : ℕ}
    {B : ℝ → Completion S →L[ℝ] Completion S}
    {B₁ B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hB₁ : ∀ t, B₁ t = B t - d t • ContinuousLinearMap.id ℝ (Completion S))
    (hB' : ∀ t x, (hT.inclusion ^ n) (B' t x) = B₁ t ((hT.inclusion ^ n) x))
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion S), T₀ ≤ weightedBounded φ →
      ∃ (k : ℕ) (z : Fin k → ℝ → Completion S), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃! c : Fin k → ℝ, f - ∑ j, c j • z j ∈ weightedRange toCompletion
          (-(toCompletion ∘ₗ T)) B φ) :
    FiniteDimensional ℝ ((ℝ →ᵇ Completion S) ⧸
      rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B') := by
  set L := hT.inclusion ^ n
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  let back : (ℝ →ᵇ Completion S) →ₗ[ℝ] ℝ → Completion S :=
    { toFun := fun w t => Real.exp (-φ t) • L (w t)
      map_add' := fun w w' => by ext t; simp
      map_smul' := fun c w => by ext t; simp [smul_comm c] }
  have hback : ∀ w t, Real.exp (φ t) • back w t = L (w t) := fun w t => exp_smul_exp_neg_smul _ _
  set R₀ := weightedRange toCompletion (-(toCompletion ∘ₗ T)) B φ
  obtain ⟨k, c, -, hsolve⟩ := hcok _ le_rfl
  let π := R₀.mkQ ∘ₗ back
  have hrange : LinearMap.range π ≤ Submodule.span ℝ (range fun j => R₀.mkQ (c j)) := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr, -⟩ := hsolve (back w) ⟨(hφc.neg.rexp).smul (L.continuous.comp w.continuous),
      ‖L‖ * ‖w‖, fun t => by
        rw [hback]
        exact (L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (norm_nonneg L))⟩
    have h0 : R₀.mkQ (back w - ∑ j, r j • c j) = 0 := (Submodule.Quotient.mk_eq_zero R₀).2 hr
    rw [map_sub, map_sum, sub_eq_zero] at h0
    rw [show π w = ∑ j, r j • R₀.mkQ (c j) by simpa [π] using h0]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional ℝ (Submodule.span ℝ (range fun j => R₀.mkQ (c j))) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  have := Submodule.finiteDimensional_of_le hrange
  have := π.quotKerEquivRange.symm.finiteDimensional
  have hle : LinearMap.ker π ≤ rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B' :=
    fun w hw => by
      obtain ⟨v, ⟨hvc, Cv, hCv⟩, hv⟩ := (Submodule.Quotient.mk_eq_zero R₀).1 hw
      have h' := hv.expSmul hφ
      simp only [hback, ← hB₁] at h'
      obtain ⟨v', -, hv'⟩ := exists_lift_of_solvable hT hB' (f' := w)
        (v := BoundedContinuousFunction.ofNormedAddCommGroup _ (hφc.rexp.smul hvc) Cv hCv) h'
      exact ⟨v', hv'⟩
  exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

variable {U Z : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace Z] {U₀ : Submodule ℝ U}
  {Q₀ : Set (U → ℝ)} {D : Z → U → U} {B : Z → ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
  (p : U₀ →ₗ[ℝ] ℝ → S)

include hT hφ in
/-- **A framing frames continuously nearby, read in an order of a scale.**  The paths `p` carry
`D z` into the weighted equation with the term `B z`, whose lifts to the order `n` are continuous
in `z`, and the admitted forms are bounded in that order. -/
theorem exists_mem_nhds_isContinuousFraming_of_scale (hd : Continuous d) {Cd : ℝ}
    (hCd : ∀ t, |d t| ≤ Cd) (hinj : Function.Injective p) {n : ℕ}
    (hp : ∀ u, Continuous (fun t => Real.exp (φ t) • hT.embed n (p u t)) ∧
      ∃ C, ∀ t, ‖Real.exp (φ t) • hT.embed n (p u t)‖ ≤ C)
    (hD : ∀ z (u f : U₀), D z u = f → IsWeak toCompletion (-(toCompletion ∘ₗ T)) (B z)
      (fun t => (p f t : Completion S)) fun t => (p u t : Completion S))
    (hsol : ∀ z (f : U₀), ∀ x ∈ weightedBounded φ, IsWeak toCompletion (-(toCompletion ∘ₗ T))
      (B z) (fun t => (p f t : Completion S)) x →
      ∃ u : U₀, D z u = f ∧ (fun t => (p u t : Completion S)) = x)
    (hdiff : ∀ z z' u, ∃ w, ∀ t, (p w t : Completion S) =
      B z' t (p u t : Completion S) - B z t (p u t : Completion S))
    {Bn : Z → ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hBn : Continuous Bn)
    (hlB : ∀ z t x, (hT.inclusion ^ n) (Bn z t x) = B z t ((hT.inclusion ^ n) x))
    (hQ : ∀ q ∈ Q₀, ∃ (t : ℝ) (ℓ : Completion S →L[ℝ] ℝ),
      ∀ u : U₀, q u = ℓ (hT.embed n (p u t)))
    {z₀ : Z}
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion S), T₀ ≤ weightedBounded φ →
      ∃ (k : ℕ) (z : Fin k → ℝ → Completion S), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃! c : Fin k → ℝ, f - ∑ j, c j • z j ∈ weightedRange toCompletion
          (-(toCompletion ∘ₗ T)) (B z₀) φ)
    {g : Border U U} (hg : g.IsFraming (D z₀) U₀ U₀ Q₀) :
    ∃ V ∈ 𝓝 z₀, IsContinuousFraming D (U₀ : Set U) (U₀ : Set U) Q₀ V g := by
  set L := hT.inclusion ^ n
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hcancel : ∀ r (x : Completion S), Real.exp (-r) • Real.exp r • x = x := fun r x => by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  set J₀ := ContinuousLinearMap.id ℝ (Completion S)
  let W : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => d t • J₀)
      (hd.smul continuous_const) Cd fun t =>
        ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (hCd t)) fun x => by
          rw [smul_apply, norm_smul, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hCd t) (norm_nonneg x)
  set B' := fun z => Bn z - W
  have hB' : ∀ z t x, L (B' z t x) = (B z t - d t • J₀) (L x) := fun z t x => by
    show L (Bn z t x - d t • x) = B z t (L x) - d t • L x
    rw [map_sub, map_smul, hlB z t x]
  let Φ : U₀ →ₗ[ℝ] ℝ →ᵇ Completion S :=
    { toFun := fun u => BoundedContinuousFunction.ofNormedAddCommGroup _ (hp u).1
        (hp u).2.choose (hp u).2.choose_spec
      map_add' := fun u v => by ext t; simp
      map_smul' := fun c u => by ext t; simp [smul_comm c] }
  have hΦ : ∀ u t, Φ u t = Real.exp (φ t) • hT.embed n (p u t) := fun u t => rfl
  have hLΦ : ∀ u t, L (Φ u t) = Real.exp (φ t) • (p u t : Completion S) := fun u t => by
    rw [hΦ, map_smul, inclusion_pow_embed_self]
  have hΦ_inj : Function.Injective Φ := fun u v h => hinj <| funext fun t =>
    Completion.coe_injective _ (by rw [← hcancel (φ t) (p u t), ← hLΦ, h, hLΦ, hcancel])
  have hkey : ∀ z (f : U₀) (w : ℝ →ᵇ Completion S),
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) (B' z) (Φ f) w ↔
        IsWeak toCompletion (-(toCompletion ∘ₗ T)) (B z) (fun t => (p f t : Completion S))
          fun t => Real.exp (-φ t) • L (w t) := fun z f w => by
    rw [isWeak_inclusion_pow_iff hT (hB' z),
      show (fun t => (hT.inclusion ^ n) (Φ f t)) =
        fun t => Real.exp (φ t) • (p f t : Completion S) from funext (hLΦ f)]
    refine ⟨fun h => IsWeak.of_expSmul hφ ?_, fun h => ?_⟩
    · simp only [exp_smul_exp_neg_smul]
      exact h
    · have h' := h.expSmul hφ
      simp only [exp_smul_exp_neg_smul] at h'
      exact h'
  have hsec : ∀ z (f : U₀) (w : ℝ →ᵇ Completion S),
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) (B' z) (Φ f) w →
        ∃ u : U₀, D z u = f ∧ Φ u = w := fun z f w h => by
    have hmem : (fun t => Real.exp (-φ t) • L (w t)) ∈ weightedBounded φ :=
      ⟨(hφc.neg.rexp).smul (L.continuous.comp w.continuous), ‖L‖ * ‖w‖, fun t => by
        rw [exp_smul_exp_neg_smul]
        exact (L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (norm_nonneg L))⟩
    obtain ⟨u, hu, huw⟩ := hsol z f _ hmem ((hkey z f w).1 h)
    refine ⟨u, hu, BoundedContinuousFunction.ext fun t => hT.injective_inclusion_pow n ?_⟩
    rw [hLΦ, congrFun huw t, exp_smul_exp_neg_smul]
  refine exists_mem_nhds_isContinuousFraming_of_model Φ hΦ_inj (B := B')
    (fun z u f => ⟨fun h => (hkey z f _).2 ?_, fun h => ?_⟩)
    (fun z f w h => let ⟨u, _, hu⟩ := hsec z f w h; ⟨u, hu⟩) (fun _ => continuous_const)
    (hBn.sub continuous_const) ?_ ?_
    (pathRightHandSides_const (i := toCompletion) (B := ⇑(B' z₀)) (-(toCompletion ∘ₗ T)) ▸
      finiteDimensional_rightHandSides_lift hT hφ (B := B z₀) (B₁ := B z₀ - W) (B' := B' z₀)
        (fun t => rfl) (hB' z₀) hcok) hg
  · simp only [hLΦ, hcancel]
    exact hD z u f h
  · obtain ⟨v, hv, hvu⟩ := hsec z f _ h
    rwa [← hΦ_inj hvu]
  · intro z z' u
    obtain ⟨w, hw⟩ := hdiff z z' u
    refine ⟨w, BoundedContinuousFunction.ext fun t => hT.injective_inclusion_pow n ?_⟩
    show L (Φ w t) = L ((mulOp (B' z' - B' z)) (Φ u) t)
    simp only [mulOp_apply, BoundedContinuousFunction.coe_sub, Pi.sub_apply, sub_apply, map_sub,
      hB', hLΦ, hw, smul_sub, map_smul]
    abel
  · intro q hq
    obtain ⟨t, ℓ, hℓ⟩ := hQ q hq
    refine ⟨Real.exp (-φ t) • (ℓ ∘L BoundedContinuousFunction.evalCLM ℝ t), fun u => ?_⟩
    show q u = Real.exp (-φ t) • ℓ (Φ u t)
    rw [hΦ, map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    exact hℓ u

end Scale

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : Form M} (hA : IsConnection A)

include hA in
/-- In one order of the scale, from the second, the evaluations at the points are bounded
functionals of the fields. -/
theorem exists_evalForms_embed :
    ∃ n, 2 ≤ n ∧ ∀ q ∈ evalForms M, ∃ (t : ℝ) (ℓ : Completion (PairFields e) →L[ℝ] ℝ),
      ∀ u : smoothPaths M,
        q u = ℓ ((solvableOperator_extendedHessianEnd hA).embed n (smoothField e u t)) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  obtain ⟨n, C, hC⟩ := exists_jetEval hT (exists_jetNorm_le_extendedHessian hA) []
  refine ⟨n + 2, by omega, fun q hq => ?_⟩
  obtain ⟨⟨t, x⟩, w, rfl⟩ := hq
  obtain ⟨L, -, hL⟩ := hC x
  let ev : imaginaryValues →ₗ[ℝ] ℝ :=
    { toFun := fun v => ⟪v.1 0, w.1⟫ + ∑ a, ⟪v.1 (Fin.succ a), w.2 a⟫
      map_add' := fun v v' => by simp [inner_add_left, Finset.sum_add_distrib]; ring
      map_smul' := fun c v => by simp [inner_smul_left, ← Finset.mul_sum, mul_add] }
  refine ⟨t, LinearMap.toContinuousLinearMap ev ∘L L ∘L hT.inclusion ^ 2, fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hT.inclusion_pow_embed,
    hL (smoothField e u t) _ (inclusion_pow_embed_self hT n _)]
  simp only [← toPair_smoothField (e := e) u t]
  rfl

namespace IsZeroOrderPath

variable {Z : Type*} [TopologicalSpace Z] {K : Z → ℝ → End ℝ (PairFields e)}
  {B : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : Z → PairPath M → PairPath M}
  (hD : ∀ z (u : smoothPaths M) t, D z u t = timeDeriv (u : PairPath M) t +
    toPair (K z t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)))
  {U₀ : Submodule ℝ (PairPath M)} {I J : Type*} [Nonempty J] {lo hi : I → J → ℝ}
  (hU : ∀ u, u ∈ U₀ ↔
    ∃ i, ∀ j, IsBddPairPath e fun t => Real.exp (weightExponent (lo i j) (hi i j) t) • u t)
  {a b : ℝ} (hne : ∀ i, ∃ j, lo i j ≤ a ∧ b ≤ hi i j)

include hD hU hne

/-- **A framing frames continuously nearby.**  Let the lifts of the terms of order zero depend
continuously on the parameter, weighted solutions gain the weights of their right hand sides and
at `z₀` the weighted range have finite codimension.  A border which frames the operator of `z₀`
on the space frames those of the nearby parameters, with solutions continuous in the parameter. -/
theorem exists_mem_nhds_isContinuousFraming (hK : ∀ z, IsZeroOrderPath hA (K z) (B z))
    (hlift : ∀ n, 2 ≤ n →
      ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t x,
          ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Bn z t x) =
            B z t (((solvableOperator_extendedHessianEnd hA).inclusion ^ n) x))
    (hdecay : ∀ z i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ weightedBounded (weightExponent a b) →
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) (B z) f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k)
    {z₀ : Z}
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion (PairFields e)),
      T₀ ≤ weightedBounded (weightExponent a b) →
      ∃ (n : ℕ) (z : Fin n → ℝ → Completion (PairFields e)), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈ weightedRange toCompletion
          (-(toCompletion ∘ₗ extendedHessianEnd hA)) (B z₀) (weightExponent a b))
    {g : Border (PairPath M) (PairPath M)} (hg : g.IsFraming (D z₀) U₀ U₀ (evalForms M)) :
    ∃ V ∈ 𝓝 z₀, IsContinuousFraming D (U₀ : Set (PairPath M)) (U₀ : Set (PairPath M))
      (evalForms M) V g := by
  obtain ⟨n, hn, heval⟩ := exists_evalForms_embed (e := e) hA
  obtain ⟨Bn, hBn, hlB⟩ := hlift n hn
  have hφ : ∀ t, HasDerivAt (weightExponent a b) (deriv (weightExponent a b) t) t := fun t =>
    ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt
  have hd := isBddSmooth_deriv_weightExponent a b 0
  obtain ⟨Cd, hCd⟩ := hd.exists_bound
  have hsm : U₀ ≤ smoothPaths M := fun u hu => by
    obtain ⟨i, hi'⟩ := (hU u).1 hu
    exact mem_smoothPaths_of_exp_smul (hi' (Classical.arbitrary J))
  have hU' : ∀ u ∈ U₀, IsBddPairPath e fun t => Real.exp (weightExponent a b t) • u t :=
    fun u hu => by
      obtain ⟨i, hi'⟩ := (hU u).1 hu
      obtain ⟨j, h1, h2⟩ := hne i
      exact isBddPairPath_exp_smul_of_le h1 h2 (hi' j)
  have hmaps : ∀ z, ∀ u ∈ U₀, D z u ∈ U₀ := fun z u hu => by
    obtain ⟨i, hi'⟩ := (hU u).1 hu
    exact (hU _).2
      ⟨i, fun j => (hK z).isBddPairPath_apply hA (hD z) (u := ⟨u, hsm hu⟩) (hi' j)⟩
  let p : U₀ →ₗ[ℝ] ℝ → PairFields e := smoothField e ∘ₗ Submodule.inclusion hsm
  have hp : ∀ u, p u = smoothField e ⟨u, hsm u.2⟩ := fun u => rfl
  refine exists_mem_nhds_isContinuousFraming_of_scale (solvableOperator_extendedHessianEnd hA) hφ
    p hd.continuous (by simpa using hCd) (fun u v h => Subtype.ext (funext fun t => by
      rw [← toPair_smoothField (e := e) ⟨u, hsm u.2⟩, ← hp, h, hp, toPair_smoothField]))
    (fun u => ?_) (fun z u f h => ?_) (fun z f x hx hw => ?_) (fun z z' u => ?_) hBn hlB
    (fun q hq => let ⟨t, ℓ, hℓ⟩ := heval q hq; ⟨t, ℓ, fun u => hℓ ⟨u, hsm u.2⟩⟩) hcok hg
  · have h := (hU' u u.2).isBddFieldPath_fieldPath hA n 0
    simp only [fieldPath_exp_smul (u := ⟨u, hsm u.2⟩) (hU' u u.2), map_smul] at h
    exact ⟨h.continuous, h.exists_bound⟩
  · exact (hK z).isWeak_smoothField hA (hD z) (u := ⟨u, hsm u.2⟩) (f := ⟨f, hsm f.2⟩)
      (hU' u u.2) h
  · exact exists_eq_of_isWeak hA (hD z) hsm
      (Φ := (toCompletion : PairFields e →ₗ[ℝ] _).compLeft ℝ ∘ₗ p) (fun u => rfl) hU (hK z)
      (P := weightedBounded (weightExponent a b)) (hdecay z) f hx hw
  · set w : U₀ := ⟨D z' u - D z u, sub_mem (hmaps z' u u.2) (hmaps z u u.2)⟩
    have hw : ∀ t, p w t = K z' t (p u t) - K z t (p u t) := fun t => toPair_injective (by
      rw [hp, hp, toPair_smoothField]
      show D z' u t - D z u t = _
      rw [hD z' ⟨u, hsm u.2⟩ t, hD z ⟨u, hsm u.2⟩ t, map_sub, map_sub, map_sub]
      abel)
    exact ⟨w, fun t => (congrArg _ (hw t)).trans ((Completion.coe_sub _ _).trans
      (congrArg₂ (· - ·) ((hK z').apply_coe t _).symm ((hK z).apply_coe t _).symm))⟩

/-- **Continuous framings near each parameter.**  If moreover the weighted kernels have finite
dimension and the weighted ranges finite codimension, near each parameter one border frames the
operators with solutions continuous in the parameter. -/
theorem exists_isContinuousFraming (hK : ∀ z, IsZeroOrderPath hA (K z) (B z))
    (hlin : ∀ z, IsLinearMap ℝ fun u : U₀ => D z u)
    (hlift : ∀ n, 2 ≤ n →
      ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t x,
          ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Bn z t x) =
            B z t (((solvableOperator_extendedHessianEnd hA).inclusion ^ n) x))
    (hdecay : ∀ z i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ weightedBounded (weightExponent a b) →
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) (B z) f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k)
    {z₀ : Z}
    (hker : FiniteDimensional ℝ (weightedKernel toCompletion
      (-(toCompletion ∘ₗ extendedHessianEnd hA)) (B z₀) (weightExponent a b)))
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion (PairFields e)),
      T₀ ≤ weightedBounded (weightExponent a b) →
      ∃ (n : ℕ) (z : Fin n → ℝ → Completion (PairFields e)), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈ weightedRange toCompletion
          (-(toCompletion ∘ₗ extendedHessianEnd hA)) (B z₀) (weightExponent a b)) :
    ∃ g, ∃ V ∈ 𝓝 z₀, IsContinuousFraming D (U₀ : Set (PairPath M)) (U₀ : Set (PairPath M))
      (evalForms M) V g := by
  obtain ⟨g, hg⟩ := (hK z₀).exists_isFraming hA (hD z₀) hU (hlin z₀) hne hker hcok (hdecay z₀)
    (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq
  exact ⟨g, exists_mem_nhds_isContinuousFraming hA hD hU hne hK hlift hdecay hcok hg⟩

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder

end
