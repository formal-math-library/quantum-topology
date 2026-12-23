/-
The values of the operator which fixes the gauge near an irreducible pair.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GaugeDirection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Basic

/-!
# The Laplace operator with a potential

Let `φ` be a spinor for which the operator `d*d + |φ|²` on functions has a gap.  Then this operator
is an isomorphism from the functions of class `L²_2` to the square-integrable functions.  So its
values at smooth functions with compact support are dense.

## Main result

* `FurtherProofs.MonopoleKnot.HasPhaseGap.mem_of_isClosed`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal ENNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {ξ : M → ℝ} {φ : M → ℍ[ℝ]} {C : ℝ≥0} {N : ℝ} {τ : M → ℝ}

/-- The first component. -/
private def head : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0

/-- The divergence of one-forms of class `L²_1`. -/
private def div (T : MetricFrame I M 4) : (trivial T ℝ).forms.jets →L[ℝ] Lp ℝ 2 T.volume :=
  (head.compLpL 2 T.volume).comp ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0)

/-- The values of the divergence. -/
private theorem coeFn_div (K : (trivial T ℝ).forms.jets) : div T K =ᵐ[T.volume]
    fun x => head ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0 K x) :=
  head.coeFn_compLp _

/-- The form of a function. -/
private theorem exists_ae_eq_cons (g : Lp ℝ 2 T.volume) :
    ∃ q : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume,
      q =ᵐ[T.volume] fun x => toLp 2 (Fin.cons (g x) 0) := by
  set A : ℝ →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ := .toSpanSingleton ℝ (toLp 2 (Fin.cons 1 0))
  refine ⟨A.compLpL 2 T.volume g, (A.coeFn_compLpL g).trans (ae_of_all _ fun x =>
    ofLp_injective 2 (funext fun i => ?_))⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · exact mul_one (g x)
  · exact mul_zero (g x)

/-- The inner product with the form of a function. -/
private theorem inner_eq_of_ae_eq {p q : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume}
    {f g : Lp ℝ 2 T.volume} (hp : p =ᵐ[T.volume] fun x => toLp 2 (Fin.cons (f x) 0))
    (hq : g =ᵐ[T.volume] fun x => q x 0) : ⟪p, q⟫ = ⟪g, f⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hp, hq] with x h1 h2
  rw [h1, h2, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [mul_comm]

variable [BoundarylessManifold I M]

/-- The operator of Dirac type on the gradient of a smooth function. -/
private theorem coeFn_diracOperator_gradient {K : (trivial T ℝ).forms.jets}
    (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (hK : (trivial T ℝ).forms.IsJet K.1 ((trivial T ℝ).gradient ξ)) :
    (trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0 K =ᵐ[T.volume] fun x =>
      toLp 2 (Fin.cons ((trivial T ℝ).divergence ((trivial T ℝ).gradient ξ) x) 0) := by
  filter_upwards [hK.coeFn_diracOperator (valueSymbol ℝ)] with x hx
  rw [hx, sum_valueSymbol_gradient (hξ x)]

/-- The values at smooth functions. -/
private theorem coeFn_mul_sub_div {m : Lp ℝ 2 T.volume →L[ℝ] Lp ℝ 2 T.volume}
    (hm : ∀ f, m f =ᵐ[T.volume] fun x => ‖φ x‖ ^ 2 * f x) {K : (trivial T ℝ).secondJets}
    (hK : (trivial T ℝ).IsSecondJet K.1 ξ) :
    (m ((trivial T ℝ).jetValue ((trivial T ℝ).toJet K)) - div T ((trivial T ℝ).gradientJet K) :
      Lp ℝ 2 T.volume) =ᵐ[T.volume] fun x => ‖φ x‖ ^ 2 * ξ x -
        (trivial T ℝ).divergence ((trivial T ℝ).gradient ξ) x := by
  have h1 := isSmooth_trivial.1 hK.fst.isSmooth
  have h2 : (trivial T ℝ).jetValue ((trivial T ℝ).toJet K) =ᵐ[T.volume] ξ := hK.fst.fst_ae_eq
  filter_upwards [Lp.coeFn_sub (m ((trivial T ℝ).jetValue ((trivial T ℝ).toJet K)))
    (div T ((trivial T ℝ).gradientJet K)), hm ((trivial T ℝ).jetValue ((trivial T ℝ).toJet K)), h2,
      coeFn_div ((trivial T ℝ).gradientJet K), coeFn_diracOperator_gradient
        (K := (trivial T ℝ).gradientJet K) h1 hK.snd] with x h3 h4 h5 h6 h7
  rw [h3, Pi.sub_apply, h4, h5, h6, h7]
  rfl

variable [SigmaCompactSpace M] [T2Space M]

/-- The gradient of a smooth function is a weak solution. -/
private theorem inner_jetGradient_of_isJet (L : (trivial T ℝ).values.jets)
    {J : (trivial T ℝ).jets} (hξ : HasCompactSupport ξ) (hJ : (trivial T ℝ).IsJet J.1 ξ) :
    ⟪(trivial T ℝ).jetGradient J, (trivial T ℝ).values.formalAdjoint (valueSymbol ℝ) 0 L⟫ =
      -⟪(trivial T ℝ).jetGradient (mapJets (trivial T ℝ).isParallel_values_proj L),
        (trivial T ℝ).jetGradient J⟫ := by
  obtain ⟨Q, hQ⟩ := (isSmooth_gradient hJ.isSmooth).exists_isJet (hasCompactSupport_gradient hξ)
  have h1 : (trivial T ℝ).forms.jetValue Q = (trivial T ℝ).jetGradient J :=
    Lp.ext (hQ.fst_ae_eq.trans hJ.snd_ae_eq.symm)
  have h2 := coeFn_diracOperator_gradient (isSmooth_trivial.1 hJ.isSmooth) hQ
  have h3 : div T Q =ᵐ[T.volume] (trivial T ℝ).divergence ((trivial T ℝ).gradient ξ) := by
    filter_upwards [coeFn_div Q, h2] with x h3 h4
    rw [h3, h4]
    rfl
  have h4 := inner_jetGradient (mapJets (trivial T ℝ).isParallel_values_proj L) hJ h3
  have h5 := (isParallelSymbol_valueSymbol (trivial T ℝ)).inner_diracOperator (B := 0) Q L
  have h6 := inner_eq_of_ae_eq (f := div T Q) (h2.trans (h3.mono fun x hx =>
    congrArg (fun r => toLp 2 (Fin.cons r 0)) hx.symm))
    (coeFn_jetValue_mapJets (trivial T ℝ).isParallel_values_proj L)
  rw [h4, neg_neg, ← h6, h5, h1]

/-- The gradient is a weak solution. -/
private theorem inner_jetGradient_formalAdjoint (L : (trivial T ℝ).values.jets)
    (J : (trivial T ℝ).jets) :
    ⟪(trivial T ℝ).jetGradient J, (trivial T ℝ).values.formalAdjoint (valueSymbol ℝ) 0 L⟫ =
      -⟪(trivial T ℝ).jetGradient (mapJets (trivial T ℝ).isParallel_values_proj L),
        (trivial T ℝ).jetGradient J⟫ :=
  jets_induction (P := fun J => ⟪(trivial T ℝ).jetGradient J,
    (trivial T ℝ).values.formalAdjoint (valueSymbol ℝ) 0 L⟫ =
      -⟪(trivial T ℝ).jetGradient (mapJets (trivial T ℝ).isParallel_values_proj L),
        (trivial T ℝ).jetGradient J⟫) (isClosed_eq (by fun_prop) (by fun_prop))
          (fun _ _ hξ hJ => inner_jetGradient_of_isJet L hξ hJ) J

/-- Weak solutions for the symbol of the values are of class `L²_1`. -/
private theorem exists_jet_of_weakSolution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    (hτ : PropertyP.IsExhaustion T.frame τ) (hN : F.forms.IsCurvatureBound N)
    {p q : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume}
    (h : ∀ L, ⟪p, F.values.formalAdjoint (valueSymbol V) 0 L⟫ = ⟪q, F.values.jetValue L⟫) :
    ∃ Q : F.forms.jets, F.forms.jetValue Q = p ∧ F.forms.diracOperator (valueSymbol V) 0 Q = q := by
  obtain ⟨Q, hQ, hQ'⟩ := (isParallelSymbol_valueSymbol F).adjoint.exists_jet_of_weakSolution
    isDiracSymbol_valueSymbol.adjoint hτ hN (p := p) (q := q) (B := ContinuousLinearMap.adjoint 0)
      fun L => by exact h L
  refine ⟨Q, hQ, ?_⟩
  rw [← hQ']
  simp [formalAdjoint]

/-- A function of class `L²_1` with a weak Laplacian has a gradient of class `L²_1`. -/
private theorem exists_jet_gradient (hτ : PropertyP.IsExhaustion T.frame τ)
    (hN : (trivial T ℝ).forms.IsCurvatureBound N) {J : (trivial T ℝ).jets} {g : Lp ℝ 2 T.volume}
    (hJ : ∀ K, ⟪(trivial T ℝ).jetGradient J, (trivial T ℝ).jetGradient K⟫ =
      ⟪g, (trivial T ℝ).jetValue K⟫) :
    ∃ Q : (trivial T ℝ).forms.jets, (trivial T ℝ).forms.jetValue Q = (trivial T ℝ).jetGradient J ∧
      div T Q = -g := by
  obtain ⟨q, hq⟩ := exists_ae_eq_cons (-g)
  have h1 (L : (trivial T ℝ).values.jets) : ⟪(trivial T ℝ).jetGradient J,
      (trivial T ℝ).values.formalAdjoint (valueSymbol ℝ) 0 L⟫ =
        ⟪q, (trivial T ℝ).values.jetValue L⟫ := by
    rw [inner_jetGradient_formalAdjoint, real_inner_comm, hJ, ← inner_neg_left, real_inner_comm]
    exact (inner_eq_of_ae_eq hq
      (coeFn_jetValue_mapJets (trivial T ℝ).isParallel_values_proj L)).symm
  obtain ⟨Q, hQ, h2⟩ := exists_jet_of_weakSolution hτ hN h1
  refine ⟨Q, hQ, Lp.ext ?_⟩
  filter_upwards [coeFn_div Q, hq] with x h3 h4
  rw [h3, h2, h4]
  rfl

/-- A function of class `L²_1` whose gradient is of class `L²_1` is of class `L²_2`. -/
private theorem exists_secondJet (hτ : IsSecondExhaustion T τ) {J : (trivial T ℝ).jets}
    {Q : (trivial T ℝ).forms.jets}
    (hQ : (trivial T ℝ).forms.jetValue Q = (trivial T ℝ).jetGradient J) :
    ∃ K : (trivial T ℝ).secondJets, (trivial T ℝ).toJet K = J ∧ (trivial T ℝ).gradientJet K = Q :=
  have hK : toLp 2 (J.1, Q.1) ∈ (trivial T ℝ).secondJets :=
    secondJets_eq_secondPairs hτ (trivial T ℝ) ▸ ⟨J.2, Q.2, hQ⟩
  ⟨⟨_, hK⟩, rfl, rfl⟩

/-- The equation for the values. -/
private theorem eq_mul_sub {X : Type*} {_ : MeasurableSpace X} {μ : Measure X} {w : X → ℝ}
    {m : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hm : ∀ f, m f =ᵐ[μ] fun x => w x * f x) {f g v v' d : Lp ℝ 2 μ}
    (hg : g =ᵐ[μ] fun x => f x - w x * v x) (hv : v' = v) (hd : d = -g) : f = m v' - d := by
  subst hv hd
  refine Lp.ext ?_
  filter_upwards [hg, Lp.coeFn_neg g, hm v', Lp.coeFn_sub (m v') (-g)] with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h2, Pi.neg_apply, h1, h3]
  ring

/-- **The operator `d*d + |φ|²`** takes all square-integrable functions as values. -/
private theorem exists_secondJets (h : HasPhaseGap T φ C) (hτ : IsSecondExhaustion T τ)
    (hN : (trivial T ℝ).forms.IsCurvatureBound N) {m : Lp ℝ 2 T.volume →L[ℝ] Lp ℝ 2 T.volume}
    (hm : ∀ f, m f =ᵐ[T.volume] fun x => ‖φ x‖ ^ 2 * f x) (f : Lp ℝ 2 T.volume) :
    ∃ K : (trivial T ℝ).secondJets, f = m ((trivial T ℝ).jetValue ((trivial T ℝ).toJet K)) -
      div T ((trivial T ℝ).gradientJet K) :=
  (h.exists_linear_eq f).elim fun _ h1 => h1.elim fun _ h2 =>
    (exists_jet_gradient hτ.toIsExhaustion hN h2.2).elim fun _ hQ =>
      (exists_secondJet hτ hQ.1).imp fun _ hK => eq_mul_sub hm h2.1
        (congrArg (trivial T ℝ).jetValue hK.1) ((congrArg (div T) hK.2).trans hQ.2)

/-- **The values of `d*d + |φ|²`** at smooth functions with compact support are dense. -/
theorem HasPhaseGap.mem_of_isClosed (h : HasPhaseGap T φ C) (hτ : IsSecondExhaustion T τ)
    (hN : (trivial T ℝ).forms.IsCurvatureBound N) {s : Set (Lp ℝ 2 T.volume)} (hs : IsClosed s)
    (h0 : ∀ ξ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ξ → HasCompactSupport ξ → ∀ f : Lp ℝ 2 T.volume,
      (f =ᵐ[T.volume] fun x => ‖φ x‖ ^ 2 * ξ x -
        (trivial T ℝ).divergence ((trivial T ℝ).gradient ξ) x) → f ∈ s)
    (f : Lp ℝ 2 T.volume) : f ∈ s := by
  obtain ⟨m, hm, -⟩ := h.exists_mul
  have h1 : Continuous fun K => m ((trivial T ℝ).jetValue ((trivial T ℝ).toJet K)) -
      div T ((trivial T ℝ).gradientJet K) :=
    (m ∘L (trivial T ℝ).jetValue ∘L (trivial T ℝ).toJet -
      div T ∘L (trivial T ℝ).gradientJet).continuous
  have h2 := secondJets_induction (P := fun K => m ((trivial T ℝ).jetValue
    ((trivial T ℝ).toJet K)) - div T ((trivial T ℝ).gradientJet K) ∈ s) (hs.preimage h1)
      fun K ξ hξ hK => h0 ξ (isSmooth_trivial.1 hK.fst.isSmooth) hξ _ (coeFn_mul_sub_div hm hK)
  exact (exists_secondJets h hτ hN hm f).elim fun K hK => mem_of_eq_of_mem hK (h2 K)

end FurtherProofs.MonopoleKnot
