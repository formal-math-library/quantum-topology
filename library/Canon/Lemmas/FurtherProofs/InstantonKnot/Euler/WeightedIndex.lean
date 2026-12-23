/-
The deformation operator on one-forms with exponential weights.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CentreBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.QuarterTurns

/-!
# The weighted index of the deformation operator

Let a connected four-manifold have two cylindrical ends with connected slices, where the one end
detects closed one-forms and the other one closed two-forms.  Then the operator `(d*, d⁺)` is
bijective on the one-forms with values in a vector space which decay on the one end and grow slowly
on the other one.  So its index is zero.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.End.isSliceBundle_forms`,
  `FurtherProofs.InstantonKnot.MetricFrame.End.isSliceBundle_values`: one-forms and the values of
  the operator on an end.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_bijective_weightTerm`: the operator is
  bijective.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- The product of a function and the image of a function under a linear map. -/
private theorem memLp_smul_map {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (L : V →ₗ[ℝ] W) {c : X → ℝ} {f : X → V}
    (h : MemLp (fun x => c x • f x) 2 μ) : MemLp (fun x => c x • L (f x)) 2 μ := by
  refine (L.toContinuousLinearMap.comp_memLp' h).ae_eq (ae_of_all _ fun x => ?_)
  exact map_smul L _ _

/-- A Fredholm operator without kernel is bijective if the dual operator has no kernel either. -/
private theorem bijective_of_eq_zero {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {L : V →L[ℝ] W} {L' : V' →L[ℝ] W'}
    (hL : L.IsFredholm)
    (hi : L.toLinearMap.index = (finrank ℝ L.ker : ℤ) - finrank ℝ L'.ker)
    (h : ∀ v, L v = 0 → v = 0) (h' : ∀ v, L' v = 0 → v = 0) : Function.Bijective L := by
  have := hL.finite_coker
  have h1 : L.ker = ⊥ := (Submodule.eq_bot_iff _).2 h
  rw [(Submodule.eq_bot_iff L'.ker).2 h', LinearMap.index_eq_finrank_sub, h1, finrank_bot,
    finrank_bot, sub_right_inj, Nat.cast_inj] at hi
  exact ⟨LinearMap.ker_eq_bot.1 h1, LinearMap.range_eq_top.1
    (Submodule.Quotient.subsingleton_iff.1 (finrank_zero_iff.1 hi))⟩

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

variable [FiniteDimensional ℝ V]

/-- **The symbol on the slices** is that of the extended Hessian. -/
theorem consForm_symm_valueSymbol (i : Fin 3) (a : PiLp 2 fun _ : Fin 4 => V) :
    (consForm 3 V).symm (valueSymbol V i.succ a) = hessianSymbol V i ((consForm 3 V).symm a) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · refine (valueSymbol_apply i.succ a 0).trans ?_
    show _ = a i.succ
    fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four]
  · refine (valueSymbol_apply i.succ a j.succ).trans ?_
    show _ = if j = i then -a 0 else if j = i + 1 then -a (i + 2).succ else a (i + 1).succ
    fin_cases i <;> fin_cases j <;> simp [symbolMatrix, Fin.sum_univ_four]

/-- The adjoint of the symbol commutes with linear maps of the values. -/
theorem mapForm_adjoint_valueSymbol [FiniteDimensional ℝ V'] (L : V →ₗ[ℝ] V') (i : Fin 4)
    (a : PiLp 2 fun _ : Fin 4 => V) :
    mapForm 4 L (ContinuousLinearMap.adjoint (valueSymbol V i) a) =
      ContinuousLinearMap.adjoint (valueSymbol V' i) (mapForm 4 L a) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [valueSymbol_zero, valueSymbol_zero, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.adjoint_id]
    rfl
  · rw [adjoint_valueSymbol_succ, adjoint_valueSymbol_succ, neg_apply, neg_apply, map_neg,
      mapForm_valueSymbol]

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- **The one-forms on an end** are pairs over the slices. -/
theorem MetricFrame.End.isSliceBundle_forms {n : ℕ} {T : MetricFrame I M (n + 1)} (e : T.End J)
    {F : MetricBundle T V} {F₁ : MetricBundle e.frame V}
    (h : F₁.cylinder.IsIdentification F e.map) :
    e.IsSliceBundle F.forms (F₁.prod F₁.forms) (consForm n V).symm :=
  ⟨F₁.cylinder.forms, h.forms, F₁.isParallel_consForm.symm⟩

variable {T : MetricFrame I M 4}

/-- **The values of the deformation operator on an end** are pairs over the slices. -/
theorem MetricFrame.End.isSliceBundle_values (e : T.End J) {F : MetricBundle T V}
    {F₁ : MetricBundle e.frame V} (h : F₁.cylinder.IsIdentification F e.map) :
    e.IsSliceBundle F.values (F₁.prod F₁.forms) (consForm 3 V).symm :=
  ⟨F₁.cylinder.values, h.values, F₁.cylinder_values ▸ F₁.isParallel_consForm.symm⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- Linear maps of the fibres of trivial bundles are parallel. -/
theorem isParallel_trivial {n : ℕ} {T : MetricFrame I M n} (L : V →ₗ[ℝ] V') :
    IsParallel (trivial T V) (trivial T V') L where
  turn _ _ := rfl
  form _ _ _ := (map_zero L).symm

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) (p q : κ)
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [J.Boundaryless] in
/-- The difference of the times has bounded derivatives. -/
theorem IsEndSystem.isExponent_timeDifference : T.IsExponent (timeDifference τ Φ p q) :=
  (h.isNeckTime_lateTimeOn {p}).isExponent.sub (h.isNeckTime_lateTimeOn {q}).isExponent

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [J.Boundaryless] in
/-- The derivatives of the difference of the times far out. -/
theorem IsEndSystem.frameDeriv_timeDifference (k : κ) {P : ℝ × (Φ k).Slice}
    (hP : 3 < (Φ k).sign * P.1) (i : Fin 4) :
    frameDeriv T.frame i (timeDifference τ Φ p q) ((Φ k).map P) =
      (Pi.single 0 ((({p} : Set κ).indicator 1 k - ({q} : Set κ).indicator 1 k) * (Φ k).sign) :
        Fin 4 → ℝ) i := by
  have hP' : P ∈ (Φ k).map.source := ((Φ k).mem_source_map P).2 (by linarith)
  have h1 : HasDerivAt (fun t => PropertyP.lateTime ((Φ k).sign * t - 1) + 1)
      (Φ k).sign P.1 := by
    have h2 := ((PropertyP.hasDerivAt_lateTime ((Φ k).sign * P.1 - 1)).comp P.1
      (((hasDerivAt_id P.1).const_mul (Φ k).sign).sub_const 1)).add_const 1
    rwa [Real.smoothTransition.one_of_one_le (by linarith), mul_one, one_mul] at h2
  have h2 := (Φ k).gradient_map (φ := timeDifference τ Φ p q)
    (fun Q hQ => h.timeDifference_map p q hQ) hP'
    ((h.isExponent_timeDifference p q).contMDiff.mdifferentiableAt (by simp)) (h1.const_mul _)
  have h3 := congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i) h2
  simp only [gradient_apply, deriv_trivial] at h3
  rw [h3]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E']
  [Finite κ] {p q} (hpq : p ≠ q) (hk : ∀ k, k = p ∨ k = q) (hc : ∀ k, ConnectedSpace (Φ k).Slice)
include hpq hk hc

/-- **No weighted kernel** for forms with values in a vector space. -/
theorem exists_eq_zero_of_weighted_trivial (h1 : (Φ p).DetectsOneForms) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ a, (trivial T V).forms.IsSmooth a →
      (∀ x, ∑ k, valueSymbol V k ((trivial T V).forms.deriv k a x) = 0) →
      MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) • a x) 2 T.volume →
      MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) •
        (trivial T V).forms.gradient a x) 2 T.volume → a = 0 := by
  obtain ⟨δ₀, hδ₀, h2⟩ := exists_eq_zero_of_weighted h hpq hk hc h1
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' a ha h3 h4 h5 => ?_⟩
  have key (v : V) : (fun x => mapForm 4 (innerₛₗ ℝ v) (a x)) = 0 := by
    have hL := (isParallel_trivial (T := T) (innerₛₗ ℝ v : V →ₗ[ℝ] ℝ)).forms
    have hd (k : Fin 4) (x : M) := hL.deriv (ha.isDiffAt x) k
    refine h2 δ hδ hδ' _ (hL.isSmooth ha) (fun x => ?_) (memLp_smul_map _ h4)
      (MemLp.of_eval_piLp fun k => ?_)
    · simp only [hd, ← mapForm_valueSymbol, ← map_sum, h3, map_zero]
    · refine (memLp_smul_map (mapForm 4 (innerₛₗ ℝ v : V →ₗ[ℝ] ℝ)) (h5.eval_piLp k)).ae_eq
        (ae_of_all _ fun x => ?_)
      exact congrArg (_ • ·) (hd k x).symm
  refine funext fun x => PiLp.ext fun i => ext_inner_left ℝ fun v => ?_
  refine Eq.trans ?_ (inner_zero_right v).symm
  exact congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i) (congrFun (key v) x)

/-- **No weighted cokernel** for forms with values in a vector space. -/
theorem exists_eq_zero_of_weighted_adjoint_trivial [ConnectedSpace M]
    (h2 : (Φ q).DetectsTwoForms) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ b, (trivial T V).values.IsSmooth b →
      (∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol V k)
        ((trivial T V).values.deriv k b x) = 0) →
      MemLp (fun x => Real.exp (-δ * timeDifference τ Φ p q x) • b x) 2 T.volume →
      MemLp (fun x => Real.exp (-δ * timeDifference τ Φ p q x) •
        (trivial T V).values.gradient b x) 2 T.volume → b = 0 := by
  obtain ⟨δ₀, hδ₀, h2⟩ := exists_eq_zero_of_weighted_adjoint h hpq hk hc h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' b hb h3 h4 h5 => ?_⟩
  have key (v : V) : (fun x => mapForm 4 (innerₛₗ ℝ v) (b x)) = 0 := by
    have hL := (isParallel_trivial (T := T) (innerₛₗ ℝ v : V →ₗ[ℝ] ℝ)).values
    have hd (k : Fin 4) (x : M) := hL.deriv (hb.isDiffAt x) k
    refine h2 δ hδ hδ' _ (hL.isSmooth hb) (fun x => ?_) (memLp_smul_map _ h4)
      (MemLp.of_eval_piLp fun k => ?_)
    · simp only [hd, ← mapForm_adjoint_valueSymbol, ← map_sum, h3, map_zero]
    · refine (memLp_smul_map (mapForm 4 (innerₛₗ ℝ v : V →ₗ[ℝ] ℝ)) (h5.eval_piLp k)).ae_eq
        (ae_of_all _ fun x => ?_)
      exact congrArg (_ • ·) (hd k x).symm
  refine funext fun x => PiLp.ext fun i => ext_inner_left ℝ fun v => ?_
  refine Eq.trans ?_ (inner_zero_right v).symm
  exact congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i) (congrFun (key v) x)

/-- **The deformation operator with a small weight is bijective** on the one-forms with values in a
vector space, if the one end detects closed one-forms and the other one closed two-forms. -/
theorem IsEndSystem.exists_bijective_weightTerm [ConnectedSpace M] (h1 : (Φ p).DetectsOneForms)
    (h2 : (Φ q).DetectsTwoForms) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      Function.Bijective ((trivial T V).forms.diracOperator (valueSymbol V)
        (T.weightTerm (valueSymbol V) ((h.isExponent_timeDifference p q).const_mul (-δ)))) := by
  have hE : finrank ℝ E = 4 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have h3 := finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt (T.mem_source_index x))
    rwa [Fintype.card_fin] at h3
  have hsign (k : κ) :
      (({p} : Set κ).indicator 1 k - ({q} : Set κ).indicator 1 k) * (Φ k).sign ≠ 0 := by
    have h3 : (Φ k).sign ≠ 0 := left_ne_zero_of_mul_eq_one (Φ k).sign_mul_self
    obtain rfl | rfl := hk k
    · simpa [hpq] using h3
    · simpa [hpq.symm] using h3
  obtain ⟨δ₁, hδ₁, h3⟩ := exists_eq_zero_of_weighted_trivial (V := V) h hpq hk hc h1
  obtain ⟨δ₂, hδ₂, h4⟩ := exists_eq_zero_of_weighted_adjoint_trivial (V := V) h hpq hk hc h2
  obtain ⟨δ₃, hδ₃, h5⟩ := ((trivial T V).isParallelSymbol_valueSymbol).exists_isFredholm_weightTerm
    isDiracSymbol_valueSymbol h
    (fun k => (Φ k).isSliceBundle_forms ((Φ k).isIdentification_trivial V))
    (fun k => (Φ k).isSliceBundle_values ((Φ k).isIdentification_trivial V))
    (fun a => by rw [valueSymbol_zero]; rfl)
    (fun k => isParallelSymbol_hessianSymbol (trivial (Φ k).frame V)) consForm_symm_valueSymbol
    (h.isExponent_timeDifference p q) three_pos hsign
    fun k P hP => h.frameDeriv_timeDifference p q k hP
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun δ hδ hδ' => ?_⟩
  have h6 (x : M) : -(-δ * timeDifference τ Φ p q x) = δ * timeDifference τ Φ p q x := by ring
  obtain ⟨hF, hi⟩ := h5 (-δ) (neg_ne_zero.2 hδ.ne') (by
    rw [abs_neg, abs_of_pos hδ]
    exact hδ'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine bijective_of_eq_zero hF hi (fun K hK => ?_) fun K hK => ?_
  · obtain ⟨a, ha, h7, h8, h9, h10⟩ := (trivial T V).isParallelSymbol_valueSymbol
      |>.exists_of_diracOperator_weightTerm_eq_zero _ hE isDiracSymbol_valueSymbol hK
    simp only [h6] at h8 h9
    exact h10 (h3 δ hδ (hδ'.trans_le (min_le_left _ _)) a ha h7 h8 h9)
  · obtain ⟨b, hb, h7, h8, h9, h10⟩ := (trivial T V).isParallelSymbol_valueSymbol
      |>.exists_of_formalAdjoint_weightTerm_eq_zero _ hE isDiracSymbol_valueSymbol hK
    exact h10 (h4 δ hδ (hδ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) b hb h7 h8 h9)

end FurtherProofs.InstantonKnot
