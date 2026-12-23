/-
The index along paths of connections over three-orbifolds with a contact form.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.ContactForm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexJets
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.EvenIndex

/-!
# The index over orbifolds with a contact form

Let a path of connections over a three-orbifold with a contact form of length one tend to flat
connections whose extended Hessians have no kernel.  A term on the sections joins the linearised
equation along the path to a complex linear one, through Fredholm operators, and so the index is
even.

## Main result

* `FurtherProofs.Orbifold.IsContactForm.even_index_evolution`
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace BoundedContinuousFunction
open Filter Module MeasureTheory UniformSpace
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsHyperbolic IsPathBounded hessianMap_hessianMap hessianSymbol imaginary
  inner_hessianMap isHyperbolic_of_isSymmetric isNormalPair_of_isSymmetric pairsIn valuesIn)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

/-- Bounded terms with which an operator is bounded below on paths. -/
private theorem isHyperbolic_add_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D D' L L' : End ℝ S} {P K : Completion S →L[ℝ] Completion S}
    (hP : ∀ v : S, P v = ((D' - D) v : S)) (hK : ∀ v : S, K v = L v) (hD : D.IsSymmetric)
    (hD' : D'.IsSymmetric) (hL : L'.IsSymmetric) {r : ℝ} (hr : ∀ v, L' v = r • L v) {δ : ℝ}
    (h : IsPathBounded (D' + L') (D' + L') δ) : IsHyperbolic D (P + r • K) δ := by
  refine isHyperbolic_of_isSymmetric (Q := D' - D + L') (fun v => ?_) ((hD'.sub hD).add hL) ?_
  · rw [add_apply, smul_apply, hP, hK, LinearMap.add_apply, hr, Completion.coe_add,
      Completion.coe_smul]
  · rwa [← add_assoc, add_sub_cancel]

private theorem coe_add_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D D' L : End ℝ S} {P K : Completion S →L[ℝ] Completion S}
    (hP : ∀ v : S, P v = ((D' - D) v : S)) (hK : ∀ v : S, K v = L v) (v : S) :
    (P + K) v + (D v : S) = ((D' + L) v : S) := by
  rw [add_apply, hP, hK, ← Completion.coe_add, ← Completion.coe_add]
  refine congrArg _ ?_
  rw [LinearMap.sub_apply, LinearMap.add_apply]
  abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] [T2Space X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {c : X → ℝ} (hc : IsSmoothFunction I c)

namespace QuaternionBundle

/-- With a term on the sections the extended Hessian is of Dirac type. -/
theorem exists_isDirac_hessian_add_headTerm (hA : F.forms.IsSmooth A) :
    ∃ a b, F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (F.hessian hA + F.headTerm hc) a b := by
  obtain ⟨h, Z, hZ, h1⟩ := hasSymbol_hessian hA
  refine h.exists_isDirac (D := F.hessian hA + F.headTerm hc) (Y := fun x => Z x + headMap (c x))
    (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    ((isSymmetric_hessian hA).add (F.isSymmetric_headTerm hc))
    (hZ.add (F.isSmoothField_headMap hc)).contMDiffOn_turn fun u x => ?_
  have e : (F.hessian hA + F.headTerm hc) u x = F.hessian hA u x + headMap (c x) (u x) := rfl
  rw [e, h1, h.operator_apply, LinearMap.add_apply, add_assoc]

set_option maxSynthPendingDepth 3 in
/-- The term on the square integrable sections. -/
theorem exists_coe_headTerm : ∃ K : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
    Completion (SmoothSection F.imaginaryPairs),
      ∀ u : SmoothSection F.imaginaryPairs, K u = (F.headTerm hc u : SmoothSection _) := by
  obtain ⟨a, b, h⟩ := exists_isDirac_hessian (F := F) MetricBundle.isSmooth_zero
  exact ⟨_, ((F.isFieldTerm_headTerm hc).isBoundedTerm h).extension_coe⟩

omit [T2Space X] in
private theorem headTerm_mul_apply (r : ℝ) (hr : IsSmoothFunction I fun x => r * c x)
    (u : SmoothSection F.imaginaryPairs) : F.headTerm hr u = r • F.headTerm hc u :=
  DFunLike.ext _ _ fun x =>
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (mul_smul r (c x) _) (smul_zero r).symm))

/-- Symmetric operators of Dirac type without kernel are bounded below on paths. -/
private theorem exists_isPathBounded {D : Module.End ℝ (SmoothSection F.imaginaryPairs)}
    (hD : ∃ a b, F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) D a b) (hs : D.IsSymmetric)
    (hk : ∀ u, D u = 0 → u = 0) : ∃ δ > 0, IsPathBounded D D δ := by
  obtain ⟨_, _, h⟩ := hD
  obtain ⟨-, δ, hδ, h2⟩ := h.solvableOperator.exists_gap hk
  exact ⟨δ, hδ, (isNormalPair_of_isSymmetric hs h2).isPathBounded hδ.le⟩

/-- **Flat connections whose extended Hessian has no kernel**: the operators with a term on the
sections are bounded below on paths. -/
theorem exists_isHyperbolic (hA : F.forms.IsSmooth A)
    (hF : ∀ i x, F.curvature A (i + 1) (i + 2) x = 0) (hker : ∀ u, F.hessian hA u = 0 → u = 0)
    (h0 : F.forms.IsSmooth 0) {P K : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hP : ∀ u : SmoothSection F.imaginaryPairs,
      P u = ((F.hessian hA - F.hessian h0) u : SmoothSection F.imaginaryPairs))
    (hK : ∀ u : SmoothSection F.imaginaryPairs,
      K u = (F.headTerm hc u : SmoothSection F.imaginaryPairs)) (r : ℝ) :
    ∃ δ > 0, IsHyperbolic F.isParallelSymbol_imaginaryPairs.operator (P + r • K) δ := by
  rw [← hessian_eq_operator h0]
  have hr : IsSmoothFunction I fun x => r * c x := ContMDiff.mul contMDiff_const hc
  have h2 : ∃ δ > 0,
      IsPathBounded (F.hessian hA + F.headTerm hr) (F.hessian hA + F.headTerm hr) δ :=
    exists_isPathBounded (exists_isDirac_hessian_add_headTerm hr hA)
      ((isSymmetric_hessian hA).add (F.isSymmetric_headTerm hr))
      fun _ hu => eq_zero_of_hessian_add_headTerm hr hA hF hker hu
  obtain ⟨δ, hδ, h1⟩ := h2
  exact ⟨δ, hδ, isHyperbolic_add_smul hP hK (isSymmetric_hessian h0) (isSymmetric_hessian hA)
    (F.isSymmetric_headTerm hr) (headTerm_mul_apply hc r hr) h1⟩

end QuaternionBundle

section Bundle

variable {n : ℕ} {S : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {G : MetricBundle S V} {β : Fin n → V →L[ℝ] V} {Y : X → V →L[ℝ] V}
  [MeasurableSpace X] [BorelSpace X]
  {b : ℝ →ᵇ Completion (SmoothSection G) →L[ℝ] Completion (SmoothSection G)}

set_option maxSynthPendingDepth 3 in
/-- The index of evolution operators does not change along a line of terms which do not depend on
the time. -/
theorem IsParallelSymbol.index_evolution_eq [Nonempty X] (h : IsParallelSymbol G G β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {P P' K : Completion (SmoothSection G) →L[ℝ] Completion (SmoothSection G)}
    (hP : Tendsto b atBot (𝓝 P)) (hP' : Tendsto b atTop (𝓝 P'))
    (h1 : ∀ r : ℝ, ∃ δ > 0, IsHyperbolic h.operator (P + r • K) δ)
    (h2 : ∀ r : ℝ, ∃ δ > 0, IsHyperbolic h.operator (P' + r • K) δ) :
    IsFredholm (G.evolution β (b + BoundedContinuousFunction.const ℝ K)) ∧
      (G.evolution β (b + BoundedContinuousFunction.const ℝ K)).toLinearMap.index =
        (G.evolution β b).toLinearMap.index := by
  have h3 (r : ℝ) : IsFredholm (G.evolution β (b + r • BoundedContinuousFunction.const ℝ K)) := by
    obtain ⟨δ, hδ, h4⟩ := h1 r
    obtain ⟨δ', hδ', h5⟩ := h2 r
    rw [show r • BoundedContinuousFunction.const ℝ K = .const ℝ (r • K) from rfl]
    exact h.isFredholm_evolution hs hcl (hP.add_const _) (hP'.add_const _) (lt_min hδ hδ')
      (h4.mono (lt_min hδ hδ').le (min_le_left _ _)) (h5.mono (lt_min hδ hδ').le (min_le_right _ _))
  have h6 : Continuous fun r : ℝ => b + r • BoundedContinuousFunction.const ℝ K :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h7 : Continuous fun r : ℝ => G.sliceTerm (b + r • BoundedContinuousFunction.const ℝ K) :=
    G.sliceTerm.continuous.comp h6
  have h4 : Continuous fun r : ℝ =>
      G.evolution β (b + r • BoundedContinuousFunction.const ℝ K) :=
    continuous_const.add (h7.clm_comp continuous_const)
  have h5 := FloerAnalysis.isFredholm_index_eq_of_preconnected h4
    (fun r => ⟨(h3 r).finite_ker, (h3 r).isClosed_range⟩) (h3 0) 1
  have e0 : b + (0 : ℝ) • BoundedContinuousFunction.const ℝ K = b :=
    DFunLike.ext _ _ fun t => (congrArg (b t + ·) (zero_smul ℝ K)).trans (add_zero _)
  have e1 : (1 : ℝ) • BoundedContinuousFunction.const ℝ K = .const ℝ K :=
    DFunLike.ext _ _ fun _ => one_smul ℝ K
  rwa [e0, e1] at h5

namespace IsComplexField

variable (hY : IsComplexField G β Y)

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
private theorem term_term (z : Completion (SmoothSection G)) : hY.term (hY.term z) = -z := by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    rw [hY.term_coe, hY.term_coe, ← Completion.coe_neg]
    exact congrArg _ (DFunLike.ext _ _ fun x => hY.apply_apply x (u x))

private theorem lpI_comp_lpI : hY.lpI ∘L hY.lpI = -.id ℝ (Lp V 2 S.cylinder.volume) := by
  ext1 f
  refine G.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [G.coeFn_sliceEquiv_sliceTerm (.const ℝ hY.term) (hY.lpI f),
    G.coeFn_sliceEquiv_sliceTerm (.const ℝ hY.term) f, Lp.coeFn_neg (G.sliceEquiv f)]
    with t h1 h2 h3
  refine h1.trans ((congrArg hY.term h2).trans ((hY.term_term _).trans (h3.symm.trans ?_)))
  exact congrArg (fun g : Lp (Completion (SmoothSection G)) 2 volume => g t) (map_neg _ f).symm

private theorem jetsI_comp_jetsI : hY.jetsI ∘L hY.jetsI = -.id ℝ G.cylinder.jets := by
  ext1 K
  refine G.cylinder.injective_jetValue ?_
  exact (hY.jetValue_jetsI _).trans ((congrArg hY.lpI (hY.jetValue_jetsI K)).trans
    ((DFunLike.congr_fun hY.lpI_comp_lpI _).trans (map_neg G.cylinder.jetValue K).symm))

set_option maxSynthPendingDepth 3 in
/-- The index of complex linear evolution operators is even. -/
theorem even_index_evolution (h : IsParallelSymbol G G β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hb : ∀ t, hY.IsLinearTerm h (b t)) (hT : IsFredholm (G.evolution β b)) :
    Even (G.evolution β b).toLinearMap.index := by
  have e0 (K : G.cylinder.jets) : G.evolution β b (hY.jetsI K) = hY.lpI (G.evolution β b K) :=
    hY.evolution_jetsI h hs hcl hb K
  have e : G.evolution β b ∘L hY.jetsI - hY.lpI ∘L G.evolution β b = 0 :=
    sub_eq_zero.2 (ContinuousLinearMap.ext e0)
  have e' : PropertyP.IsAlmostComplex hY.jetsI hY.lpI (G.evolution β b) := by
    rw [PropertyP.IsAlmostComplex, e]
    exact zero_mem _
  exact e'.even_index hY.jetsI_comp_jetsI hY.lpI_comp_lpI hT

end IsComplexField

end Bundle

variable {v : X → PiLp 2 fun _ : Fin 3 => ℝ} {s : X → ℝ}

omit [T2Space X] in
/-- The term which makes the operators along a path complex linear. -/
private theorem IsContactForm.isLinearTerm (h : IsContactForm T v s) (hA : F.forms.IsSmooth A)
    (h0 : F.forms.IsSmooth 0) {P K : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hP : ∀ u : SmoothSection F.imaginaryPairs,
      P u = ((F.hessian hA - F.hessian h0) u : SmoothSection F.imaginaryPairs))
    (hK : ∀ u : SmoothSection F.imaginaryPairs,
      K u = (F.headTerm h.isSmooth_two_mul u : SmoothSection F.imaginaryPairs)) :
    (h.isComplexField F).IsLinearTerm F.isParallelSymbol_imaginaryPairs (P + K) := by
  have e (u : SmoothSection F.imaginaryPairs) :
      (P + K) u + (F.isParallelSymbol_imaginaryPairs.operator u : SmoothSection F.imaginaryPairs) =
        ((F.hessian hA + F.headTerm h.isSmooth_two_mul) u : SmoothSection F.imaginaryPairs) := by
    rw [← QuaternionBundle.hessian_eq_operator h0]
    exact coe_add_apply hP hK u
  exact fun u => (e _).trans ((congrArg _ (h.hessian_add_headTerm_sections hA u)).trans
    ((congrArg _ (e u)).trans (IsComplexField.term_coe _ _)).symm)

variable [MeasurableSpace X] [BorelSpace X]

/-- **The index over an orbifold with a contact form** is even. -/
theorem IsContactForm.even_index_evolution [Nonempty X] (h : IsContactForm T v s)
    {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : ∀ t, F.forms.IsSmooth (a t))
    (h0 : F.forms.IsSmooth 0) {B : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hB : ∀ t (u : SmoothSection F.imaginaryPairs), B t (u : Completion _) =
      ((F.hessian (ha t) - F.hessian h0) u : SmoothSection F.imaginaryPairs))
    {α α' : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : F.forms.IsSmooth α) (hα' : F.forms.IsSmooth α')
    (hF : ∀ i x, F.curvature α (i + 1) (i + 2) x = 0)
    (hF' : ∀ i x, F.curvature α' (i + 1) (i + 2) x = 0)
    (hk : ∀ u, F.hessian hα u = 0 → u = 0) (hk' : ∀ u, F.hessian hα' u = 0 → u = 0)
    {P P' : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hP : ∀ u : SmoothSection F.imaginaryPairs,
      P u = ((F.hessian hα - F.hessian h0) u : SmoothSection F.imaginaryPairs))
    (hP' : ∀ u : SmoothSection F.imaginaryPairs,
      P' u = ((F.hessian hα' - F.hessian h0) u : SmoothSection F.imaginaryPairs))
    (hl : Tendsto B atBot (𝓝 P)) (hl' : Tendsto B atTop (𝓝 P')) :
    Even (F.imaginaryPairs.evolution (fun i =>
      (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) B).toLinearMap.index := by
  obtain ⟨K, hK⟩ := QuaternionBundle.exists_coe_headTerm (F := F) h.isSmooth_two_mul
  have hs (i : Fin 3) (p q : pairsIn imaginary (valuesIn 3 imaginary)) :
      ⟪(hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i) p, q⟫ =
        -⟪p, (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i) q⟫ :=
    inner_hessianMap i p.1 q.1
  have h1 := F.isParallelSymbol_imaginaryPairs.index_evolution_eq hs
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) hl hl' (K := K)
    (QuaternionBundle.exists_isHyperbolic h.isSmooth_two_mul hα hF hk h0 hP hK)
    (QuaternionBundle.exists_isHyperbolic h.isSmooth_two_mul hα' hF' hk' h0 hP' hK)
  rw [← h1.2]
  exact (h.isComplexField F).even_index_evolution F.isParallelSymbol_imaginaryPairs hs
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (fun t => h.isLinearTerm (ha t) h0 (hB t) hK) h1.1

end FurtherProofs.Orbifold

end
