/-
Half of a gauge transformation on one-forms with values in the quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PairingTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexEnds

/-!
# Half of a gauge transformation

A gauge transformation `g` acts by `a ↦ g a g⁻¹` on one-forms `a` with values in the quaternions.
This is the square of the map `a ↦ g ā`, which keeps the principal part of operators of first order.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsLocallyNear.comp_pairJets`: products with bounded
  sections keep the principal part of an operator.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_halfTurn`: half of a gauge transformation.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (mapForm symbolMatrix symbolPairing valueSymbol)
open FurtherProofs.PropertyP (approximable comp_mem_approximable mem_approximable_comp lpSmul
  coeFn_lpSmul mem_approximable_of_isCompactOperator)
open FurtherProofs.Orbifold.MetricBundle (pairJets coeFn_jetValue_pairJets
  coeFn_jetValue_jetSmul diracOperator_pairJets jetValue_jetSmul)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Two terms with a factor which is a limit of operators of finite rank. -/
private theorem comp_add_mem_approximable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {s b : Y →L[ℝ] Y} {s' : Z →L[ℝ] Z} {K : X →L[ℝ] Y} {P : X →L[ℝ] X} {c : Z →L[ℝ] Y}
    {v : X →L[ℝ] Z} (hb : s ∘L b = b ∘L s) (hc : s ∘L c = c ∘L s')
    (hK : s ∘L K ∈ approximable X Y) (hv : s' ∘L v ∈ approximable X Z) :
    s ∘L (b ∘L K ∘L P + b ∘L c ∘L v) ∈ approximable X Y := by
  have h1 : s ∘L (K ∘L P + c ∘L v) ∈ approximable X Y := by
    rw [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc, hc]
    exact add_mem (mem_approximable_comp hK P) (comp_mem_approximable c hv)
  rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hb]
  exact comp_mem_approximable b h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- Gauge transformations with bounded derivatives are bounded sections. -/
theorem QuaternionBundle.isBounded_coe {T : MetricFrame I M 4} {F : QuaternionBundle T}
    (g : F.boundedGaugeGroup) : F.IsBounded g.1.1 := by
  obtain ⟨C, hC⟩ := g.2
  refine ⟨g.1.2.1, 1 + 2 * C, fun x => ⟨?_, ?_⟩⟩
  · rw [g.1.2.2]
    linarith [C.coe_nonneg]
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h : ∑ i, ‖F.gradient g.1.1 x i‖ ^ 2 ≤ ∑ _i : Fin 4, (C : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hC x i) 2
    rw [Fin.sum_const, nsmul_eq_mul] at h
    rw [PiLp.norm_sq_eq_of_L2]
    push_cast at h
    nlinarith [C.coe_nonneg]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

section Near

variable {n : ℕ} {T : MetricFrame I M n} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F₀ : MetricBundle T U} {F : MetricBundle T V} {B : U →ₗ[ℝ] V →ₗ[ℝ] V}
  {B' : U →ₗ[ℝ] W →ₗ[ℝ] W} {γ : Fin n → V →L[ℝ] W} {a : M → U} {L : F.jets →L[ℝ] Lp W 2 T.volume}

omit [I.Boundaryless] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Cut-offs commute with bounded fields. -/
private theorem lpSmul_comp_fieldMulL {β : M → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume) {θ : M → ℝ}
    (hθ : T.IsBoundedCutoff θ) :
    lpSmul W hθ ∘L fieldMulL T.volume β hβ = fieldMulL T.volume β hβ ∘L lpSmul V hθ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_lpSmul hθ (fieldMulL T.volume β hβ f), coeFn_fieldMulL hβ f,
    coeFn_fieldMulL hβ (lpSmul V hθ f), coeFn_lpSmul hθ f] with x h1 h2 h3 h4
  exact h1.trans (by rw [h2, ← map_smul, ← h4]; exact h3.symm)

omit [I.Boundaryless] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Fields of maps with a left inverse. -/
private theorem fieldMulL_fieldMulL {β : M → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume)
    {β' : M → W →L[ℝ] V} (hβ' : MemLp β' ∞ T.volume) (h : ∀ x v, β' x (β x v) = v)
    (f : Lp V 2 T.volume) : fieldMulL T.volume β' hβ' (fieldMulL T.volume β hβ f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hβ' (fieldMulL T.volume β hβ f), coeFn_fieldMulL hβ f]
    with x h1 h2
  rw [h1, h2, h]

/-- Products with bounded sections which are inverse to each other. -/
private theorem pairJets_pairJets (hB : IsParallelPairing F₀ F F B) (ha : F₀.IsBounded a)
    {C : U →ₗ[ℝ] V →ₗ[ℝ] V} (hC : IsParallelPairing F₀ F F C) {c : M → U} (hc : F₀.IsBounded c)
    (h : ∀ x v, C (c x) (B (a x) v) = v) (u : F.jets) : pairJets hC hc (pairJets hB ha u) = u := by
  refine F.injective_jetValue (Lp.ext ?_)
  filter_upwards [coeFn_jetValue_pairJets hC hc (pairJets hB ha u), coeFn_jetValue_pairJets hB ha u]
    with x h1 h2
  rw [h1, h2, h]

/-- Cut-offs commute with products with bounded sections. -/
private theorem pairJets_comp_jetSmul (hB : IsParallelPairing F₀ F F B) (ha : F₀.IsBounded a)
    {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ) :
    pairJets hB ha ∘L F.jetSmul hθ = F.jetSmul hθ ∘L pairJets hB ha := by
  refine ContinuousLinearMap.ext fun u => F.injective_jetValue (Lp.ext ?_)
  filter_upwards [coeFn_jetValue_pairJets hB ha (F.jetSmul hθ u), coeFn_jetValue_jetSmul hθ u,
    coeFn_jetValue_jetSmul hθ (pairJets hB ha u), coeFn_jetValue_pairJets hB ha u]
    with x h1 h2 h3 h4
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h3, h4, map_smul]

omit [I.Boundaryless] in
/-- The difference of an operator and the principal part, after a product with a bounded section. -/
private theorem comp_pairJets_sub (hB : IsParallelPairing F₀ F F B)
    (hγ : ∀ i p v, γ i (B p v) = B' p (γ i v)) (ha : F₀.IsBounded a) {β : M → W →L[ℝ] W}
    (hβ : MemLp β ∞ T.volume) (h : ∀ x v, β x (B' (a x) v) = v) :
    fieldMulL T.volume β hβ ∘L L ∘L pairJets hB ha - F.diracOperator γ 0 =
      fieldMulL T.volume β hβ ∘L (L - F.diracOperator γ 0) ∘L pairJets hB ha +
        fieldMulL T.volume β hβ ∘L fieldMulL T.volume _
          (ha.memLp_gradient (symbolPairing γ B)) ∘L F.jetValue := by
  ext u : 1
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, diracOperator_pairJets hB hγ ha,
    map_sub, map_add, fieldMulL_fieldMulL (ha.memLp B') hβ h]
  abel

/-- **Products with bounded sections** keep the principal part of an operator of first order. -/
theorem MetricBundle.IsLocallyNear.comp_pairJets
    (hL : F.IsLocallyNear (F.diracOperator γ 0) L) (hB : IsParallelPairing F₀ F F B)
    (hγ : ∀ i p v, γ i (B p v) = B' p (γ i v)) (ha : F₀.IsBounded a) {β : M → W →L[ℝ] W}
    (hβ : MemLp β ∞ T.volume) (h : ∀ x v, β x (B' (a x) v) = v) :
    F.IsLocallyNear (F.diracOperator γ 0)
      (fieldMulL T.volume β hβ ∘L L ∘L pairJets hB ha) := by
  constructor
  · intro θ hθ hc
    have h3 := mem_approximable_comp (hL.sub_comp_jetSmul hθ hc) (pairJets hB ha)
    have h4 := mem_approximable_of_isCompactOperator (F.isCompactOperator_jetValue_jetSmul hθ hc)
    rw [ContinuousLinearMap.comp_assoc, ← pairJets_comp_jetSmul] at h3
    rw [comp_pairJets_sub hB hγ ha hβ h, ContinuousLinearMap.add_comp]
    simp only [ContinuousLinearMap.comp_assoc]
    exact add_mem (comp_mem_approximable _ h3)
      (comp_mem_approximable _ (comp_mem_approximable _ h4))
  · intro θ hθ hc
    refine (congrArg (fun A => lpSmul W hθ ∘L A ∈ approximable F.jets (Lp W 2 T.volume))
      (comp_pairJets_sub hB hγ ha hβ h)).mpr ?_
    refine comp_add_mem_approximable (lpSmul_comp_fieldMulL hβ hθ) (lpSmul_comp_fieldMulL _ hθ)
      (hL.lpSmul_comp_sub hθ hc) ?_
    have h3 : F.jetValue ∘L F.jetSmul hθ = lpSmul V hθ ∘L F.jetValue :=
      ContinuousLinearMap.ext fun u => jetValue_jetSmul hθ u
    have h4 := mem_approximable_of_isCompactOperator (F.isCompactOperator_jetValue_jetSmul hθ hc)
    exact (congrArg (fun A => A ∈ approximable F.jets (Lp V 2 T.volume)) h3).mp h4

end Near

/-- **Half of a gauge transformation**: on forms with values in all quaternions the map `a ↦ g ā`
has the square `a ↦ g a g⁻¹`.  It keeps the principal part of operators of first order. -/
theorem QuaternionBundle.exists_halfTurn {T : MetricFrame I M 4} {F : QuaternionBundle T}
    (g : F.boundedGaugeGroup) :
    ∃ (a : F.forms.jets ≃L[ℝ] F.forms.jets) (b : Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume ≃L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume),
      (∀ u, F.forms.jetValue (a u) =ᵐ[T.volume]
        fun x => WithLp.toLp 2 fun i => g.1.1 x * star (F.forms.jetValue u x i)) ∧
      (∀ f, b f =ᵐ[T.volume] fun x => WithLp.toLp 2 fun i => g.1.1 x * star (f x i)) ∧
      ∀ L, F.forms.IsLocallyNear (F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0) L →
        F.forms.IsLocallyNear (F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0)
          (b ∘L L ∘L a.symm) := by
  let s : (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    mapForm 4 { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }
  let B := mapForm 4 ∘ₗ LinearMap.mul ℝ ℍ[ℝ]
  let B₁ := (B.flip ∘ₗ s).flip
  let B₂ := B.compr₂ s
  have hs : IsParallel F.forms F.forms s := F.isParallel_star.forms
  have hB : IsParallelPairing F.toMetricBundle F.forms F.forms B := F.isParallelPairing_mul.forms
  have h1 : IsParallelPairing F.toMetricBundle F.forms F.forms B₁ := (hB.flip.comp hs).flip
  have h2 : IsParallelPairing F.toMetricBundle F.forms F.forms B₂ := hs.comp_pairing hB
  have hg := isBounded_coe g
  have hg' := isBounded_coe g⁻¹
  have h0 := ne_zero_of_mem_gaugeGroup g.1.2
  have h3 (x : M) (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
      B₁ (g.1.1 x) (B₂ ((g⁻¹).1.1 x) v) = v := PiLp.ext fun i => by
    change g.1.1 x * star (star ((g.1.1 x)⁻¹ * v i)) = v i
    rw [star_star, ← mul_assoc, mul_inv_cancel₀ (h0 x), one_mul]
  have h4 (x : M) (v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
      B₂ ((g⁻¹).1.1 x) (B₁ (g.1.1 x) v) = v := PiLp.ext fun i => by
    change star ((g.1.1 x)⁻¹ * (g.1.1 x * star (v i))) = v i
    rw [← mul_assoc, inv_mul_cancel₀ (h0 x), one_mul, star_star]
  refine ⟨.equivOfInverse (pairJets h1 hg) (pairJets h2 hg') (pairJets_pairJets h1 hg h2 hg' h4)
      (pairJets_pairJets h2 hg' h1 hg h3),
    .equivOfInverse (fieldMulL T.volume _ (hg.memLp B₁)) (fieldMulL T.volume _ (hg'.memLp B₂))
      (fieldMulL_fieldMulL _ _ h4) (fieldMulL_fieldMulL _ _ h3),
    coeFn_jetValue_pairJets h1 hg, coeFn_fieldMulL (hg.memLp B₁), fun L hL =>
      hL.comp_pairJets h2 (fun i p v => PiLp.ext fun j => ?_) hg' (hg.memLp B₁) h3⟩
  change ∑ k, symbolMatrix i j k • star (p * v k) = star (p * ∑ k, symbolMatrix i j k • v k)
  simp [Finset.mul_sum]

end FurtherProofs.Orbifold
