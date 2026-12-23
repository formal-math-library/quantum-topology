/-
Problems of gauge theory which correspond to each other point by point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Isomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SliceMap

/-!
# Problems which correspond to each other point by point

Let the points of two four-manifolds correspond to each other, and over each point the values of the
fields, of the variations and of the equations of two problems.  Then the problems are isomorphic.
The values of the equations may correspond in a way which depends on the parameter.

## Main definitions

* `FurtherProofs.InstantonKnot.Problem.Transfer P P'`: a correspondence.
* `FurtherProofs.InstantonKnot.Problem.Transfer.isomorphism`: **the isomorphism of the problems**.

## Main result

* `FurtherProofs.InstantonKnot.Problem.Transfer.isSliceMap_iff`: the slice maps correspond to each
  other.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4}
  {V' D' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup D']
  [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] {𝒯' : Theory T' V' D'}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The field over the second manifold which corresponds to `A`, if `b` corresponds to zero. -/
def carry (j : M' → M) (φ : M' → V ≃L[ℝ] V') (b : M' → V') (A : M → V) (x : M') : V' :=
  φ x (A (j x)) + b x

/-- The derivative of a product at a zero of the second factor. -/
private theorem hasDerivAt_apply {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {R : ℝ → V →L[ℝ] V'} {g : ℝ → V} {v : V}
    (hR : ContinuousAt R 0) (h0 : g 0 = 0) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun s => R s (g s)) (R 0 v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have h : slope (fun s => R s (g s)) 0 = fun s => R s (slope g 0 s) :=
    funext fun s => by simp [slope_def_module, h0]
  rw [h]
  exact (isBoundedBilinearMap_apply.continuous.tendsto (R 0, v)).comp
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hg)

/-- The fields, the variations and the values of the equation of the problem `P` correspond to those
of the problem `P'`. -/
structure Transfer (P : Problem 𝒯 Λ Φ) (P' : Problem 𝒯' Λ Φ) where
  /-- The points. -/
  map : M' ≃ M
  /-- The fields, up to one of them. -/
  linear : M' → V ≃L[ℝ] V'
  /-- The field which corresponds to zero. -/
  shift : M' → V'
  /-- The variations. -/
  variation : M' → D ≃L[ℝ] D'
  /-- The values of the equation for one parameter. -/
  value : Λ → M' → V ≃L[ℝ] V'
  /-- The variations of class `L²_1`. -/
  jets : 𝒯.bundle.jets ≃L[ℝ] 𝒯'.bundle.jets
  /-- The square integrable values for one parameter. -/
  values : Λ → Lp D 2 T.volume ≃L[ℝ] Lp D' 2 T'.volume
  continuous_value (x : M') : Continuous fun l => (value l x : V →L[ℝ] V')
  continuous_value_symm (x : M') : Continuous fun l => ((value l x).symm : V' →L[ℝ] V)
  ae_iff (p : M → Prop) : (∀ᵐ x ∂T'.volume, p (map x)) ↔ ∀ᵐ y ∂T.volume, p y
  linear_inclusion (x : M') (d : D) : linear x (𝒯.inclusion d) = 𝒯'.inclusion (variation x d)
  isJet_iff (J : 𝒯.bundle.jets) (w : M → D) :
    𝒯'.bundle.IsJet (jets J).1 (fun x => variation x (w (map x))) ↔ 𝒯.bundle.IsJet J.1 w
  coeFn_values (l : Λ) (f : Lp D 2 T.volume) :
    ∀ᵐ x ∂T'.volume, 𝒯'.inclusion (values l f x) = value l x (𝒯.inclusion (f (map x)))
  isField_iff (A : M → V) : 𝒯'.IsField (carry map linear shift A) ↔ 𝒯.IsField A
  isGaugeEquivalent_iff {A B : M → V} : 𝒯.IsField A → 𝒯.IsField B →
    (𝒯'.IsGaugeEquivalent (carry map linear shift A) (carry map linear shift B) ↔
      𝒯.IsGaugeEquivalent A B)
  condition_eq (l : Λ) (A : M → V) : P'.condition l (carry map linear shift A) = P.condition l A
  equation_eq {A : M → V} {w : M → D} (l : Λ) (x : M') : 𝒯.IsField A → 𝒯.bundle.IsSmooth w →
    P'.equation (l, carry map linear shift (A + fun y => 𝒯.inclusion (w y))) x =
      value l x (P.equation (l, A + fun y => 𝒯.inclusion (w y)) (map x))
  fixing_zero {A : M → V} (l : Λ) (y : M) : 𝒯.IsField A → 𝒯.fixing (P.metric l) A 0 y = 0
  fixing_eq {A : M → V} {w : M → D} (l l' : Λ) (x : M') : 𝒯.IsField A → 𝒯.bundle.IsSmooth w →
    𝒯'.fixing (P'.metric l) (carry map linear shift A)
      (fun x => 𝒯'.inclusion (variation x (w (map x)))) x =
        value l' x (𝒯.fixing (P.metric l) A (fun y => 𝒯.inclusion (w y)) (map x))

/-- Multiples of variations. -/
private theorem smul_inclusion {X Λ D V : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ι : D →ₗᵢ[ℝ] V) (s : ℝ) (l : Λ) (w : X → D) :
    s • (l, fun x => ι (w x)) = (s • l, fun x => ι (s • w x)) :=
  Prod.ext rfl (funext fun _ => (map_smul _ _ _).symm)

namespace Transfer

variable {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ} (S : Transfer P P')

/-- The fields which correspond. -/
private def field : (M → V) ≃ (M' → V') where
  toFun := carry S.map S.linear S.shift
  invFun A y := (S.linear (S.map.symm y)).symm (A (S.map.symm y) - S.shift (S.map.symm y))
  left_inv A := funext fun y => by simp [carry]
  right_inv A := funext fun x => by simp [carry]

/-- The variation over the second manifold which corresponds to `w`. -/
private def vary (w : M → D) (x : M') : V' := 𝒯'.inclusion (S.variation x (w (S.map x)))

omit [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
private theorem field_add (A : M → V) (w : M → D) :
    S.field A + S.vary w = S.field (A + fun y => 𝒯.inclusion (w y)) := by
  funext x
  show S.linear x (A (S.map x)) + S.shift x + 𝒯'.inclusion (S.variation x (w (S.map x))) =
    S.linear x (A (S.map x) + 𝒯.inclusion (w (S.map x))) + S.shift x
  rw [map_add, S.linear_inclusion, add_right_comm]

omit [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The equations with gauge fixing correspond to each other.** -/
private theorem sliceEquation_eq {A : M → V} (hA : 𝒯.IsField A) (l l' : Λ) {w : M → D}
    (hw : 𝒯.bundle.IsSmooth w) (x : M') : P'.sliceEquation (l, S.field A) (l', S.vary w) x =
      S.value (l + l') x (P.sliceEquation (l, A) (l', fun y => 𝒯.inclusion (w y)) (S.map x)) := by
  have h1 : P'.sliceEquation (l, S.field A) (l', S.vary w) x =
      P'.equation (l + l', S.field A + S.vary w) x +
        𝒯'.fixing (P'.metric l) (S.field A) (S.vary w) x := rfl
  rw [h1, field_add]
  exact (congrArg₂ _ (S.equation_eq (l + l') x hA hw) (S.fixing_eq l (l + l') x hA hw)).trans
    (map_add _ _ _).symm

omit [NormedSpace ℝ Φ] [NormedAddCommGroup Φ] [NormedSpace ℝ Λ] in
/-- The conditions on the fields which correspond. -/
private theorem condition_eq' (A : M → V) (l l' : Λ) (w : M → D) :
    P'.condition ((l, S.field A) + (l', S.vary w)).1 ((l, S.field A) + (l', S.vary w)).2 =
      P.condition ((l, A) + (l', fun y => 𝒯.inclusion (w y))).1
        ((l, A) + (l', fun y => 𝒯.inclusion (w y))).2 :=
  (congrArg (P'.condition (l + l')) (S.field_add A w)).trans (S.condition_eq _ _)

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- Multiples of variations. -/
private theorem smul_vary (s : ℝ) (l : Λ) (w : M → D) :
    s • (l, S.vary w) = (s • l, S.vary fun y => s • w y) :=
  Prod.ext rfl (funext fun y => by simp [vary])

omit [NormedSpace ℝ Φ] in
/-- The derivatives of the equations at a solution correspond to each other. -/
private theorem ae_hasDerivAt_iff {l : Λ} {A : M → V} (hA : P.IsSolution (l, A)) (l' : Λ)
    {w : M → D} (hw : 𝒯.bundle.IsSmooth w) (f : Lp D 2 T.volume) :
    (∀ᵐ x ∂T'.volume, HasDerivAt (fun s : ℝ => P'.sliceEquation (l, S.field A)
      (s • (l', S.vary w)) x) (𝒯'.inclusion (S.values l f x)) 0) ↔
    ∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => P.sliceEquation (l, A)
      (s • (l', fun y => 𝒯.inclusion (w y))) x) (𝒯.inclusion (f x)) 0 := by
  rw [← S.ae_iff]
  refine eventually_congr ((S.coeFn_values l f).mono fun x hx => ?_)
  simp only [smul_vary, smul_inclusion, S.sliceEquation_eq hA.isField _ _ (hw.const_smul _), hx]
  have h0 : P.sliceEquation (l, A) ((0 : ℝ) • l', fun y => 𝒯.inclusion ((0 : ℝ) • w y)) (S.map x) =
      0 := by
    have h1 : ((0 : ℝ) • l', fun y => 𝒯.inclusion ((0 : ℝ) • w y)) = (0 : Λ × (M → V)) :=
      Prod.ext (zero_smul ℝ l') (funext fun y => by simp)
    rw [h1, sliceEquation, add_zero, hA.equation_eq_zero]
    exact (zero_add _).trans (S.fixing_zero l _ hA.isField)
  have hl : Continuous fun s : ℝ => l + s • l' := by fun_prop
  have hl0 : l + (0 : ℝ) • l' = l := by rw [zero_smul, add_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hasDerivAt_apply ((S.continuous_value_symm x).comp hl).continuousAt
      ((congrArg (S.value _ x) h0).trans (map_zero _)) h
    simpa [Function.comp_def, hl0] using h1
  · have h1 := hasDerivAt_apply ((S.continuous_value x).comp hl).continuousAt h0 h
    simpa [Function.comp_def, hl0] using h1

omit [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- Each variation corresponds to one. -/
private theorem of_isJet {p : 𝒯'.bundle.jets → (M' → D') → Prop}
    (h : ∀ (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      p (S.jets J) fun x => S.variation x (w (S.map x)))
    (J' : 𝒯'.bundle.jets) (w' : M' → D') (hw' : 𝒯'.bundle.IsJet J'.1 w') : p J' w' := by
  let w (y : M) : D := (S.variation (S.map.symm y)).symm (w' (S.map.symm y))
  have h1 : (fun x => S.variation x (w (S.map x))) = w' := funext fun x => by simp [w]
  have h2 := S.jets.apply_symm_apply J'
  rw [← h1, ← h2] at hw' ⊢
  exact h _ _ ((S.isJet_iff _ w).1 hw')

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
/-- **Solutions correspond to each other.** -/
private theorem isSolution_iff (l : Λ) (A : M → V) :
    P'.IsSolution (l, S.field A) ↔ P.IsSolution (l, A) := by
  have h1 (hA : 𝒯.IsField A) (x : M') :
      P'.equation (l, S.field A) x = S.value l x (P.equation (l, A) (S.map x)) := by
    have h2 := S.equation_eq (w := 0) l x hA MetricBundle.isSmooth_zero
    have h3 : (A + fun y => 𝒯.inclusion ((0 : M → D) y)) = A :=
      funext fun y => (congrArg (A y + ·) (map_zero _)).trans (add_zero _)
    rwa [h3] at h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hA := (S.isField_iff A).1 h.isField
    refine ⟨hA, funext fun y => ?_, (S.condition_eq l A).symm.trans h.condition_eq_zero⟩
    obtain ⟨x, rfl⟩ := S.map.surjective y
    refine (S.value l x).injective ((h1 hA x).symm.trans ?_)
    rw [h.equation_eq_zero]
    exact (map_zero _).symm
  · refine ⟨(S.isField_iff A).2 h.isField, funext fun x => (h1 h.isField x).trans ?_,
      (S.condition_eq l A).trans h.condition_eq_zero⟩
    rw [h.equation_eq_zero]
    exact map_zero _

/-- The variations which correspond, with their parameters. -/
def unknowns : (Λ × 𝒯.bundle.jets) ≃L[ℝ] Λ × 𝒯'.bundle.jets :=
  (ContinuousLinearEquiv.refl ℝ Λ).prodCongr S.jets

/-- The values of the equation and of the conditions which correspond for the parameter `l`. -/
def results (l : Λ) : (Lp D 2 T.volume × Φ) ≃L[ℝ] Lp D' 2 T'.volume × Φ :=
  (S.values l).prodCongr (.refl ℝ Φ)

/-- Maps which correspond. -/
private theorem results_comp_apply (Ψ : Λ × 𝒯.bundle.jets → Lp D 2 T.volume × Φ) (l l' : Λ)
    (J : 𝒯.bundle.jets) : S.results l (Ψ (S.unknowns.symm (l', S.jets J))) =
      (S.values l (Ψ (l', J)).1, (Ψ (l', J)).2) :=
  congrArg (fun J => (S.values l (Ψ (l', J)).1, (Ψ (l', J)).2)) (S.jets.symm_apply_apply J)

/-- **The linearised problems correspond to each other.** -/
private theorem isLinearization_iff {l : Λ} {A : M → V} (hA : P.IsSolution (l, A))
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P'.IsLinearization (l, S.field A) (S.unknowns.arrowCongr (S.results l) L) ↔
      P.IsLinearization (l, A) L := by
  have h1 (l' : Λ) (J : 𝒯.bundle.jets) : S.unknowns.arrowCongr (S.results l) L (l', S.jets J) =
      (S.values l (L (l', J)).1, (L (l', J)).2) := S.results_comp_apply L l l' J
  have h2 (l' : Λ) (J : 𝒯.bundle.jets) {w : M → D} (hw : 𝒯.bundle.IsSmooth w) :
      ((∀ᵐ x ∂T'.volume, HasDerivAt (fun s : ℝ => P'.sliceEquation (l, S.field A)
          (s • (l', S.vary w)) x)
          (𝒯'.inclusion ((S.unknowns.arrowCongr (S.results l) L (l', S.jets J)).1 x)) 0) ∧
        HasDerivAt (fun s : ℝ => P'.condition ((l, S.field A) + s • (l', S.vary w)).1
          ((l, S.field A) + s • (l', S.vary w)).2)
          (S.unknowns.arrowCongr (S.results l) L (l', S.jets J)).2 0) ↔
      (∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => P.sliceEquation (l, A)
          (s • (l', fun y => 𝒯.inclusion (w y))) x) (𝒯.inclusion ((L (l', J)).1 x)) 0) ∧
        HasDerivAt (fun s : ℝ => P.condition ((l, A) + s • (l', fun y => 𝒯.inclusion (w y))).1
          ((l, A) + s • (l', fun y => 𝒯.inclusion (w y))).2) (L (l', J)).2 0 := by
    rw [h1]
    refine and_congr (S.ae_hasDerivAt_iff hA l' hw _) ?_
    simp only [smul_vary, smul_inclusion, condition_eq']
  exact ⟨fun h l' J w hw => (h2 l' J hw.isSmooth).1 (h l' (S.jets J) _ ((S.isJet_iff J w).2 hw)),
    fun h l' => S.of_isJet fun J w hw => (h2 l' J hw.isSmooth).2 (h l' J w hw)⟩

/-- **Problems which correspond to each other point by point are isomorphic.** -/
def isomorphism : P.Isomorphism P' where
  field := S.field
  jets := S.jets
  values := S.values
  isField_iff := S.isField_iff
  isGaugeEquivalent_iff := S.isGaugeEquivalent_iff
  isSolution_iff := S.isSolution_iff
  isLinearization_iff h := S.isLinearization_iff h

theorem isomorphism_field (A : M → V) :
    S.isomorphism.field A = carry S.map S.linear S.shift A := rfl

/-- **The slice maps correspond to each other** if the values do so in one way for all
parameters. -/
theorem isSliceMap_iff {l : Λ} (hl : ∀ l', S.value l' = S.value l) {A : M → V} (hA : 𝒯.IsField A)
    {Ψ : Λ × 𝒯.bundle.jets → Lp D 2 T.volume × Φ} :
    P'.IsSliceMap (l, S.isomorphism.field A) (S.results l ∘ Ψ ∘ S.unknowns.symm) ↔
      P.IsSliceMap (l, A) Ψ := by
  let p (l' : Λ) (J' : 𝒯'.bundle.jets) (w' : M' → D') : Prop :=
    (∀ᵐ x ∂T'.volume, 𝒯'.inclusion ((S.results l (Ψ (S.unknowns.symm (l', J')))).1 x) =
      P'.sliceEquation (l, S.field A) (l', fun x => 𝒯'.inclusion (w' x)) x) ∧
    (S.results l (Ψ (S.unknowns.symm (l', J')))).2 =
      P'.condition ((l, S.field A) + (l', fun x => 𝒯'.inclusion (w' x))).1
        ((l, S.field A) + (l', fun x => 𝒯'.inclusion (w' x))).2
  have h1 (l' : Λ) {w : M → D} (hw : 𝒯.bundle.IsSmooth w) (J : 𝒯.bundle.jets) :
      p l' (S.jets J) (fun x => S.variation x (w (S.map x))) ↔
      (∀ᵐ x ∂T.volume, 𝒯.inclusion ((Ψ (l', J)).1 x) =
          P.sliceEquation (l, A) (l', fun y => 𝒯.inclusion (w y)) x) ∧
        (Ψ (l', J)).2 = P.condition ((l, A) + (l', fun y => 𝒯.inclusion (w y))).1
          ((l, A) + (l', fun y => 𝒯.inclusion (w y))).2 := by
    refine and_congr ?_ ?_
    · rw [results_comp_apply, ← S.ae_iff]
      refine eventually_congr ((S.coeFn_values l (Ψ (l', J)).1).mono fun x hx => ?_)
      have h2 := S.sliceEquation_eq hA l l' hw x
      rw [hl] at h2
      exact (iff_of_eq (congrArg₂ _ hx h2)).trans (S.value l x).injective.eq_iff
    · rw [results_comp_apply]
      exact iff_of_eq (congrArg _ (S.condition_eq' A l l' w))
  refine ⟨fun h => ⟨?_, fun l' J w hw =>
      (h1 l' hw.isSmooth J).1 (h.apply_eq l' ((S.isJet_iff J w).2 hw))⟩,
    fun h => ⟨?_, fun l' J' w' => ?_⟩⟩
  · exact S.unknowns.symm.toHomeomorph.comp_continuous_iff'.1
      ((S.results l).toHomeomorph.comp_continuous_iff.1 h.continuous)
  · exact (S.results l).continuous.comp (h.continuous.comp S.unknowns.symm.continuous)
  · exact S.of_isJet (p := p l') (fun J w hw => (h1 l' hw.isSmooth J).2 (h.apply_eq l' hw)) J' w'

end Transfer

end FurtherProofs.InstantonKnot.Problem
