/-
The variation of the equations over a family of cobordisms as a value of the linearised equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ContractedCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedEquation
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismValues
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyRegular
import Canon.Lemmas.FurtherProofs.SingularSigns.VariedEquation

/-!
# The variation of the equations over a family of cobordisms

The pieces of the cobordisms of a family are translated against each other.  The derivative of the
equations at a solution which is carried along is a value of the weighted spaces of the cobordism,
for small weights.  It is the derivative of the family of equations over the orbifold of the
cobordism, up to values of the linearised equations.

## Main results

* `FurtherProofs.Orbifold.IsFamilyReading.exists_variation`: **the variation.**
* `FurtherProofs.Orbifold.IsFamilyReading.isIsolated_iff_isRegular`: isolated solutions.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open SingularInstanton TranslationFamily Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart imaginarySymbol readPath readValue
  scalarPart scalarPart_apply toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

set_option maxSynthPendingDepth 3

/-- The part of a value which is a function. -/
private def functionPart : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L scalarPart ∘L InstantonKnot.toForm.toContinuousLinearMap

private theorem toForm_functionPart (u : ImaginaryForm 4) :
    InstantonKnot.toForm (functionPart u) = scalarPart (InstantonKnot.toForm u) :=
  toForm_imaginaryPart (Fin.cases (by simp [scalarPart_apply]) fun i => by simp [scalarPart_apply])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4} {r : X → ℝ × ℍ[ℝ]}

section Values

variable {V : ℝ → Set ℍ[ℝ]} {G : Gram4} {A₀ ψ : PairPath} {ε : ℝ}
  {y : Lp (ImaginaryForm 4) 2 T.volume} (h : IsCobordism V G A₀ R F r)
  (𝒮 : BordismSpaces F V G R r) (hψ : ∀ t, ∀ x ∉ V t, (ψ t).1 x = 0 ∧ ∀ a, (ψ t).2 a x = 0)
include h 𝒮 hψ

/-- Sections with a square integrable reading are measurable. -/
private theorem aestronglyMeasurable_valueAt (hy : ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readValue R r ψ x) :
    AEStronglyMeasurable (valueAt ψ) cylinderMeasure := by
  by_contra hm
  obtain ⟨hv, h1⟩ := 𝒮.exists_tgt_eq h hψ hy
  rw [show (⟨toClass ψ, hv⟩ : 𝒮.values ε) = 0 from Subtype.ext (dif_neg hm), map_zero] at h1
  have h2 := h.ae_of_ae (P := fun p => valueAt ψ p = 0) <| by
    filter_upwards [h.ae_mem, hy, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h2 h3 h4
    rw [← h1, h4, Pi.zero_apply, map_zero] at h3
    exact h.valueAt_eq_of_readValue (v := 0) h2 (((smul_eq_zero.1 h3.symm).resolve_left
      (Real.exp_pos _).ne').trans (PiLp.ext (Fin.cases rfl fun i => by simp [readValue])))
  refine hm (aestronglyMeasurable_zero.congr ?_)
  filter_upwards [h2] with p h3
  by_cases hp : toQuaternion p.2 ∈ V p.1
  · exact (h3 hp).symm
  · exact (Prod.ext (hψ _ _ hp).1 (funext (hψ _ _ hp).2)).symm

/-- Sections whose two-form is given are values, up to a function. -/
private theorem exists_tgt_add (hψ' : ∀ t, (ψ t).1 = 0)
    (hy : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, InstantonKnot.toForm (y x) i.succ =
      Real.exp (ε * (r x).1) • readValue R r ψ x i.succ) :
    AEStronglyMeasurable (valueAt ψ) cylinderMeasure ∧ ∃ hv : toClass ψ ∈ 𝒮.values ε,
      ∃ z : Lp (ImaginaryForm 4) 2 T.volume, y = (𝒮.realisation ε).tgt ⟨_, hv⟩ + z ∧
        ∀ᵐ x ∂T.volume, scalarPart (InstantonKnot.toForm (z x)) = InstantonKnot.toForm (z x) := by
  have h1 := functionPart.coeFn_compLp y
  have h2 : ∀ᵐ x ∂T.volume, InstantonKnot.toForm ((y - functionPart.compLp y :
      Lp (ImaginaryForm 4) 2 T.volume) x) = Real.exp (ε * (r x).1) • readValue R r ψ x := by
    filter_upwards [hy, h1, Lp.coeFn_sub y (functionPart.compLp y)] with x h2 h3 h4
    rw [h4, Pi.sub_apply, h3, map_sub, toForm_functionPart, scalarPart_apply]
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · simp [readValue, hψ']
    · simpa using h2 i
  obtain ⟨hv, h3⟩ := 𝒮.exists_tgt_eq h hψ h2
  refine ⟨aestronglyMeasurable_valueAt h 𝒮 hψ h2, hv, functionPart.compLp y, ?_, ?_⟩
  · rw [h3, sub_add_cancel]
  · filter_upwards [h1] with x h4
    rw [h4, toForm_functionPart, scalarPart_apply, scalarPart_apply]
    rfl

end Values

variable [T2Space X] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {n : ℕ}
  {K : Finset (Fin n)} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4}
  {A₀ : (Fin n → ℝ) → PairPath} {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ}
  {τ : parameterSpace K} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ}

namespace IsFamilyReading

variable (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r) (hQ : IsFamilyReading W G P χ τ r e Q θ)
  {κ : Type*} [Finite κ] {N : κ → SliceDatum (𝓡 3)} [∀ k, ConnectedSpace (N k).Slice]
  {ς c : κ → ℝ} {Z : F.Ends N ς} (hZ : Q.IsCylindrical Z)
  (hr : Z.IsClock (fun x => (r x).1) c) (hN : ∀ k, (N k).term.IsRegular) {a : X → FormSpace}
  (ha : (Q.problem fun _ _ => ()).IsSolution (e τ, a)) {x : ∀ k, (N k).CriticalClass}
  (hx : a ∈ Z.withLimits x) {A : PairPath}
  (hA : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x)
include h hQ hZ hr hN ha hx hA

/-- The derivative of the equations over the orbifold, together with the linearised equations at a
translation of the solution in the time, has the two-form of the variation over the cobordisms. -/
private theorem exists_jet (v : parameterSpace K)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (Q.problem fun _ _ => ()).IsLinearization (e τ, a) L) :
    (∀ t k, ∀ y ∈ W τ t, DifferentiableAt ℝ (familyEquation K G P χ τ A t k y) 0) ∧
    (∃ J, ∀ᵐ x ∂T.volume, ∀ i : Fin 3, InstantonKnot.toForm
        (((L (e v, 0)).1 + Q.operator (e τ) a J : Lp (ImaginaryForm 4) 2 T.volume) x) i.succ =
      readValue R r (variationField K W G P χ τ A v) x i.succ) ∧
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y : Lp (ImaginaryForm 4) 2 T.volume, ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
      InstantonKnot.toForm (y x) i.succ =
        Real.exp (ε * (r x).1) • readValue R r (variationField K W G P χ τ A v) x i.succ := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  obtain ⟨C, hC⟩ := Z.exists_isEmbedded
  obtain ⟨S, -, hS, -⟩ := Q.exists_perturbation (e τ)
  have ha' := ha.isField.1
  -- translations of the solution
  obtain ⟨δ, hδ, D, hD⟩ := Z.exists_orderSize_contraction_le_exp hr hN (fun k => by
      obtain ⟨R, h1, h2⟩ := (hZ.eventually.and (eventually_ge_atTop 0)).exists
      exact ⟨R, fun A hA t y ht => hS ▸ h1.term_map hA h2 ht y⟩)
    (Family.isSolution_of_metric_eq_one hQ.metric_eq_one hS ha) ha.isField.2 hx
  set Ξ := F.contraction (fun x => (r x).1) a
  have hΞ : F.IsConnection Ξ := ha'.contraction hr.contMDiff
  have h1 := QuaternionBundle.Ends.eventually_exists_isJet hr hΞ hδ hD
  let γ (x : X) : ℝ := fderiv ℝ (fun l => θ l x) (e τ) (e v) - displacement χ v (r x).2
  obtain ⟨hγ, hγ'⟩ := hQ.exists_bound h hr v (γ := γ) fun _ => rfl
  have hγb : T.IsBoundedCutoff γ := ⟨hγ, hγ'⟩
  obtain ⟨J', hJ'⟩ := h1.self_of_nhds
  simp only [zero_mul, Real.exp_zero, one_smul] at hJ'
  set J := F.imaginaryForms.jetSmul hγb J'
  have hJ : F.imaginaryForms.IsJet J.1 fun x => γ x • imaginaryPart (Ξ x) := hJ'.smulJet hγb
  have h2 : (fun x => InstantonKnot.toForm (γ x • imaginaryPart (Ξ x))) = fun x => γ x • Ξ x :=
    funext fun x => by rw [map_smul, toForm_imaginaryPart (hΞ.2 x)]
  have h3 : F.IsConnection fun x => γ x • Ξ x :=
    h2 ▸ QuaternionBundle.isConnection_toForm hJ.isSmooth
  have h4 : eLpNorm (fun x => γ x • Ξ x) 2 T.volume ≠ ⊤ := by
    rw [← h2, eLpNorm_congr_norm_ae (ae_of_all _ fun x => InstantonKnot.toForm.norm_map _),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  -- the linearised equations
  obtain ⟨L', hL', hop⟩ := Q.exists_operator_eq (e τ) ha.isField hC
  obtain rfl := hL'.eq hL
  have h5 : ∀ᵐ x ∂T.volume, ∃ w,
      HasDerivAt (fun s : ℝ => Q.term (e τ) (a + s • fun x => γ x • Ξ x) x) w 0 ∧
        InstantonKnot.toForm (Q.operator (e τ) a J x) =
          F.deformation a (fun x => γ x • Ξ x) x + w := by
    filter_upwards [(hL 0 J _ hJ).1, Perturbation.ae_majorant_ne_top (P := S) h3.1 h4] with x h5 h6
    refine ⟨_, hS ▸ Perturbation.hasDerivAt_toFun ha' h3 x h6, ?_⟩
    change HasDerivAt (fun s : ℝ => (Q.problem fun _ _ => ()).sliceEquation (e τ, a)
      (s • (0, fun x => InstantonKnot.toForm (γ x • imaginaryPart (Ξ x)))) x) _ 0 at h5
    rw [h2] at h5
    rw [hop]
    exact h5.unique (Family.hasDerivAt_sliceEquation hQ.metric_eq_one hS ha' h3 h6)
  have h6 : ∀ᵐ x ∂T.volume, HasDerivAt
      (fun s : ℝ => (Q.problem fun _ _ => ()).equation (e τ + s • e v, a) x)
        (InstantonKnot.toForm ((L' (e v, 0)).1 x)) 0 := by
    filter_upwards [(hL (e v) 0 0 .zero).1] with x h6
    refine h6.congr_of_eventuallyEq (.of_forall fun s => ?_)
    have h7 : s • ((e v, fun x => InstantonKnot.toForm ((0 : X → ImaginaryForm 4) x)) :
        Λ × (X → FormSpace)) = (s • e v, 0) := Prod.ext rfl (funext fun x => by simp)
    refine Eq.trans ?_ (congrArg (fun y =>
      (Q.problem fun _ _ => ()).sliceEquation (e τ, a) y x) h7).symm
    rw [Problem.sliceEquation, Prod.mk_add_mk, add_zero]
    exact (add_eq_left.2 (QuaternionBundle.fixing_zero _ _ x)).symm
  obtain ⟨hd, h7⟩ := hQ.exists_hasDerivAt h v hγ (fun _ => rfl) hA ha
  have h8 : ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
      InstantonKnot.toForm ((L' (e v, 0)).1 x + Q.operator (e τ) a J x) i.succ =
        readValue R r (variationField K W G P χ τ A v) x i.succ := by
    filter_upwards [h5, h6, h7] with x ⟨w, e1, e2⟩ e3 ⟨w₁, w₂, e4, e5, e6⟩ i
    rw [map_add, e2, ← e6, e4.unique e3, e5.unique e1]
  refine ⟨hd, ⟨J, ?_⟩, ?_⟩
  · filter_upwards [h8, Lp.coeFn_add (L' (e v, 0)).1 (Q.operator (e τ) a J)] with x e1 e2
    rwa [e2]
  -- small weights
  have h9 : ∀ᵐ x ∂T.volume, x ∉ Q.core → (L' (e v, 0)).1 x = 0 := by
    filter_upwards [h6] with x e1 e2
    refine InstantonKnot.toForm.injective ((e1.unique ((hasDerivAt_const (0 : ℝ)
      ((Q.problem fun _ _ => ()).equation (e τ, a) x)).congr_of_eventuallyEq
        (.of_forall fun s => ?_))).trans (map_zero _).symm)
    exact congrArg₂ (· + ·) (QuaternionBundle.equation_congr (ha'.1.isSmoothAt x)
      ((Q.metric_eq_one _ e2).trans (Q.metric_eq_one _ e2).symm))
        ((Q.term_eq_of_notMem _ e2).trans (Q.term_eq_of_notMem _ e2).symm)
  have h10 : Q.metric (e τ) = 1 := by
    have h10 := funext hQ.metric_eq_one
    revert h10
    cases Q.metric (e τ)
    rintro rfl
    rfl
  obtain ⟨B, hB, hop'⟩ :=
    Family.exists_operator_eq_diracOperator hC h10 (hQ.term_congr h) ha.isField
  filter_upwards [h1] with ε ⟨J₁, hJ₁⟩
  set J₂ := F.imaginaryForms.jetSmul hγb J₁
  have hJ₂ : F.imaginaryForms.IsJet J₂.1 fun x =>
      Real.exp (ε * (r x).1) • γ x • imaginaryPart (Ξ x) := by
    simp only [smul_comm (Real.exp _) (γ _)]
    exact hJ₁.smulJet hγb
  have hc : Continuous fun x => Real.exp (ε * (r x).1) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.comp h.continuous))
  obtain ⟨b, hb⟩ := Q.isCompact_core.exists_bound_of_continuousOn hc.continuousOn
  have h11 : MemLp (fun x => Real.exp (ε * (r x).1) • (L' (e v, 0)).1 x) 2 T.volume := by
    refine (Lp.memLp (L' (e v, 0)).1).of_le_mul (c := b)
      (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [h9] with x e1
    by_cases hx : x ∈ Q.core
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    · simp [e1 hx]
  set y := F.imaginaryForms.diracOperator imaginarySymbol B J₂ -
    T.weightTerm imaginarySymbol (hr.isExponent.const_mul ε) (F.imaginaryForms.jetValue J₂)
  refine ⟨h11.toLp _ + y, ?_⟩
  filter_upwards [h8, MetricBundle.diracOperator_exp_smul (γ := imaginarySymbol) hr.isExponent hB ε
    hJ hJ₂, h11.coeFn_toLp, Lp.coeFn_add (h11.toLp _) y] with x e1 e2 e3 e4 i
  rw [e4, Pi.add_apply, e2, e3, ← smul_add, ← hop', map_smul, PiLp.smul_apply, e1]

variable [ConnectedSpace X] [Nonempty κ]

/-- **The variation of the equations** along the translations of the pieces is a value for all small
weights.  It is the derivative of the equations over the orbifold, up to values of the linearised
equations. -/
theorem exists_variation (𝒮 : BordismSpaces F (W τ) (G τ) R r) :
    (∀ t k, ∀ y ∈ W τ t, DifferentiableAt ℝ (familyEquation K G P χ τ A t k y) 0) ∧
    (∀ v, AEStronglyMeasurable (valueAt (variationField K W G P χ τ A v)) cylinderMeasure) ∧
    ∀ v, (∀ᶠ ε in 𝓝[>] (0 : ℝ), toClass (variationField K W G P χ τ A v) ∈ 𝒮.values ε) ∧
      ∃ hv : toClass (variationField K W G P χ τ A v) ∈ 𝒮.values 0,
        ∀ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit,
          (Q.problem fun _ _ => ()).IsLinearization (e τ, a) L →
            ∃ J, (L (e v, 0)).1 = (𝒮.realisation 0).tgt ⟨_, hv⟩ + Q.operator (e τ) a J := by
  have : FiniteDimensional ℝ Λ := e.toLinearEquiv.finiteDimensional
  obtain ⟨C, hC⟩ := Z.exists_isEmbedded
  obtain ⟨L, hL, -⟩ := Q.exists_operator_eq (e τ) ha.isField hC
  have h1 (v : parameterSpace K) (t : ℝ) (q : ℍ[ℝ]) (hq : q ∉ W τ t) :
      (variationField K W G P χ τ A v t).1 q = 0 ∧
        ∀ k, (variationField K W G P χ τ A v t).2 k q = 0 :=
    ⟨indicator_of_notMem hq _, fun k => indicator_of_notMem hq _⟩
  have h2 (v : parameterSpace K) (t : ℝ) : (variationField K W G P χ τ A v t).1 = 0 :=
    indicator_zero' _
  have h3 (v : parameterSpace K) := hQ.exists_jet h hZ hr hN ha hx hA v hL
  choose J hJ using fun v => (h3 v).2.1
  have h4 (v : parameterSpace K) := exists_tgt_add h 𝒮 (h1 v) (h2 v) (ε := 0)
    ((hJ v).mono fun x hx i => by rw [zero_mul, Real.exp_zero, one_smul, hx])
  refine ⟨(h3 0).1, fun v => (h4 v).1, fun v => ⟨?_, ?_⟩⟩
  · exact ((h3 v).2.2.filter_mono nhdsWithin_le_nhds).mono fun ε ⟨y, hy⟩ =>
      (exists_tgt_add h 𝒮 (h1 v) (h2 v) hy).2.fst
  · obtain ⟨-, hv, z, h5, h6⟩ := h4 v
    obtain ⟨J', hJ'⟩ := Family.exists_operator_eq_of_scalarPart hZ hQ.metric_eq_one hN ha hx h6
    refine ⟨hv, fun L' hL' => ⟨J' - J v, ?_⟩⟩
    rw [hL'.eq hL, map_sub, hJ', ← add_sub_assoc, ← h5, add_sub_cancel_right]

/-- **Isolated solutions** over the family of cobordisms are the regular ones over the orbifold. -/
theorem isIsolated_iff_isRegular {hK : K.Nonempty} {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
    {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (hf : IsFamilyBetween K hK W G P A₀ a₁ a₀)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hS : IsSolution K hK W G P A₀ a₁ a₀ τ β₁ β₀ A) :
    IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A ↔
      (Q.problem fun _ _ => ()).IsRegular (e τ, a) := by
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  obtain ⟨hd, hm, hv⟩ := hQ.exists_variation h hZ hr hN ha hx hA 𝒮
  exact hQ.isIsolated_iff h hr (hQ.isPathTermOf h) hA hZ hN hx ha hd hm (fun v => (hv v).2) hf hβ₁
    hβ₀ hS

end IsFamilyReading

end FurtherProofs.Orbifold
