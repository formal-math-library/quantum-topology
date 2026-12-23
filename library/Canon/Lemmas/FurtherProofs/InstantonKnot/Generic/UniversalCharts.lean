/-
Charts of spaces of solutions with variable perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SliceCharts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SolutionFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSpace

/-!
# Charts with variable perturbations

The slice maps of a family of equations with variable perturbations are charts of the space of its
solutions near a connection with given limits on the ends.

## Main results

* `FurtherProofs.InstantonKnot.Family.isGaugeInvariant_universal`: the problem is invariant under
  gauge transformations.
* `FurtherProofs.InstantonKnot.Family.isFredholm_universal`: the linearised problem for fixed
  perturbations.
* `FurtherProofs.InstantonKnot.Family.hasCharts_universal`: the charts.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Gauge equivalent fields** have linearised problems which are onto over the same parameters. -/
theorem Problem.IsLinearization.isOntoOver {P : Problem F.theory Λ Φ} (hP : P.IsGaugeInvariant)
    {l : Λ} {A B : M → FormSpace} (hA : F.theory.IsField A) (hB : F.theory.IsField B)
    (h : F.IsGaugeEquivalent A B)
    {L L' : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : P.IsLinearization (l, A) L) (hL' : P.IsLinearization (l, B) L') {V : Submodule ℝ Λ}
    (hV : IsOntoOver L V) : IsOntoOver L' V := by
  obtain ⟨g, rfl⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB h
  have h1 := hL.gaugeTransform hP hA g⁻¹
  have h2 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
  rw [h2] at h1
  rw [hL'.eq h1]
  intro y
  obtain ⟨p, hp, J, hJ⟩ := hV ((conjugateValue Φ (g⁻¹).1).symm y)
  refine ⟨p, hp, QuaternionBundle.conjugateJets g⁻¹ J, ?_⟩
  show conjugateValue Φ (g⁻¹).1 (L ((conjugateVariation Λ g⁻¹).symm
    (conjugateVariation Λ g⁻¹ (p, J)))) = y
  rw [ContinuousLinearEquiv.symm_apply_apply, hJ, ContinuousLinearEquiv.apply_symm_apply]

namespace Family

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Fintype ι]
  {P : Family F Λ} {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {f : Λ → Φ}
  (hPD : Disjoint P.core D.domain) (hb : ∀ i, ContDiff ℝ ∞ (b i))

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The term with variable perturbations. -/
theorem withTerms_term {w : ι → X} (l : Λ) (A : M → FormSpace) {c : Λ → (M → FormSpace) → Φ} :
    (P.withTerms D w hPD hb).term l A = (P.universal D b c).term (l, w) A :=
  P.addTerms_term _ _ _ _ _ l A

include hPD hb in
/-- **The problem with variable perturbations is invariant** under gauge transformations. -/
theorem isGaugeInvariant_universal (hf : ContDiff ℝ ∞ f) :
    (P.universal D b fun l _ => f l).IsGaugeInvariant where
  term_gaugeTransform l A u x hA hu := by
    obtain ⟨l, w⟩ := l
    have h := ((P.withTerms D w hPD hb).isGaugeInvariant_problem
      (F.theory.isCondition_of_contDiff hf)).term_gaugeTransform l x hA hu
    simp only [problem_term] at h
    rwa [withTerms_term hPD hb (c := fun l _ => f l),
      withTerms_term hPD hb (c := fun l _ => f l)] at h
  isCondition := F.theory.isCondition_of_contDiff (hf.comp contDiff_fst)

omit [NormedSpace ℝ Φ] in
/-- **Solutions for fixed perturbations.** -/
theorem isSolution_withTerms_iff {w : ι → X} {l : Λ} {A : M → FormSpace}
    {c : Λ → (M → FormSpace) → Φ} : ((P.withTerms D w hPD hb).problem c).IsSolution (l, A) ↔
      (P.universal D b c).IsSolution ((l, w), A) := by
  refine ⟨fun h => ⟨h.1, ?_, h.3⟩, fun h => ⟨h.1, ?_, h.3⟩⟩
  · rw [← P.withTerms_equation D w hPD hb]
    exact h.2
  · rw [P.withTerms_equation D w hPD hb]
    exact h.2

variable [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {z : (Λ × (ι → X)) × (M → FormSpace)}
  {L : (Λ × (ι → X)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}

include hPD hb in
/-- **The linearised problem with variable perturbations** is a Fredholm operator for fixed
perturbations and parameters, and it takes all values in the direction of the gauge group. -/
theorem isFredholm_universal (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hf : ContDiff ℝ ∞ f)
    (hz : (P.universal D b fun l _ => f l).IsSolution z) (hx : z.2 ∈ W.withLimits x)
    (hL : (P.universal D b fun l _ => f l).IsLinearization z L) :
    (L ∘L .inr ℝ (Λ × (ι → X)) F.imaginaryForms.jets).IsFredholm ∧
      ∀ v : Lp (ImaginaryForm 4) 2 T.volume,
        (∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm (v x) i.succ = 0) →
          (v, 0) ∈ (L ∘L .inr ℝ (Λ × (ι → X)) F.imaginaryForms.jets).range := by
  obtain ⟨⟨l, w⟩, A⟩ := z
  have h1 := (isSolution_withTerms_iff hPD hb).2 hz
  have h2 := isLinearization_withTerms hPD hb hz.isField.1 hL
  have h3 : (P.withTerms D w hPD hb).IsAdapted W := hW
  have h4 := isFredholm_comp_inr (isFredholm_linearization h3 hN
    (F.theory.isCondition_of_contDiff hf) hx h1 h2)
  refine ⟨h4, fun v hv => ?_⟩
  exact exists_linearization_eq W hM h1 h2 h4.isClosed_range hv

omit [FiniteDimensional ℝ Φ] in
include hPD hb in
/-- **The slice map with variable perturbations** at a solution. -/
theorem exists_isSliceMap_isLinearization (W : F.Ends N ε) (hf : ContDiff ℝ ∞ f)
    (hz : (P.universal D b fun l _ => f l).IsSolution z) : ∃ Ψ, ContDiff ℝ 2 Ψ ∧
      (P.universal D b fun l _ => f l).IsSliceMap z Ψ ∧
        (P.universal D b fun l _ => f l).IsLinearization z (fderiv ℝ Ψ 0) := by
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_isSliceMap_universal hPD hb (F.theory.isCondition_of_contDiff hf)
    hz.isField (hz.equation_eq_zero ▸ MemLp.zero) (F.imaginaryForms.isEmbedded hS)
  exact ⟨Ψ, hΨ, hΨ',
    isLinearization_universal hPD hb hz.isField hΨ' (hΨ.differentiable (by simp) 0)⟩

include hPD hb in
/-- **Charts with variable perturbations**: the solutions near a connection which is constant far
out. -/
theorem hasCharts_universal (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hf : ContDiff ℝ ∞ f)
    {K : Set ((Λ × (ι → X)) × (M → FormSpace))}
    [(P.universal D b fun l _ => f l).IsInvariant K] {A₀ : M → FormSpace}
    (hA₀ : ∀ A, F.IsConnection A → T.IsNear A A₀ → A ∈ W.withLimits x)
    (hnear : ∀ z : (P.universal D b fun l _ => f l).SolutionSpace K, T.IsNear z.field A₀ → ∀ Ψ,
      (P.universal D b fun l _ => f l).IsSliceMap (z.parameter, z.field) Ψ → ContDiff ℝ 1 Ψ →
        ∀ N ∈ 𝓝 0, ∀ᶠ y in 𝓝 z, ∃ x ∈ N, Ψ x = 0 ∧ ∃ g : F.boundedGaugeGroup,
          F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field)) :
    HasCharts 1 (fun z : {z : (P.universal D b fun l _ => f l).SolutionSpace K //
      T.IsNear z.field A₀} => z.1.parameter) fun z =>
        (P.universal D b fun l _ => f l).linearization (z.1.parameter, z.1.field) := by
  set U := P.universal D b fun l _ => f l
  have h1 (z : U.SolutionSpace K) : ∃ Ψ, ContDiff ℝ 2 Ψ ∧ U.IsSliceMap (z.parameter, z.field) Ψ ∧
      U.IsLinearization (z.parameter, z.field) (fderiv ℝ Ψ 0) :=
    exists_isSliceMap_isLinearization hPD hb W hf z.isSolution
  have h2 (z : U.SolutionSpace K) :
      U.IsLinearization (z.parameter, z.field) (U.linearization (z.parameter, z.field)) := by
    obtain ⟨Ψ, -, -, h⟩ := h1 z
    rwa [h.linearization_eq]
  have h3 (z : {z : U.SolutionSpace K // T.IsNear z.field A₀}) := isFredholm_universal hPD hb hW
    hM hN hf z.1.isSolution (hA₀ _ z.1.isSolution.isField.1 z.2) (h2 z)
  set π : FormSpace →L[ℝ] Fin 3 → ℍ[ℝ] := .pi fun i => PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ
  have h4 (G : T.Stretch) (A a : M → FormSpace) (p : M) : π (F.theory.fixing G A a p) = 0 :=
    funext fun i => rfl
  have h5 (z : {z : U.SolutionSpace K // T.IsNear z.field A₀})
      (v : Lp (ImaginaryForm 4) 2 T.volume) (hv : ∀ᵐ p ∂T.volume, π (toForm (v p)) = 0) :=
    (h3 z).2 v (hv.mono fun p hp i => congrFun hp i)
  refine Problem.hasCharts (P := U) (k := 1)
    (f := fun z : {z : U.SolutionSpace K // T.IsNear z.field A₀} => (z.1.parameter, z.1.field))
    (L := fun z => U.linearization (z.1.parameter, z.1.field)) (π := π)
    (Problem.SolutionSpace.continuous_parameter.comp continuous_subtype_val) (fun z => h2 z)
      (fun z => (h3 z).1) (fun z z' h h' V hV => ?_) h4 h5 fun z => ?_
  · have h6 := h2 z'
    change z.1.parameter = z'.1.parameter at h
    rw [← h] at h6 ⊢
    exact (h2 z).isOntoOver (isGaugeInvariant_universal hPD hb hf) z.1.isSolution.isField
      z'.1.isSolution.isField h' h6 hV
  · obtain ⟨Ψ, hΨ, hΨ', hΨL⟩ := h1 z
    refine ⟨Ψ, hΨ, hΨ', hΨL, fun N hN => ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (hnear z.1 z.2 Ψ hΨ' (hΨ.of_le one_le_two) N hN)] with z' ⟨y, hy, hy0, g, hg⟩
    refine ⟨y, hy, hy0, ⟨g • z'.1, .trans ?_ z.2⟩, rfl, F.theory.equivalence.symm
      (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨g, rfl⟩).2, hg⟩
    obtain ⟨w, hw, h6⟩ := hg
    obtain ⟨B, hB⟩ := z.1.isSolution.isField.2
    obtain ⟨B', hB'⟩ := (g • z'.1).isSolution.isField.2
    refine ⟨?_, B' + B, fun p => norm_sub_le_of_le (hB' p) (hB p)⟩
    have h7 : (fun p => (g • z'.1).field p - z.1.field p) = fun p => toForm (w p) :=
      funext fun p => sub_eq_of_eq_add' (congrFun (congrArg Prod.snd h6) p)
    exact h7 ▸ toForm.toContinuousLinearMap.comp_memLp'
      ((memLp_congr_ae hw.fst_ae_eq).1 (Lp.memLp y.2.1.fst))

end Family

end FurtherProofs.InstantonKnot
