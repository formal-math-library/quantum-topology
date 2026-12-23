/-
Periods and Bergman kernels on a compact Riemann surface with a symplectic basis of cycles.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Canon.Lemmas.FurtherTheory.LogCurve.Genus
import Canon.Lemmas.FurtherTheory.RiemannRelations.Bidifferential
import Canon.Lemmas.FurtherTheory.RiemannRelations.BidifferentialExistence

/-!
# Cycles, periods and the Bergman kernel

Riemann's relations for the cycles of `TopologicalRecursion.IsMarking`.

## Main results

* `FurtherTheory.Marking.isMarking_iff`: a symplectic basis is a canonical system of loops, as many
  as the genus.
* `FurtherTheory.Marking.exists_isPeriodData`, `FurtherTheory.Marking.eq_of_isPeriodData`: there are
  unique period data.
* `FurtherTheory.Marking.isSymm_and_posDef`: the period matrix lies in the Siegel upper half space.
* `FurtherTheory.Marking.periodMatrix_eq`: it is `RiemannSurface.periodMatrix` of the forms.
* `FurtherTheory.Marking.exists_isNormalised`, `FurtherTheory.Marking.eq_of_isNormalised`: there is
  a unique normalised Bergman kernel.
* `FurtherTheory.Marking.integralAlong_cycleB`: its integrals over the `B` cycles.
-/

noncomputable section

open Filter Set TopologicalRecursion RiemannSurface StableMappingClass.Moduli
open FurtherTheory.RiemannRelations
open scoped Topology Manifold ContDiff Real

namespace FurtherTheory.Marking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- The cycles of a symplectic basis are a canonical system of loops. -/
theorem isCanonicalLoopSystem (h : IsMarking A B) : IsCanonicalLoopSystem A B where
  isSimpleLoop_A i := ⟨(h.periodic i).1, (h.contMDiff i).1, (h.injOn i).1⟩
  isSimpleLoop_B i := ⟨(h.periodic i).2, (h.contMDiff i).2, (h.injOn i).2⟩
  disjoint_A_A i j hij := (h.disjoint i j hij).1
  disjoint_B_B i j hij := (h.disjoint i j hij).2.1
  disjoint_A_B i j hij := (h.disjoint i j hij).2.2
  exists_crossing i := by
    obtain ⟨q, ⟨⟨s, hs⟩, t, ht⟩, -⟩ := h.meet i
    exact ⟨s, t, hs.trans ht.symm⟩
  crossing_unique i s t s' t' e e' := by
    obtain ⟨q, -, hq⟩ := h.meet i
    exact (hq _ ⟨⟨s, rfl⟩, t, e.symm⟩).trans (hq _ ⟨⟨s', rfl⟩, t', e'.symm⟩).symm
  isPositiveCrossing i s t e := by
    have h1 := h.crossing i s t e
    rw [velocity, velocity, ← e] at h1
    exact ⟨e, h1⟩

/-- The last condition on a symplectic basis says that `g` is the genus. -/
theorem finrank_eq (h : IsMarking A B) : Module.finrank ℂ (holomorphicOneForms X) = g :=
  finrank_eq_of_basis h.genus.choose_spec.1 h.genus.choose_spec.2

omit [CompactSpace X] [ConnectedSpace X] in
/-- A combination of holomorphic forms is holomorphic. -/
theorem isHolomorphicForm_sum {η : Fin g → X → ℂ} (hη : ∀ i, IsHolomorphicForm (η i))
    (c : Fin g → ℂ) : IsHolomorphicForm (∑ i, c i • η i) := by
  rw [← coefficient_sum hη c]
  exact analyticAt_chartCoeff (Subtype.property _)

omit [CompactSpace X] [ConnectedSpace X] in
/-- The integrals of a combination of holomorphic forms. -/
theorem integralAlong_sum {η : Fin g → X → ℂ} (hη : ∀ i, IsHolomorphicForm (η i)) (c : Fin g → ℂ)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    integralAlong (∑ i, c i • η i) γ = ∑ i, c i * integralAlong (η i) γ := by
  set θ : holomorphicOneForms X := ∑ i, c i • ⟨formOf (η i), formOf_mem (hη i)⟩ with hθ
  have h1 : formOf (∑ i, c i • η i) = θ.1 := by
    rw [← coefficient_sum hη c]
    exact formOf_coefficient θ.2
  have h2 := congrFun (map_sum (loopPeriods fun _ : Fin 1 => hγ)
    (fun i => c i • (⟨formOf (η i), formOf_mem (hη i)⟩ : holomorphicOneForms X)) Finset.univ) 0
  rw [← loopIntegral_formOf, h1]
  refine h2.trans ?_
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (loopIntegral_formOf (η i) γ)

/-- A symplectic basis is a canonical system of loops, as many as the genus. -/
theorem isMarking_iff : IsMarking A B ↔
    IsCanonicalLoopSystem A B ∧ Module.finrank ℂ (holomorphicOneForms X) = g := by
  refine ⟨fun h => ⟨isCanonicalLoopSystem h, finrank_eq h⟩, fun ⟨h, hg⟩ => ?_⟩
  choose η hη hηA using fun j => exists_integralAlong_eq hg h (Pi.single j 1)
  have hper : ∀ (c : Fin g → ℂ) j, integralAlong (∑ i, c i • η i) (A j) = c j := fun c j => by
    rw [integralAlong_sum hη c (h.isSimpleLoop_A j).contMDiff]
    simp [hηA, Pi.single_apply]
  exact
    { contMDiff := fun i => ⟨(h.isSimpleLoop_A i).contMDiff, (h.isSimpleLoop_B i).contMDiff⟩
      periodic := fun i => ⟨(h.isSimpleLoop_A i).periodic, (h.isSimpleLoop_B i).periodic⟩
      injOn := fun i => ⟨(h.isSimpleLoop_A i).injOn, (h.isSimpleLoop_B i).injOn⟩
      disjoint := fun i j hij => ⟨h.disjoint_A_A i j hij, h.disjoint_B_B i j hij,
        h.disjoint_A_B i j hij⟩
      meet := fun i => by
        obtain ⟨s, t, hst⟩ := h.exists_crossing i
        refine ⟨A i s, ⟨⟨s, rfl⟩, t, hst.symm⟩, ?_⟩
        rintro q ⟨⟨s', rfl⟩, t', ht'⟩
        exact h.crossing_unique i s' t' s t ht'.symm hst
      crossing := fun i s t hst => by
        have h1 := (h.isPositiveCrossing i s t hst).2
        rwa [velocity, velocity, ← hst]
      genus := ⟨η, hη, fun f hf => ⟨fun i => integralAlong f (A i),
        eq_of_integralAlong_eq hg h hf (isHolomorphicForm_sum hη _) fun i =>
          (hper (fun i => integralAlong f (A i)) i).symm, fun c hc => by
            funext i
            rw [hc, hper]⟩⟩ }

/-- There are period data. -/
theorem exists_isPeriodData (h : IsMarking A B) : ∃ η τ, IsPeriodData A B η τ := by
  choose η hη hηA using fun j =>
    exists_integralAlong_eq (finrank_eq h) (isCanonicalLoopSystem h) (Pi.single j 1)
  exact ⟨η, Matrix.of fun j k => integralAlong (η j) (B k), h, hη, fun j k => by
    rw [hηA, Pi.single_apply]
    exact if_congr eq_comm rfl rfl, fun j k => rfl⟩

variable {η η' : Fin g → X → ℂ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}

/-- They are unique. -/
theorem eq_of_isPeriodData (h : IsPeriodData A B η τ) (h' : IsPeriodData A B η' τ') :
    η' = η ∧ τ' = τ := by
  have h1 : η' = η := funext fun j => eq_of_integralAlong_eq (finrank_eq h.isMarking)
    (isCanonicalLoopSystem h.isMarking) (h'.holomorphic j) (h.holomorphic j)
      fun i => (h'.periodA j i).trans (h.periodA j i).symm
  refine ⟨h1, Matrix.ext fun j k => ?_⟩
  rw [← h.periodB, ← h'.periodB, h1]

/-- The period matrix lies in the Siegel upper half space. -/
theorem isSymm_and_posDef (h : IsPeriodData A B η τ) :
    τ.IsSymm ∧ (τ.map Complex.im).PosDef :=
  isSymm_and_posDef_periods (finrank_eq h.isMarking) (isCanonicalLoopSystem h.isMarking)
    h.holomorphic h.periodA fun j k => (h.periodB j k).symm

/-- The period matrix of the forms dual to the `A` cycles. -/
theorem periodMatrix_eq (h : IsPeriodData A B η τ) : RiemannSurface.periodMatrix A B η = τ := by
  have h1 : (Matrix.of fun i j => integralAlong (η j) (A i)) = 1 := by
    ext i j
    simp [h.periodA, Matrix.one_apply, eq_comm]
  rw [RiemannSurface.periodMatrix, h1, inv_one, mul_one]
  ext i j
  rw [Matrix.of_apply, h.periodB, (isSymm_and_posDef h).1.apply]

/-- There is a normalised Bergman kernel. -/
theorem exists_isNormalised (h : IsMarking A B) : ∃ K, IsNormalised h K := by
  obtain ⟨K, hs, hd, hA⟩ := exists_isSymm_hasDoublePole (finrank_eq h) (isCanonicalLoopSystem h)
  exact ⟨K, hs, fun p q hpq => (hd q).1 p hpq, fun q => (hd q).2,
    fun i p hp => hA i p fun t ht => hp ⟨t, ht⟩⟩

variable {hAB : IsMarking A B} {K K' : X → X → ℂ}

/-- A Bergman kernel has a double pole at its first point. -/
theorem hasDoublePole (hK : IsNormalised hAB K) (p : X) : HasDoublePole (K p) p 1 :=
  ⟨fun q hq => hK.analyticAt q p hq, hK.diagonal p⟩

/-- The normalised Bergman kernel is unique. -/
theorem eq_of_isNormalised (hK : IsNormalised hAB K) (hK' : IsNormalised hAB K') {p q : X}
    (h : p ≠ q) : K' p q = K p q :=
  eq_of_isSymm_of_hasDoublePole (finrank_eq hAB) (isCanonicalLoopSystem hAB) (hasDoublePole hK')
    (hasDoublePole hK) hK'.symm hK.symm (fun p hp i => by
      have hp' : p ∉ range (A i) := fun ⟨t, ht⟩ => hp i t ht
      rw [hK'.integralAlong_eq_zero i p hp', hK.integralAlong_eq_zero i p hp']) h.symm

/-- The integrals of the normalised Bergman kernel over the `B` cycles. -/
theorem integralAlong_cycleB (hη : IsPeriodData A B η τ) (hK : IsNormalised hη.isMarking K)
    (j : Fin g) {p : X} (hA : ∀ i, p ∉ range (A i)) (hB : ∀ i, p ∉ range (B i)) :
    integralAlong (K p) (B j) = 2 * π * Complex.I * η j p := by
  rw [integralAlong_eq_of_hasDoublePole (finrank_eq hη.isMarking)
    (isCanonicalLoopSystem hη.isMarking) (hasDoublePole hK p) (fun i t ht => hA i ⟨t, ht⟩)
    (fun i t ht => hB i ⟨t, ht⟩)
    (fun i => hK.integralAlong_eq_zero i p (hA i)) (hη.holomorphic j) (hη.periodA j), mul_one]

end FurtherTheory.Marking

end
