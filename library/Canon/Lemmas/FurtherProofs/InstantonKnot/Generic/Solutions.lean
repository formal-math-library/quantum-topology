/-
Generic parameters for problems of gauge theory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Charts
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Restriction
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Separable

/-!
# Generic parameters for problems of gauge theory

Near a solution the others are, up to gauge equivalence, small zeros of the slice map on variations
of class `L²_2`, whose derivative is the restriction of the linearised problem.  For generic
parameters all solutions are regular at which the problem with all parameters is regular.

## Main definitions

* `FurtherProofs.InstantonKnot.IsRestrictedChart`: charts on smaller spaces.
* `FurtherProofs.InstantonKnot.Problem.IsLinearizationAt`: the linearised problem at a variation
  of class `L²_2`.
* `FurtherProofs.InstantonKnot.Problem.IsTransverse`: problems which are regular if all parameters
  vary.

## Main results

* `FurtherProofs.InstantonKnot.IsOntoOver.of_sub_mem_range`: a criterion for operators to be onto.
* `FurtherProofs.InstantonKnot.exists_isGδ_of_isRestrictedChart`: generic parameters for solutions
  with such charts.
* `FurtherProofs.InstantonKnot.Problem.IsTransverse.exists_isGδ`: generic parameters for problems.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Restriction

variable {P X X' Y Y' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y}
  {D : P × X →L[ℝ] Y} {D' : P × X' →L[ℝ] Y'}

/-- If an operator on smaller spaces is onto, up to terms in the range for fixed parameters, so is
the operator. -/
theorem IsOntoOver.of_sub_mem_range {V : Submodule ℝ P} (hV : IsOntoOver D' V) (hj : DenseRange j)
    (hD : (D ∘L .inr ℝ P X).IsFredholm)
    (h : ∀ p x, j (D' (p, x)) - D (p, i x) ∈ (D ∘L .inr ℝ P X).range) : IsOntoOver D V := by
  set R := (D ∘L .inr ℝ P X).range
  have : FiniteDimensional ℝ (Y ⧸ R) := hD.finite_coker
  have hR : IsClosed (R : Set Y) := hD.isClosed_range
  set S : Submodule ℝ Y := (V.prod ⊤).map D.toLinearMap
  have hRS : R ≤ S := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(0, x), ⟨V.zero_mem, trivial⟩, rfl⟩
  have h1 : DenseRange (R.mkQL ∘ j) :=
    R.mkQ_surjective.denseRange.comp hj R.mkQL.continuous
  have h2 : range (R.mkQL ∘ j) ⊆ S.map R.mkQ := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨p, hp, x, rfl⟩ := hV y
    exact ⟨D (p, i x), ⟨(p, i x), ⟨hp, trivial⟩, rfl⟩, ((Submodule.Quotient.eq R).2 (h p x)).symm⟩
  intro y
  obtain ⟨y', hy', hyy'⟩ :=
    closure_minimal h2 (S.map R.mkQ).closed_of_finiteDimensional (h1 (R.mkQ y))
  have h3 : y ∈ S := by simpa using S.sub_mem hy' (hRS ((Submodule.Quotient.eq R).1 hyy'))
  obtain ⟨z, hz, hzy⟩ := h3
  exact ⟨z.1, hz.1, z.2, hzy⟩

namespace IsRegularRestriction

variable (h : IsRegularRestriction ((ContinuousLinearMap.id ℝ P).prodMap i) j D D')
include h

/-- The restriction for fixed parameters. -/
theorem comp_inr : IsRegularRestriction i j (D ∘L .inr ℝ P X) (D' ∘L .inr ℝ P X') where
  injective_left x y hxy := congrArg Prod.snd <|
    h.injective_left (a₁ := ((0 : P), x)) (a₂ := ((0 : P), y)) (Prod.ext rfl hxy)
  injective_right := h.injective_right
  denseRange := h.denseRange
  apply_eq x := h.apply_eq (0, x)
  exists_eq hxy := (h.exists_eq hxy).imp' Prod.snd fun _ hx => congrArg Prod.snd hx

/-- The restriction is onto over the same parameters. -/
theorem isOntoOver_iff (hD : (D ∘L .inr ℝ P X).IsFredholm) {V : Submodule ℝ P} :
    IsOntoOver D' V ↔ IsOntoOver D V := by
  refine ⟨fun hV => hV.of_sub_mem_range (i := i) h.denseRange hD fun p x => ?_, fun hV y => ?_⟩
  · have h1 : j (D' (p, x)) = D (p, i x) := h.apply_eq (p, x)
    rw [h1, sub_self]
    exact Submodule.zero_mem _
  · obtain ⟨p, hp, x, hx⟩ := hV (j y)
    obtain ⟨z, hz⟩ := h.exists_eq hx
    refine ⟨p, hp, z.2, h.injective_right ?_⟩
    have h0 : z.1 = p := congrArg (fun v : P × X => v.1) hz
    have h1 : z = (p, z.2) := Prod.ext h0 rfl
    rw [← h1, h.apply_eq, hz, hx]

end IsRegularRestriction

end Restriction



/-- The solutions in `K` near `s` are zeros of the map `Ψ` of class `C^(k + 1)`, which is regular at
the zero only if the solution is regular.  Here `R s L` means that `L` is the linearised equation at
`s`, and its restriction to smaller spaces is the derivative of `Ψ`. -/
structure IsRestrictedChart {S P X X' Y Y' : Type*} [TopologicalSpace S] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] (i : X' →L[ℝ] X) (j : Y' →L[ℝ] Y) (k : ℕ) (π : S → P)
    (R : S → (P × X →L[ℝ] Y) → Prop) (K : Set S) (s : S) (L : P × X →L[ℝ] Y) (Ψ : P × X' → Y') :
    Prop where
  contDiff : ContDiff ℝ (k + 1) Ψ
  isFredholm : (L ∘L .inr ℝ P X).IsFredholm
  isRegularRestriction :
    IsRegularRestriction ((ContinuousLinearMap.id ℝ P).prodMap i) j L (fderiv ℝ Ψ 0)
  eventually_exists (N : Set X') : N ∈ 𝓝 0 → ∀ᶠ s' in 𝓝[K] s, ∃ x ∈ N, Ψ (π s' - π s, x) = 0 ∧
    ∀ L' V, R s' L' → IsOntoOver (fderiv ℝ Ψ (π s' - π s, x)) V → IsOntoOver L' V

/-- **Generic parameters for charts on smaller spaces.**  For a dense `G_δ` of values of `q` all
solutions at which the equation together with all parameters is regular are regular with the
parameters in the kernel of `q`. -/
theorem exists_isGδ_of_isRestrictedChart {S P X X' Y Y' W : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    [CompleteSpace Y'] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y} {k : ℕ} {π : S → P} (hπ : Continuous π) {K : Set S}
    {R : S → (P × X →L[ℝ] Y) → Prop} (hR : ∀ s L L', R s L → R s L' → L = L')
    (h : ∀ s ∈ K, ∃ L Ψ, R s L ∧ Surjective L ∧ IsRestrictedChart i j k π R K s L Ψ)
    {q : P →L[ℝ] W} (hq : q.HasRightInverse) [FiniteDimensional ℝ q.ker] :
    ∃ G : Set W, IsGδ G ∧ Dense G ∧ ∀ s ∈ K, q (π s) ∈ G → ∀ L, R s L →
      (L ∘L .inr ℝ P X).toLinearMap.index + finrank ℝ q.ker ≤ k → IsOntoOver L q.ker := by
  choose! L Ψ hRL hs h using h
  have h0 (s : S) (hs : s ∈ K) : Ψ s 0 = 0 := by
    have h1 : IsClosed {x | Ψ s (0, x) = 0} :=
      isClosed_eq ((h s hs).contDiff.continuous.comp (by fun_prop)) continuous_const
    refine h1.closure_subset (mem_closure_iff_nhds.2 fun N hN => ?_)
    obtain ⟨x, hx, hx0, -⟩ := ((h s hs).eventually_exists N hN).self_of_nhdsWithin hs
    exact ⟨x, hx, by rwa [sub_self] at hx0⟩
  have hr (s : S) (hs : s ∈ K) {V : Submodule ℝ P} :
      IsOntoOver (fderiv ℝ (Ψ s) 0) V ↔ IsOntoOver (L s) V :=
    (h s hs).isRegularRestriction.isOntoOver_iff (h s hs).isFredholm
  have h1 : HasCharts k (fun s : K => π s) fun s : K => fderiv ℝ (Ψ s) 0 := by
    refine ⟨hπ.comp continuous_subtype_val, fun s =>
      (h s s.2).isRegularRestriction.comp_inr.isFredholm (h s s.2).isFredholm, fun s => ?_⟩
    have h3 (z : P × X') : fderiv ℝ (fun z => Ψ s (z - (π s, 0))) z =
        fderiv ℝ (Ψ s) (z - (π s, 0)) := fderiv_comp_sub _
    refine ⟨fun z => Ψ s (z - (π s, 0)), ?_, ?_, ?_, fun N hN => ?_⟩
    · exact ((h s s.2).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    · simp [h0 s s.2]
    · rw [h3, sub_self]
    · filter_upwards [(eventually_nhds_subtype_iff K s _).2 ((h s s.2).eventually_exists N hN)]
        with s' ⟨x, hx, hx0, hV⟩
      have h4 : ((π s', x) : P × X') - (π s, 0) = (π s' - π s, x) := by simp
      refine ⟨x, hx, by rw [h4, hx0], fun V hV' => ?_⟩
      rw [h3, h4] at hV'
      exact (hr s' s'.2).2 (hV _ V (hRL s' s'.2) hV')
  obtain ⟨G, hG, hGd, hG'⟩ := h1.exists_isGδ hq
  refine ⟨G, hG, hGd, fun s hsK hqs L' hL' hi => ?_⟩
  obtain rfl := hR s _ _ (hRL s hsK) hL'
  refine (hr s hsK).1 (hG' ⟨s, hsK⟩ hqs ?_ ?_)
  · exact isOntoOver_top.1 ((hr s hsK).2 (isOntoOver_top.2 (hs s hsK)))
  · rwa [(h s hsK).isRegularRestriction.comp_inr.index_eq (h s hsK).isFredholm]

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The operator `L` is the linearised problem at the parameter `y.1` and the sum of the field `v`
and of the smooth variation `y.2` of class `L²_2`. -/
def IsLinearizationAt (P : Problem 𝒯 Λ Φ) (v : M → V) (y : Λ × 𝒯.bundle.secondJets)
    (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) : Prop :=
  ∃ w, 𝒯.bundle.IsSecondJet y.2.1 w ∧ P.IsLinearization (y.1, v + fun x => 𝒯.inclusion (w x)) L

variable {P : Problem 𝒯 Λ Φ} {v : M → V}

theorem IsLinearizationAt.eq [BoundarylessManifold I M] {y : Λ × 𝒯.bundle.secondJets}
    {L L' : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (h : P.IsLinearizationAt v y L)
    (h' : P.IsLinearizationAt v y L') : L = L' := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  obtain rfl := hw.fst.section_eq hw'.fst
  exact h.eq h'

variable (P v) in
/-- The solutions in `K`, which differ from the field `v` by variations of class `L²_2`, have charts
of class `C^(k + 1)` on the variations of class `L²_2`, and at each of them the problem is
regular. -/
def IsTransverse (F' : MetricBundle T D) (k : ℕ) (K : Set (Λ × 𝒯.bundle.secondJets)) : Prop :=
  ∀ y ∈ K, ∃ L Ψ, P.IsLinearizationAt v y L ∧ Surjective L ∧ IsRestrictedChart 𝒯.bundle.toJet
    (F'.jetValue.prodMap (ContinuousLinearMap.id ℝ Φ)) k Prod.fst (P.IsLinearizationAt v) K y L Ψ

/-- **Generic parameters for problems of gauge theory.**  If the problem with all parameters is
regular at the solutions in `K`, then for a dense `G_δ` of values of `q` those of index at most `k`
are regular with the parameters in the kernel of `q`. -/
theorem IsTransverse.exists_isGδ [BoundarylessManifold I M] [SigmaCompactSpace M]
    [SecondCountableTopology Λ] [CompleteSpace Φ] {F' : MetricBundle T D} {k : ℕ}
    {K : Set (Λ × 𝒯.bundle.secondJets)} (h : P.IsTransverse v F' k K)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {q : Λ →L[ℝ] W}
    (hq : q.HasRightInverse) [FiniteDimensional ℝ q.ker] :
    ∃ G : Set W, IsGδ G ∧ Dense G ∧ ∀ y ∈ K, q y.1 ∈ G → ∀ L, P.IsLinearizationAt v y L →
      (L ∘L .inr ℝ Λ 𝒯.bundle.jets).toLinearMap.index + finrank ℝ q.ker ≤ k →
        IsOntoOver L q.ker := by
  have := 𝒯.bundle.secondCountableTopology_secondJets
  exact exists_isGδ_of_isRestrictedChart continuous_fst (fun _ _ _ => IsLinearizationAt.eq) h hq

end Problem

end FurtherProofs.InstantonKnot
