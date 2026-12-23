/-
Regular solutions with insertions on a half of a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceChart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TruncateInsertions

/-!
# Regular solutions which tend to a connection

On a manifold with an infinite end finitely many regular solutions with insertions, replaced by
their limits far out on the end, are approximate solutions with common constants.

## Main definitions

* `FurtherProofs.PropertyP.IsRegularToward he P C s x a p`: the solution `a` with insertions at
  the points `p` tends to `x`.

## Main results

* `FurtherProofs.PropertyP.exists_isApproximateInsertion_of_isRegularToward`: the constants.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ}

variable (he P C) in
/-- The solution `a` is regular with the insertions at the points `p`, and on the end it tends to
the connection `x`. -/
structure IsRegularToward (s : M → ℝ) (x a : Fin 4 → M → ℍ[ℝ]) (p : ι → M) : Prop where
  isSolution : IsSolution he P a
  exists_norm_le : ∃ K, ∀ i y, ‖a i y‖ ≤ K
  exists_hasGap : ∃ K, HasGap (I := I) e q a K
  hasEndLimit : HasEndLimit he P s a x
  mem_domain (i : ι) : p i ∈ C.domain i
  value_eq_zero : C.value q a p = 0
  isRegular : IsRegularInsertion he P C a p

/-- The solution, replaced by its limit far out, is bounded. -/
theorem IsRegularToward.exists_norm_truncate_le {s : M → ℝ} {x a : Fin 4 → M → ℍ[ℝ]} {p : ι → M}
    (h : IsRegularToward he P C s x a p) {r : ℝ} (hr : 0 < r) :
    ∃ K, ∀ i y, ‖truncate s r x a i y‖ ≤ K := by
  obtain ⟨K, hK⟩ := h.exists_norm_le
  obtain ⟨m, hm⟩ := h.hasEndLimit.exists_norm_le
  refine ⟨m + K, fun i y => (norm_le_norm_sub_add _ (a i y)).trans (add_le_add ?_ (hK i y))⟩
  refine (PiLp.norm_apply_le (toForm (truncate s r x a - a) y) i).trans
    ((norm_toForm_truncate_sub_le x a r y).trans ?_)
  by_cases h1 : r ≤ s y
  · rw [indicator_of_mem (show y ∈ {y | r ≤ s y} from h1)]
    exact hm y (hr.trans_le h1)
  · rw [indicator_of_notMem (show y ∉ {y | r ≤ s y} from h1), norm_zero]
    exact m.coe_nonneg

/-- The constants of approximate solutions may be larger, and the distances smaller. -/
theorem IsApproximateInsertion.mono {A : Fin 4 → M → ℍ[ℝ]} {ψ : (ι → ℍ[ℝ]) → ι → M}
    {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ} {K K' c c' ε ε' δ δ' : ℝ≥0}
    (h : IsApproximateInsertion he P C A ψ l K c ε δ) (hK : K ≤ K') (hc : c ≤ c') (hε : ε ≤ ε')
    (hδ : δ' ≤ δ) : IsApproximateInsertion he P C A ψ l K' c' ε' δ' where
  isConnection := h.isConnection
  isSliceBound := h.isSliceBound.mono hK
  eLpNorm_le := h.eLpNorm_le.trans (ENNReal.coe_le_coe.2 hε)
  selfDualCurvature_eq_zero := h.selfDualCurvature_eq_zero
  mem_domain hv := h.mem_domain (hv.trans hδ)
  value_eq_zero := h.value_eq_zero
  eq_zero := h.eq_zero
  exists_equiv := by
    obtain ⟨D, T, hD, hT, hTc, hmod⟩ := h.exists_equiv
    exact ⟨D, T, hD, hT, fun w => (hTc w).trans (by gcongr), hmod.mono hδ⟩

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℂ Φ] {s τ : M → ℝ}

/-- **Finitely many regular solutions, replaced by their limits far out**, are approximate solutions
with common constants. -/
theorem exists_isApproximateInsertion_of_isRegularToward (ht : IsTwist e q)
    (hs : IsNeckTimeFunction G e s) (hτ : IsExhaustion e τ)
    (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) (hP : P.IsLocalOver fun y => max 0 (s y))
    (hC : C.IsAdmissible P)
    (hrun : ∀ a k, ∀ y ∈ (C.path a k).source, ∀ s, (C.path a k).point (s, y) ∈ C.region a)
    {r₀ : ℝ} (hr₀ : ∀ i, C.region i ⊆ {y | s y ≤ r₀}) {α : Type*} [Finite α]
    {x a : α → Fin 4 → M → ℍ[ℝ]} {p : α → ι → M}
    (h : ∀ j, IsRegularToward he P C s (x j) (a j) (p j)) :
    ∃ (K c δ : ℝ≥0) (l : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
      0 < δ ∧ P.majorant.bound ≤ K ∧ ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ r in atTop, ∀ j,
        IsApproximateInsertion he P C (truncate s r (x j) (a j))
          (fun v i => frameShift e (p j i) (v i)) (l j) K c ε δ := by
  have key : ∀ j, ∃ (K c δ : ℝ≥0)
      (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ), 0 < δ ∧
      ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ r in atTop, IsApproximateInsertion he P C (truncate s r (x j) (a j))
        (fun v i => frameShift e (p j i) (v i)) l K c ε δ := fun j => by
    have hj := h j
    obtain ⟨K, hK⟩ := hj.exists_hasGap
    obtain ⟨T, -, hT⟩ := (⟨(), a j, hj.isSolution, .refl _⟩ :
      SolutionSpace he (fun _ : Unit => P) (a j)).exists_isSliceBound hN hj.exists_norm_le hK
        P.majorant.bound
    refine hj.hasEndLimit.exists_isApproximateInsertion ht hs hP hj.isSolution.isConnection
      hj.isSolution.selfDualCurvature_add hS (hT P le_rfl) (hτ.isEmbedded he hS q)
      (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ) hC hrun
      (r₀ := r₀ + 1) (fun y hy => ?_) hj.mem_domain hj.value_eq_zero hj.isRegular
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact lt_of_le_of_lt (hr₀ i hi) (lt_add_one r₀)
  choose K c δ l hδ hl using key
  obtain ⟨K₁, hK₁⟩ := (finite_range K).bddAbove
  obtain ⟨c₁, hc₁⟩ := (finite_range c).bddAbove
  obtain ⟨d, hd⟩ := (finite_range fun j => (δ j)⁻¹).bddAbove
  refine ⟨max K₁ P.majorant.bound, c₁, (d + 1)⁻¹, l, by positivity, le_max_right _ _, fun ε hε =>
    eventually_all.2 fun j => (hl j ε hε).mono fun r hr => hr.mono
      ((hK₁ (mem_range_self j)).trans (le_max_left _ _)) (hc₁ (mem_range_self j)) le_rfl ?_⟩
  rw [inv_le_comm₀ (by positivity) (hδ j)]
  exact (hd (mem_range_self j)).trans le_self_add

end FurtherProofs.PropertyP
