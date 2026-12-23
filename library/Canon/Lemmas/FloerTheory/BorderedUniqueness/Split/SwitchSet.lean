/-
The tuples at which split paths switch form a closed set, and small switches along sequences.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle

/-!
# The switching tuples

For finitely many marks the tuples at which a split path switches, those with a repeated point, a
marked point or a point outside the interior of the left core, form a closed set.  A property holds
near a closed set of switches once it holds eventually along all sequences shrinking to it.

## Main results

* `FloerTheory.BorderedUniqueness.isClosed_switchSet`: the statement.
* `FloerTheory.BorderedUniqueness.exists_switch_of_forall_seq`: small switches along sequences.
-/

open scoped Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The tuples with a repeated point or a point in a closed set are a closed set. -/
private theorem isClosed_setOf_mem_or_not_nodup {S : Type*} [TopologicalSpace S] [T2Space S]
    {n : ℕ} {K : Set S} (hK : IsClosed K) :
    IsClosed {q : SymmetricProductSpace S n | (∃ a ∈ points q, a ∈ K) ∨ ¬ (points q).Nodup} := by
  rw [← isOpen_compl_iff, show {q : SymmetricProductSpace S n | (∃ a ∈ points q, a ∈ K) ∨
      ¬ (points q).Nodup}ᶜ = {q | ∀ x ∈ points q, x ∈ Kᶜ} ∩ {q | (points q).Nodup} by
    ext q
    simp]
  refine IsOpen.inter ?_ SymmetricProductSpace.isOpen_setOf_nodup
  rw [← SymmetricProductSpace.isQuotientMap_mk.isOpen_preimage]
  convert isOpen_set_pi (i := (univ : Set (Fin n))) finite_univ
    (fun _ _ => hK.isOpen_compl) using 1
  ext p
  simp [SymmetricProductSpace.mem_points_mk, Set.mem_pi]

/-- The switching tuples of finitely many marks are a closed set. -/
theorem isClosed_switchSet {M : Set (GluedSurface L H)} (hM : M.Finite) :
    IsClosed (switchSet L H M) :=
  isClosed_setOf_mem_or_not_nodup (K := M ∪ (interior (leftCore L H))ᶜ)
    (hM.isClosed.union isOpen_interior.isClosed_compl)

/-- Small switches are decided along sequences whose switches shrink to a closed set. -/
theorem exists_switch_of_forall_seq {X : Type*} [TopologicalSpace X] [T3Space X]
    [SecondCountableTopology X] [CompactSpace X] {Q : Set X} (hQ : IsClosed Q)
    {P₁ P₂ P₃ R : (X → ℝ) → Prop}
    (h : ∀ χ : ℕ → X → ℝ, (∀ n, P₁ (χ n)) → (∀ n, P₂ (χ n)) → (∀ n, P₃ (χ n)) →
      (∀ V, IsOpen V → Q ⊆ V → ∀ᶠ n in atTop, ∀ q, χ n q ≠ 1 → q ∈ V) →
      ∀ᶠ n in atTop, R (χ n)) :
    ∃ Vs, IsOpen Vs ∧ Q ⊆ Vs ∧ ∀ χ, P₁ χ → P₂ χ → P₃ χ → (∀ x ∉ Vs, χ x = 1) → R χ := by
  let := TopologicalSpace.metrizableSpaceMetric X
  by_contra hne
  push Not at hne
  choose χ h₁ h₂ h₃ h₄ hR using fun n : ℕ => hne (thickening ((1 : ℝ) / (n + 1)) Q)
    isOpen_thickening (self_subset_thickening (by positivity) Q)
  have hlim : ∀ V, IsOpen V → Q ⊆ V → ∀ᶠ n in atTop, ∀ q, χ n q ≠ 1 → q ∈ V :=
    fun V hV hQV => by
    obtain ⟨δ, hδ, hδV⟩ := hQ.isCompact.exists_thickening_subset_open hV hQV
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with n hn q hq
    by_contra hqV
    exact hq (h₄ n q fun hm => hqV (hδV (thickening_mono hn.le Q hm)))
  obtain ⟨n, hn⟩ := (h χ h₁ h₂ h₃ hlim).exists
  exact hR n hn

end FloerTheory.BorderedUniqueness

end
