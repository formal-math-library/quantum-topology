import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The spectrum of the ring of sequences in a field

The ring of all sequences in a field has an idempotent for every natural number. So its spectrum has
a continuous map to the one-point compactification of the natural numbers.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (K : Type*) [Field K]

/-- The sequence with the entry one at `n` and zero elsewhere. -/
def unitSequence (n : ℕ) : ℕ → K := Pi.single n 1

/-- The product of `unitSequence K n` and its complement is zero. -/
theorem unitSequence_mul_one_sub (n : ℕ) : unitSequence K n * (1 - unitSequence K n) = 0 := by
  rw [mul_sub, mul_one, unitSequence, ← Pi.single_mul, mul_one, sub_self]

variable {K} in
/-- At most one of the sequences `unitSequence K n` lies outside a given prime ideal. -/
theorem eq_of_unitSequence_notMem {p : PrimeSpectrum (ℕ → K)} {m n : ℕ}
    (hm : unitSequence K m ∉ p.asIdeal) (hn : unitSequence K n ∉ p.asIdeal) : m = n := by
  by_contra h
  have : unitSequence K m * unitSequence K n = 0 := by
    ext i
    by_cases hi : i = m
    · subst hi; simp [unitSequence, h]
    · simp [unitSequence, hi]
  exact (p.isPrime.mem_or_mem (this ▸ Ideal.zero_mem _)).elim hm hn

open Classical in
/-- The map from the spectrum to the one-point compactification of the natural numbers that takes
the basic open set of the `n`-th idempotent to `n`. -/
noncomputable def sequenceIndex (p : PrimeSpectrum (ℕ → K)) : OnePoint ℕ :=
  if h : ∃ n, unitSequence K n ∉ p.asIdeal then (h.choose : OnePoint ℕ) else .infty

variable {K} in
/-- A prime ideal has the index `n` if and only if `unitSequence K n` lies outside it. -/
theorem sequenceIndex_eq_coe {p : PrimeSpectrum (ℕ → K)} {n : ℕ} :
    sequenceIndex K p = n ↔ unitSequence K n ∉ p.asIdeal := by
  unfold sequenceIndex
  split_ifs with h
  · refine ⟨fun h' ↦ OnePoint.coe_injective h' ▸ h.choose_spec, fun h' ↦ ?_⟩
    rw [eq_of_unitSequence_notMem h.choose_spec h']
  · exact ⟨fun h' ↦ (OnePoint.infty_ne_coe n h').elim, fun h' ↦ (h ⟨n, h'⟩).elim⟩

/-- Every natural number is the index of a prime ideal. -/
theorem exists_sequenceIndex_eq (n : ℕ) : ∃ p, sequenceIndex K p = n := by
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun _ ↦ K) n) ⊥, sequenceIndex_eq_coe.2 fun h ↦ ?_⟩
  have h : unitSequence K n n = 0 := h
  simp [unitSequence] at h

/-- The index of a prime ideal depends continuously on it. -/
theorem continuous_sequenceIndex : Continuous (sequenceIndex K) := by
  have h₁ (t : Set ℕ) : sequenceIndex K ⁻¹' ((↑) '' t) =
      ⋃ n ∈ t, PrimeSpectrum.basicOpen (unitSequence K n) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion₂, exists_prop]
    exact exists_congr fun n ↦ and_congr_right fun _ ↦ eq_comm.trans sequenceIndex_eq_coe
  have h₂ {s : Set (OnePoint ℕ)} (hs : .infty ∉ s) : (↑) '' ((↑) ⁻¹' s : Set ℕ) = s :=
    Set.image_preimage_eq_of_subset fun x hx ↦ by_contra fun h ↦
      hs (OnePoint.notMem_range_coe_iff.1 h ▸ hx)
  refine ⟨fun s hs ↦ ?_⟩
  by_cases hs' : .infty ∈ s
  · rw [← isClosed_compl_iff, ← Set.preimage_compl, ← h₂ (Set.notMem_compl_iff.2 hs'), h₁]
    exact ((OnePoint.isOpen_iff_of_mem hs').1 hs).2.finite_of_discrete.isClosed_biUnion fun n _ ↦
      (PrimeSpectrum.isClopen_basicOpen_of_mul_add _ _ (unitSequence_mul_one_sub K n)
        (add_sub_cancel _ _)).isClosed
  · rw [← h₂ hs', h₁]
    exact isOpen_biUnion fun n _ ↦ (PrimeSpectrum.basicOpen _).isOpen

end ComparisonTheorems.GeometricCanonicalBasis
