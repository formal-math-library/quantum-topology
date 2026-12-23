/-
The dimensions of chains of trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Chain

/-!
# Gradings

Let the dimensions of the trajectories over a closed three-manifold with a perturbation be given by
their charges and their limits, and let no trajectory but the constant ones have dimension zero.
Then the charge of a chain of trajectories and bubbles gives its dimension, the sum of those of the
trajectories and of eight for each bubble.  A chain of dimension zero is calm, and a chain of
dimension one consists of one trajectory.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.IsGrading c`: the numbers `c s s'` and the charges give
  the dimensions of the trajectories from `s` to `s'`.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.IsChain.exists_nat`: the dimension of a chain.
* `FurtherProofs.InstantonKnot.SliceDatum.IsChain.isCalmBetween`: chains of dimension zero.
* `FurtherProofs.InstantonKnot.SliceDatum.IsChain.exists_trajectory`: chains of dimension one.
-/

open scoped Manifold Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : SliceDatum J} {ι : Type*}

variable (N) in
/-- A bounded trajectory from `s` to `s'` has the dimension `8 q + c s s'`, where `q` is its charge.
The dimension is not negative, and it is zero for constant trajectories only.  If `s` and `s'` are
equal, it is a multiple of eight. -/
structure IsGrading (c : N.CriticalClass → N.CriticalClass → ℝ) : Prop where
  add (s t u : N.CriticalClass) : c s t + c t u = c s u
  exists_nat {B : ℝ × N.Slice → FormSpace} {s s' : N.CriticalClass} :
    N.term.IsSolutionOn univ B → (∃ C, ∀ p, ‖B p‖ ≤ C) →
    B ∈ N.cylinder.between (fun _ => s) (fun _ => s') →
    Integrable (N.bundle.cylinder.chargeDensity B) N.frame.cylinder.volume →
      ∃ d : ℕ, 8 * N.bundle.cylinder.charge B + c s s' = d ∧
        (d = 0 → s = s' ∧ N.bundle.cylinder.charge B = 0) ∧ (s = s' → 8 ∣ d)

variable {c : N.CriticalClass → N.CriticalClass → ℝ} (hc : N.IsGrading c) {l : Filter ι}
  {A : ι → ℝ × N.Slice → FormSpace} {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
include hc

/-- **The dimension of a chain.** -/
theorem IsChain.exists_nat (h : N.IsChain l A b s' a s q) : ∃ d : ℕ, 8 * q + c s s' = d := by
  induction h with
  | calm h =>
    refine ⟨0, ?_⟩
    have h1 := hc.add s' s' s'
    push_cast
    linarith
  | @step _ _ _ s u _ k _ _ _ hB _ _ ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he, -⟩ :=
      hc.exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
    refine ⟨e + 8 * k + d, ?_⟩
    push_cast
    linarith [hc.add s u s']

/-- **The first trajectory of a chain** has a positive dimension, or there is a bubble. -/
private theorem one_le {T : ι → ℝ} {u : N.CriticalClass} {B : ℝ × N.Slice → FormSpace} {k : ℕ}
    (hB : N.IsTrajectoryLimit l A T s u B k) (hk : k = 0 → s = u → 0 < N.bundle.cylinder.charge B) :
    ∃ d : ℕ, 8 * N.bundle.cylinder.charge B + c s u = d ∧ 1 ≤ d + k := by
  obtain ⟨d, hd, h0, -⟩ :=
    hc.exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
  refine ⟨d, hd, Nat.one_le_iff_ne_zero.2 fun h => ?_⟩
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
  exact (hk rfl (h0 rfl).1).ne' (h0 rfl).2

/-- **Chains of dimension zero** are calm. -/
theorem IsChain.isCalmBetween (h : N.IsChain l A b s' a s q) (h0 : 8 * q + c s s' = 0) :
    s = s' ∧ N.IsCalmBetween l A a b s := by
  cases h with
  | calm h => exact ⟨rfl, h⟩
  | @step _ t T _ u B k q h hT hB hk h' =>
    obtain ⟨d, hd⟩ := h'.exists_nat hc
    obtain ⟨e, he, h1⟩ := one_le hc hB hk
    have h2 : ((e + 8 * k + d : ℕ) : ℝ) = 0 := by
      push_cast
      linarith [hc.add s u s']
    rw [Nat.cast_eq_zero] at h2
    omega

/-- **Chains of dimension one** consist of one trajectory. -/
theorem IsChain.exists_trajectory (h : N.IsChain l A b s' a s q) (h1 : 8 * q + c s s' = 1) :
    s ≠ s' ∧ ∃ (t T : ι → ℝ) (B : ℝ × N.Slice → FormSpace), Tendsto T l atTop ∧
      N.IsCalmBetween l A a (fun n => t n - T n) s ∧
      N.IsTrajectoryLimit l (fun n => A n ∘ translate N.Slice (t n)) T s s' B 0 ∧
      N.IsCalmBetween l A (fun n => t n + T n) b s' := by
  cases h with
  | calm h =>
    have h2 := hc.add s s s
    linarith
  | @step _ t T _ u B k q h hT hB hk h' =>
    obtain ⟨d, hd⟩ := h'.exists_nat hc
    obtain ⟨e, he, h2⟩ := one_le hc hB hk
    have h3 : ((e + 8 * k + d : ℕ) : ℝ) = 1 := by
      push_cast
      linarith [hc.add s u s']
    rw [Nat.cast_eq_one] at h3
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ d = 0 := by omega
    obtain ⟨rfl, h4⟩ := h'.isCalmBetween hc (by simpa using hd)
    refine ⟨fun hs => ?_, t, T, B, hT, h, hB, h4⟩
    obtain ⟨d, hd, -, h5⟩ :=
      hc.exists_nat hB.isSolutionOn hB.exists_norm_le hB.mem_between hB.integrable
    have h6 := h5 hs
    have h7 : (d : ℝ) = e := by linarith
    rw [Nat.cast_inj] at h7
    omega

end FurtherProofs.InstantonKnot.SliceDatum
