/-
The numbers of solutions on slices and bordisms over orbifolds have degrees modulo two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Differential
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitParities

/-!
# Degrees of the numbers of solutions over orbifolds

The parity of the linearised equation on an orbifold with ends is the sum of the degrees of the
limits and of a constant.  So the differential of the chains of a slice changes the degree, and the
map of a bordism has a degree.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_hasParity_sum`: parities.
* `FurtherProofs.Orbifold.Bordism.IsCount.exists_degree`: **the map of a bordism**.
-/

open scoped Manifold ContDiff
open Set Function Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} (W : F.Ends N ε)

/-- **The parity of the linearised equation** is the sum of the degrees of the limits and of a
constant. -/
theorem exists_hasParity_sum (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    {d : ∀ k, (N k).CriticalClass → ZMod 2} (hd : ∀ k, (N k).cylinder.HasParity
      ((N k).family Unit) fun x => d k (x (.inl 0)) + d k (x (.inr 0))) :
    ∃ c, W.HasParity P fun x => c + ∑ k, d k (x k) := by
  classical
  obtain ⟨a, ha⟩ := exists_hasParity W hN hP.isAdapted hP.isStraight
  suffices h : ∃ c, ∀ x, a x = c + ∑ k, d k (x k) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, (funext hc : a = _) ▸ ha⟩
  by_cases hx : Nonempty (∀ k, (N k).CriticalClass)
  · obtain ⟨x₀⟩ := hx
    have h1 (x : ∀ k, (N k).CriticalClass) (k : κ) (t : (N k).CriticalClass) :
        a (update x k t) + a x = d k (x k) + d k t := by
      choose B hB using fun j => Quotient.exists_rep (x j)
      obtain ⟨C, rfl⟩ := Quotient.exists_rep t
      obtain rfl : (fun j => ⟦B j⟧) = x := funext hB
      refine (congrArg (fun y => a y + _) (funext fun j => ?_)).trans
        (parity_update_add hP hN (hP.isStraight 0) ha hd B k C)
      exact (apply_update (fun j B => (⟦B⟧ : (N j).CriticalClass)) B k C j).symm
    refine ⟨a x₀ + ∑ k, d k (x₀ k), fun x => ?_⟩
    have h2 (s : Finset κ) : a (s.piecewise x x₀) = a x₀ + ∑ k ∈ s, (d k (x₀ k) + d k (x k)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        have h3 := h1 (s.piecewise x x₀) k (x k)
        rw [Finset.piecewise_eq_of_notMem _ _ _ hk] at h3
        rw [Finset.piecewise_insert, Finset.sum_insert hk, add_left_comm, ← ih, ← h3, add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
    have h3 := h2 Finset.univ
    rwa [Finset.piecewise_univ, Finset.sum_add_distrib, ← add_assoc] at h3
  · exact ⟨0, fun x => (hx ⟨x⟩).elim⟩

end QuaternionBundle.Ends

namespace Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X : Bordism N N'} {r : ι → ℕ} {r' : κ → ℕ} {c : Entries N N'}

/-- **The map of a bordism has a degree.** -/
theorem IsCount.exists_degree (h : IsCount X r r' c) :
    ∃ s : ZMod 2, ∀ x y, c x y ≠ 0 → ∑ k, degrees y k = ∑ i, degrees x i + s := by
  obtain ⟨-, -, m, P, o, -, -, hP, -, rfl⟩ := h
  have hN (e : ι ⊕ κ) : (slice N N' e).term.IsRegular := (Sum.elim N N' e).isRegular
  obtain ⟨s, hs⟩ := m.ends.exists_hasParity_sum hP.isCylindrical hN
    fun e => (Sum.elim N N' e).hasParity_cylinder
  refine ⟨s, fun x y hxy => ?_⟩
  have h1 := hs.eq_of_number_ne_zero (fun z hz => hz.1) hxy
  rw [finrank_zero_of_subsingleton, add_zero, Nat.cast_zero] at h1
  replace h1 : s + (∑ i, degrees x i + ∑ k, degrees y k) = 0 :=
    (congrArg (s + ·) (Fintype.sum_sum_type _)).symm.trans h1
  linear_combination h1 - CharTwo.add_self_eq_zero (∑ i, degrees x i + s)

end Bordism

end FurtherProofs.Orbifold
