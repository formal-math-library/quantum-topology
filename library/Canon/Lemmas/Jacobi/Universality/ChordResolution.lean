/-
The limit of chord diagrams on the model resolutions of a singular knot.
-/
import Canon.Lemmas.Jacobi.Universality.ChordLimit
import Canon.Lemmas.Jacobi.Universality.ChordDiagram
import Canon.Lemmas.Jacobi.Universality.Model
import Canon.Lemmas.Jacobi.Universality.Namings
import Canon.Lemmas.Jacobi.Universality.Resolution
import Canon.Lemmas.Jacobi.Universality.Uniform

/-!
# Chord diagrams on the resolutions of a singular knot

On the model resolutions of a singular knot with `n` double points the jump of one chord at a
double point is one, so the alternating sums of the integrals of a diagram of `n` chords tend to
the number of its namings by the parameters of the double points.

## Main results

* `Jacobi.Universality.exists_chordResolution`
-/

open Knot Filter Set MeasureTheory
open scoped Manifold Topology Real

noncomputable section

namespace Jacobi.Universality

/-- **Chord diagrams on the model resolutions of a singular knot.** -/
theorem exists_chordResolution {n : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n) :
    ∃ (g : ℝ → (Fin n → Bool) → ℝ → Space) (η C r₀ : ℝ) (P : Finset ℝ) (a : Fin n → ℝ)
        (p : Fin n → Space), 0 < r₀ ∧
        (∀ r ∈ Ioo 0 r₀, ResolutionBounds (g r) P a p r η C) ∧
        (∀ r ∈ Ioo 0 r₀, ∃ T : (Fin n → Bool) →
          Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            K.IsPositiveResolution T ∧ ∀ ε, ∃ L, (T ε).IsotopicB L ∧ L 0 = g r ε) ∧
        ∀ D : Diagram (Fin 0) (Fin (2 * n)), D.IsLoopFree →
          Tendsto (fun r => altSum fun ε => D.knotConfigurationIntegral (g r ε)) (𝓝[>] 0)
            (𝓝 (namingCount (branchParam K) D : ℝ)) := by
  obtain ⟨e, μ, η, C, r₀, hμ, hr₀, he, hli, h⟩ := exists_model K
  set a : Fin n → ℝ := fun j => (K.branch j true).2
  set b : Fin n → ℝ := fun j => (K.branch j false).2
  set up : Fin n → Bool := fun j =>
    decide (0 < tripleProduct (deriv (K 0) (a j)) (deriv (K 0) (b j)) e)
  have h' : ∀ r ∈ Ioo 0 r₀, ResolutionBounds (pushCurve (K 0) e a μ r) (centres a b) a
      (fun j => K 0 (a j)) r η C := fun r hr =>
    ⟨isLocal_pushCurve _ _ _ _ hr.1, fun σ => ((h r hr).1 σ).1, fun σ => ((h r hr).1 σ).2.1,
      fun σ => ((h r hr).1 σ).2.2⟩
  refine ⟨fun r ε => pushCurve (K 0) e a μ r fun j => decide (ε j = up j), η, C, r₀, centres a b,
    a, fun j => K 0 (a j), hr₀, fun r hr => (h' r hr).comp_flip up, fun r hr => (h r hr).2.2.2,
    fun D hD => ?_⟩
  have hκ := Vassiliev.isSingCurve_singularLink K
  set τ : Fin n → ℝ := fun j => tripleProduct (deriv (K 0) (a j)) (deriv (K 0) (b j)) e
  have hτ : ∀ j, Manifold.spaceVolume ![deriv (K 0) (a j), deriv (K 0) (b j), e] = τ j :=
    fun j => by
      rw [Convergence.spaceVolume_eq_tripleDet]
      simp only [τ, Vassiliev.tripleProduct_eq, Convergence.tripleDet]
      ring
  have hτ0 : ∀ j, τ j ≠ 0 := fun j => Vassiliev.tripleProduct_ne_zero_of_linearIndependent (hli j)
  have hpos : ∀ x y : Fin n × Bool, x ≠ y →
      circleDist (endParam a b x) (endParam a b y) ≠ 0 := fun x y hxy =>
    (circleDist_endParam_pos hxy).ne'
  have hone : ∀ x : Fin 1, x = 0 := fun x => Subsingleton.elim _ _
  have hzero : ∀ (u : ℝ) (q : Fin 1 × ℝ), SameParam ((0 : Fin 1), u) q → circleDist u q.2 = 0 := by
    rintro u q ⟨-, m, hm⟩
    rw [show u = q.2 + m * (2 * π) by linarith, circleDist_add_turns]
    simp [circleDist]
  have hself : ∀ j β, SameParam (K.branch j β) (K.branch j β) := fun j β => ⟨rfl, 0, by simp⟩
  have hab : ∀ j, K 0 (a j) = K 0 (b j) := fun j => by
    have h2 := (K.eq_iff (K.branch j true) (K.branch j false)).2
      (Or.inr ⟨j, true, hself j true, hself j false⟩)
    rwa [hone (K.branch j true).1, hone (K.branch j false).1] at h2
  have honly : ∀ j v, K 0 v = K 0 (a j) → circleDist v (a j) = 0 ∨ circleDist v (b j) = 0 := by
    intro j v hv
    have hv' : K ((0 : Fin 1), v).1 ((0 : Fin 1), v).2 =
        K (K.branch j true).1 (K.branch j true).2 := by rwa [hone (K.branch j true).1]
    rcases (K.eq_iff ((0 : Fin 1), v) (K.branch j true)).1 hv' with h2 | ⟨j', β, h2, h3⟩
    · exact Or.inl (hzero v _ h2)
    · obtain ⟨rfl, hβ⟩ := K.branch_injective _ _ _ _ h3
      obtain rfl : β = false := by revert hβ; cases β <;> simp
      exact Or.inr (hzero v _ h2)
  have H := fun j => exists_chord_limit hκ.1 hκ.periodic e a b hμ j (hab j)
    (by rw [hτ]; exact hτ0 j) (honly j) (fun l => hpos (l, true) (j, false) (by simp))
    (fun l hl => ⟨hpos (l, true) (j, true) (by simp [hl]),
      hpos (l, false) (j, false) (by simp [hl])⟩)
    hr₀ fun r hr σ => ((h r hr).1 σ).1
  choose η₁ hη₁ H using H
  obtain ⟨η₂, hη₂, hle⟩ := Model.exists_pos_le hη₁
  have H' := fun j σ δ (hδ : δ ∈ Ioc 0 η₂) => H j δ ⟨hδ.1, hδ.2.trans (hle j)⟩ σ
  have hjump : ∀ j, (if up j then (1 : ℝ) else -1) * Real.sign (τ j) / 2 -
      (if !up j then (1 : ℝ) else -1) * Real.sign (τ j) / 2 = 1 := fun j => by
    rcases lt_or_gt_of_ne (hτ0 j) with hj | hj
    · rw [show up j = false from decide_eq_false (not_lt.2 hj.le), Real.sign_of_neg hj]
      norm_num
    · rw [show up j = true from decide_eq_true hj, Real.sign_of_pos hj]
      norm_num
  rw [← namingCount_endParam]
  refine tendsto_altSum_chordDiagram (uniformBounds fun v => v.elim0) hr₀ h'
    (fun _ _ hxy => circleDist_endParam_pos hxy) hη₂
    (S := fun j β => (if β then 1 else -1) * Real.sign (τ j) / 2) (fun j σ δ hδ => ?_)
    (fun j σ δ hδ => ?_) (fun j σ δ hδ => ?_) hjump
  · have h1 := (H' j σ δ hδ).1
    simp only [hτ, Set.inter_comm (Ico (0 : ℝ) (2 * π))] at h1
    exact h1
  · obtain ⟨M, hM⟩ := (H' j σ δ hδ).2.2.2
    refine ⟨M, ?_⟩
    filter_upwards [(H' j σ δ hδ).2.2.1, hM] with r h1 h2
    simp only [Set.inter_comm (Ico (0 : ℝ) (2 * π))] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := (H' j σ δ hδ).2.1
    simp only [Set.inter_comm (Ico (0 : ℝ) (2 * π))] at h1
    exact h1

end Jacobi.Universality
