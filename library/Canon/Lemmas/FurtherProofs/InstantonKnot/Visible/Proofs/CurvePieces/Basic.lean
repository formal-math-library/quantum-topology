/-
First lemmas: closed curves made of pieces.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LocalCurves

/-!
# Closed curves made of pieces: first lemmas

## Main results

* `FurtherProofs.InstantonKnot.IsCircles.exists_image`
* `FurtherProofs.InstantonKnot.IsCircles.union`
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] {w w' : Set N} {n n' : ℕ}
  {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {c' : Fin n' → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

theorem continuous_circle (c : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) :
    Continuous fun t : ℝ => c (Circle.exp (2 * Real.pi * t)) :=
  c.contMDiff.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

theorem periodic_circle (c : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) :
    Periodic (fun t : ℝ => c (Circle.exp (2 * Real.pi * t))) 1 := fun t =>
  congrArg c (by rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])

theorem IsCircles.mem (hc : IsCircles w c) (k : Fin n) (z : Circle) : c k z ∈ w :=
  hc.eq_iUnion ▸ mem_iUnion.2 ⟨k, z, rfl⟩

/-- Disjoint closed curves are one closed curve. -/
theorem IsCircles.union (hc : IsCircles w c) (hc' : IsCircles w' c') (h : Disjoint w w') :
    IsCircles (w ∪ w') (Fin.append c c') := by
  have h1 : ∀ k l, Disjoint (range (c k)) (range (c' l)) := fun k l => h.mono
    (range_subset_iff.2 (hc.mem k)) (range_subset_iff.2 (hc'.mem l))
  let P (c : C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) : Prop := IsEmbedding c ∧
    ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ) ≠ 0
  have hP : ∀ k, P (Fin.append c c' k) := fun k => by
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      exact ⟨hc.isEmbedding k, hc.mfderiv_ne_zero k⟩
    | right k =>
      rw [Fin.append_right]
      exact ⟨hc'.isEmbedding k, hc'.mfderiv_ne_zero k⟩
  refine ⟨fun k => (hP k).1, fun k l => ?_, ?_, fun k => (hP k).2⟩
  · induction k using Fin.addCases <;> induction l using Fin.addCases <;> intro hkl <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hc.pairwise_disjoint fun h => hkl (by rw [h])
    · exact h1 _ _
    · exact (h1 _ _).symm
    · exact hc'.pairwise_disjoint fun h => hkl (by rw [h])
  · ext x
    rw [mem_iUnion, (finSumFinEquiv (m := n) (n := n')).surjective.exists, Sum.exists, mem_union,
      hc.eq_iUnion, hc'.eq_iUnion]
    simp

/-- A local diffeomorphism, injective on a closed curve, takes it to a closed curve. -/
theorem IsCircles.exists_image [T2Space N'] (hc : IsCircles w c) {φ : N → N'}
    (hφ : ∀ x ∈ w, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hi : InjOn φ w) :
    ∃ c' : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N'⟯, (∀ k z, c' k z = φ (c k z)) ∧
      IsCircles (φ '' w) c' := by
  refine ⟨fun k => ⟨fun z => φ (c k z), fun z => (hφ _ (hc.mem k z)).contMDiffAt.comp z
    (c k).contMDiff.contMDiffAt⟩, fun _ _ => rfl, fun k => ?_, fun k l hkl => ?_, ?_, fun k t => ?_⟩
  · have h1 : Continuous fun z => φ (c k z) := continuous_iff_continuousAt.2 fun z =>
      (hφ _ (hc.mem k z)).contMDiffAt.continuousAt.comp (c k).contMDiff.continuous.continuousAt
    exact (h1.isClosedEmbedding fun z z' h => (hc.isEmbedding k).injective
      (hi (hc.mem k z) (hc.mem k z') h)).isEmbedding
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    exact disjoint_left.1 (hc.pairwise_disjoint hkl) ⟨z, rfl⟩
      ⟨z', hi (hc.mem l z') (hc.mem k z) h⟩
  · conv_lhs => rw [hc.eq_iUnion, image_iUnion]
    exact iUnion_congr fun k => (range_comp φ (c k)).symm
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c k (Circle.exp s)) t :=
      ((c k).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t
    have h2 := hφ _ (hc.mem k (Circle.exp t))
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (φ ∘ fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ) ≠ 0
    rw [mfderiv_comp t (h2.mdifferentiableAt (by simp)) h1]
    exact fun h => hc.mfderiv_ne_zero k t ((h2.mfderivToContinuousLinearEquiv (by simp)).injective
      (Eq.trans h (ContinuousLinearEquiv.map_zero _).symm))

end FurtherProofs.InstantonKnot

end
