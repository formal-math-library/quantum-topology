/-
Lemmas only: the boundary circles of an embedded pair of pants.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants

/-!
# The boundary of an embedded pair of pants

The three boundary circles of an embedded pair of pants are disjoint, in whatever order they are
given.
-/

open Set

noncomputable section

namespace FurtherTheory

/-- The three boundary circles of an embedded pair of pants are disjoint, so when they are the
three given sets, any two of these are disjoint. -/
theorem disjoint_of_pants_boundary {X : Type*} {U : Set ℂ} {P : ℂ → X}
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U) {A B C : Set X}
    (h : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4), P '' Metric.sphere 1 (1 / 4)} :
      Set (Set X)) = {A, B, C}) : Disjoint B C := by
  have key : ∀ (c : ℂ) (r : ℝ), (c = 0 ∧ (r = 3 ∨ r = 1 / 4)) ∨ (c = 1 ∧ r = 1 / 4) →
      Metric.sphere c r ⊆ U ∧ (Metric.sphere c r).Nonempty := by
    intro c r hcr
    refine ⟨fun z hz => hsub (FloerAnalysis.mem_discWithHoles_two.2 ?_),
      NormedSpace.sphere_nonempty.2 (by rcases hcr with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;> norm_num)⟩
    rw [mem_sphere_iff_norm] at hz
    have h1 := norm_sub_norm_le z 1
    have h2 := norm_sub_norm_le (1 : ℂ) z
    rw [norm_sub_rev] at h2
    rcases hcr with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hz h1 h2 <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  have hd : ∀ (c c' : ℂ) (r r' : ℝ), ((c = 0 ∧ (r = 3 ∨ r = 1 / 4)) ∨ (c = 1 ∧ r = 1 / 4)) →
      ((c' = 0 ∧ (r' = 3 ∨ r' = 1 / 4)) ∨ (c' = 1 ∧ r' = 1 / 4)) → (c, r) ≠ (c', r') →
      Disjoint (P '' Metric.sphere c r) (P '' Metric.sphere c' r') := by
    intro c c' r r' hc hc' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hinj ((key c' r' hc').1 hw) ((key c r hc).1 hz) hwz
    rw [mem_sphere_iff_norm] at hz hw
    have h1 := norm_sub_norm_le w 1
    have h2 := norm_sub_norm_le (1 : ℂ) w
    rw [norm_sub_rev] at h2
    rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact hne rfl | (norm_num at hz hw h1 h2; linarith)
  have p0 : ((0 : ℂ) = 0 ∧ ((3 : ℝ) = 3 ∨ (3 : ℝ) = 1 / 4)) ∨ ((0 : ℂ) = 1 ∧ (3 : ℝ) = 1 / 4) :=
    Or.inl ⟨rfl, Or.inl rfl⟩
  have p1 : ((0 : ℂ) = 0 ∧ ((1 / 4 : ℝ) = 3 ∨ (1 / 4 : ℝ) = 1 / 4)) ∨
      ((0 : ℂ) = 1 ∧ (1 / 4 : ℝ) = 1 / 4) := Or.inl ⟨rfl, Or.inr rfl⟩
  have p2 : ((1 : ℂ) = 0 ∧ ((1 / 4 : ℝ) = 3 ∨ (1 / 4 : ℝ) = 1 / 4)) ∨
      ((1 : ℂ) = 1 ∧ (1 / 4 : ℝ) = 1 / 4) := Or.inr ⟨rfl, rfl⟩
  have h01 := hd 0 0 3 (1 / 4) p0 p1 (by simp; norm_num)
  have h02 := hd 0 1 3 (1 / 4) p0 p2 (by simp)
  have h12 := hd 0 1 (1 / 4) (1 / 4) p1 p2 (by simp)
  have hne : ∀ {S T : Set X}, Disjoint S T → S.Nonempty → S ≠ T := fun hST hS he =>
    hS.ne_empty (disjoint_self.1 (he ▸ hST))
  have hBC : B ≠ C := fun he => by
    have h3 : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
        P '' Metric.sphere 1 (1 / 4)} : Set (Set X)).ncard = 3 := by
      rw [ncard_eq_three]
      exact ⟨_, _, _, hne h01 ((key _ _ p0).2.image P), hne h02 ((key _ _ p0).2.image P),
        hne h12 ((key _ _ p1).2.image P), rfl⟩
    rw [h, he, insert_eq_of_mem (by simp : C ∈ ({C} : Set (Set X)))] at h3
    linarith [ncard_insert_le A ({C} : Set (Set X)), ncard_singleton C]
  have hB : B ∈ ({A, B, C} : Set (Set X)) := by simp
  have hC : C ∈ ({A, B, C} : Set (Set X)) := by simp
  rw [← h] at hB hC
  simp only [mem_insert_iff, mem_singleton_iff] at hB hC
  rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl
  exacts [absurd rfl hBC, h01, h02, h01.symm, absurd rfl hBC, h12, h02.symm, h12.symm,
    absurd rfl hBC]

end FurtherTheory

end
