/-
Collars of disjoint discs in the sphere.
-/
import Canon.Lemmas.Links2.Proofs.DiscSlabs.DiscCollars
import Canon.Lemmas.Links2.Proofs.DiscSlabs.LiftedDiscs
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Collars of discs in the sphere

Pairs of disjoint closed discs in the sphere miss a point, so they lie in a plane and have disjoint
collars.

## Main results

* `Published2.Links.DiscSlabs.exists_sphere_collars`: the collars.
-/

open Set Metric Topology Function

noncomputable section

namespace Published2.Links.DiscSlabs

/-- The sphere without a point is a plane. -/
theorem exists_isOpenEmbedding_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ q : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsOpenEmbedding q ∧ range q = {v}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let φ := (stereographic' 2 v).symm
  have hφ : φ.source = univ := stereographic'_target v
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨φ ∘ e, (φ.isOpenEmbedding hφ).comp e.isOpenEmbedding, ?_⟩
  rw [e.surjective.range_comp, ← image_univ, ← hφ, φ.image_source_eq_target]
  exact stereographic'_source v

/-- **Collars of discs in the sphere.** The boundary circles of pairs of disjoint closed discs in
the sphere have disjoint collars that start at the circles, avoid the open discs, and are open,
without their outer circles, in the complement of the open discs. -/
theorem exists_sphere_collars {ι : Type*} [Finite ι]
    {d : ι × Bool → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hd : ∀ p, Continuous (d p)) (hi : ∀ {p q z w}, d p z = d q w → p = q ∧ z = w) :
    ∃ c : ι × Bool → ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (∀ p, Continuous (c p)) ∧
      (∀ {p q a b}, a ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 → b ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 →
        c p a = c q b → p = q ∧ a = b) ∧
      (∀ p (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → c p (z, 0) = d p z) ∧
      (∀ p, ∀ a ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q (z : closedBall (0 : ℂ) 1),
        ‖(z : ℂ)‖ < 1 → d q z ≠ c p a) ∧
      ∀ p, ∃ W, IsOpen W ∧ c p '' (sphere 0 1 ×ˢ Ico 0 1) =
        W ∩ {x | ∀ q (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → d q z ≠ x} := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨isEmptyElim, isEmptyElim, fun {p} => isEmptyElim p, isEmptyElim, isEmptyElim,
      isEmptyElim⟩
  obtain ⟨v, hv⟩ := exists_forall_ne_of_discs hd hi
  obtain ⟨q, hq, hqr⟩ := exists_isOpenEmbedding_sphere v
  let F (p : ι × Bool) (z : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    if hz : z ∈ closedBall (0 : ℂ) 1 then d p ⟨z, hz⟩ else v
  have hF (p) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : F p z = d p ⟨z, hz⟩ := dif_pos hz
  have hoff : (⋃ p, F p '' ball 0 1)ᶜ =
      {x | ∀ p (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → d p z ≠ x} := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro h p z hz rfl
      exact h p ⟨z, mem_ball_zero_iff.2 hz, hF p z.2⟩
    · rintro h p ⟨z, hz, rfl⟩
      exact h p ⟨z, ball_subset_closedBall hz⟩ (mem_ball_zero_iff.1 hz)
        (hF p (ball_subset_closedBall hz)).symm
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := exists_disc_collars hq (f := F)
    (fun p => continuousOn_iff_continuous_domRestrict.2 ((hd p).congr fun z => (hF p z.2).symm))
    (fun p z hz => by
      rw [hqr, hF p hz]
      exact hv p _)
    fun {p p' z w} hz hw h => by
      rw [hF p hz, hF p' hw] at h
      exact ⟨(hi h).1, congrArg Subtype.val (hi h).2⟩
  refine ⟨c, h₁, h₂, fun p z hz => (h₃ p z (mem_sphere_zero_iff_norm.2 hz)).trans (hF p z.2),
    fun p a ha => hoff.subset (h₄ p ha), fun p => ?_⟩
  obtain ⟨W, hW, h⟩ := h₅ p
  exact ⟨W, hW, by rw [h, sdiff_eq, hoff]⟩

end Published2.Links.DiscSlabs
