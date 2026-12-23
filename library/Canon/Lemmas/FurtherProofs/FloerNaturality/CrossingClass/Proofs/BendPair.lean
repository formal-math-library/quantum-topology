/-
The two circles of a bend, as a pair of circles with discs.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.BendStabilisation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.DiscPair

/-!
# The circles of a bend

The two ovals of the model of a birth meet in the origin and bound discs on the two sides of the
level.  In the chart of a bend they become a pair of circles with discs in the two sides.

## Main results

* `FurtherProofs.CrossingClass.isDiscPair_ovalLoop`: the model.
* `FurtherProofs.CrossingClass.isDiscPair_bend`: a bend.
-/

noncomputable section

open Set Metric Function Canon Canon.BirthModel FloerAnalysis.BendLevel
open scoped Manifold ContDiff

namespace FurtherProofs.CrossingClass

attribute [local instance] finrank_real_complex_fact'

/-- The ovals are smoothly embedded. -/
theorem isSmoothEmbedding_ovalLoop {σ : ℝ} {i : Fin 3} (h : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ovalLoop σ i) := by
  have hσ : σ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi : i ≠ 0 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨contMDiff_ovalLoop σ i, injective_ovalLoop hσ hi, fun u => ?_⟩
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun v : Circle => (v : ℂ)) u :=
    (contMDiff_coe_sphere (n := 1) (m := ∞) u).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (ovalDisc σ i) (u : ℂ) :=
    ((contDiff_ovalDisc σ i).contMDiff _).mdifferentiableAt (by simp)
  rw [show ovalLoop σ i = ovalDisc σ i ∘ fun v : Circle => (v : ℂ) from rfl, mfderiv_comp u h2 h1,
    mfderiv_eq_fderiv]
  refine (fderiv_ovalDisc_injective hσ hi (Circle.norm_coe u).le).comp ?_
  convert! injective_mvfderiv_subtypeVal_sphere (n := 1) u

/-- **The ovals of the model** are a pair with discs on the two sides of the level. -/
theorem isDiscPair_ovalLoop : IsDiscPair {p : Space | height 1 (-1) 0 p ≤ 0}
    {p | 0 ≤ height 1 (-1) 0 p} (ovalLoop 1 1) (ovalLoop (-1) 2) := by
  have hlev : ∀ {σ : ℝ} {i : Fin 3}, (i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) → range (ovalLoop σ i) ⊆
      {p : Space | height 1 (-1) 0 p ≤ 0} ∩ {p | 0 ≤ height 1 (-1) 0 p} := by
    rintro σ i h _ ⟨u, rfl⟩
    exact ⟨(ovalLoop_spec h u).1.le, (ovalLoop_spec h u).1.ge⟩
  have hdir : ∀ {σ : ℝ} {i : Fin 3}, (i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) →
      direction (ovalLoop σ i) (-1) i ≠ 0 ∧ ∀ j, j ≠ i → direction (ovalLoop σ i) (-1) j = 0 := by
    intro σ i h
    obtain ⟨D, hD, hDi, hDj⟩ := exists_hasDerivAt_ovalLoop h
    have : direction (ovalLoop σ i) (-1) = D := by
      rw [direction, mfderiv_eq_fderiv, hD.hasFDerivAt.fderiv]
      exact one_smul ℝ D
    exact this ▸ ⟨hDi, hDj⟩
  refine ⟨isSmoothEmbedding_ovalLoop (.inl ⟨rfl, rfl⟩),
    isSmoothEmbedding_ovalLoop (.inr ⟨rfl, rfl⟩), hlev (.inl ⟨rfl, rfl⟩), hlev (.inr ⟨rfl, rfl⟩),
    ⟨-1, -1, ?_, ?_, ?_⟩,
    ⟨fun z => ovalDisc 1 1 z, (contDiff_ovalDisc 1 1).continuous.comp continuous_subtype_val, ?_,
      fun _ _ e => congrArg (ovalDisc 1 1) e⟩,
    ⟨fun z => ovalDisc (-1) 2 z, (contDiff_ovalDisc (-1) 2).continuous.comp
      continuous_subtype_val, ?_, fun _ _ e => congrArg (ovalDisc (-1) 2) e⟩⟩
  · rw [ovalLoop_neg_one, ovalLoop_neg_one]
  · rw [inter_ovalLoop, ovalLoop_neg_one]
  · obtain ⟨h1, h1'⟩ := hdir (σ := 1) (i := 1) (.inl ⟨rfl, rfl⟩)
    obtain ⟨h2, h2'⟩ := hdir (σ := -1) (i := 2) (.inr ⟨rfl, rfl⟩)
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e1 := congrArg (fun v : Space => v 1) hab
    have e2 := congrArg (fun v : Space => v 2) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, h2' 1 (by decide),
      h1' 2 (by decide), mul_zero, add_zero, zero_add] at e1 e2
    exact ⟨(mul_eq_zero.1 e1).resolve_right h1, (mul_eq_zero.1 e2).resolve_right h2⟩
  · rintro _ ⟨z, rfl⟩
    simpa using (mul_height_ovalDisc_nonpos (.inl ⟨rfl, rfl⟩) (mem_closedBall_zero_iff.1 z.2)).1
  · rintro _ ⟨z, rfl⟩
    simpa using (mul_height_ovalDisc_nonpos (.inr ⟨rfl, rfl⟩) (mem_closedBall_zero_iff.1 z.2)).1

/-- **The circles of a bend** are a pair with discs in the two sides. -/
theorem isDiscPair_bend {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {V : Set M}
    {ψ : OpenPartialHomeomorph M Space} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : ψ.target = univ) (hV : ∀ x ∈ ψ.source, x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0) :
    IsDiscPair (closure V) Vᶜ (ψ.symm ∘ ovalLoop 1 1) (ψ.symm ∘ ovalLoop (-1) 2) := by
  have hmem : ∀ y, y ∈ ψ.target := fun y => ht ▸ mem_univ y
  have hc : Continuous ψ.symm := ψ.continuousOn_symm.comp_continuous continuous_id hmem
  have hd : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ.symm y := fun y =>
    Manifold.isLocalDiffeomorphAt_chart_symm hψ (hmem y)
  refine isDiscPair_ovalLoop.map (fun y _ => (hd y).contMDiffAt)
    (fun y _ => ((hd y).mfderivToContinuousLinearEquiv (by simp)).injective)
    (ψ.symm.injOn.mono fun y _ => hmem y) hc.continuousOn (fun y hy => ?_) (eqOn_refl _ _)
    hc.continuousOn (fun y hy => ?_) (eqOn_refl _ _)
  · rwa [Bridge.Stable.mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0)
      (fun _ => Bridge.Stable.fderiv_height_ne_zero) hV (ψ.map_target (hmem y)),
      ψ.right_inv (hmem y)]
  · rwa [mem_compl_iff, hV _ (ψ.map_target (hmem y)), ψ.right_inv (hmem y), not_lt]

end FurtherProofs.CrossingClass

end
