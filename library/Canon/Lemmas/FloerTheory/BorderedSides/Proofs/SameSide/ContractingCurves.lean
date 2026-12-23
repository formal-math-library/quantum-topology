/-
Curves that contract in a part of an exact placement.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopConjugation

/-!
# Contracting curves

When cocycles with potentials on a family of sets extend over a part, a curve that contracts in
the part is killed by the family: the disc carries values from its centre to the curve.  A loop
keeps, up to conjugation by the potential at its base point, its value in the part.

## Main results

* `FloerTheory.BorderedSides.ExtendsKilled.isKilledBy`: contracting curves are killed.
* `FloerTheory.BorderedSides.holonomy_of_gauge`: the values of loops seen in the part.
-/

open Set Filter Topology Metric FloerAnalysis IsLocalCocycle
open scoped unitInterval

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {X : Type} {Y : Type*} {κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  {S : Set Y} {A : κ → Set X}

/-- **Contracting curves are killed.** -/
theorem ExtendsKilled.isKilledBy (h : ExtendsKilled f S A) {c : Circle → X}
    (hc : Topology.IsEmbedding c) (F : C(closedBall (0 : ℂ) 1, Y)) (hF : range F ⊆ S)
    (hFc : ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = f (c u)) :
    IsKilledBy A (range c) := by
  intro G _ φ hφ hA
  obtain ⟨hfS, hext⟩ := h
  obtain ⟨ψ, u, hψ, hu⟩ := hext G φ hφ hA
  have hmem : ∀ q : Circle × I, ((q.2 : ℝ) : ℂ) * (q.1 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg q.2.2.1]
    exact q.2.2.2
  let K : Circle × I → S := fun q => ⟨F ⟨_, hmem q⟩, hF (mem_range_self _)⟩
  have hK : Continuous K := by fun_prop
  choose μ hμ hμ0 using fun p : Circle =>
    hψ.exists_follows (γ := fun r => K (p, r)) (by fun_prop) (1 : G)
  have hrow : Follows ψ (fun p => K (p, 0)) fun p => μ p 0 := fun p => by
    refine Eventually.of_forall fun p' => ?_
    have he : K (p, 0) = K (p', 0) := by simp [K]
    simp [hμ0, he, hψ.self]
  have := locallyConnectedSpace_unitInterval
  have hall := hψ.follows_prod_of_row (F := K) (ν := fun q => μ q.1 q.2) hK hμ (s₀ := 0) hrow
  have hend : Follows ψ (fun p => (⟨f (c p), hfS _⟩ : S)) fun p => μ p 1 := by
    have he : ∀ p, K (p, 1) = ⟨f (c p), hfS _⟩ := fun p =>
      Subtype.ext (hFc _ p (by simp))
    simpa [Function.comp_def, he] using
      hall.comp (f := fun p : Circle => (p, (1 : I))) (by fun_prop)
  refine killed_range hc (ν := fun p => u (c p) * μ p 1) fun p => ?_
  filter_upwards [hend p, (hc.continuous.tendsto p).eventually (hu (c p))] with p' hp hp'
  simp only [smul_eq_mul] at hp ⊢
  rw [hp, hp']
  group

/-- The value of a loop for a cocycle is, up to the potential at its base point, that of its
image for the extension. -/
theorem holonomy_of_gauge {G : Type*} [Group G] {ψ : S → S → G} (hψ : IsLocalCocycle ψ)
    {φ : X → X → G} (hφ : IsLocalCocycle φ) (hf : Continuous f) (hfS : ∀ x, f x ∈ S) {u : X → G}
    (hu : ∀ x, ∀ᶠ y in 𝓝 x, ψ ⟨f x, hfS x⟩ ⟨f y, hfS y⟩ = (u x)⁻¹ * φ x y * u y) {x : X}
    (c : Path x x) :
    hψ.holonomy ⟨f x, hfS x⟩ (Path.Homotopic.Quotient.mk (c.map (hf.subtype_mk hfS))) =
      (u x)⁻¹ * hφ.holonomy x (Path.Homotopic.Quotient.mk c) * u x :=
  hψ.holonomy_map'_of_gauge hφ (hf.subtype_mk hfS).continuousOn fun t => hu (c t)

end FloerTheory.BorderedSides

end
