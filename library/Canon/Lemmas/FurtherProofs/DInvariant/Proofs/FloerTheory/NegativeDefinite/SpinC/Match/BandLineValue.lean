import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.SquashedLoops

/-!
# Squashed circles and their lines

When the strip between a line of a band and a parallel one is free of the centres and the other
points left out, and the second line keeps away from the paths of the centres and from the balls
that hold the bad points, the squashed first line has the value of the second.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_line_homotopy`: the homotopy of the
  strip.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.loopValue_squash_line`: the value in the
  end `M`. -/

open Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass
  FloerAnalysis.Isotopy EulerVect PoleDegree

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The homotopy between two lines of a band.** -/
theorem exists_line_homotopy {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) (y₀ y₁ : ℝ) :
    ∃ (γ ℓ : C(Circle, S)) (H : ContinuousMap.Homotopy γ ℓ),
      (∀ t, γ (Circle.exp t) = Γ (t, y₀)) ∧ (∀ t, ℓ (Circle.exp t) = Γ (t, y₁)) ∧
      ∀ (τ : unitInterval) (t : ℝ),
        H (τ, Circle.exp t) = Γ (t, (1 - (τ : ℝ)) * y₀ + τ * y₁) := by
  have he : ∀ (t y : ℝ), Γ (Complex.arg (Circle.exp t : ℂ), y) = Γ (t, y) := fun t y => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm, hΓ.periodic_int]
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) Circle.exp) :=
    IsOpenQuotientMap.id.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  let G : C(unitInterval × Circle, S) :=
    ⟨fun p => Γ (Complex.arg (p.2 : ℂ), (1 - (p.1 : ℝ)) * y₀ + (p.1 : ℝ) * y₁),
      hq.isQuotientMap.continuous_iff.2 ((hΓ.contMDiff.continuous.comp
        (f := fun p : unitInterval × ℝ => (p.2, (1 - (p.1 : ℝ)) * y₀ + (p.1 : ℝ) * y₁))
        (by fun_prop)).congr fun p => (he p.2 _).symm)⟩
  refine ⟨G.comp (SpinC.annulusRim 0), G.comp (SpinC.annulusRim 1),
    { toContinuousMap := G, map_zero_left := fun z => rfl, map_one_left := fun z => rfl },
    fun t => ?_, fun t => ?_, fun τ t => he t _⟩
  · show Γ (Complex.arg (Circle.exp t : ℂ),
      (1 - ((0 : unitInterval) : ℝ)) * y₀ + ((0 : unitInterval) : ℝ) * y₁) = _
    rw [he, Icc.coe_zero]
    ring_nf
  · show Γ (Complex.arg (Circle.exp t : ℂ),
      (1 - ((1 : unitInterval) : ℝ)) * y₀ + ((1 : unitInterval) : ℝ) * y₁) = _
    rw [he, Icc.coe_one]
    ring_nf

variable [T2Space S] {κ : Type} [Finite κ]
  {e : κ → OpenPartialHomeomorph S ℂ} (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
  (hd : Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k))
  {Zs : Set S} (hZd : ∀ p ∈ Zs, ∀ k, p ∉ closedDisc e k) {B : Set S}
  (hB : ∀ p ∈ B, (∀ k, p ∉ openDisc e k) → p ∈ Zs)

include he hd hZd hB

/-- **The value of a squashed line of the end `M`.** -/
theorem loopValue_squash_line {M : Type} [TopologicalSpace M] {ιM : S → M} {n : M → ℝ × ℂ}
    {y : S → ℝ × ℂ} {φ : singularCochain ↥Bᶜ ℚ 1}
    (hφ : singularCoboundary ℚ ↥Bᶜ ℚ 1 φ = 0)
    (hdisc : ∀ (f : C(Circle, ↥Bᶜ)) (d : C(closedBall (0 : ℂ) 1, M)),
      (∀ z, d (discRim z) = ιM (f z)) → ∀ s : closedBall (0 : ℂ) 1 → ℂ × ℂ, Continuous s →
      (∀ a, IsSpinor (n (d a)) (s a) ∧ s a ≠ 0) → ∀ m : ℤ,
      Winds (fun θ => normal (s (discRim (Circle.exp θ))) (y (f (Circle.exp θ)))) m →
      loopValue φ f = -(m : ℚ))
    {q x : κ → ℂ} (c : C(unitInterval, κ → ℂ)) (hc : ∀ τ k, ‖c τ k‖ < 1) (hc0 : c 0 = x)
    (hc1 : c 1 = q) {ρ : κ → ℝ} (hxρ : ∀ k, ‖x k‖ + ρ k ≤ 1)
    (hBx : ∀ k u, ‖u‖ ≤ 1 → (e k).symm u ∈ B → ‖u - x k‖ < ρ k)
    {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {y₀ y₁ : ℝ}
    (hstrip : ∀ t, ∀ v ∈ uIcc y₀ y₁, Γ (t, v) ∉ Zs ∧ ∀ k, Γ (t, v) ≠ (e k).symm (q k))
    (hline : ∀ t k, (∀ τ, Γ (t, y₁) ≠ (e k).symm (c τ k)) ∧
      ∀ u, ‖u - x k‖ < ρ k → ‖u‖ ≤ 1 → Γ (t, y₁) ≠ (e k).symm u)
    {d : C(closedBall (0 : ℂ) 1, M)} (hdr : ∀ θ, d (discRim (Circle.exp θ)) = ιM (Γ (θ, y₁)))
    {s : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs : Continuous s)
    (hsn : ∀ a, IsSpinor (n (d a)) (s a) ∧ s a ≠ 0) {m : ℤ}
    (hm : Winds (fun θ => normal (s (discRim (Circle.exp θ))) (y (Γ (θ, y₁)))) m)
    (g : C(Circle, ↥Bᶜ)) (hg : ∀ t, (g (Circle.exp t) : S) = squash e q (Γ (t, y₀))) :
    loopValue φ g = -(m : ℚ) := by
  obtain ⟨γ, ℓ, H, hγ, hℓ, hH⟩ := exists_line_homotopy hΓ y₀ y₁
  have hmem : ∀ τ : unitInterval, (1 - (τ : ℝ)) * y₀ + τ * y₁ ∈ uIcc y₀ y₁ := fun τ => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - τ, τ, by linarith [τ.2.2], τ.2.1, by ring, rfl⟩
  obtain ⟨ℓ₀, hℓ₀, hhom⟩ := exists_homotopic_squash he hd hZd hB c hc hc0 hc1 hxρ hBx H
    (fun p => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
      rw [show p = (p.1, Circle.exp t) from Prod.ext rfl ht.symm, hH]
      exact (hstrip t _ (hmem _)).1)
    (fun p k => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
      rw [show p = (p.1, Circle.exp t) from Prod.ext rfl ht.symm, hH]
      exact (hstrip t _ (hmem _)).2 k)
    (fun z τ k => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hℓ]
      exact (hline t k).1 τ)
    (fun z k u h₁ h₂ => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hℓ]
      exact (hline t k).2 u h₁ h₂)
    g fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hg, hγ]
  rw [loopValue_eq_of_homotopic hφ hhom]
  refine hdisc ℓ₀ d (fun z => ?_) s hs hsn m ?_
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hdr, hℓ₀, hℓ]
  · simpa only [hℓ₀, hℓ] using hm

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
