import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.Proofs.DiscSurjective

/-!
# The shift from a rim marking

A closed surface of positive genus has a quartic section with zeros inside a disc, a marking of the
surface less the centre that reads the rim of the disc as the surface word, and embedded circles off
the disc that do not separate, represent the generators and have turns `0` and `m`. In genus at
least two one diffeomorphism that fixes the disc moves a first generator into the span of the first
generators, to a word with the value `2` of `θ`, and its circle to one with turns `m`. Then the
reading of the diffeomorphisms that fix the disc is multiplicative and the shift of each of them
along the circles of the generators is `m` times the crossed homomorphism `k'` of its reading.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_reading_turns_shift`: the theorem.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_reading_turns_shift_one`: genus one,
  where no moved circle is needed. -/

open Set Function Metric Topology FundamentalGroup

open FloerAnalysis FloerAnalysis.IND HeegaardFloer.CurveFamily

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut cl omega)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {D : EuclideanSpace ℝ (Fin 2) → S} {n : ℕ} {m : ℤ}

/-- **The reading and the shift.** -/
theorem exists_reading_turns_shift (hS : Surface.IsOfType S (n + 2) 0 0)
    (hD : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D) (hinj : Injective D)
    (hbij : ∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v))
    {rim : C(Circle, ↥({D 0}ᶜ : Set S))} (hrim : ∀ u, (rim u : S) = D (Surface.circlePlane u))
    (E : FundamentalGroup ↥({D 0}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)))
    (hrel : E (FundamentalGroup.circleClass rim) = Surface.surfaceRelator (n + 2))
    {σ : S → ℂ} (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ p, σ p = 0 → D '' closedBall 0 1 ∈ 𝓝 p)
    {circ : Fin (n + 2) ⊕ Fin (n + 2) → C(Circle, ↥((D '' closedBall 0 1)ᶜ : Set S))}
    (hemb : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (circ a t : S))
    (hconn : ∀ a, IsPreconnected (range fun t => (circ a t : S))ᶜ)
    (hword : ∀ a, RepresentsLoop (E.symm (FreeGroup.of a)) ((inclDisc D).comp (circ a)))
    (hA : ∀ i, circleTurning σ (fun t => (circ (.inl i) t : S)) = 0)
    (hB : ∀ i, circleTurning σ (fun t => (circ (.inr i) t : S)) = m)
    {s₁ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hs₁ : EqOn s₁ id (D '' closedBall 0 1)) {i₁ : Fin (n + 2)}
    (hL : ∀ i, cl ((reading E hrel ⟨s₁.toHomeomorph, mem_rimFixing_of_eqOn hrim hs₁⟩ : Aut (n + 2))
      (genA i₁)) (.inr i) = 0)
    (hθ : turnForm ((reading E hrel ⟨s₁.toHomeomorph, mem_rimFixing_of_eqOn hrim hs₁⟩ :
      Aut (n + 2)) (genA i₁)) = 2)
    (hside : circleTurning σ (fun t => s₁ (circ (.inl i₁) t : S)) = m) :
    ∃ ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer (n + 2),
      (∀ (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hs : EqOn s id (D '' closedBall 0 1)),
        ρ s = reading E hrel ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩) ∧
      (∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ t ∈ fixedSubgroup S (D '' closedBall 0 1),
        ρ (t.trans s) = ρ s * ρ t) ∧
      ∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ a,
        loopTurns (shiftRatio s σ ∘ fun t => (circ a t : S)) =
          m * omega (windingCrossed (ρ s)) (Pi.single a 1) := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have hoD := isOpenEmbedding_discPlane hD hinj hbij
  obtain ⟨x₀, E', ρ, hiff, hρ, hmove, hmul, hsymm⟩ :=
    exists_discReading hS hD hinj hbij hrim E hrel
  have hW : IsClosed (D '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed
  have hs₁' : s₁ ∈ fixedSubgroup S (D '' closedBall 0 1) :=
    mem_fixedSubgroup_of_eqOn (p := D 0) (Filter.mem_of_superset
      (hoD.isOpenMap.image_mem_nhds (ball_mem_nhds 0 one_pos))
      (image_mono ball_subset_closedBall)) hs₁
  refine ⟨ρ, hρ, hmul, fun s hs a => loopTurns_shiftRatio_eq (E := E') (ρ := ρ) hσ hW hzero
    ⟨_, mem_image_of_mem D (mem_closedBall_self zero_le_one)⟩
    (fun a => ⟨hemb a, hconn a, (hiff _ _).2 (hword a)⟩) hA hB hmove hmul hsymm
    (fun x => ?_) hs₁' (i₁ := i₁) (fun i => ?_) ?_ hside hs a⟩
  · obtain ⟨t, ht, htm, k, hk⟩ :=
      exists_reading_eq_mul_zpow (Nat.succ_pos _) hS hD hinj hbij hrim E hrel x
    exact ⟨t, htm, k, (hρ t ht).trans hk⟩
  · rw [hρ s₁ hs₁]
    exact hL i
  · rw [hρ s₁ hs₁]
    exact hθ

/-- **The reading and the shift**, in genus one. -/
theorem exists_reading_turns_shift_one (hS : Surface.IsOfType S 1 0 0)
    (hD : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D) (hinj : Injective D)
    (hbij : ∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v))
    {rim : C(Circle, ↥({D 0}ᶜ : Set S))} (hrim : ∀ u, (rim u : S) = D (Surface.circlePlane u))
    (E : FundamentalGroup ↥({D 0}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin 1 ⊕ Fin 1))
    (hrel : E (FundamentalGroup.circleClass rim) = Surface.surfaceRelator 1)
    {σ : S → ℂ} (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ p, σ p = 0 → D '' closedBall 0 1 ∈ 𝓝 p)
    {circ : Fin 1 ⊕ Fin 1 → C(Circle, ↥((D '' closedBall 0 1)ᶜ : Set S))}
    (hemb : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (circ a t : S))
    (hconn : ∀ a, IsPreconnected (range fun t => (circ a t : S))ᶜ)
    (hword : ∀ a, RepresentsLoop (E.symm (FreeGroup.of a)) ((inclDisc D).comp (circ a)))
    (hA : ∀ i, circleTurning σ (fun t => (circ (.inl i) t : S)) = 0)
    (hB : ∀ i, circleTurning σ (fun t => (circ (.inr i) t : S)) = m) :
    ∃ ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer 1,
      (∀ (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hs : EqOn s id (D '' closedBall 0 1)),
        ρ s = reading E hrel ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩) ∧
      (∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ t ∈ fixedSubgroup S (D '' closedBall 0 1),
        ρ (t.trans s) = ρ s * ρ t) ∧
      ∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ a,
        loopTurns (shiftRatio s σ ∘ fun t => (circ a t : S)) =
          m * omega (windingCrossed (ρ s)) (Pi.single a 1) := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have hoD := isOpenEmbedding_discPlane hD hinj hbij
  obtain ⟨x₀, E', ρ, hiff, hρ, hmove, hmul, hsymm⟩ :=
    exists_discReading hS hD hinj hbij hrim E hrel
  have hW : IsClosed (D '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed
  refine ⟨ρ, hρ, hmul, fun s hs a => loopTurns_shiftRatio_eq_one (E := E') (ρ := ρ) hσ hW hzero
    ⟨_, mem_image_of_mem D (mem_closedBall_self zero_le_one)⟩
    (fun a => ⟨hemb a, hconn a, (hiff _ _).2 (hword a)⟩) hA hB hmove hmul hsymm (fun x => ?_)
    hs a⟩
  obtain ⟨t, ht, htm, k, hk⟩ := exists_reading_eq_mul_zpow one_pos hS hD hinj hbij hrim E hrel x
  exact ⟨t, htm, k, (hρ t ht).trans hk⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
