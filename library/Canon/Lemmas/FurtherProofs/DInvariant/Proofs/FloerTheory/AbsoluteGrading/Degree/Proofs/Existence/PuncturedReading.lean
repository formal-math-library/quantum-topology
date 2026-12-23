import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.Proofs.ChartDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Marking.Shift

/-!
# The reading at the rim of a chart disc

A closed surface of positive genus has a marking of the surface less a point that reads the rim of
a chart disc about it, run one way or the other, as the surface word, a quartic section with
zeros in the disc and circles off it that represent the generators and have turns `0` and `m`,
and, in genus at least two, a further circle with turns `m` that represents the product of the
first two first generators.  Then the diffeomorphisms that fix the disc act on the marking through
a multiplicative reading, and their shifts along the circles are `m` times the crossed
homomorphism of the reading.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_puncturedReading`: the reading.
-/

open Set Function Metric Topology FundamentalGroup

open FloerAnalysis FloerAnalysis.IND HeegaardFloer.CurveFamily

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut omega)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {m : ℤ}

/-- The reading on loops, at a base point equal to that of the rim. -/
private theorem exists_reading_of_plane [NeZero n] {D : EuclideanSpace ℝ (Fin 2) → S}
    (hS : Surface.IsOfType S n 0 0) (hD : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D) (hinj : Injective D)
    (hbij : ∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v))
    {rim : C(Circle, ↥({D 0}ᶜ : Set S))} (hrim : ∀ u, (rim u : S) = D (Surface.circlePlane u))
    {x₀ : ↥({D 0}ᶜ : Set S)} (hx₀ : rim 1 = x₀)
    (E : FundamentalGroup ↥({D 0}ᶜ : Set S) x₀ ≃* FreeGroup (Fin n ⊕ Fin n))
    (hrel : ∀ l : Path x₀ x₀, (∀ t, l t = rim (Circle.exp (2 * Real.pi * t))) →
      E (fromPath (Path.Homotopic.Quotient.mk l)) = Surface.surfaceRelator n)
    {σ : S → ℂ} (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ p, σ p = 0 → D '' closedBall 0 1 ∈ 𝓝 p)
    {circ : Fin n ⊕ Fin n → C(Circle, ↥({D 0}ᶜ : Set S))}
    (hoff : ∀ j t, (circ j t : S) ∉ D '' closedBall 0 1)
    (hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (circ j t : S))
    (hconn : ∀ j, IsPreconnected (range fun t => (circ j t : S))ᶜ)
    (hword : ∀ j, RepresentsLoop (E.symm (FreeGroup.of j)) (circ j))
    (hA : ∀ i, circleTurning σ (fun t => (circ (.inl i) t : S)) = 0)
    (hB : ∀ i, circleTurning σ (fun t => (circ (.inr i) t : S)) = m)
    (hjoin : ∀ i j : Fin n, (i : ℕ) = 0 → (j : ℕ) = 1 → ∃ c : C(Circle, ↥({D 0}ᶜ : Set S)),
      (∀ t, (c t : S) ∉ D '' closedBall 0 1) ∧
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun t => (c t : S)) ∧
        IsPreconnected (range fun t => (c t : S))ᶜ ∧
        RepresentsLoop (E.symm (genA i * genA j)) c ∧
        circleTurning σ (fun t => (c t : S)) = m) :
    ∃ ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer n,
      (∀ s ∈ fixedSubgroup S (D '' closedBall 0 1),
        ∀ g : C(↥({D 0}ᶜ : Set S), ↥({D 0}ᶜ : Set S)), (∀ x, (g x : S) = s x) →
          ∀ (hg : g x₀ = x₀) (w), (ρ s : Aut n) (E w) = E (mapOfEq g hg w)) ∧
      (∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ t ∈ fixedSubgroup S (D '' closedBall 0 1),
        ρ (t.trans s) = ρ s * ρ t) ∧
      ∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ j,
        loopTurns (shiftRatio s σ ∘ fun t => (circ j t : S)) =
          m * omega (windingCrossed (ρ s)) (Pi.single j 1) := by
  subst hx₀
  have hrel' : E (FundamentalGroup.circleClass rim) = Surface.surfaceRelator n :=
    hrel (FundamentalGroup.circleLoop rim) fun t => rfl
  let off : ∀ c : C(Circle, ↥({D 0}ᶜ : Set S)), (∀ t, (c t : S) ∉ D '' closedBall 0 1) →
      C(Circle, ↥((D '' closedBall 0 1)ᶜ : Set S)) := fun c h =>
    ⟨fun t => ⟨c t, h t⟩, (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  have hincl : ∀ c h, (inclDisc D).comp (off c h) = c := fun c h =>
    ContinuousMap.ext fun t => Subtype.ext rfl
  have hword' : ∀ j, RepresentsLoop (E.symm (FreeGroup.of j))
      ((inclDisc D).comp (off (circ j) (hoff j))) := fun j => by
    rw [hincl]
    exact hword j
  suffices h : ∃ ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer n,
      (∀ (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hs : EqOn s id (D '' closedBall 0 1)),
        ρ s = reading E hrel' ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩) ∧
      (∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ t ∈ fixedSubgroup S (D '' closedBall 0 1),
        ρ (t.trans s) = ρ s * ρ t) ∧
      ∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ j,
        loopTurns (shiftRatio s σ ∘ fun t => (off (circ j) (hoff j) t : S)) =
          m * omega (windingCrossed (ρ s)) (Pi.single j 1) by
    obtain ⟨ρ, hρ, hmul, hturn⟩ := h
    refine ⟨ρ, fun s hs g hgs hg w => ?_, hmul, hturn⟩
    rw [hρ s hs.2, reading_apply]
    obtain rfl : g = ⟨punctured (⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs.2⟩ :
        rimFixing (D 0) rim), (punctured _).continuous⟩ :=
      ContinuousMap.ext fun x => Subtype.ext (hgs x)
    rfl
  obtain rfl | ⟨k, rfl⟩ : n = 1 ∨ ∃ k, n = k + 2 := by
    rcases n with _ | _ | k
    exacts [absurd rfl (NeZero.ne 0), .inl rfl, .inr ⟨k, rfl⟩]
  · exact exists_reading_turns_shift_one hS hD hinj hbij hrim E hrel' hσ hzero hemb hconn hword'
      hA hB
  · obtain ⟨c, hc, hcemb, hcconn, hcword, hcturn⟩ := hjoin 0 1 rfl rfl
    exact exists_reading_turns_shift_of_join hS hD hinj hbij hrim E hrel' hσ hzero hemb hconn
      hword' hA hB (c := off c hc) hcemb hcconn (by rw [hincl]; exact hcword) hcturn

/-- **The reading at a rim.**  A marking that reads the rim of a chart disc, either way round, as
the surface word, a section with zeros in the disc and circles of the generators and of the
product of the first two with the turns `0`, `m` and `m` give a multiplicative reading of the
diffeomorphisms that fix the disc, through which they act on the marking and shift the
windings. -/
theorem exists_puncturedReading [NeZero n] (hS : Surface.IsOfType S n 0 0) {z : S} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (htgt : closedBall (chartAt ℂ z z) R ⊆ (chartAt ℂ z).target)
    {rim : C(Circle, ↥({z}ᶜ : Set S))}
    (hrim : ∀ u, (rim u : S) = (chartAt ℂ z).symm (chartAt ℂ z z + r * u)) {k : ℤ}
    (hk : k = 1 ∨ k = -1)
    (E : FundamentalGroup ↥({z}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin n ⊕ Fin n))
    (hrel : E (FundamentalGroup.circleClass rim) = Surface.surfaceRelator n ^ k)
    {σ : S → ℂ} (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ p, σ p = 0 → (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r ∈ 𝓝 p)
    {circ : Fin n ⊕ Fin n → C(Circle, ↥({z}ᶜ : Set S))}
    (hoff : ∀ j t, (circ j t : S) ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r)
    (hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (circ j t : S))
    (hconn : ∀ j, IsPreconnected (range fun t => (circ j t : S))ᶜ)
    (hword : ∀ j, RepresentsLoop (E.symm (FreeGroup.of j)) (circ j))
    (hA : ∀ i, circleTurning σ (fun t => (circ (.inl i) t : S)) = 0)
    (hB : ∀ i, circleTurning σ (fun t => (circ (.inr i) t : S)) = m)
    (hjoin : ∀ i j : Fin n, (i : ℕ) = 0 → (j : ℕ) = 1 → ∃ c : C(Circle, ↥({z}ᶜ : Set S)),
      (∀ t, (c t : S) ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r) ∧
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun t => (c t : S)) ∧
        IsPreconnected (range fun t => (c t : S))ᶜ ∧
        RepresentsLoop (E.symm (genA i * genA j)) c ∧
        circleTurning σ (fun t => (c t : S)) = m) :
    ∃ ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer n,
      (∀ s ∈ fixedSubgroup S ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r),
        ∀ g : C(↥({z}ᶜ : Set S), ↥({z}ᶜ : Set S)), (∀ x, (g x : S) = s x) →
          ∀ (hg : g (rim 1) = rim 1) (w), (ρ s : Aut n) (E w) = E (mapOfEq g hg w)) ∧
      (∀ s ∈ fixedSubgroup S ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r),
        ∀ t ∈ fixedSubgroup S ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r),
          ρ (t.trans s) = ρ s * ρ t) ∧
      ∀ s ∈ fixedSubgroup S ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r), ∀ j,
        loopTurns (shiftRatio s σ ∘ fun t => (circ j t : S)) =
          m * omega (windingCrossed (ρ s)) (Pi.single j 1) := by
  obtain rfl | rfl := hk
  · obtain ⟨D, hD, hinj, hbij, rfl, hrimD, himg⟩ := exists_chartDiscPlane z hr hrR htgt
    rw [← himg] at hzero hoff hjoin ⊢
    rw [zpow_one] at hrel
    exact exists_reading_of_plane hS hD hinj hbij (fun u => (hrim u).trans (hrimD u).symm) rfl E
      (fun l hl => (congrArg (fun q => E (fromPath (Path.Homotopic.Quotient.mk q)))
        (show l = FundamentalGroup.circleLoop rim from Path.ext (funext hl))).trans hrel)
      hσ hzero hoff hemb hconn hword hA hB hjoin
  · obtain ⟨D, hD, hinj, hbij, rfl, hrimD, himg⟩ :=
      exists_chartDiscPlane_clockwise z hr hrR htgt
    rw [← himg] at hzero hoff hjoin ⊢
    refine exists_reading_of_plane hS hD hinj hbij
      (rim := rim.comp ⟨fun t => t⁻¹, continuous_inv⟩)
      (fun u => (hrim _).trans (hrimD u).symm)
      (show rim (1 : Circle)⁻¹ = rim 1 by rw [inv_one]) E (fun l hl => ?_)
      hσ hzero hoff hemb hconn hword hA hB hjoin
    have hsymm : l = (FundamentalGroup.circleLoop rim).symm := Path.ext (funext fun t => (hl t).trans
      (congrArg rim (show (Circle.exp (2 * Real.pi * t))⁻¹ =
          Circle.exp (2 * Real.pi * (unitInterval.symm t : ℝ)) by
        rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi,
          one_div])))
    rw [hsymm, ← inv_inv (Surface.surfaceRelator n), ← zpow_neg_one (Surface.surfaceRelator n),
      ← hrel, ← map_inv]
    rfl

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
