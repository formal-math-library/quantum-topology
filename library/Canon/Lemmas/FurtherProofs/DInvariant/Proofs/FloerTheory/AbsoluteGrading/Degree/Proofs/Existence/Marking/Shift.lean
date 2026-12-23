import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.Proofs.DiscShift

/-!
# The shift from a join circle

In genus at least two an element of the stabiliser of the surface word carries the first generator
of the first handle to its product with that of the second.  A diffeomorphism that reads as it, up
to a power of the conjugation by the word, carries the first circle to a circle of the product, so
with the turns of any embedded circle of the product that does not separate.  Hence such a circle
with turns `m` gives the shift of the windings as `m` times the crossed homomorphism.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_apply_genA_eq_mul`: the element.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_reading_turns_shift_of_join`: **the
  shift**. -/

open Set Function Metric Topology FundamentalGroup

open FloerAnalysis FloerAnalysis.IND HeegaardFloer.CurveFamily

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel (alpha beta gamma alpha_beta_gen
  joinWord)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- An element of the stabiliser carries the first generator of the first handle to its product
with that of the second. -/
theorem exists_apply_genA_eq_mul (n : ℕ) : ∃ x : wordStabilizer (n + 2),
    (x : Aut (n + 2)) (genA 0) = genA 0 * genA 1 := by
  set r : wordStabilizer (n + 2) := alpha 0 * ((beta 0)⁻¹ * alpha 0)
  set R : wordStabilizer (n + 2) :=
    gamma (0 : Fin (n + 1)) * (beta (0 : Fin (n + 1)).castSucc * gamma 0)
  obtain ⟨aA, aB, bA, bB⟩ := alpha_beta_gen (g := n + 2) 0 0
  obtain ⟨aA', -, bA', -⟩ := alpha_beta_gen (g := n + 2) 0 1
  rw [if_pos rfl] at aB bA
  rw [if_neg (by simp)] at bA'
  set b : Aut (n + 2) := (beta (0 : Fin (n + 2)) : Aut (n + 2))
  set a : Aut (n + 2) := (alpha (0 : Fin (n + 2)) : Aut (n + 2))
  have hbi : b⁻¹ (genA 0) = genA 0 * (genB 0)⁻¹ := b.injective (by
    rw [MulAut.apply_inv_self, map_mul, map_inv, bA, bB, mul_inv_cancel_right])
  have hbiB : b⁻¹ (genB 0) = genB 0 := b.injective (by rw [MulAut.apply_inv_self, bB])
  have hbi' : b⁻¹ (genA 1) = genA 1 := b.injective (by rw [MulAut.apply_inv_self, bA'])
  have hr : ∀ y, (r : Aut (n + 2)) y = a (b⁻¹ (a y)) := fun y => rfl
  have hrA : (r : Aut (n + 2)) (genA 0) = (genB 0)⁻¹ := by
    rw [hr, aA, hbi, map_mul, map_inv, aA, aB, mul_inv_rev, mul_inv_cancel_left]
  have hrB : (r : Aut (n + 2)) (genB 0) = genB 0 * genA 0 * (genB 0)⁻¹ := by
    rw [hr, aB, map_mul, hbi, hbiB, ← mul_assoc, map_mul, map_mul, map_inv, aA, aB]
    group
  have hrA' : (r : Aut (n + 2)) (genA 1) = genA 1 := by rw [hr, aA', hbi', aA']
  have hJ : (r : Aut (n + 2)) ((r : Aut (n + 2)) (genA 0 * genA 1)) =
      joinWord (0 : Fin (n + 1)) := by
    rw [map_mul, hrA, hrA', map_mul, map_inv, hrB, hrA', joinWord]
    simp [mul_assoc]
  refine ⟨r⁻¹ * (r⁻¹ * (R⁻¹ * r)), ?_⟩
  apply (r : Aut (n + 2)).injective
  apply (r : Aut (n + 2)).injective
  rw [hJ]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply, MulAut.apply_inv_self, hrA]
  refine (R : Aut (n + 2)).injective ?_
  rw [MulAut.apply_inv_self, gamma_beta_gamma_joinWord, Fin.castSucc_zero]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {D : EuclideanSpace ℝ (Fin 2) → S} {n : ℕ} {m : ℤ}

/-- **The reading and the shift, from a join circle.** -/
theorem exists_reading_turns_shift_of_join (hS : Surface.IsOfType S (n + 2) 0 0)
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
    {c : C(Circle, ↥((D '' closedBall 0 1)ᶜ : Set S))}
    (hcemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (c t : S))
    (hcconn : IsPreconnected (range fun t => (c t : S))ᶜ)
    (hcword : RepresentsLoop (E.symm (genA 0 * genA 1)) ((inclDisc D).comp c))
    (hc : circleTurning σ (fun t => (c t : S)) = m) :
    ∃ ρ : (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) → wordStabilizer (n + 2),
      (∀ (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hs : EqOn s id (D '' closedBall 0 1)),
        ρ s = reading E hrel ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩) ∧
      (∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ t ∈ fixedSubgroup S (D '' closedBall 0 1),
        ρ (t.trans s) = ρ s * ρ t) ∧
      ∀ s ∈ fixedSubgroup S (D '' closedBall 0 1), ∀ a,
        loopTurns (shiftRatio s σ ∘ fun t => (circ a t : S)) =
          m * omega (windingCrossed (ρ s)) (Pi.single a 1) := by
  have := hS.compactSpace
  obtain ⟨x, hx⟩ := exists_apply_genA_eq_mul n
  obtain ⟨s₁, hs₁, hs₁m, k, hk⟩ :=
    exists_reading_eq_mul_zpow (Nat.succ_pos _) hS hD hinj hbij hrim E hrel x
  obtain ⟨x₀, E', ρ, hiff, hρ, hmove, -, -⟩ := exists_discReading hS hD hinj hbij hrim E hrel
  set R := Surface.surfaceRelator (n + 2)
  have hw : ((reading E hrel ⟨s₁.toHomeomorph, mem_rimFixing_of_eqOn hrim hs₁⟩ : Aut (n + 2))
      (genA 0)) = R ^ k * (genA 0 * genA 1) * (R ^ k)⁻¹ := by
    rw [hk, Subgroup.coe_mul, MulAut.mul_apply, coe_relatorConj_zpow_apply, map_mul, map_mul,
      map_inv, map_zpow, show (x : Aut (n + 2)) R = R from x.2, hx]
  have hR : ∀ j : ℤ, cl (R ^ j) = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [zpow_add_one, cl_mul, ih, cl_surfaceRelator, add_zero]
    | pred j ih => rw [zpow_sub_one, cl_mul, cl_inv, ih, cl_surfaceRelator, neg_zero, add_zero]
  refine exists_reading_turns_shift hS hD hinj hbij hrim E hrel hσ hzero hemb hconn hword hA hB
    hs₁ (i₁ := 0) (fun i => ?_) ?_ ?_
  · rw [hw]
    simp [genA, hR k]
  · rw [hw, turnForm_conj, hR k, map_zero, LinearMap.zero_apply, mul_zero, add_zero, turnForm_mul,
      turnForm_genA, turnForm_genA]
    simp [genA, omega_apply]
  · have hW : IsClosed (D '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image hD.continuous).isClosed
    have hne : (D '' closedBall 0 1).Nonempty :=
      ⟨_, mem_image_of_mem D (mem_closedBall_self zero_le_one)⟩
    have hcl : cl (genA (0 : Fin (n + 2)) * genA 1) ≠ 0 := fun h => by
      simpa [genA] using congrFun h (.inl 0)
    have h₁ : IsCircleOfWord E' (genA 0 * genA 1) c :=
      ⟨hcemb, hcconn, (hiff _ _).2 hcword⟩
    have h₂ : IsCircleOfWord E' (genA 0 * genA 1)
        ((restrictCompl hs₁m.2).comp (circ (.inl 0))) := by
      have h := IsCircleOfWord.moved hmove
        (⟨hemb (.inl 0), hconn _, (hiff _ _).2 (hword (.inl 0))⟩ :
          IsCircleOfWord E' (genA 0) (circ (.inl 0))) hs₁m
      rwa [hρ s₁ hs₁, hw, isCircleOfWord_conj] at h
    exact (h₂.wordTurning_eq hσ hW hzero hne hcl).symm.trans
      ((h₁.wordTurning_eq hσ hW hzero hne hcl).trans hc)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
