/-
Even charges on a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignLevel

/-!
# Even charges

A connection of finite energy on a half of a twisted space tends on the torus ends to connections
which are trivial as connections of rotations.  The Chern-Simons function has even values there.  So
the charge is an even integer if the value at the limit on the neck is even.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_charge_eq_chernSimons_add_two_mul`
* `FurtherProofs.PropertyP.TwistedHalf.exists_charge_eq_two_mul`
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame chernSimons starCurvature chernSimons_gaugeTransform)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {β : Fin 3 → N → ℍ[ℝ]} {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

theorem IsTrivialisation.starCurvature_eq_zero {G : Type*} [CommGroup G] [MulAction G N]
    {q : G → ℍ[ℝ]} (h : IsTrivialisation (𝓡 3) f.toFun q β univ T) (hβ : IsConnection (𝓡 3) q β) :
    starCurvature f β = 0 :=
  funext fun a => funext fun x => h.curvature_eq_zero f.isFrame (fun i => (hβ i).1)
    (fun i => (hβ i).2.1) (a + 1) (a + 2) x

variable [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]

/-- **Even values of the Chern-Simons function.** -/
theorem IsTrivialisation.exists_chernSimons_eq_two_mul {G : Type*} [CommGroup G] [IsKleinFour G]
    [MulAction G N] {q : G → ℍ[ℝ]} (h : IsTrivialisation (𝓡 3) f.toFun q β univ T)
    (ht : IsTwist f.toFun q) (hβ : IsConnection (𝓡 3) q β) :
    ∃ m : ℤ, chernSimons f β = 2 * m := by
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [IsKleinFour.card_four])
  obtain ⟨-, k, hk⟩ := h.exists_chernSimons_eq ht hβ
  refine ⟨k, ?_⟩
  rw [IsKleinFour.card_four] at hk
  push_cast at hk
  linarith

namespace TwistedHalf

variable [MulAction (Fin 2 → ℤˣ) N] {R : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  (L : TwistedHalf f.toFun R c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {A : Fin 4 → L.toPiece → ℍ[ℝ]}

/-- **The charge** is the value of the Chern-Simons function at the limit on the neck, up to even
numbers. -/
theorem exists_charge_eq_chernSimons_add_two_mul (ht : IsTwist f.toFun pairTwist)
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hE : Integrable (energyDensity L.toPiece.isLocalFrameOn A) (frameVolume L.toPiece.frame))
    (hA0 : ∃ T, ∀ x, T ≤ L.time x → ∀ i, selfDualCurvature L.toPiece.isLocalFrameOn A i x = 0)
    (hβ : IsConnection (𝓡 3) pairTwist β) (hβ0 : starCurvature f β = 0)
    (hlim : ∃ u ∈ gaugeGroup (𝓡 3) pairTwist, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      (∀ x, L.neckTime x ≤ 0 → g x = 1) ∧ HasExpLimit L.neckTime R L.neck
        (gaugeTransform L.toPiece.frame g A) (gaugeTransform f.toFun u β)) :
    ∃ m : ℤ, charge L.toPiece.isLocalFrameOn A = chernSimons f β + 2 * m := by
  obtain ⟨u, hu, g₁, hg₁, hg₁1, hlim₁⟩ := hlim
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  have hβ' := hβ.gaugeTransform ht f.isFrame hu
  have hβ0' : starCurvature f (gaugeTransform f.toFun u β) = 0 := funext fun i => funext fun y => by
    refine (InstantonFloer.Closed.starCurvature_gaugeTransform f ⟨hu.1, hu.2.1⟩
      (fun l => ⟨(hβ l).1, (hβ l).2.1⟩) i y).trans ?_
    rw [hβ0, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, chernSimons f (gaugeTransform f.toFun u β) =
      chernSimons f β + 2 * m := by
    obtain ⟨k, hk⟩ := exists_gaugeDegree_eq_card_mul ht hu
    refine ⟨2 * k, ?_⟩
    refine (chernSimons_gaugeTransform f hβ.closed (mem_closed_gaugeGroup hu)).trans ?_
    rw [hk]
    simp
    ring
  have hE' : ∀ g ∈ gaugeGroup (𝓡 4) pairTwist, Integrable (energyDensity he
      (gaugeTransform L.toPiece.frame g A)) (frameVolume L.toPiece.frame) := fun g hg => by
    rwa [show energyDensity he (gaugeTransform L.toPiece.frame g A) = energyDensity he A from
      funext (energyDensity_gaugeTransform hg hA)]
  rw [chernSimons_eq_of_starCurvature_eq_zero (fun i => (hβ' i).2.1) hβ0'] at hm
  rcases L.card.eq_zero_or_pos with h | h
  · have hA₁ := hA.gaugeTransform ht' he hg₁
    have h1 := fun p (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) => hlim₁.memLp L.isProductEnd f.isFrame he
      L.continuous_neckTime (fun i => (hA₁ i).1.continuous) (fun i => (hβ' i).1.continuous) hp
    refine ⟨m, ?_⟩
    rw [← charge_gaugeTransform hg₁ hA, ← hm]
    exact L.isProductEnd.charge_eq f.isFrame he (L.isExhaustion_neckTime h) (fun i => (hA₁ i).1)
      (fun i => (hA₁ i).2.1) (hE' _ hg₁) (fun i => (hβ' i).1.continuous) (fun i => (hβ' i).2.1)
      (h1 2 (by simp)) (h1 4 (by simp))
  · have : Nonempty (Fin L.card) := ⟨0, h⟩
    obtain ⟨j, hj, hjt⟩ := TorusSlices.exists_isProductEnd he L.isTorusTime
    obtain ⟨o₂, f₂, hf₂⟩ := exists_orientedFrame (TorusSlices.isLocalFrameOn_frame (Φ := L.ends))
    obtain ⟨γ, T, hγ, hT, g₂, hg₂, hg₂1, hlim₂⟩ := L.isTorusTime.exists_hasExpLimit ht'
      hasNoInvariants_pairTwist hj hjt hA hE hA0
    have ht₂ := TorusSlices.isTwist (Φ := L.ends) ht'
    rw [← hf₂] at hj hT ht₂
    have hg := mul_mem hg₁ hg₂
    have h1 : HasExpLimit L.neckTime R L.neck (gaugeTransform L.toPiece.frame (g₁ * g₂) A)
        (gaugeTransform f.toFun u β) := hlim₁.congr fun x hx i => gaugeTransform_congr (by
      filter_upwards [(isOpen_lt continuous_const L.continuous_neckTime).mem_nhds
        (one_pos.trans_le hx)] with y hy
      rw [Pi.mul_apply, hg₂1 y (by rw [L.time_eq_of_neckTime y hy]; norm_num), mul_one]) i
    have h2 : HasExpLimit L.time _ j (gaugeTransform L.toPiece.frame (g₁ * g₂) A) γ :=
      hlim₂.congr fun x hx i => gaugeTransform_congr (by
        filter_upwards [(isOpen_lt continuous_const L.contMDiff_time.continuous).mem_nhds
          (one_pos.trans_le hx)] with y hy
        rw [Pi.mul_apply, hg₁1 y (by rw [L.neckTime_eq_of_time y hy]; norm_num), one_mul]) i
    have hA₁ := hA.gaugeTransform ht' he hg
    obtain ⟨k, hk⟩ := hT.exists_chernSimons_eq_two_mul ht₂ hγ
    rw [chernSimons_eq_of_starCurvature_eq_zero (fun i => (hγ i).2.1)
      (hT.starCurvature_eq_zero hγ)] at hk
    refine ⟨m + k, ?_⟩
    rw [← charge_gaugeTransform hg hA]
    refine (L.isTimeUnion.symm.charge_eq L.isProductEnd hj f.isFrame f₂.isFrame he L.isExhaustion
      L.continuous_neckTime L.contMDiff_time.continuous (fun i => (hA₁ i).1) (fun i => (hA₁ i).2.1)
      (hE' _ hg) (fun i => (hβ' i).1.continuous) (fun i => (hγ i).1.continuous)
      (fun i => (hβ' i).2.1) (fun i => (hγ i).2.1)
      (fun p hp => h1.memLp L.isProductEnd f.isFrame he L.continuous_neckTime
        (fun i => (hA₁ i).1.continuous) (fun i => (hβ' i).1.continuous) hp)
      fun p hp => h2.memLp hj f₂.isFrame he L.contMDiff_time.continuous
        (fun i => (hA₁ i).1.continuous) (fun i => (hγ i).1.continuous) hp).trans ?_
    rw [mul_add, hm, hk]
    push_cast
    ring

/-- **The charge is even** if the Chern-Simons function is even at the limit on the neck. -/
theorem exists_charge_eq_two_mul (ht : IsTwist f.toFun pairTwist)
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hE : Integrable (energyDensity L.toPiece.isLocalFrameOn A) (frameVolume L.toPiece.frame))
    (hA0 : ∃ T, ∀ x, T ≤ L.time x → ∀ i, selfDualCurvature L.toPiece.isLocalFrameOn A i x = 0)
    (hβ : IsConnection (𝓡 3) pairTwist β) (hβ0 : starCurvature f β = 0)
    (hβ2 : ∃ m : ℤ, chernSimons f β = 2 * m)
    (hlim : ∃ u ∈ gaugeGroup (𝓡 3) pairTwist, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      (∀ x, L.neckTime x ≤ 0 → g x = 1) ∧ HasExpLimit L.neckTime R L.neck
        (gaugeTransform L.toPiece.frame g A) (gaugeTransform f.toFun u β)) :
    ∃ m : ℤ, charge L.toPiece.isLocalFrameOn A = 2 * m := by
  obtain ⟨m, hm⟩ := L.exists_charge_eq_chernSimons_add_two_mul ht hA hE hA0 hβ hβ0 hlim
  obtain ⟨k, hk⟩ := hβ2
  refine ⟨k + m, ?_⟩
  rw [hm, hk]
  push_cast
  ring

end TwistedHalf

end FurtherProofs.PropertyP
