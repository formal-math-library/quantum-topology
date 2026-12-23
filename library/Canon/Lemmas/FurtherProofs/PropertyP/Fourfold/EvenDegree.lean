/-
Halves of twisted spaces with even degree.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.FieldPath
import Canon.Lemmas.FurtherProofs.PropertyP.Index.KaehlerParity
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionParity
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfDegree

/-!
# Even degrees

Let the slices of a half of a twisted space have half a turn, as the product of a circle and a
surface has, and let the complex structure be constant on the slices up to the conjugation by a
function with the degree of a function which the half turn preserves.  Then the degree of the half is
even.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.even_degree`
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame gaugeDegree)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]

/-- Odd functions for a given element of a Klein four-group. -/
theorem IsTwist.exists_isOddPair_of_ne_one {G : Type*} [Group G] [MulAction G N] [IsKleinFour G]
    {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} (ht : IsTwist f q) {a : G}
    (ha : a ≠ 1) : ∃ (b : G) (p p' : N → ℍ[ℝ]), IsOddPair a b p p' := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by simp)
  have := Fintype.ofFinite G
  obtain ⟨b, hb⟩ : ∃ b : G, b ∉ ({1, a} : Finset G) := by
    by_contra! h
    have h1 := Finset.card_le_card (fun b _ => h b : (Finset.univ : Finset G) ⊆ {1, a})
    rw [Finset.card_univ, IsKleinFour.card_four'] at h1
    exact absurd (h1.trans Finset.card_le_two) (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have ha2 := IsKleinFour.mul_self a
  have hb2 := IsKleinFour.mul_self b
  have hab2 := mul_comm_of_exponent_two (by simp) a b
  obtain ⟨p, hp, hpa, hpb⟩ := ht.exists_odd_function ha2 hb2 hab2 ha (Ne.symm hb.2)
  obtain ⟨p', hp', hpb', hpa'⟩ := ht.exists_odd_function hb2 ha2 hab2.symm hb.1 hb.2
  refine ⟨b, p, p', ha2, hb2, hab2, fun g => ?_, hp, hp', hpa, hpb, hpb', hpa'⟩
  have h := Finset.mem_univ g
  rw [← IsKleinFour.eq_finset_univ ha hb.1 (Ne.symm hb.2)] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  tauto

variable [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} {Z : Type*} [Group Z] [MulAction Z N] {q' : Z → ℍ[ℝ]} {z : Z}
  {a : Fin 2 → ℤˣ} {n u : N → ℍ[ℝ]} {δ : ℝ}

/-- **The degree is even** if the slices have half a turn `z` of the function `u`, and the complex
structure is the conjugate of a constant by a function of the same degree. -/
theorem TwistedHalf.even_degree (L : TwistedHalf f.toFun R c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (ht : IsTwist f.toFun pairTwist) (hz : IsTwist f.toFun q')
    (h : IsHalfTurn f a z n u unitI) (ha : a ≠ 1)
    (hc : IsConjField f (Fin 2 → ℤˣ) unitI u fun y => quaternionTurn (R y) (c y))
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _))) :
    Even (L.degree δ) := by
  obtain ⟨v, hv, hvG, hvu, hc⟩ := hc
  obtain ⟨b, p, p', hp⟩ := ht.exists_isOddPair_of_ne_one ha
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  obtain ⟨K₀, hK₀⟩ := L.exists_structureFunction_le
  obtain ⟨ε, hε⟩ := exists_injective_leftField ht
  have hk₀ : Continuous (leftField f.isFrame ε 0) := continuous_leftField fun _ => continuous_const
  have hm₀ : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun) :=
    Continuous.memLp_top_of_hasCompactSupport (f := leftField f.isFrame ε 0) hk₀
      (.of_compactSpace _) _
  have hr₀ := isTwistedField_leftField (hf := f.isFrame) (ε := ε) (α := 0) ht fun _ _ _ => rfl
  obtain ⟨k, hk⟩ := h.exists_boundedFlow_add_eq ht hz hp ε δ hm₀ hr₀
  have hs : ∀ t y, 0 < t → quaternionTurn (R y) (L.complexField (L.neck (t, y))) =
      v y * ⟨0, 1, 0, 0⟩ * star (v y) := fun t y h1 => by
    rw [L.complexField_neck t y h1]
    exact hc y
  have key : ∀ k' : ℤ, (L.degree δ : ℝ) =
      boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) (twistedField (frameVolume f.toFun) _ hm₀ hr₀)
          (δ • .id ℝ ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))) +
            3 / 4 * gaugeDegree f v + 2 * k' → Even (L.degree δ) := fun k' h1 => by
    rw [hvu, hk, ← mul_add] at h1
    exact even_iff_two_dvd.2 ⟨k + k', by exact_mod_cast h1⟩
  rcases L.card.eq_zero_or_pos with h1 | h1
  · obtain ⟨k', hk'⟩ := L.isProductEnd.exists_index_eq he ht' ht hp (L.isExhaustion_neckTime h1)
      L.isNeckTimeFunction.smul hK₀ (smul_id_mem_symmOps δ) hδ (L.hasSliceLimit_neckTerm ht δ)
      L.contMDiff_complexField L.complexField_mul_self L.complexField_smul hv hvG hs hm₀ hr₀
      (hε hm₀ hr₀)
    exact key k' hk'
  · have : Nonempty (Fin L.card) := ⟨0, h1⟩
    obtain ⟨j, hj, -⟩ := TorusSlices.exists_isProductEnd he L.isTorusTime
    have hf₂ := TorusSlices.isLocalFrameOn_frame (Φ := L.ends)
    have ht₂ := TorusSlices.isTwist (Φ := L.ends) ht'
    have h0 := isConnection_zero (q := pairTwist) (𝓡 3) (M := TorusSlices L.ends) (ι := Fin 3)
    have hB₂ : hj.HasSliceLimit hf₂ he ht' ht₂ (L.neckTerm δ) (connectionTerm ht₂ hf₂ h0) := by
      rw [connectionTerm_zero]
      exact ⟨0, ⟨zero_mem_symmOps, fun v g u => by simp, fun z u _ => by simp⟩, by
        rw [sub_zero]
        exact L.isSmallFarOut_neckTerm δ⟩
    have hi := TorusSlices.injective_sliceOperator (Φ := L.ends) ht' hasNoInvariants_pairTwist
    obtain ⟨k', hk'⟩ := L.isTimeUnion.symm.exists_index_eq L.isProductEnd hj hf₂ he ht' ht ht₂ hp
      L.isExhaustion L.endTime_smul L.continuous_neckTime L.contMDiff_time.continuous
      L.isNeckTimeFunction.smul L.time_smul hK₀ (smul_id_mem_symmOps δ) hδ h0
      (by rwa [perturbed_connectionTerm_zero]) (L.hasSliceLimit_neckTerm ht δ) hB₂
      L.contMDiff_complexField L.complexField_mul_self L.complexField_smul L.exists_bound
      L.exists_leftCommutator_eq_zero hv hvG hs hm₀ hr₀ (hε hm₀ hr₀)
    exact key k' hk'

end FurtherProofs.PropertyP
