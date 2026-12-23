/-
The Nahm sum of an adequate alternating code is regular and does not depend on the chosen face.
-/
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.CutArc
import Canon.Lemmas.ColoredJones.Tail.LowestNormalisation
import Canon.Lemmas.ColoredJones.Tail.NahmLimit

/-!
# Regularity of the Nahm sum

For a connected `A`-adequate alternating code with a crossing and any face `p₀` of its Tait graph
the exponents on `Λ` are integers, at least the sum of the two values at each crossing, and the
coefficients of the Nahm sum are those of one power series with constant coefficient `1`, the same
for every face.

## Main definitions

* `FurtherTheory.NahmSum.nahmTerm`: the series of one labelling.

## Main results

* `FurtherTheory.NahmSum.exists_outerTurning`: the exponent of a labelling as a centred weight.
* `FurtherTheory.NahmSum.labelState_le_exponent`: the values of a labelling are bounded by its
  exponent.
* `FurtherTheory.NahmSum.exists_series`: one power series for all faces.
* `FurtherTheory.NahmSum.nahmSumCoeff_eq_sum_nahmTerm`: the coefficient as a finite sum.
-/

open Finset
open ColoredJones.Tail
open Diagram

namespace FurtherTheory

namespace NahmSum

/-- The series of one labelling: its sign, its power of `q` and the product of `(q; q)_∞ ^ c`
with the inverses of the symbols of the incidences. -/
noncomputable def nahmTerm (D : PD)
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) : PowerSeries ℤ :=
  PowerSeries.C (((-1 : ℤˣ) ^ D.nahmTwiceB l : ℤˣ) : ℤ) *
    (PowerSeries.X ^ (D.nahmExponent l).toNat *
      (PowerSeries.qPochhammerInfty PowerSeries.X ^ D.numCrossings * D.nahmDenominatorInv l))

variable {D : PD}

section Regular

variable (h : D.IsAlternating) (hA : D.IsAAdequate) (hP : D.numPieces = 1) (hl : D.loops = 0)
include hP

/-- A code in one piece has a crossing. -/
theorem numCrossings_pos : 0 < D.numCrossings := by
  rw [PD.numPieces] at hP
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
  · have : IsEmpty D.Crossing := by
      unfold PD.Crossing
      rw [h0]
      infer_instance
    simp at hP
  · exact hpos

include h

include hl in
/-- For every face of the Tait graph there is a centred turning with that face outside, and for it
the exponent and the sign of a labelling are those of its centred state. -/
theorem exists_outerTurning (O : D.Dart) (hO : D.isOver O = false) :
    ∃ τ : D.Dart → ℤ, D.IsCentredTurning τ ∧
      CombinatorialMapB.cycleSum (D.rotPerm * D.edgePerm)
        (CombinatorialMapB.stepTurn D.edgePerm (fun _ => -1) τ) O = 4 ∧
      ∀ l ∈ D.nahmLattice (D.incidenceFace ⟨O, hO⟩),
        D.centredLinear τ (D.labelState l) = 2 * D.nahmTwiceB l ∧
        D.nahmExponent l = D.centredWeight h τ (D.labelState l) ∧
        D.nahmA l + D.nahmTwiceB l =
          (2 * (Centred.pairing (PD.centredSucc h) (D.labelState l) : ℤ) +
            D.centredLinear τ (D.labelState l)) / 2 := by
  classical
  obtain ⟨τ, hτ, hout⟩ := PD.exists_centredTurning_outer h hP hO
  refine ⟨τ, hτ, ?_, fun l hlat => ?_⟩
  · refine (hτ.1.face O).resolve_right fun hneg => ?_
    obtain ⟨v, hv⟩ := PD.exists_outer hτ.1 (numCrossings_pos hP).ne'
    have h4 : ∀ d, CombinatorialMapB.cycleSum (D.rotPerm * D.edgePerm)
        (CombinatorialMapB.stepTurn D.edgePerm (fun _ => -1) τ) d = -4 := fun d => by
      by_cases hs : D.nextCorner.SameCycle O d
      · exact (CombinatorialMapB.cycleSum_eq_of_sameCycle _ hs).symm.trans hneg
      · exact hout d hs
    rw [h4 v] at hv
    norm_num at hv
  · have hL := PD.centredLinear_labelState h hlat hl hτ hout hO rfl
    refine ⟨hL, ?_, ?_⟩
    · rw [PD.nahmExponent, PD.centredWeight, PD.nahmA_eq_pairing h hlat, hL,
        show (4 : ℤ) = 2 * 2 by norm_num, ← mul_add, Int.mul_ediv_mul_of_pos _ _ two_pos]
    · rw [PD.nahmA_eq_pairing h hlat, hL, ← mul_add, Int.mul_ediv_cancel_left _ two_ne_zero]

include hA hl in
/-- The values of a labelling in `Λ`, and their sum at each crossing, are at most the exponent,
which is not negative. -/
theorem labelState_le_exponent (p₀ : D.TaitFace)
    {l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ}
    (hlat : l ∈ D.nahmLattice p₀) :
    0 ≤ D.nahmExponent l ∧ (2 : ℤ) ∣ D.nahmA l + D.nahmTwiceB l ∧
      ∀ e, (D.labelState l e : ℤ) ≤ D.nahmExponent l := by
  obtain ⟨⟨O, hO⟩, rfl⟩ := Quotient.mk_surjective p₀
  obtain ⟨τ, hτ, -, hl'⟩ := exists_outerTurning h hP hl O hO
  obtain ⟨-, he, hsum⟩ := hl' l hlat
  have hu := PD.isState_labelState h hlat
  obtain ⟨⟨w, hw⟩, hload⟩ := PD.weight_dvd_and_load_le h hτ hA hu
  refine ⟨he ▸ PD.centredWeight_nonneg h hτ hA hu, ⟨w, ?_⟩, fun e => ?_⟩
  · rw [hsum, hw]
    omega
  · rw [he]
    refine le_trans ?_ (hload e.1)
    rw [Centred.load_eq]
    push_cast
    omega

include hA hl in
/-- **Regularity**: only finitely many labellings have an exponent at most a given number. -/
theorem finite_exponent_le (p₀ : D.TaitFace) (N : ℤ) :
    {l | l ∈ D.nahmLattice p₀ ∧ D.nahmExponent l ≤ N}.Finite := by
  classical
  refine Set.Finite.of_finite_image ?_ ((PD.labelState_injOn h hP hl p₀).mono fun l hl' => hl'.1)
  refine (Fintype.piFinset fun _ : D.Crossing × Fin 2 => range (N.toNat + 1)).finite_toSet.subset ?_
  rintro u ⟨l, ⟨hlat, hN⟩, rfl⟩
  simp only [mem_coe, Fintype.mem_piFinset, mem_range]
  intro e
  have := (labelState_le_exponent h hA hP hl p₀ hlat).2.2 e
  omega

include hA hl in
/-- **One series for every face**: the coefficients of the Nahm sum are those of a power series
with constant coefficient `1` that does not depend on the face. -/
theorem exists_series :
    ∃ Φ : PowerSeries ℤ, PowerSeries.constantCoeff Φ = 1 ∧ ∀ p₀ : D.TaitFace,
      (∀ d : ℕ, D.nahmSumCoeff p₀ d = PowerSeries.coeff d Φ) ∧
      ∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0 := by
  obtain ⟨p₁⟩ := PD.nonempty_taitFace (numCrossings_pos hP)
  obtain ⟨-, -, τ₁, hτ₁, Φ, hΦ, -, hdvd₁⟩ := PD.exists_nahmSum_limit h hA hP hl p₁
  refine ⟨Φ, ?_, fun p₀ => ?_⟩
  · have h1 := PowerSeries.X_pow_dvd_iff.1 (hdvd₁ 0) 0 Nat.one_pos
    rwa [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PD.constantCoeff_vertexTail (PD.IsStateTurning.of_isTurning D hτ₁) hA, sub_eq_zero,
      eq_comm] at h1
  · obtain ⟨-, -, τ, hτ, Ψ, hΨ, hneg, hdvd⟩ := PD.exists_nahmSum_limit h hA hP hl p₀
    refine ⟨fun d => ?_, hneg⟩
    have h1 := hdvd d
    rw [PD.vertexTail_eq_vertexTail hτ hτ₁ hA] at h1
    have h2 := PowerSeries.X_pow_dvd_iff.1 (dvd_sub (hdvd₁ d) h1) d d.lt_succ_self
    rw [sub_sub_sub_cancel_left, map_sub, sub_eq_zero] at h2
    rw [hΨ, h2]

include hA hl in
/-- The coefficient of `q ^ d` as the sum of the series of the labellings in a finite set that
holds those of exponent at most `d`. -/
theorem nahmSumCoeff_eq_sum_nahmTerm (p₀ : D.TaitFace) (d : ℕ)
    (F : Finset ((D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ))
    (hF : ∀ l ∈ F, l ∈ D.nahmLattice p₀)
    (hd : ∀ l ∈ D.nahmLattice p₀, D.nahmExponent l ≤ d → l ∈ F) :
    D.nahmSumCoeff p₀ d = ∑ l ∈ F, PowerSeries.coeff d (nahmTerm D l) := by
  classical
  have hval : ∀ l ∈ D.nahmLattice p₀, PowerSeries.coeff d (nahmTerm D l) =
      if D.nahmExponent l ≤ (d : ℤ) then
        (((-1 : ℤˣ) ^ D.nahmTwiceB l : ℤˣ) : ℤ) *
          PowerSeries.coeff ((d : ℤ) - D.nahmExponent l).toNat
            (PowerSeries.qPochhammerInfty PowerSeries.X ^ D.numCrossings *
              D.nahmDenominatorInv l)
      else 0 := by
    intro l hlat
    have h0 := (labelState_le_exponent h hA hP hl p₀ hlat).1
    rw [nahmTerm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hle : D.nahmExponent l ≤ (d : ℤ)
    · rw [if_pos hle, if_pos (show (D.nahmExponent l).toNat ≤ d by omega),
        show ((d : ℤ) - D.nahmExponent l).toNat = d - (D.nahmExponent l).toNat by omega]
    · rw [if_neg hle, if_neg (show ¬ (D.nahmExponent l).toNat ≤ d by omega), mul_zero]
  unfold PD.nahmSumCoeff
  rw [finsum_mem_congr rfl fun l hlat => (hval l hlat).symm]
  refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun l => ?_)
  simp only [Set.mem_inter_iff, mem_coe, Function.mem_support]
  refine ⟨fun ⟨hlat, hne⟩ => ⟨hd l hlat ?_, hne⟩, fun ⟨hl', hne⟩ => ⟨hF l hl', hne⟩⟩
  by_contra hgt
  exact hne (by rw [hval l hlat, if_neg hgt])

end Regular

end NahmSum

end FurtherTheory
