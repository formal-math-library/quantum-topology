/-
Hitchin's connection in the Verlinde bundle is projectively flat.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Proofs.Equivalence
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.Formula
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.Proofs.Curvature
import Canon.Lemmas.QuantumRep.HitchinOperator
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# Projective flatness of Hitchin's connection

For coprime rank and degree and for `(g, n, d) = (2, 2, 0)` the operators of Hitchin's explicit
formula give a connection in the Verlinde bundle, whose curvature is a scalar two-form times the
identity.

## Main result

* `FurtherNotions.exists_hitchinConnection_projectivelyFlat`
-/

open FlatConnection QuantumRep.SUn FurtherTheory.Faithful FurtherNotions.HitchinOperator
  FurtherNotions.ProjectiveFlatness

namespace FurtherNotions

/-- **Hitchin's connection in the Verlinde bundle is projectively flat**: the theorem of Axelrod,
Della Pietra and Witten and of Hitchin.

Route: the flatness rests on `FurtherTheory.Faithful.exists_isProjectivelyFlat_of_coprime` and, for
`(2, 2, 0)`, on `FurtherTheory.Faithful.hasFlatVerlindeBundles_genusTwo`; that Hitchin's formula
gives a connection in the bundle is `FurtherNotions.HitchinOperator.hasHeatLaws`.
Departure: the flat sections come first, and the curvature of every connection with the formula is
the differential of their connection forms. -/
theorem exists_hitchinConnection_projectivelyFlat {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n) (d : ZMod n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) :
    CompactSpace (SpecialUnitaryModuli g n d) ∧
    (Nat.Coprime d.val n → irreducibleModuli g n d = Set.univ) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    ∀ Q : QuantumModuli g n d, Q.IsAmple → ∀ k : ℕ+,
      (∃ N : ℕ, ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh) ∧
        Module.finrank ℂ (Q.verlindeFibre k h hh) = N) ∧
      (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh,
        ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s) ∧
      (∃ u, Q.IsHitchinFormula k u) ∧
      ∀ u, Q.IsHitchinFormula k u →
        Q.PreservesVerlindeBundle k u ∧
        Q.HasScalarCurvature k u ∧
        ∃ hop : Q.IsHitchinOperator k u, ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ T, Q.IsCovariantConstant k u hop T ∧ T h = s := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨compactSpace_moduli, fun hd => irreducibleModuli_eq_univ hd, ?_,
    fun Q _ k => ?_⟩
  · rcases hd with hd | ⟨rfl, rfl, rfl⟩
    · exact exists_isAmple_of_coprime hg (two_pos.trans_le hn) hd
    · obtain ⟨Q⟩ := nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
      exact ⟨Q, isAmple_genusTwo Q⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates hg
  have hQ := hasFlatVerlindeBundles (Q := Q) hd
  have hT : ∀ {u}, Q.IsHitchinFormula k u → HasSmoothFlatSections Q k u :=
    fun hu => hQ.hasSmoothFlatSections (hasHeatLaws hd hu)
  obtain ⟨u₀, hu₀⟩ := HitchinFormula.exists_isHitchinFormula Q hd k
  have hu₀' := (hasHeatLaws hd hu₀).toIsConnectionForm
  refine ⟨⟨_, fun h hh => ⟨hQ.finiteDimensional k h hh, finrank_verlindeFibre_eq hu₀'
    hQ.differentiableAt (hQ.hasSmoothFrames k) C hh (C.isTeichmullerPoint_lift 0)⟩⟩,
    fun h hh s hs => ?_, ⟨u₀, hu₀⟩, fun u hu => ?_⟩
  · rcases eq_or_ne s 0 with rfl | hne
    · exact ⟨0, ⟨fun _ _ => zero_mem _, fun _ _ _ => rfl, fun _ _ => contMDiff_const⟩, rfl⟩
    · obtain ⟨S, hS, -, hSh⟩ := exists_smooth_isFlatSection hu₀' hQ.differentiableAt
        (hQ.hasSmoothFrames k) C (hT hu₀) hh hs hne
      exact ⟨S, hS, hSh⟩
  · have hu' := (hasHeatLaws hd hu).toIsConnectionForm
    refine ⟨preservesVerlindeBundle hu' hQ.differentiableAt (hQ.hasSmoothFrames k),
      hasScalarCurvature hu' hQ.differentiableAt (hQ.hasSmoothFrames k) C (hT hu),
      QuantumModuli.isHitchinOperator_iff.2
        ⟨hu', fun h => (ExplicitFormula.hasExplicitFormula_iff h).2 hu⟩, fun h hh s hs hne => ?_⟩
    obtain ⟨T, hTc, hTh, -⟩ := hT hu h hh s hs hne
    exact ⟨T, hTc, hTh⟩

end FurtherNotions
