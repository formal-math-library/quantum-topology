/-
The exact triangle of a resolved submanifold of a fibre.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SphereFrames
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MarkedPairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.CommonPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Marked
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.ResolutionTriangle

/-!
# The exact triangle of a resolved submanifold

If a submanifold of the fibre over the symmetric points has a resolution over one plane, its Floer
cohomology with an isotopic copy of another submanifold is in an exact triangle with those of the
two resolved submanifolds.

## Main results

* `SymplecticKhovanov.IsResolution.exists_isTriangle`: the triangle for regular pairs.
-/

open Set Function EmbeddedKahler HeegaardFloer SeidelSmith Braid
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {K : GradedSubmanifold n} {L : (Fin 1 → Bool) → GradedSubmanifold n}
  {V : Set (PlaneSpace (Slice n) 1)} {θ : PlaneSpace (Slice n) 1 → ℝ} {r : ℝ}

/-- **The exact triangle of a resolved submanifold**, for regular pairs with one isotopic copy of
the other submanifold. -/
theorem IsResolution.exists_isTriangle (hn : 1 ≤ n)
    (h : IsResolution (fibre n fun k => (symmetricPoints n k : ℂ)) (fibreVolume n) K.carrier
      K.grading (fun S => (L S).carrier) (fun S => (L S).grading) V θ r) (B : GradedSubmanifold n) :
    ∃ (T : GradedSubmanifold n) (P : Option (Fin 1 → Bool) → MarkedPair _), Carries 1 B T ∧
      (∀ i, T.IsRegular (i.elim K L) (rootValue fun k => (symmetricPoints n k : ℂ)) (P i)) ∧
      ∀ {F : Type} [Field F] {U : Option (Fin 1 → Bool) → DottedSpace F},
        (∀ i, (P i).HasDots F (U i)) →
          (U (some fun _ => false)).IsTriangle (U (some fun _ => true)) (U none) := by
  obtain ⟨T, hBT, ht⟩ := B.exists_carries_transverse hn fun i => Option.elim i K L
  obtain ⟨M, _, _, _, _, ι, J, deg, hr, hX⟩ := GradedSubmanifold.exists_isSpherePair_forall hn ht
  refine ⟨T, _, hBT, fun i => .mk hr (areJoined_self (i.elim K L).isExactPath
    (i.elim K L).isGrading) (hX i), fun {F} _ U hU => ?_⟩
  have hι := (hX none).isKahlerEmbedding
  have hT := (hX none).isGradedLagrangian_fst
  obtain ⟨C, hC, hJ⟩ := (hX none).isTamedStructure
  have := (simplyConnected_of_isSpherePower T.isSpherePower).1
  have st i := isStraightPair_preimage hι hT.2.1 (hX i).isGradedLagrangian_snd.2.1 hT.1
    (hX i).isGradedLagrangian_snd.1 (hX i).inf_eq_bot
  have hd i x hx := exists_isEndBasis_of_hasMaslovDegree hι hT.2.1
    (hX i).isGradedLagrangian_snd.2.1 hT.1 (hX i).isGradedLagrangian_snd.1 hx
    ((hX i).hasMaslovDegree x hx.1 hx.2)
  rw [← hr] at h
  choose hv hU using hU
  exact h.isTriangle hι (hX none).isVolumeFormOn hT T.isExactPath.isCompact
    (isStablyFramed_of_isSpherePower T.isSpherePower) (hX none).isGradedLagrangian_snd hC hJ
    (st none) (hX none).isRegularFor (fun S => st (some S)) (fun S => (hX (some S)).isRegularFor)
    (hd none) (fun S => hd (some S)) (fun k => isClosed_fibre_lineCondition _ fun x =>
      rootValue_mem (injective_symmetricPoints n) (hr ▸ mem_range_self x) k)
    (fun S => hU (some S)) (hU none)

end SymplecticKhovanov
