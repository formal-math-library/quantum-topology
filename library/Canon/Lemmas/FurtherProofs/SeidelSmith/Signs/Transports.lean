/-
Framings and transported signs of the operators of a straight pair.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Families
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.EndBasis
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative

/-!
# Deformations of the operators of a straight pair

The operators of strips between two straight subsets are realised by Fredholm operators, with no
frames of the subsets.  So they have framings, and along a deformation signs are transported.

## Main results

* `SeidelSmith.IsStraightPair.realises_operator`: the realisation.
* `SeidelSmith.IsStraightPair.exists_framing`: framings exist.
* `SeidelSmith.IsStraightPair.hasTransports`: deformations transport signs.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.IsStraightPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y}

/-- The operator of a strip for a tamed path is realised by a Fredholm operator. -/
theorem realises_operator (h : IsStraightPair (d := d) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) :
    (realisation d).Realises (r.operator J) (TR.linOperator (lead r J) r.potential) ∧
      (TR.linOperator (lead r J) r.potential : StripW d →L[ℝ] StripE d).IsFredholm := by
  have hI' : IsTamedPath Tα Tβ (complexStructurePath (d := d) X) := ⟨hI, fun z => by
    obtain ⟨β, hβ, -, hα, hβ'⟩ := hJ.2 z
    exact ⟨β, hβ, fun s _ v hv => hβ.pos v hv, hα, hβ'⟩⟩
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨Bm, θm, hx⟩ := h.exists_isEndBasis hJ hxI
  obtain ⟨Bp, θp, hy⟩ := h.exists_isEndBasis hJ hyI
  obtain ⟨G, B, θ, hG, hB, -⟩ :=
    StripIndex.exists_stripGauge h.flattened_fst h.flattened_snd hI' hr hx hy
  exact ⟨hG.realises two_lt_four four_ne_top hI hJ hr hx hB,
    (hG.isFredholm_index two_lt_four four_ne_top hI hJ hr hx hB).1⟩

/-- Framings exist. -/
theorem exists_framing (h : IsStraightPair (d := d) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) :
    ∃ b : StripBorder d,
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) :=
  (realisation d).exists_framing (h.realises_operator hI hJ hr).1 (h.realises_operator hI hJ hr).2

/-- **Deformations transport signs.** -/
theorem hasTransports (h : IsStraightPair (d := d) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) : HasTransports {J} Tα Tβ := by
  intro x y φ K r hK hKc hr
  have hKt : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (K τ) := fun τ hτ => by
    rwa [show K τ = J from (hK τ hτ).1]
  obtain ⟨b, hb⟩ := h.exists_framing hI (hKt 0 (left_mem_Icc.2 zero_le_one))
    (hK 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨b', hb'⟩ := h.exists_framing hI (hKt 1 (right_mem_Icc.2 zero_le_one))
    (hK 1 (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨σ, hσ⟩ := (realisation d).exists_transportSign
    (fun τ hτ => (h.realises_operator hI (hKt τ hτ) (hK τ hτ).2).1)
    (fun τ hτ => (h.realises_operator hI (hKt τ hτ) (hK τ hτ).2).2)
    (continuousOn_linOperator_family (g := fun τ => τ) continuousOn_id (mapsTo_id _)
      (fun τ hτ => (hK τ hτ).2) hr
      (continuousOn_coefficients_of_continuousOn hKc fun τ hτ => (hKt τ hτ).1) isCompact_Icc
      fun τ hτ => (hKt τ hτ).1) b b'
  exact ⟨b, b', σ, hb, hb', hσ⟩

end SeidelSmith.IsStraightPair
