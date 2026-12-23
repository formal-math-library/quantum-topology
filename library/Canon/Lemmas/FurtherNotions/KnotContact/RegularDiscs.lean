/-
Regular discs in weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscIndex

/-!
# Regular discs

The regularity of a disc is stated with smooth right-hand sides that decay at the punctures.  It is
the usual one: the linearised operator, with the motions of the punctures and the translations at
the ends as added unknowns, is onto from the Sobolev space of sections with one derivative in `L⁴`
to `L⁴`, both with a small exponential weight at the ends.

## Main definitions

* `KnotContact.LinkDisc.linearProblem`, `KnotContact.ConeDisc.linearProblem`

## Main results

* `KnotContact.LinkDisc.isRegular_iff_onto`: discs on the cone over the conormal torus and a fibre.
* `KnotContact.ConeDisc.isRegular_iff_onto`: discs on the cone over the conormal torus.
-/

open MeasureTheory Set
open ScaledHalfPlane (area scale)

noncomputable section

namespace KnotContact

open DiscProblem
open Gluing (endWeight)

variable {P : DiscProblem} {X : Finset ℂ} {m : ℤ}

/-- A problem with an index is regular exactly if its operator is onto in the Sobolev spaces with
small weights. -/
theorem DiscProblem.HasIndex.isRegular_iff_onto (h : P.HasIndex m) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, P.IsRegular ↔
      ∀ f : Lp Vec 4 (area X (endWeight X δ 0)), ∃ (ξ : P.weightedSections X (endWeight X δ 0))
        (y : Fin P.unknowns → ℝ), f =ᵐ[area X (endWeight X δ 0)] fun z =>
          P.weightedOperator X (endWeight X δ 0) ξ z + scale X z • ∑ j, y j • P.image j z := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isSolvedBy hX
  refine ⟨δ₀, hδ₀, fun δ hδ => ⟨fun hreg f => ?_, fun ho f hf => ?_⟩⟩
  · have S := h₀ δ hδ
    obtain ⟨ξ, g, hg, hf⟩ := S.exists_openTests hX f
    obtain ⟨v, hv, y, hy⟩ := hreg g (openTests_le_discTargetSpace _ hg)
    obtain ⟨η, hη⟩ := S.exists_section_of_openTests hX hv hg hy
    refine ⟨ξ + η, y, ?_⟩
    rw [map_add]
    filter_upwards [hf, S.operator_ae_eq hX hη, Lp.coeFn_add (P.weightedOperator X _ ξ)
      (P.weightedOperator X _ η)] with z h₁ h₂ h₃
    rw [h₁, h₃, Pi.add_apply, h₂, ← hy, Pi.add_apply, smul_add, add_assoc, Finset.sum_apply]
    rfl
  · have S := h₀ δ hδ
    obtain ⟨v, hv, g, hg, rfl⟩ := h.exists_add_openTests hf
    obtain ⟨C, hw⟩ := S.isWeight
    have hgm := IsSolvedBy.memLp_openTests hX hw hg
    obtain ⟨ξ, y, hξ⟩ := ho hgm.toLp
    obtain ⟨v', hv', hvg, -⟩ := S.exists_solution (g - ∑ j, y j • P.image j)
      (sub_mem (openTests_le_discTargetSpace _ hg)
        (sum_mem fun j _ => Submodule.smul_mem (discTargetSpace P.puncture) _ (h.2.1 j))) ξ (by
      filter_upwards [hξ, hgm.coeFn_toLp] with z h₁ h₂
      rw [Pi.sub_apply, smul_sub, eq_sub_iff_add_eq, ← h₂, h₁, Finset.sum_apply]
      rfl)
    refine ⟨v + v', (discSectionSpace P.puncture P.frame P.radial).add_mem hv hv', y, ?_⟩
    rw [operator, dbarOperator_add hv.2.1 hv'.2.1, add_assoc]
    exact congrArg _ (eq_sub_iff_add_eq.1 hvg)

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The linearised equation of a disc, with its added unknowns. -/
abbrev LinkDisc.linearProblem (D : LinkDisc K p J) : DiscProblem :=
  (linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)

/-- **Regular discs.**  A disc on the cone over the conormal torus and a fibre sphere is regular
exactly if its linearised operator, with the motions of the punctures and the translations at the
ends, is onto in the Sobolev spaces with a small exponential weight. -/
theorem LinkDisc.isRegular_iff_onto (D : LinkDisc K p J) (h : HasMorseLinkChords K p)
    (hX : D.linearProblem.IsMarkedBy X) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, D.IsRegular ↔
      ∀ f : Lp Vec 4 (area X (endWeight X δ 0)),
        ∃ (ξ : D.linearProblem.weightedSections X (endWeight X δ 0)) (y : Fin (D.arity * 2) → ℝ),
          f =ᵐ[area X (endWeight X δ 0)] fun z =>
            D.linearProblem.weightedOperator X (endWeight X δ 0) ξ z +
              scale X z • ∑ j, y j • D.endImage j z :=
  (D.hasIndex h).isRegular_iff_onto hX

/-- The linearised equation of a disc, with its added unknowns. -/
abbrev ConeDisc.linearProblem (D : ConeDisc K J) : DiscProblem :=
  (knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)

/-- **Regular discs** on the cone over the conormal torus are those whose linearised operator, with
the motions of the punctures and the translations at the ends, is onto in the Sobolev spaces with a
small exponential weight. -/
theorem ConeDisc.isRegular_iff_onto (D : ConeDisc K J) (h : HasMorseChords K)
    (hX : D.linearProblem.IsMarkedBy X) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, D.IsRegular ↔
      ∀ f : Lp Vec 4 (area X (endWeight X δ 0)),
        ∃ (ξ : D.linearProblem.weightedSections X (endWeight X δ 0)) (y : Fin (D.arity * 2) → ℝ),
          f =ᵐ[area X (endWeight X δ 0)] fun z =>
            D.linearProblem.weightedOperator X (endWeight X δ 0) ξ z +
              scale X z • ∑ j, y j • D.endImage j z :=
  (D.hasIndex h).isRegular_iff_onto hX

end KnotContact

end
