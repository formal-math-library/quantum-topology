/-
The linking of a link over a plane diagram with its vertical push-off.
-/
import Canon.BarNatan.LinkCode
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.VerticalSelfLinking
import Canon.Lemmas.Knot.Transverse.PushoffLink

/-!
# The writhe as the linking with the vertical push-off

Let a plane diagram be the vertical projection of a link of `ℝ³`.  For all small `ε > 0` the link
misses its copy raised by `ε`, and the Gauss linking integrals of all components with all raised
components add up to `4π` times the writhe of the diagram.  For the mirror image, with the copy
raised as well, they add up to minus this number.

## Main results

* `Lasagna.GlTwo.exists_pos_sum_linkingIntegral_vertical`: the statement for a plane diagram.
* `Lasagna.GlTwo.exists_pos_sum_linkingIntegral_frame`,
  `Lasagna.GlTwo.exists_pos_sum_linkingIntegral_frame_mirror`: the statements for a frame of an
  oriented tangle diagram without ends, by the numbers of its positive and negative crossings.

This file contains auxiliary lemmas only.
-/

open Diagram
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

variable {n : ℕ}

/-- **The writhe as a linking number.**  For all small `ε > 0` a link over a plane diagram misses
its copy raised by `ε`, and the linking integrals of all components with all raised components add
up to `4π` times the writhe. -/
theorem exists_pos_sum_linkingIntegral_vertical {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ i j s t, L i s ≠ L j t + ε • vertical) ∧
      ∑ i, ∑ j, Knot.linkingIntegral (L i) (fun t => L j t + ε • vertical) =
        4 * Real.pi * (D.writhe : ℝ) := by
  classical
  obtain ⟨ε₁, hε₁, hP⟩ := L.exists_pos_forall_pushoff_link (v := fun _ _ => vertical)
    (fun _ => ⟨contDiff_const, fun _ => rfl⟩) fun j t c => hD.vertical_ne_smul_deriv j t c
  choose u hu hself using hD.exists_pos_linkingIntegral_self_add_vertical
  obtain ⟨ε₀, hε₀, hle₁, hleu⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ ∀ i, ε₀ ≤ u i := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin n) => o.elim ε₁ u
    refine ⟨o.elim ε₁ u, ?_, ho none, fun i => ho (some i)⟩
    cases o with
    | none => exact hε₁
    | some i => exact hu i
  have hdis : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i j s t, L i s ≠ L j t + ε • vertical := by
    intro ε hε hle i j s t e
    obtain ⟨P, hPe, -⟩ := hP ε hε (hle.trans hle₁)
    rw [← (hPe i s).1, ← (hPe j t).2] at e
    have h := congrArg Fin.val (P.injective e).1
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h
    omega
  refine ⟨ε₀, hε₀, fun ε hε hlt => ⟨hdis ε hε hlt.le, ?_⟩⟩
  have hpair : ∀ i j, Knot.linkingIntegral (L i) (fun t => L j t + ε • vertical) =
      4 * Real.pi * ((∑ᶠ p ∈ D.overCrossings i j, D.localWrithe p : ℤ) : ℝ) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact hself i ε hε (hlt.trans_le (hleu i))
    have hne : ∀ r : ℝ, ∀ s t, L i s ≠ L j t + (ε * Real.smoothTransition r) • vertical := by
      intro r s t
      rcases (Real.smoothTransition.nonneg r).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, zero_smul, add_zero]
        exact fun e => hij (L.injective e).1
      · exact hdis _ (mul_pos hε h0)
          ((mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one r)).trans hlt.le) i j s t
    have hfam := Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => L i)
      (g₂ := fun r t => L j t + (ε * Real.smoothTransition r) • vertical)
      (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
      ((((L.contDiff j).comp contDiff_snd).add
        ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
          contDiff_const)).of_le ENat.LEInfty.out)
      (fun _ => L.periodic i) (fun r t => by simp only [L.periodic j t]) hne 1 0
    simp only [Real.smoothTransition.one_of_one_le le_rfl, mul_one,
      Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero, zero_smul, add_zero] at hfam
    rw [hfam, L.linkingIntegral_eq_four_pi_mul_linkingNumber hij, D.overCrossings_of_ne hij,
      hD.linkingNumber_eq_over hij]
  rw [D.writhe_eq_sum_overCrossings, Int.cast_sum, Finset.mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j

open BarNatan

variable {X : OrientedTangleDiagram []}

/-- The writhe of the diagram of a frame is the number of positive crossings less the number of
negative ones. -/
theorem frame_writhe_eq (F : Knot.Frame X.toCode) :
    F.diagram.writhe = (X.numPositive : ℤ) - X.numNegative := by
  have hP : X.toCode.1.Presents X.toCode.2 F.diagram := ⟨F.comp, F.par, F.isMarking⟩
  rw [← hP.writhe_eq]
  have hs : ∀ c, X.toCode.1.sign X.toCode.2 c = X.sign c := fun c => by
    have h : X.toCode.1.oddOver c = X.oddOver c := by
      change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == X.oddOver c) = X.oddOver c
      cases X.oddOver c <;> rfl
    unfold Diagram.PD.sign OrientedTangleDiagram.sign
    rw [h]
    rfl
  have h1 : ∀ c, X.sign c = (if X.sign c = 1 then (1 : ℤ) else 0) -
      (if X.sign c = -1 then (1 : ℤ) else 0) := fun c => by
    unfold OrientedTangleDiagram.sign
    split_ifs <;> simp_all
  refine (Finset.sum_congr rfl fun c _ => (hs c).trans (h1 c)).trans ?_
  rw [Finset.sum_sub_distrib]
  simp [OrientedTangleDiagram.numPositive, OrientedTangleDiagram.numNegative, Finset.sum_boole]
  rfl

/-- The link of a frame links its vertical push-off as often as the diagram has positive
crossings, less the number of negative ones. -/
theorem exists_pos_sum_linkingIntegral_frame (F : Knot.Frame X.toCode) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ i j s t, F.link i s ≠ F.link j t + ε • vertical) ∧
      ∑ i, ∑ j, Knot.linkingIntegral (F.link i) (fun t => F.link j t + ε • vertical) =
        4 * Real.pi * ((X.numPositive : ℝ) - X.numNegative) := by
  simpa [frame_writhe_eq F] using exists_pos_sum_linkingIntegral_vertical F.isProjectionOf

/-- The vertically framed mirror image of the link of a frame links its push-off as often as the
diagram has negative crossings, less the number of positive ones. -/
theorem exists_pos_sum_linkingIntegral_frame_mirror (F : Knot.Frame X.toCode) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ i j s t, F.link.mirror i s ≠ F.link.mirror j t + ε • vertical) ∧
      ∑ i, ∑ j, Knot.linkingIntegral (F.link.mirror i)
          (fun t => F.link.mirror j t + ε • vertical) =
        4 * Real.pi * ((X.numNegative : ℝ) - X.numPositive) := by
  simpa [PlaneDiagram.writhe_mirror, frame_writhe_eq F] using
    exists_pos_sum_linkingIntegral_vertical F.isProjectionOf.mirror

end Lasagna.GlTwo

end
