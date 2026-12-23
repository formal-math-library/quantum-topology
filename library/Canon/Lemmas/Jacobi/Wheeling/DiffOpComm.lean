import Canon.Lemmas.Jacobi.DiffOpMul
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# Diagrammatic differential operators at two colours commute

Gluing an open diagram `C₁` to legs of one free colour `s` of a diagram and an open diagram `C₂`
to legs of another free colour `t` can be done in either order: both composites are the sum over
the ways of gluing the two diagrams at once. Hence the operators `∂_{c₁}` at `s` and `∂_{c₂}` at
`t` commute.

## Main statements

* `Jacobi.TangleDiagram.diffOpTwo_eq_sum`: gluing at once is gluing in two stages.
* `Jacobi.diffOp_comm`: `∂_{c₁}` at `s` and `∂_{c₂}` at `t` commute.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} (C₁ C₂ : TangleDiagram Unit) (D : TangleDiagram S) (k : Type*) [CommRing k]
  (κ : S → SiteKind) (s t : S)

open Classical in
/-- The sum over all ways of gluing every leg of the open diagram `C₁` to a leg of `D` at the
site `s` and every leg of the open diagram `C₂` to a leg of `D` at the site `t`, at once: the
sum of the classes of the diagrams so obtained that have a leg on each connected component. -/
def diffOpTwo : TangleSpace k κ :=
  ∑ φ : C₁.L ⊕ C₂.L ↪ D.L,
    if h : ((∀ l, φ (Sum.inl l) ∈ D.legs s) ∧ ∀ l, φ (Sum.inr l) ∈ D.legs t) ∧
        (unionAt () C₁ C₂).GlueAdmissible D φ then
      TangleSpace.of k κ ((unionAt () C₁ C₂).glueInto D φ h.2)
    else 0

/-- Gluing `C₁` at `s` and `C₂` at `t` at once is gluing `C₂` at `t` first and then `C₁` at `s`
to legs that stayed free. -/
theorem diffOpTwo_eq_sum :
    diffOpTwo C₁ C₂ D k κ s t
      = ∑ φ₂ : C₂.L ↪ D.L,
          if h : (∀ l, φ₂ l ∈ D.legs t) ∧ C₂.GlueAdmissible D φ₂ then
            C₁.diffOp k κ s (C₂.glueInto D φ₂ h.2)
          else 0 := by
  unfold diffOpTwo diffOp
  refine (sum_joinEmb (L₁ := C₁.L) (L₂ := C₂.L) (M := D.L) _).trans ?_
  refine Finset.sum_congr rfl fun φ₂ _ => ?_
  by_cases h₂ : (∀ l, φ₂ l ∈ D.legs t) ∧ C₂.GlueAdmissible D φ₂
  · rw [dif_pos h₂]
    refine Finset.sum_congr rfl fun φ₁ _ => ?_
    have hsite : ((∀ l, joinEmb φ₂ φ₁ (Sum.inl l) ∈ D.legs s) ∧
        ∀ l, joinEmb φ₂ φ₁ (Sum.inr l) ∈ D.legs t)
        ↔ ∀ l, φ₁ l ∈ (C₂.glueInto D φ₂ h₂.2).legs s := by
      constructor
      · intro h l
        exact (mem_legs_glueInto_iff h₂.2 s _).mpr (h.1 l)
      · intro h
        exact ⟨fun l => (mem_legs_glueInto_iff h₂.2 s _).mp (h l), h₂.1⟩
    exact dite_zero_congr (and_congr hsite (glueAdmissible_unionAt_iff φ₂ h₂.2 φ₁))
      fun h h' => TangleSpace.of_iso (k := k) (iso_glueInto_unionAt κ φ₂ h₂.2 φ₁ h.2 h'.2)
  · rw [dif_neg h₂]
    refine Finset.sum_eq_zero fun φ₁ _ => dif_neg ?_
    rintro ⟨hs, ha⟩
    exact h₂ ⟨fun l => hs.2 l, GlueAdmissible.of_unionAt ha⟩

/-- Gluing two open diagrams at two sites at once does not depend on which of the two is named
first. -/
theorem diffOpTwo_comm : diffOpTwo C₁ C₂ D k κ s t = diffOpTwo C₂ C₁ D k κ t s := by
  unfold diffOpTwo
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.sumComm C₁.L C₂.L) (Equiv.refl D.L)) _ _
    fun φ => ?_
  have hφ : ∀ l, (Equiv.embeddingCongr (Equiv.sumComm C₁.L C₂.L) (Equiv.refl D.L) φ)
      (Equiv.sumComm C₁.L C₂.L l) = (Equiv.refl D.L) (φ l) := by
    intro l
    change φ ((Equiv.sumComm C₁.L C₂.L).symm (Equiv.sumComm C₁.L C₂.L l)) = φ l
    rw [Equiv.symm_apply_apply]
  have hsite : ((∀ l, (Equiv.embeddingCongr (Equiv.sumComm C₁.L C₂.L) (Equiv.refl D.L) φ)
        (Sum.inl l) ∈ D.legs t) ∧
      ∀ l, (Equiv.embeddingCongr (Equiv.sumComm C₁.L C₂.L) (Equiv.refl D.L) φ)
        (Sum.inr l) ∈ D.legs s)
      ↔ ((∀ l, φ (Sum.inl l) ∈ D.legs s) ∧ ∀ l, φ (Sum.inr l) ∈ D.legs t) :=
    ⟨fun h => ⟨fun l => h.2 l, fun l => h.1 l⟩, fun h => ⟨fun l => h.2 l, fun l => h.1 l⟩⟩
  have hsame : ∀ u, (κ u).SameLegs (D.legs u) ((D.legs u).map (Equiv.refl D.L)) :=
    fun u => SiteKind.SameLegs.of_eq _ (by simp)
  have hgraph : (unionAt () C₂ C₁).graph = (unionAt () C₁ C₂).graph.map
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.sumComm C₁.V C₂.V) (Equiv.refl (Fin 3)))
        (Equiv.sumComm C₁.L C₂.L)) := sum_comm C₁.graph C₂.graph
  exact (dite_zero_congr
    (and_congr hsite (glueAdmissible_iso_iff (C := unionAt () C₁ C₂) (C' := unionAt () C₂ C₁)
      (Equiv.sumComm C₁.V C₂.V) (Equiv.sumComm C₁.L C₂.L)
      hgraph (Equiv.refl _) (Equiv.refl _) (Diagram.eq_map_sumCongr_refl _) φ _ hφ)).symm
    fun h h' => (TangleSpace.of_iso (glueInto_iso (C := unionAt () C₁ C₂)
      (C' := unionAt () C₂ C₁) (Equiv.sumComm C₁.V C₂.V)
      (Equiv.sumComm C₁.L C₂.L) hgraph (Equiv.refl _) (Equiv.refl _)
      (Diagram.eq_map_sumCongr_refl _) φ _ hφ κ hsame h'.2 h.2)).symm)

end TangleDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind} (s t : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
  (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk)

/-- The composite of the operators of two open diagrams, at two sites, is the sum over the ways
of gluing the two diagrams at once. -/
theorem diffOp_diffOp_of_of (C₁ C₂ : TangleDiagram Unit) (D : TangleDiagram S) :
    diffOp k s hs (TangleSpace.of k _ C₁) (diffOp k t ht (TangleSpace.of k _ C₂)
        (TangleSpace.of k κ D))
      = C₁.diffOpTwo C₂ D k κ s t := by
  rw [diffOp_of_of, TangleDiagram.diffOpTwo_eq_sum, TangleDiagram.map_diffOp]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : (∀ l, φ l ∈ D.legs t) ∧ C₂.GlueAdmissible D φ
  · rw [dif_pos h, dif_pos h, diffOp_of_of]
  · rw [dif_neg h, dif_neg h]

/-- The diagrammatic differential operators at two free colours commute: the legs of the two
open diagrams are glued to legs of different colours, in either order. -/
theorem diffOp_comm (c₁ c₂ : OpenSpace k) (f : TangleSpace k κ) :
    diffOp k s hs c₁ (diffOp k t ht c₂ f) = diffOp k t ht c₂ (diffOp k s hs c₁ f) := by
  induction c₁ using TangleSpace.induction_on with
  | h0 => simp
  | hof C₁ =>
    induction c₂ using TangleSpace.induction_on with
    | h0 => simp
    | hof C₂ =>
      induction f using TangleSpace.induction_on with
      | h0 => simp
      | hof D =>
        rw [diffOp_diffOp_of_of, diffOp_diffOp_of_of, TangleDiagram.diffOpTwo_comm]
      | hadd f g hf hg => simp only [map_add, hf, hg]
      | hsmul r f hf => simp only [map_smul, hf]
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end Jacobi

end
