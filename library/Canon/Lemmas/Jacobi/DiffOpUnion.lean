import Canon.Lemmas.Jacobi.GlueStages
import Canon.Lemmas.Jacobi.GlueLinked
import Canon.Lemmas.Jacobi.JoinEmbSum
import Canon.Jacobi.UnionAt

/-!
# The operator of a disjoint union is the composite of the operators

Gluing all legs of the disjoint union of two open diagrams `C₁` and `C₂` to legs of a diagram
`D` is the same as gluing the legs of `C₂` first and then the legs of `C₁` to legs that stayed
free. Hence the sum over all ways of gluing `C₁ ⊔ C₂` into `D` is the sum, over the ways of
gluing `C₂` into `D`, of the sums over the ways of gluing `C₁` into the result
(`Jacobi.TangleDiagram.diffOp_unionAt`): the operator of `C₁ ⊔ C₂` is the composite of the
operators of `C₁` and `C₂`.
-/

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} (C₁ C₂ : TangleDiagram Unit) (D : TangleDiagram S)

/-- A leg that is left after the open diagram `C` is glued into `D` lies at the site `s` exactly
when it does so as a leg of `D`. -/
theorem mem_legs_glueInto_iff {C : TangleDiagram Unit} {D : TangleDiagram S} {φ : C.L ↪ D.L}
    (h : C.GlueAdmissible D φ) (s : S) (x : {x : C.L ⊕ D.L // matching φ x = x}) :
    x ∈ (C.glueInto D φ h).legs s ↔ freeLeg φ x ∈ D.legs s := by
  change x ∈ (D.legs s).filterMap _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hx⟩
    by_cases hfix : matching φ (Sum.inr l) = Sum.inr l
    · rw [dif_pos hfix] at hx
      rw [← Option.some.inj hx]
      exact hl
    · rw [dif_neg hfix] at hx
      exact absurd hx (by simp)
  · intro hx
    refine ⟨freeLeg φ x, hx, ?_⟩
    have hfix : matching φ (Sum.inr (freeLeg φ x)) = Sum.inr (freeLeg φ x) := by
      rw [inr_freeLeg]
      exact x.2
    rw [dif_pos hfix]
    exact congrArg some (Subtype.ext (inr_freeLeg φ x))

variable {C₁ C₂ D}

/-- If the disjoint union of `C₁` and `C₂` can be glued into `D`, then `C₂` alone can be glued
into `D` along the same legs. -/
theorem GlueAdmissible.of_unionAt {φ₂ : C₂.L ↪ D.L}
    {φ₁ : C₁.L ↪ {x : C₂.L ⊕ D.L // matching φ₂ x = x}}
    (h : (unionAt () C₁ C₂).GlueAdmissible D (joinEmb φ₂ φ₁)) : C₂.GlueAdmissible D φ₂ := by
  obtain ⟨h, hpr, hl⟩ := h
  have hv₂ : (C₂.graph.sum D.graph).GlueValid (matching φ₂) :=
    glueValid_of_involutive _ (matching_matching _)
  have hv₁ : (C₁.graph.sum ((C₂.graph.sum D.graph).glue (matching φ₂) hv₂)).GlueValid
      (matching φ₁) := glueValid_of_involutive _ (matching_matching _)
  have hg := glue_sum_sum C₁.graph C₂.graph D.graph φ₂ φ₁ hv₂ h hv₁
  have hp := (glueProper_sum_sum_iff C₁.graph C₂.graph D.graph φ₂ φ₁ hv₂).mp hpr
  refine ⟨hv₂, hp.1, ?_⟩
  have hl' : ∀ v : (C₁.V ⊕ C₂.V) ⊕ D.V, ∃ l,
      (((C₁.graph.sum ((C₂.graph.sum D.graph).glue (matching φ₂) hv₂)).glue (matching φ₁)
        hv₁).map (halfEdgeEquiv (Equiv.sumAssoc C₁.V C₂.V D.V).symm
          (stageLegEquiv φ₂ φ₁))).Linked (Sum.inl v) (Sum.inr l) := by
    rw [← hg]
    exact hl
  exact exists_linked_of_glue_sum C₁.graph _ φ₁ hv₁
    ((forall_exists_linked_map_iff _ _ _).mp hl')

/-- The disjoint union of `C₁` and `C₂` can be glued into `D` exactly when `C₁` can be glued into
the diagram obtained by gluing `C₂` into `D`. -/
theorem glueAdmissible_unionAt_iff (φ₂ : C₂.L ↪ D.L) (h₂ : C₂.GlueAdmissible D φ₂)
    (φ₁ : C₁.L ↪ {x : C₂.L ⊕ D.L // matching φ₂ x = x}) :
    (unionAt () C₁ C₂).GlueAdmissible D (joinEmb φ₂ φ₁)
      ↔ C₁.GlueAdmissible (C₂.glueInto D φ₂ h₂) φ₁ := by
  have hv : ((C₁.graph.sum C₂.graph).sum D.graph).GlueValid (matching (joinEmb φ₂ φ₁)) :=
    glueValid_of_involutive _ (matching_matching _)
  have hv₁ : (C₁.graph.sum ((C₂.graph.sum D.graph).glue (matching φ₂) h₂.fst)).GlueValid
      (matching φ₁) := glueValid_of_involutive _ (matching_matching _)
  have hg := glue_sum_sum C₁.graph C₂.graph D.graph φ₂ φ₁ h₂.fst hv hv₁
  have hp := glueProper_sum_sum_iff C₁.graph C₂.graph D.graph φ₂ φ₁ h₂.fst
  constructor
  · rintro ⟨h, hpr, hl⟩
    refine ⟨hv₁, (hp.mp hpr).2, ?_⟩
    have hl' : ∀ v : (C₁.V ⊕ C₂.V) ⊕ D.V, ∃ l,
        (((C₁.graph.sum ((C₂.graph.sum D.graph).glue (matching φ₂) h₂.fst)).glue (matching φ₁)
          hv₁).map (halfEdgeEquiv (Equiv.sumAssoc C₁.V C₂.V D.V).symm
            (stageLegEquiv φ₂ φ₁))).Linked (Sum.inl v) (Sum.inr l) := by
      rw [← hg]
      exact hl
    exact (forall_exists_linked_map_iff _ _ _).mp hl'
  · rintro ⟨h₁, hpr, hl⟩
    refine ⟨hv, hp.mpr ⟨h₂.snd.1, hpr⟩, ?_⟩
    have hl' : ∀ v : (C₁.V ⊕ C₂.V) ⊕ D.V, ∃ l,
        (((C₁.graph.sum ((C₂.graph.sum D.graph).glue (matching φ₂) h₂.fst)).glue (matching φ₁)
          hv₁).map (halfEdgeEquiv (Equiv.sumAssoc C₁.V C₂.V D.V).symm
            (stageLegEquiv φ₂ φ₁))).Linked (Sum.inl v) (Sum.inr l) :=
      (forall_exists_linked_map_iff _ _ _).mpr hl
    rw [← hg] at hl'
    exact hl'

/-- The legs left free by gluing at once, listed from a list of legs, are the legs left free
by the two stages, listed from the same list. -/
theorem filterMap_joinEmb {L₁ L₂ M : Type*} [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
    [DecidableEq L₂] [DecidableEq M] (φ₂ : L₂ ↪ M)
    (φ₁ : L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}) (ls : List M) :
    ls.filterMap (fun l =>
        if hl : matching (joinEmb φ₂ φ₁) (Sum.inr l) = Sum.inr l then
          some (⟨Sum.inr l, hl⟩ : {x : (L₁ ⊕ L₂) ⊕ M // matching (joinEmb φ₂ φ₁) x = x})
        else none)
      = ((ls.filterMap (fun l =>
          if hl : matching φ₂ (Sum.inr l) = Sum.inr l then
            some (⟨Sum.inr l, hl⟩ : {x : L₂ ⊕ M // matching φ₂ x = x})
          else none)).filterMap (fun x =>
          if hx : matching φ₁ (Sum.inr x) = Sum.inr x then
            some (⟨Sum.inr x, hx⟩ :
              {y : L₁ ⊕ {x : L₂ ⊕ M // matching φ₂ x = x} // matching φ₁ y = y})
          else none)).map (stageLegEquiv φ₂ φ₁) := by
  rw [List.filterMap_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun l _ => ?_
  by_cases hl₂ : matching φ₂ (Sum.inr l) = Sum.inr l
  · by_cases hl₁ : matching φ₁ (Sum.inr ⟨Sum.inr l, hl₂⟩) = Sum.inr ⟨Sum.inr l, hl₂⟩
    · have hl : matching (joinEmb φ₂ φ₁) (Sum.inr l) = Sum.inr l :=
        (stageLegEquiv φ₂ φ₁ ⟨Sum.inr ⟨Sum.inr l, hl₂⟩, hl₁⟩).2
      simp only [dif_pos hl, dif_pos hl₂, Option.bind_some, dif_pos hl₁, Option.map_some]
      rfl
    · have hl : ¬ matching (joinEmb φ₂ φ₁) (Sum.inr l) = Sum.inr l := by
        intro hl
        apply hl₁
        have := ((stageLegEquiv φ₂ φ₁).symm ⟨Sum.inr l, hl⟩).2
        exact this
      simp only [dif_neg hl, dif_pos hl₂, Option.bind_some, dif_neg hl₁, Option.map_none]
  · have hl : ¬ matching (joinEmb φ₂ φ₁) (Sum.inr l) = Sum.inr l := by
      intro hl
      apply hl₂
      refine matching_inr_of_not_exists φ₂ ?_
      rintro ⟨l₂, rfl⟩
      rw [← joinEmb_inr φ₂ φ₁ l₂, matching_inr_apply] at hl
      exact Sum.inl_ne_inr hl
    simp only [dif_neg hl, dif_neg hl₂, Option.bind_none, Option.map_none]

/-- Gluing `C₂` into `D` and then `C₁` into the result gives the diagram obtained by gluing the
disjoint union of `C₁` and `C₂` into `D` at once. -/
theorem iso_glueInto_unionAt (κ : S → SiteKind) (φ₂ : C₂.L ↪ D.L) (h₂ : C₂.GlueAdmissible D φ₂)
    (φ₁ : C₁.L ↪ {x : C₂.L ⊕ D.L // matching φ₂ x = x})
    (h₁ : C₁.GlueAdmissible (C₂.glueInto D φ₂ h₂) φ₁)
    (h : (unionAt () C₁ C₂).GlueAdmissible D (joinEmb φ₂ φ₁)) :
    Iso κ (C₁.glueInto (C₂.glueInto D φ₂ h₂) φ₁ h₁)
      ((unionAt () C₁ C₂).glueInto D (joinEmb φ₂ φ₁) h) := by
  refine ⟨(Equiv.sumAssoc C₁.V C₂.V D.V).symm, stageLegEquiv φ₂ φ₁, ?_, fun s => ?_⟩
  · exact glue_sum_sum C₁.graph C₂.graph D.graph φ₂ φ₁ h₂.fst h.fst h₁.fst
  · exact SiteKind.SameLegs.of_eq _ (filterMap_joinEmb φ₂ φ₁ (D.legs s))

variable (C₁ C₂ D) (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)

/-- The sum over the ways of gluing the disjoint union of `C₁` and `C₂` into `D` is the sum, over
the ways of gluing `C₂` into `D`, of the sums over the ways of gluing `C₁` into the result:
`∂_{C₁ ⊔ C₂} D = ∂_{C₁} (∂_{C₂} D)`. -/
theorem diffOp_unionAt :
    (unionAt () C₁ C₂).diffOp k κ s D
      = ∑ φ₂ : C₂.L ↪ D.L,
          if h : (∀ l, φ₂ l ∈ D.legs s) ∧ C₂.GlueAdmissible D φ₂ then
            C₁.diffOp k κ s (C₂.glueInto D φ₂ h.2)
          else 0 := by
  unfold diffOp
  refine (sum_joinEmb (L₁ := C₁.L) (L₂ := C₂.L) (M := D.L) _).trans ?_
  refine Finset.sum_congr rfl fun φ₂ _ => ?_
  by_cases h₂ : (∀ l, φ₂ l ∈ D.legs s) ∧ C₂.GlueAdmissible D φ₂
  · rw [dif_pos h₂]
    refine Finset.sum_congr rfl fun φ₁ _ => ?_
    have hsite : (∀ l, joinEmb φ₂ φ₁ l ∈ D.legs s)
        ↔ ∀ l, φ₁ l ∈ (C₂.glueInto D φ₂ h₂.2).legs s := by
      constructor
      · intro h l
        exact (mem_legs_glueInto_iff h₂.2 s _).mpr (h (Sum.inl l))
      · rintro h (l | l)
        · exact (mem_legs_glueInto_iff h₂.2 s _).mp (h l)
        · exact h₂.1 l
    exact dite_zero_congr (and_congr hsite (glueAdmissible_unionAt_iff φ₂ h₂.2 φ₁))
      fun h h' => TangleSpace.of_iso (k := k) (iso_glueInto_unionAt κ φ₂ h₂.2 φ₁ h.2 h'.2)
  · rw [dif_neg h₂]
    refine Finset.sum_eq_zero fun φ₁ _ => dif_neg ?_
    rintro ⟨hs, ha⟩
    exact h₂ ⟨fun l => hs (Sum.inr l), GlueAdmissible.of_unionAt ha⟩

end TangleDiagram

end Jacobi
