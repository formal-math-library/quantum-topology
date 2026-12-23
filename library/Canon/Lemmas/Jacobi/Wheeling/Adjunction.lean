import Canon.Lemmas.Jacobi.Wheeling.ChainGlue
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# The operator of a diagram on a disjoint union

Let `c` and `ω` be elements of the algebra of open diagrams and let `f` be an element of a space
of diagrams with a free colour `s`. When `c` is glued into the disjoint union `ω ⊔ f`, with the
legs of `ω` placed at `s`, and only the diagrams without legs at `s` are kept, every leg of `ω`
has been glued to a leg of `c`. So the result is obtained as well by gluing `ω` into `c` first and
then what is left of `c` into `f`:

`legFree (∂_c (ω ⊔ f)) = legFree (∂_{∂_ω c} f)`,

where `legFree` is the projection onto the diagrams without legs at `s`. This is the adjunction
between the disjoint union with `ω` and the operator `∂_ω`, for the pairing of open diagrams
with diagrams given by gluing all legs.

## Main results

* `Jacobi.TangleDiagram.legFree_diffOp_unionAt`: the identity for three diagrams.
* `Jacobi.legFree_diffOp_union`: the identity on the spaces of diagrams.
-/

namespace Jacobi

namespace Diagram

variable {L₂ L₃ L₄ : Type*} [Fintype L₂] [DecidableEq L₂] [Fintype L₃] [DecidableEq L₃]
  [DecidableEq L₄]

/-- The legs left free by gluing at once, listed from a list of legs in `L₂` followed by a list
of legs in `L₄`, are the legs left free by the second stage, listed from the second list: no leg
in `L₂` is left free. -/
theorem filterMap_chainEmb (ψ : L₂ ↪ L₃) (χ : {x : L₂ ⊕ L₃ // matching ψ x = x} ↪ L₄)
    (ws : List L₂) (ls : List L₄) :
    (ws.map Sum.inl ++ ls.map Sum.inr).filterMap (fun l =>
        if hl : matching (chainEmb ψ χ) (Sum.inr l) = Sum.inr l then
          some (⟨Sum.inr l, hl⟩ : {x : L₃ ⊕ (L₂ ⊕ L₄) // matching (chainEmb ψ χ) x = x})
        else none)
      = (ls.filterMap (fun l =>
          if hl : matching χ (Sum.inr l) = Sum.inr l then
            some (⟨Sum.inr l, hl⟩ :
              {y : {x : L₂ ⊕ L₃ // matching ψ x = x} ⊕ L₄ // matching χ y = y})
          else none)).map (chainLegEquiv ψ χ) := by
  have hnil : (ws.map Sum.inl).filterMap (fun l =>
      if hl : matching (chainEmb ψ χ) (Sum.inr l) = Sum.inr l then
        some (⟨Sum.inr l, hl⟩ : {x : L₃ ⊕ (L₂ ⊕ L₄) // matching (chainEmb ψ χ) x = x})
      else none) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun l hl => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hl
    refine dif_neg fun h => ?_
    rw [← chainEmb_apply ψ χ w, matching_inr_apply] at h
    exact Sum.inl_ne_inr h
  rw [List.filterMap_append, hnil, List.nil_append, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun l _ => ?_
  by_cases hl₂ : matching χ (Sum.inr l) = Sum.inr l
  · have hl : matching (chainEmb ψ χ) (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inr l) :=
      (chainLegEquiv ψ χ ⟨Sum.inr l, hl₂⟩).2
    simp only [Function.comp, dif_pos hl, dif_pos hl₂, Option.map_some]
    rfl
  · have hl : ¬ matching (chainEmb ψ χ) (Sum.inr (Sum.inr l)) = Sum.inr (Sum.inr l) := by
      intro hl
      apply hl₂
      refine matching_inr_of_not_exists χ ?_
      rintro ⟨x, rfl⟩
      rw [← chainEmb_freeLeg ψ χ x, matching_inr_apply] at hl
      exact Sum.inl_ne_inr hl
    simp only [Function.comp, dif_neg hl, dif_neg hl₂, Option.map_none]

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} [DecidableEq S] {C W : TangleDiagram Unit} {F : TangleDiagram S} (s : S)

/-- Gluing at once attaches the legs of `C` to legs of `W ⊔ F` at the site `s` exactly when the
second stage attaches the legs left of `C` to legs of `F` at `s`: the legs of `W` all lie at
`s`. -/
theorem forall_chainEmb_mem_legs_iff (ψ : W.L ↪ C.L)
    (χ : {x : W.L ⊕ C.L // matching ψ x = x} ↪ F.L) :
    (∀ l, chainEmb ψ χ l ∈ (unionAt s W F).legs s) ↔ ∀ x, χ x ∈ F.legs s := by
  constructor
  · intro h x
    have h1 := h (freeLeg ψ x)
    rw [chainEmb_freeLeg] at h1
    exact (inr_mem_unionAt_legs s W F _ s).mp h1
  · intro h l
    by_cases hl : ∃ w, ψ w = l
    · obtain ⟨w, rfl⟩ := hl
      rw [chainEmb_apply]
      exact (inl_mem_unionAt_legs s W F w s).mpr rfl
    · have h1 : chainEmb ψ χ l = Sum.inr (χ ⟨Sum.inr l, matching_inr_of_not_exists ψ hl⟩) :=
        chainEmb_freeLeg ψ χ ⟨Sum.inr l, matching_inr_of_not_exists ψ hl⟩
      rw [h1]
      exact (inr_mem_unionAt_legs s W F _ s).mpr (h _)

/-- If `C` can be glued into the disjoint union of `W` and `F` along the gluing at once of two
stages, then `W` can be glued into `C` along the first stage. -/
theorem GlueAdmissible.of_chainEmb {ψ : W.L ↪ C.L}
    {χ : {x : W.L ⊕ C.L // matching ψ x = x} ↪ F.L}
    (h : C.GlueAdmissible (unionAt s W F) (chainEmb ψ χ)) : W.GlueAdmissible C ψ := by
  obtain ⟨h, hpr, hl⟩ := h
  have hv₁ : (W.graph.sum C.graph).GlueValid (matching ψ) :=
    glueValid_of_involutive _ (matching_matching _)
  have hv₂ : (((W.graph.sum C.graph).glue (matching ψ) hv₁).sum F.graph).GlueValid
      (matching χ) := glueValid_of_involutive _ (matching_matching _)
  have hg := glue_chain W.graph C.graph F.graph ψ χ hv₁ h hv₂
  have hp := (glueProper_chain_iff W.graph C.graph F.graph ψ χ hv₁).mp hpr
  refine ⟨hv₁, hp.1, ?_⟩
  have hl' : ∀ v : C.V ⊕ (W.V ⊕ F.V), ∃ l,
      (((((W.graph.sum C.graph).glue (matching ψ) hv₁).sum F.graph).glue (matching χ) hv₂).map
        (halfEdgeEquiv (chainVertexEquiv W.V C.V F.V) (chainLegEquiv ψ χ))).Linked
          (Sum.inl v) (Sum.inr l) := by
    rw [← hg]
    exact hl
  exact exists_linked_left_of_glue_sum _ F.graph χ hv₂
    ((forall_exists_linked_map_iff _ _ _).mp hl')

/-- `C` can be glued into the disjoint union of `W` and `F` along the gluing at once of two
stages exactly when the diagram obtained by gluing `W` into `C` can be glued into `F` along the
second stage. -/
theorem glueAdmissible_chainEmb_iff (ψ : W.L ↪ C.L) (h₁ : W.GlueAdmissible C ψ)
    (χ : {x : W.L ⊕ C.L // matching ψ x = x} ↪ F.L) :
    C.GlueAdmissible (unionAt s W F) (chainEmb ψ χ)
      ↔ (W.glueInto C ψ h₁).GlueAdmissible F χ := by
  have hv : (C.graph.sum (W.graph.sum F.graph)).GlueValid (matching (chainEmb ψ χ)) :=
    glueValid_of_involutive _ (matching_matching _)
  have hv₂ : (((W.graph.sum C.graph).glue (matching ψ) h₁.fst).sum F.graph).GlueValid
      (matching χ) := glueValid_of_involutive _ (matching_matching _)
  have hg := glue_chain W.graph C.graph F.graph ψ χ h₁.fst hv hv₂
  have hp := glueProper_chain_iff W.graph C.graph F.graph ψ χ h₁.fst
  constructor
  · rintro ⟨h, hpr, hl⟩
    refine ⟨hv₂, (hp.mp hpr).2, ?_⟩
    have hl' : ∀ v : C.V ⊕ (W.V ⊕ F.V), ∃ l,
        (((((W.graph.sum C.graph).glue (matching ψ) h₁.fst).sum F.graph).glue (matching χ)
          hv₂).map (halfEdgeEquiv (chainVertexEquiv W.V C.V F.V) (chainLegEquiv ψ χ))).Linked
            (Sum.inl v) (Sum.inr l) := by
      rw [← hg]
      exact hl
    exact (forall_exists_linked_map_iff _ _ _).mp hl'
  · rintro ⟨h₂, hpr, hl⟩
    refine ⟨hv, hp.mpr ⟨h₁.snd.1, hpr⟩, ?_⟩
    have hl' : ∀ v : C.V ⊕ (W.V ⊕ F.V), ∃ l,
        (((((W.graph.sum C.graph).glue (matching ψ) h₁.fst).sum F.graph).glue (matching χ)
          hv₂).map (halfEdgeEquiv (chainVertexEquiv W.V C.V F.V) (chainLegEquiv ψ χ))).Linked
            (Sum.inl v) (Sum.inr l) :=
      (forall_exists_linked_map_iff _ _ _).mpr hl
    rw [← hg] at hl'
    exact hl'

/-- Gluing `W` into `C` and then the result into `F` gives the diagram obtained by gluing `C`
into the disjoint union of `W` and `F` at once. -/
theorem iso_glueInto_chainEmb (κ : S → SiteKind) (ψ : W.L ↪ C.L) (h₁ : W.GlueAdmissible C ψ)
    (χ : {x : W.L ⊕ C.L // matching ψ x = x} ↪ F.L)
    (h₂ : (W.glueInto C ψ h₁).GlueAdmissible F χ)
    (h : C.GlueAdmissible (unionAt s W F) (chainEmb ψ χ)) :
    Iso κ ((W.glueInto C ψ h₁).glueInto F χ h₂)
      (C.glueInto (unionAt s W F) (chainEmb ψ χ) h) := by
  refine ⟨chainVertexEquiv W.V C.V F.V, chainLegEquiv ψ χ, ?_, fun t => ?_⟩
  · exact glue_chain W.graph C.graph F.graph ψ χ h₁.fst h.fst h₂.fst
  · refine SiteKind.SameLegs.of_eq _ ?_
    have hlegs : (unionAt s W F).legs t
        = (if t = s then W.legs () else []).map Sum.inl ++ (F.legs t).map Sum.inr := by
      change (if t = s then (W.legs ()).map Sum.inl else []) ++ (F.legs t).map Sum.inr = _
      split_ifs <;> rfl
    change ((unionAt s W F).legs t).filterMap _ = _
    rw [hlegs]
    exact filterMap_chainEmb ψ χ _ (F.legs t)

/-- If a leg of `W` is not reached when `C` is glued into the disjoint union of `W` and `F`, the
diagram obtained has a leg at the site `s`. -/
theorem numLegs_glueInto_unionAt_ne_zero {φ : C.L ↪ W.L ⊕ F.L}
    (h : C.GlueAdmissible (unionAt s W F) φ) {w : W.L} (hw : ∀ l, φ l ≠ Sum.inl w) :
    (C.glueInto (unionAt s W F) φ h).numLegs s ≠ 0 := by
  have hfix : matching φ (Sum.inr (Sum.inl w)) = Sum.inr (Sum.inl w) :=
    matching_inr_of_not_exists φ fun ⟨l, hl⟩ => hw l hl
  have hmem : (⟨Sum.inr (Sum.inl w), hfix⟩ : {x : C.L ⊕ (W.L ⊕ F.L) // matching φ x = x})
      ∈ (C.glueInto (unionAt s W F) φ h).legs s :=
    (mem_legs_glueInto_iff h s _).mpr ((inl_mem_unionAt_legs s W F w s).mpr rfl)
  intro h0
  rw [TangleDiagram.numLegs, List.length_eq_zero_iff] at h0
  rw [h0] at hmem
  exact List.not_mem_nil hmem

variable (C W F) (k : Type*) [CommRing k] (κ : S → SiteKind)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- Among the diagrams obtained by gluing `C` into the disjoint union of `W` and `F`, those
without legs at the site `s` are the diagrams obtained by gluing `W` into `C` and then the
result into `F`: `legFree (∂_C (W ⊔ F)) = legFree (∂_{∂_W C} F)`. -/
theorem legFree_diffOp_unionAt :
    TangleSpace.legFree κ s hs (C.diffOp k κ s (unionAt s W F))
      = ∑ ψ : W.L ↪ C.L,
          if h : (∀ l, ψ l ∈ C.legs ()) ∧ W.GlueAdmissible C ψ then
            TangleSpace.legFree κ s hs ((W.glueInto C ψ h.2).diffOp k κ s F)
          else 0 := by
  rw [TangleDiagram.map_diffOp]
  refine (sum_chainEmb (L₂ := W.L) (L₃ := C.L) (L₄ := F.L) _ ?_).trans ?_
  · rintro φ ⟨w, hw⟩
    by_cases h : (∀ l, φ l ∈ (unionAt s W F).legs s) ∧ C.GlueAdmissible (unionAt s W F) φ
    · refine (dif_pos h).trans ?_
      rw [TangleSpace.legFree_of]
      exact if_neg (numLegs_glueInto_unionAt_ne_zero s h.2 hw)
    · exact dif_neg h
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    by_cases h₁ : (∀ l, ψ l ∈ C.legs ()) ∧ W.GlueAdmissible C ψ
    · rw [dif_pos h₁, TangleDiagram.map_diffOp]
      refine Finset.sum_congr rfl fun χ _ => ?_
      exact dite_zero_congr
        (and_congr (forall_chainEmb_mem_legs_iff s ψ χ) (glueAdmissible_chainEmb_iff s ψ h₁.2 χ))
        fun h h' => congrArg (TangleSpace.legFree κ s hs)
          (TangleSpace.of_iso (k := k) (iso_glueInto_chainEmb s κ ψ h₁.2 χ h.2 h'.2))
    · rw [dif_neg h₁]
      refine Finset.sum_eq_zero fun χ _ => dif_neg ?_
      rintro ⟨-, ha⟩
      exact h₁ ⟨fun l => C.mem_legs_unit _, GlueAdmissible.of_chainEmb s ha⟩

end TangleDiagram

open TangleSpace in
/-- The adjunction between the disjoint union and the diagrammatic differential operators: for
`c` and `ω` in the algebra of open diagrams and `f` in a space of diagrams with a free colour
`s`, the diagrams without legs at `s` in `∂_c (ω ⊔ f)` are those in `∂_{∂_ω c} f`. -/
theorem legFree_diffOp_union {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type}
    [DecidableEq S] (κ : S → SiteKind) (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (c ω : OpenSpace k)
    (f : TangleSpace k κ) :
    legFree κ s hs (diffOp k s hs c (union k κ s hs ω f))
      = legFree κ s hs (diffOp k s hs (diffOp k () (Or.inl rfl) ω c) f) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction ω using induction_on with
    | h0 => simp
    | hof W =>
      induction f using induction_on with
      | h0 => simp
      | hof F =>
        rw [union_of_of, diffOp_of_of, diffOp_of_of, TangleDiagram.legFree_diffOp_unionAt]
        have h := TangleDiagram.map_diffOp k ()
          (legFree κ s hs ∘ₗ (diffOp k s hs).flip (of k κ F)) W C
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, diffOp_of_of] at h
        exact h.symm
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul r x hx => simp only [map_smul, hx]
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end Jacobi
