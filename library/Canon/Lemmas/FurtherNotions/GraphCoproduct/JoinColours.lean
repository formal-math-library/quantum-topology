import Canon.Lemmas.FurtherNotions.GraphCoproduct.Closing

/-!
# Gluing the legs of equal colours

The legs of a coloured diagram are glued in pairs of equal colours, in all ways, a circle without
vertices counting `δ`. This map to the graphs without legs commutes with the coproduct when the
values of a circle on the two sides add up.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.joinLegs`: the gluing, for a graph with named legs.
* `FurtherNotions.GraphCoproduct.joinColours`: the gluing, for coloured diagrams.
* `FurtherNotions.GraphCoproduct.coproduct_joinColours`: its coproduct.
-/

open scoped TensorProduct
open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.GaussianParts LMO

noncomputable section

namespace FurtherNotions.GraphCoproduct

variable {k : Type*} [CommRing k] {p : ℕ} {L M : Type} [Fintype L] [DecidableEq L] [Fintype M]
  [DecidableEq M]

open Classical in
/-- Gluing the legs of a graph in pairs of equal colours, in all ways, every circle without vertices
counting `δ`. -/
def joinLegs (δ : k) (col : L → Colour p) : Space k L →ₗ[k] Space k Empty :=
  ∑ m : LegPairs L, if ∀ l, col (m.1 l) = col l then glueAll k δ m.1 m.2 else 0

/-- Renaming the legs and carrying the colours along does not change the value. -/
theorem joinLegs_relabelLegs (δ : k) (g : L ≃ M) {col : L → Colour p} {col' : M → Colour p}
    (h : ∀ l, col' (g l) = col l) (x : Space k L) :
    joinLegs δ col' (Space.relabelLegs k g x) = joinLegs δ col x := by
  classical
  let e : LegPairs L ≃ LegPairs M := (g.arrowCongr g).subtypeEquiv fun m =>
    ⟨fun hm l => by simp [hm], fun hm l => by
      have := hm (g l)
      simpa using this⟩
  have he : ∀ m l, (e m).1 (g l) = g (m.1 l) := fun m l => by simp [e]
  rw [joinLegs, joinLegs, LinearMap.sum_apply, LinearMap.sum_apply]
  refine (Fintype.sum_equiv e _ _ fun m => ?_).symm
  have hiff : (∀ l, col' ((e m).1 l) = col' l) ↔ ∀ l, col (m.1 l) = col l := by
    rw [g.surjective.forall]
    simp only [he, h]
  by_cases hm : ∀ l, col (m.1 l) = col l
  · rw [if_pos hm, if_pos (hiff.2 hm), glueAll_relabelLegs k δ g m.2 (e m).2 (he m)]
  · rw [if_neg hm, if_neg (mt hiff.1 hm)]
    rfl

/-- When no three legs have the same colour, the legs of equal colours are glued in one way. -/
theorem joinLegs_eq_pairGlue (δ : k) {col : L → Colour p} {f : L → ℕ}
    (hf : ∀ l l', col l = col l' ↔ f l = f l')
    (h : ∀ l l' r, l' ≠ l → f l' = f l → r ≠ l → f r = f l → r = l') :
    joinLegs δ col = pairGlue k δ f := by
  rw [joinLegs, pairGlue, Fintype.sum_eq_single ⟨partnerOn f, partnerOn_partnerOn f⟩, if_pos]
  · intro l
    by_cases hl : partnerOn f l = l
    · exact congrArg col hl
    · exact (hf _ _).2 (partnerOn_spec hl).1
  · intro m hm
    split_ifs with hc
    · refine glueAll_of_not k δ m.2 fun hne => hm (Subtype.ext (funext fun l => ?_))
      exact (partnerOn_eq_of (hne l) ((hf _ _).1 (hc l)) fun r hr hfr =>
        h l (m.1 l) r (hne l) ((hf _ _).1 (hc l)) hr hfr).symm
    · rfl

/-- Gluing the legs of coloured diagrams in pairs of equal colours, in all ways, every circle
without vertices counting `δ`. -/
def joinColours (δ : k) : TangleSpace k (colourKinds p) →ₗ[k] Space k Empty :=
  TangleSpace.lift (fun D => joinLegs δ D.site (D.graph.cls k))
    (fun D E h => by
      obtain ⟨f, g, hG, hl⟩ := h
      have e : E.graph.cls k = Space.relabelLegs k g (D.graph.cls k) := by
        rw [Space.relabelLegs_cls, ← Diagram.cls_relabel _ f, hG]
        refine congrArg (Diagram.cls k) (Diagram.map_map _ _ _ |>.trans
          (congrArg (fun e => D.graph.map e) ?_)).symm
        ext (⟨v, i⟩ | l) <;> rfl
      rw [e]
      exact joinLegs_relabelLegs δ g (site_of_iso g hl) _)
    (fun D v i j hij => by
      rw [← map_neg, ← Diagram.cls_swap_slots D.graph v hij]
      rfl)
    (fun D v w hD hvw => by
      rw [Diagram.cls_ihx D.graph hvw hD, map_add]
      rfl)
    (fun _ s _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ s _ hs _ => absurd hs (by simp [colourKinds]))

/-- The value on a diagram. -/
theorem joinColours_of (δ : k) (D : TangleDiagram (Colour p)) :
    joinColours δ (TangleSpace.of k _ D) = joinLegs δ D.site (D.graph.cls k) :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- **Gluing the legs of equal colours commutes with the coproduct.** -/
theorem coproduct_joinColours (δ₀ δ₁ : k) (x : TangleSpace k (colourKinds p)) :
    coproduct k (joinColours (δ₀ + δ₁) x) =
      TensorProduct.map (joinColours δ₀) (joinColours δ₁) (splitHom k p x) := by
  classical
  refine LinearMap.congr_fun (f := (coproduct k).toLinearMap ∘ₗ joinColours (δ₀ + δ₁))
    (g := TensorProduct.map (joinColours δ₀) (joinColours δ₁) ∘ₗ (splitHom k p).toLinearMap)
    (TangleSpace.hom_ext fun D => ?_) x
  let W : ∀ E : TangleDiagram (Colour p), LegPairs E.L → k := fun E m =>
    if ∀ l, E.site (m.1 l) = E.site l then 1 else 0
  have hs : ∀ δ (E : TangleDiagram (Colour p)), joinColours δ (TangleSpace.of k _ E) =
      ∑ m : LegPairs E.L, W E m • glueAll k δ m.1 m.2 (E.graph.cls k) := fun δ E => by
    rw [joinColours_of, joinLegs, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : ∀ l, E.site (m.1 l) = E.site l
    · simp only [W, if_pos h, one_smul]
    · simp only [W, if_neg h, zero_smul, LinearMap.zero_apply]
  have h := coproduct_sum_glueAll D W (fun c hc m₀ m₁ => ?_) δ₀ δ₁
  · simp only [← hs] at h
    refine h.trans ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, splitHom, AlgHom.ofLinearMap_apply,
      splitTensor, TangleSpace.map_splitMap, TangleSpace.splitMap_of]
    rfl
  · have hiff : (∀ l, D.site ((partsPairs D c hc m₀ m₁).1 l) = D.site l) ↔
        (∀ l, (D.part c hc 0).site (m₀.1 l) = (D.part c hc 0).site l) ∧
          ∀ l, (D.part c hc 1).site (m₁.1 l) = (D.part c hc 1).site l := by
      rw [(partLegEquiv D c hc).surjective.forall, Sum.forall]
      simp only [partsPairs_apply, site_part]
      exact Iff.rfl
    simp only [W, hiff]
    rw [ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl

end FurtherNotions.GraphCoproduct

end
