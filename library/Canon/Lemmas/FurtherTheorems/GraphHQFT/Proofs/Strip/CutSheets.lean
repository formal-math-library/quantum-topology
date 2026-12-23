/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutDress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matched
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move

/-!
# The weight of a composite for labels on its sheets

The sheets of a composite have the labels and states of those of both parts.  Then the weight of the
composite is a sum over the states of the marked points between the parts.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.weight_eq`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section

variable {W W₀ W₁ : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {Γ₀ : RibbonGraph W₀}
  {Γ₁ : RibbonGraph W₁} {L M N : Type} {tip₀ : L ⊕ M → Fin Γ₀.arcs × Bool}
  {tip₁ : M ⊕ N → Fin Γ₁.arcs × Bool} (K : RibbonGraph.Splitting Γ tip₀ tip₁) (a : M)

/-- Both strips at an inserted coupon are next to each other. -/
theorem RibbonGraph.Splitting.next_bottom : Leg.next (K.bottom a, true) = (K.top a, false) := by
  simp [Leg.next, nextSide, bottom, top, K.length_bottom, K.length_top]

end

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {L M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism L M} {P' : ColouredCobordism M N} {Q : ColouredCobordism L N}
  {D : P.Composite P' Q}

/-- The weight of a graph for objects and states that are those of labels on its sheets. -/
theorem Dress.openWeight_eq_weight {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type}
    {tip : ι → Fin Γ.arcs × Bool} (d : Dress (Grading.GCentre.forget γ) Γ tip)
    {ρ ρ' : Γ.Flank → Bool} (hρ : ρ = ρ') {out : ι → Bool} {b : ι → ℕ}
    {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C} {s : Γ.Leg ⊕ ι → Bool → Bool → ℕ} {R : Reps k γ}
    {tri : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W)} {χ : W.W → R.Label} {t : W.W → ℕ}
    (h : ∀ h near o i, ob h near o i =
      R.obj (χ (tri ((endOf tip h, !o), near) (sideMiddlePoint i))))
    (h' : ∀ h near o, s h near o = t (tri ((endOf tip h, !o), near) stdSimplex.barycenter)) :
    d.openWeight (k := k) ρ out b ob s = d.weight ρ' out b R tri χ t := by
  obtain rfl := hρ
  obtain rfl : ob = _ := funext fun _ => funext fun _ => funext fun _ => funext fun _ => h _ _ _ _
  obtain rfl : s = _ := funext fun _ => funext fun _ => funext fun _ => h' _ _ _
  rfl

namespace ColouredCobordism.Composite.Choice

open RibbonGraph

variable {a : Frame L} {b : Frame M} {c : Frame N}
  (d : D.Choice a b c) (ha : P.source.Fits a) (hb : P.target.Fits b) (hb' : P'.source.Fits b)
  (hc : P'.target.Fits c) (ha' : Q.source.Fits a) (hc' : Q.target.Fits c)
  (hA : ∀ h, ∀ p ∈ stripBox, block ((D.part₀.arc h.1, h.2), false)
    ((d.whole.strips.map (D.part₀.arc h.1, h.2) p).1, 0,
      (d.whole.strips.map (D.part₀.arc h.1, h.2) p).2) =
    D.j₀ (block (h, false) ((d.left.strips.map h p).1, 0, (d.left.strips.map h p).2)))
  (hA' : ∀ h, ∀ p ∈ stripBox, block ((D.part₁.arc h.1, h.2), false)
    ((d.whole.strips.map (D.part₁.arc h.1, h.2) p).1, 0,
      (d.whole.strips.map (D.part₁.arc h.1, h.2) p).2) =
    D.j₁ (block (h, false) ((d.right.strips.map h p).1, 0, (d.right.strips.map h p).2)))
  (hS : IsGCentreConstruction γ S) (hγ : γ.IsGFusion k) {R : Reps k γ}

variable
  (hρ : ∀ a : P.graph.Flank, d.whole.rises ((D.part₀.arc a.1.1, a.1.2), a.2) = d.left.rises a)
  (hρ' : ∀ a : P'.graph.Flank, d.whole.rises ((D.part₁.arc a.1.1, a.1.2), a.2) = d.right.rises a)
  {χ : Q.space.W → R.Label} {s : Q.space.W → ℕ} {χ₀ : P.space.W → R.Label} {s₀ : P.space.W → ℕ}
  {χ₁ : P'.space.W → R.Label} {s₁ : P'.space.W → ℕ} (h₀ : ∀ (a : P.graph.Flank) near q,
    χ (d.whole.sheet (((D.part₀.arc a.1.1, a.1.2), a.2), near) q) = χ₀ (d.left.sheet (a, near) q) ∧
    s (d.whole.sheet (((D.part₀.arc a.1.1, a.1.2), a.2), near) q) = s₀ (d.left.sheet (a, near) q))
  (h₁ : ∀ (a : P'.graph.Flank) near q,
    χ (d.whole.sheet (((D.part₁.arc a.1.1, a.1.2), a.2), near) q) = χ₁ (d.right.sheet (a, near) q) ∧
    s (d.whole.sheet (((D.part₁.arc a.1.1, a.1.2), a.2), near) q) = s₁ (d.right.sheet (a, near) q))

include ha hb hb' hc ha' hc' hA hA' hγ hρ hρ' h₀ h₁ in
/-- **The weight of a composite** whose colours are turned back is the sum over the states of the
marked points between the parts of the products of the weights of both parts. -/
theorem weight_eq (n : L.marks ⊕ N.marks → ℕ) :
    ((d.whole.gdress.gauge fun s => (d.turn s)⁻¹).toDress hS).weight (k := k) d.whole.rises
        (Sum.elim (fun _ => false) fun _ => true) n R d.whole.sheet χ s =
      ∑ᶠ m : M.marks → ℕ, (d.left.dress hS).weight (k := k) d.left.rises
          (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun l => n (.inl l)) m) R
            d.left.sheet χ₀ s₀ *
        (d.right.dress hS).weight (k := k) d.right.rises (Sum.elim (fun _ => false) fun _ => true)
          (Sum.elim m fun l => n (.inr l)) R d.right.sheet χ₁ s₁ := by
  have := L.finite_marks.to_subtype
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  have H := (d.dressSplitting ha hb hb' hc ha' hc' hA hA' hS).openWeight_eq hγ
    (isMatched R.obj χ d.whole.strips d.whole.rises) (fun m => ?_) n d.whole.rises
    (Dress.isJoined R.obj χ d.whole.strips d.whole.rises Q.tip) P.bijective_endOf P'.bijective_endOf
    (fun h near o => s (d.whole.sheet ((endOf Q.tip h, !o), near) stdSimplex.barycenter))
  · refine H.trans (finsum_congr fun m => ?_)
    rw [← d.left.toDress_gdress hS, ← d.right.toDress_gdress hS]
    exact congrArg₂ (· * ·)
      (Dress.openWeight_eq_weight _ (funext hρ) (fun h near o i => congrArg R.obj
        ((congrArg (fun h => χ (d.whole.sheet ((h, !o), near) _))
          ((d.leftTurn ha hb ha' hA).endOf_eq h)).trans (h₀ (_, !o) near _).1)) fun h near o =>
        (congrArg (fun h => s (d.whole.sheet ((h, !o), near) _))
          ((d.leftTurn ha hb ha' hA).endOf_eq h)).trans (h₀ (_, !o) near _).2)
      (Dress.openWeight_eq_weight _ (funext hρ') (fun h near o i => congrArg R.obj
        ((congrArg (fun h => χ (d.whole.sheet ((h, !o), near) _))
          ((d.rightTurn hb' hc hc' hA').endOf_eq h)).trans (h₁ (_, !o) near _).1)) fun h near o =>
        (congrArg (fun h => s (d.whole.sheet ((h, !o), near) _))
          ((d.rightTurn hb' hc hc' hA').endOf_eq h)).trans (h₁ (_, !o) near _).2)
  · have h := d.whole.strips.face_next d.whole.rises (D.splitting.bottom m, true)
    rw [D.splitting.next_bottom] at h
    exact congrArg (fun w => R.obj (χ w)) h.symm

end ColouredCobordism.Composite.Choice

end FurtherTheory.GraphHQFT

end
