/-
Weights of coloured slab foams do not see decorations.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsCongr
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix

/-!
# Slab foams and decorations

The stack of slab foams and the weights of their colourings are read off the undecorated foams, so
slab foams that differ only in their decorations have the same transfer weights.

* `GlFoam.SlabFoam.stack_congr_left`, `GlFoam.SlabFoam.stack_congr_right`: the stacks.
* `GlFoam.SlabFoam.transferWeight_congr_toFoam`: the weights.
-/

namespace Supplements.FoamStack

open GlFoam

/-- The foam that underlies a stack is made of the data of the two undecorated foams. -/
theorem exists_toFoam_stack {Γ Γ' Γ'' : PlaneWeb} (W : SlabFoam Γ Γ') (G : SlabFoam Γ' Γ'') :
    ∃ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁, (W.stack G).toFoam =
      ⟨W.numTriangles + G.numTriangles, W.stackVertex G, W.stackNext G, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
        W.stackThickness G, h₈, h₉, h₁₀, h₁₁⟩ :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩

end Supplements.FoamStack

namespace GlFoam

open Triangulation Supplements.FoamStack

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- A stack does not see the decorations of its lower foam. -/
theorem SlabFoam.stack_congr_left {W W' : SlabFoam Γ Γ'} (e : W.toFoam = W'.toFoam)
    (G : SlabFoam Γ' Γ'') : (W.stack G).toFoam = (W'.stack G).toFoam := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := exists_toFoam_stack W G
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h'⟩ := exists_toFoam_stack W' G
  rw [h, h']
  obtain ⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ := W
  obtain ⟨⟨F', d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ := W'
  change F = F' at e
  subst e
  rfl

/-- A stack does not see the decorations of its upper foam. -/
theorem SlabFoam.stack_congr_right (G : SlabFoam Γ Γ') {W W' : SlabFoam Γ' Γ''}
    (e : W.toFoam = W'.toFoam) : (G.stack W).toFoam = (G.stack W').toFoam := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := exists_toFoam_stack G W
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h'⟩ := exists_toFoam_stack G W'
  rw [h, h']
  obtain ⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ := W
  obtain ⟨⟨F', d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ := W'
  change F = F' at e
  subst e
  rfl

/-- Colourings glued from the same pigments have the same pigments. -/
theorem SlabFoam.samePigments_glueColouring {W W' : SlabFoam Γ Γ'} {G G' : SlabFoam Γ' Γ''}
    (e : W.numTriangles = W'.numTriangles) {x : Colouring N W.toFoam} {x' : Colouring N W'.toFoam}
    {y : Colouring N G.toFoam} {y' : Colouring N G'.toFoam} (hx : SamePigments x x')
    (hy : SamePigments y y') (h : W.topPigments x = G.bottomPigments y)
    (h' : W'.topPigments x' = G'.bottomPigments y') :
    SamePigments (W.glueColouring G x y h) (W'.glueColouring G' x' y' h') := by
  intro (t : Fin (W.numTriangles + G.numTriangles)) (t' : Fin (W'.numTriangles + G'.numTriangles)) ht
  show W.gluedPigments G x y t = W'.gluedPigments G' x' y' t'
  induction t using Fin.addCases with
  | left a =>
    induction t' using Fin.addCases with
    | left b =>
      simp only [SlabFoam.gluedPigments, Fin.append_left]
      exact hx a b ht
    | right b =>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at ht
      omega
  | right a =>
    induction t' using Fin.addCases with
    | left b =>
      simp only [Fin.val_castAdd, Fin.val_natAdd] at ht
      omega
    | right b =>
      simp only [SlabFoam.gluedPigments, Fin.append_right]
      simp only [Fin.val_natAdd] at ht
      exact hy a b (by omega)

/-- Transfer weights of slab foams do not see the decorations. -/
theorem SlabFoam.transferWeight_congr_toFoam {W W' : SlabFoam Γ Γ'} (e : W.toFoam = W'.toFoam)
    {y : Colouring N W.toFoam} {y' : Colouring N W'.toFoam} (hy : SamePigments y y')
    (ey₀ : W'.bottomPigments y' = W.bottomPigments y) (ey₁ : W'.topPigments y' = W.topPigments y)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) :
    SlabFoam.transferWeight W y = SlabFoam.transferWeight W' y' := by
  obtain ⟨B, G₀, c₀, e₀⟩ := id hb
  obtain ⟨B₁, G, c₁, e₂⟩ := id ht
  set x := B.lowerColouring G₀ c₀
  set z := B₁.upperColouring G c₁
  have e₁ : B.toSlab.topPigments x = W.bottomPigments y := e₀
  have e₁' : B.toSlab.topPigments x = W'.bottomPigments y' := e₁.trans ey₀.symm
  have e₂' : W.topPigments y = G.toSlab.bottomPigments z :=
    e₂.symm.trans (B₁.topPigments_lowerColouring G c₁)
  obtain ⟨a₁, a₂⟩ := SlabFoam.restrict_glueColouring B.toSlab W x y e₁
  obtain ⟨a₁', a₂'⟩ := SlabFoam.restrict_glueColouring B.toSlab W' x y' e₁'
  have f₂ : (B.toSlab.stack W).topPigments (B.toSlab.glueColouring W x y e₁) =
      G.toSlab.bottomPigments z := by
    rw [SlabFoam.topPigments_stack, a₂]
    exact e₂'
  have f₂' : (B.toSlab.stack W').topPigments (B.toSlab.glueColouring W' x y' e₁') =
      G.toSlab.bottomPigments z := by
    rw [SlabFoam.topPigments_stack, a₂', ey₁]
    exact e₂'
  obtain ⟨b₁, b₂⟩ := SlabFoam.restrict_glueColouring (B.toSlab.stack W) G.toSlab
    (B.toSlab.glueColouring W x y e₁) z f₂
  obtain ⟨b₁', b₂'⟩ := SlabFoam.restrict_glueColouring (B.toSlab.stack W') G.toSlab
    (B.toSlab.glueColouring W' x y' e₁') z f₂'
  have k := SlabFoam.colourWeight_stack_stack B W G
    ((B.toSlab.stack W).glueColouring G.toSlab (B.toSlab.glueColouring W x y e₁) z f₂)
    (by rw [b₁, a₂]; exact hb) (by rw [b₁, a₂]; exact ht)
  have k' := SlabFoam.colourWeight_stack_stack B W' G
    ((B.toSlab.stack W').glueColouring G.toSlab (B.toSlab.glueColouring W' x y' e₁') z f₂')
    (by rw [b₁', a₂', ey₀]; exact hb) (by rw [b₁', a₂', ey₁]; exact ht)
  rw [b₁, a₁, a₂, b₂] at k
  rw [b₁', a₁', a₂', b₂'] at k'
  have hn : W.numTriangles = W'.numTriangles := congrArg Foam.numTriangles e
  have rfl' : ∀ {α : Type} [DecidableEq α] {F : Foam α} (c : Colouring N F), SamePigments c c :=
    fun c t t' h => congrArg c.pigments (Fin.ext h)
  refine mul_left_cancel₀ ((FoamBetween.lowerWeight_ne_zero_iff B x).2 (e₀.symm ▸ hb))
    (mul_right_cancel₀ ((FoamBetween.upperWeight_ne_zero_iff G z).2
      ((e₂.symm.trans (B₁.topPigments_lowerColouring G c₁)) ▸ ht))
      (k.symm.trans (Eq.trans ?_ k')))
  refine Colouring.colourWeight_eq_of_pigments
    (SlabFoam.stack_congr_left (W := B.toSlab.stack W) (W' := B.toSlab.stack W')
      (SlabFoam.stack_congr_right B.toSlab e) G.toSlab) _ _ ?_
  exact SlabFoam.samePigments_glueColouring (congrArg (B.numTriangles + ·) hn)
    (SlabFoam.samePigments_glueColouring rfl (rfl' x) hy e₁ e₁') (rfl' z) f₂ f₂'

end GlFoam
