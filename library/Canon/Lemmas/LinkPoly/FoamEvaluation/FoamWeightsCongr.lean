/-
Weights of coloured foams do not see decorations.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeights

/-!
# Weights and decorations

The factors of coloured foams in the weights are read off the undecorated foams, so foams that
differ only in their decorations have the same ones.

* `GlFoam.FoamBetween.lowerWeight_congr`, `GlFoam.FoamBetween.transferWeight_congr`: the
  statements.
-/

namespace GlFoam

/-- Two colourings give the triangles of the same number the same pigments. -/
def SamePigments {N : ℕ} {α : Type} [DecidableEq α] {F F' : Foam α} (c : Colouring N F)
    (c' : Colouring N F') : Prop :=
  ∀ (t : Fin F.numTriangles) (t' : Fin F'.numTriangles), t.val = t'.val →
    c.pigments t = c'.pigments t'

/-- A colouring is known from the pigments of its triangles. -/
theorem SamePigments.eq {N : ℕ} {α : Type} [DecidableEq α] {F : Foam α} {c c' : Colouring N F}
    (h : SamePigments c c') : c = c' :=
  Subtype.ext (funext fun f => by
    induction f using Quot.inductionOn with
    | h t => exact h t t rfl)

/-- The weight of a colouring is known from the foam and the pigments of its triangles. -/
theorem Colouring.colourWeight_eq_of_pigments {N : ℕ} {α : Type} [DecidableEq α] {F F' : Foam α}
    (e : F = F') (c : Colouring N F) (c' : Colouring N F') (h : SamePigments c c') :
    c.colourWeight = c'.colourWeight := by
  subst e
  rw [h.eq]

namespace FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- A factor below does not see the decorations. -/
theorem lowerWeight_congr {F F' : FoamBetween PlaneWeb.empty Γ} (e : F.toFoam = F'.toFoam)
    {c : Colouring N F.toFoam} {c' : Colouring N F'.toFoam} (hc : SamePigments c c') :
    lowerWeight F c = lowerWeight F' c' := by
  classical
  obtain ⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ := F
  obtain ⟨⟨F', d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ := F'
  change F = F' at e
  subst e
  obtain rfl := hc.eq
  unfold lowerWeight
  refine dite_congr rfl (fun hγ => congrArg (· / _) ?_) fun _ => rfl
  refine Colouring.colourWeight_eq_of_pigments (by simp only [stack]; rfl) _ _ fun t t' ht => ?_
  obtain rfl : t = t' := Fin.ext ht
  rfl

/-- Transfer weights do not see the decorations. -/
theorem transferWeight_congr {W W' : FoamBetween Γ Γ'} (e : W.toFoam = W'.toFoam)
    (c : Colouring N W.toFoam) (hb : IsFillable (W.bottomPigments c)) :
    transferWeight W c = transferWeight W' (e ▸ c) := by
  obtain ⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ := W
  obtain ⟨⟨F', d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ := W'
  change F = F' at e
  subst e
  obtain ⟨B, G₀, c₀, e₀⟩ := id hb
  set x := B.lowerColouring G₀ c₀
  have e₁ : B.topPigments x =
      (⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ : FoamBetween Γ Γ').bottomPigments c := e₀
  have e₁' : B.topPigments x =
      (⟨⟨F, d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ : FoamBetween Γ Γ').bottomPigments c := e₀
  have hx : lowerWeight B x ≠ 0 := (lowerWeight_ne_zero_iff B x).2 (e₁ ▸ hb)
  have k := lowerWeight_stack B (⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ : FoamBetween Γ Γ')
    (B.glueColouring (⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ : FoamBetween Γ Γ') x c e₁)
  have k' := lowerWeight_stack B (⟨⟨F, d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ : FoamBetween Γ Γ')
    (B.glueColouring (⟨⟨F, d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ : FoamBetween Γ Γ') x c e₁')
  obtain ⟨a₁, a₂⟩ := restrict_glueColouring B
    (⟨⟨F, d⟩, h₁, h₂, h₃, h₄, h₅⟩ : FoamBetween Γ Γ') x c e₁
  obtain ⟨a₁', a₂'⟩ := restrict_glueColouring B
    (⟨⟨F, d'⟩, h₁', h₂', h₃', h₄', h₅'⟩ : FoamBetween Γ Γ') x c e₁'
  rw [a₁, a₂] at k
  rw [a₁', a₂'] at k'
  refine mul_left_cancel₀ hx (k.symm.trans (Eq.trans ?_ k'))
  refine lowerWeight_congr (by simp only [stack]; rfl) fun t t' ht => ?_
  obtain rfl : t = t' := Fin.ext ht
  rfl

end FoamBetween

end GlFoam
