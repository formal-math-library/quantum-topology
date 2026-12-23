/-
Operators with the same further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together

/-!
# The same further unknowns and equations

Two operators with further unknowns and equations may differ in their corners only.  Then so do the
operators which are glued from them, whatever their own corners are.

## Main definition

* `FurtherProofs.InstantonKnot.HaveSameBorder S S'`: the further unknowns and equations agree.

## Main results

* `FurtherProofs.InstantonKnot.HaveSameBorder.glued`,
  `FurtherProofs.InstantonKnot.HaveSameBorder.together`: glued operators.
* `FurtherProofs.InstantonKnot.HaveSameBorder.continuous`: continuous families.
-/

namespace FurtherProofs.InstantonKnot

section Border

variable {E F E' F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The operators `S` and `S'` have the same further unknowns and equations. -/
structure HaveSameBorder (S S' : E × U →L[ℝ] F × W) : Prop where
  inr_eq (u : U) : S (0, u) = S' (0, u)
  snd_eq (x : E × U) : (S x).2 = (S' x).2

namespace HaveSameBorder

variable {S S' : E × U →L[ℝ] F × W}

theorem refl (S : E × U →L[ℝ] F × W) : HaveSameBorder S S := ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Glued operators**: the corners do not matter. -/
theorem glued (h : HaveSameBorder S S') (P : Pieces E' F' E F) (T T' : E' →L[ℝ] F') :
    HaveSameBorder (P.glued T S) (P.glued T' S') where
  inr_eq u := by
    refine Prod.ext ?_ (h.snd_eq _)
    show T 0 + P.glueF (S (0, u)).1 = T' 0 + P.glueF (S' (0, u)).1
    rw [map_zero, map_zero, h.inr_eq]
  snd_eq x := h.snd_eq _

/-- The operators differ in their corners. -/
private theorem sub_eq (h : HaveSameBorder S S') :
    S = S' + .inl ℝ F W ∘L (corner S - corner S') ∘L .fst ℝ E U := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ((h.snd_eq x).trans (add_zero _).symm)
  have h1 (S : E × U →L[ℝ] F × W) : (S x).1 = (S (x.1, 0)).1 + (S (0, x.2)).1 := by
    rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  show (S x).1 = (S' x).1 + ((S (x.1, 0)).1 - (S' (x.1, 0)).1)
  rw [h1 S, h1 S', h.inr_eq]
  abel

/-- **Continuous families** of operators: only the corners have to be continuous. -/
theorem continuous {Z : Type*} [TopologicalSpace Z] {S : Z → E × U →L[ℝ] F × W}
    (h : ∀ z z', HaveSameBorder (S z) (S z')) (hS : Continuous fun z => corner (S z)) :
    Continuous S := by
  refine continuous_iff_continuousAt.2 fun z₀ => ContinuousAt.congr (f := fun z =>
    S z₀ + .inl ℝ F W ∘L (corner (S z) - corner (S z₀)) ∘L .fst ℝ E U) ?_
      (.of_forall fun z => (h z z₀).sub_eq.symm)
  exact (continuous_const.add (continuous_const.clm_comp ((hS.sub continuous_const).clm_comp
    continuous_const))).continuousAt

end HaveSameBorder

end Border

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {p₁ q₁ p₂ q₂ : ℕ} {S₁ S₁' : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ S₂' : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}

/-- **Operators side by side.** -/
theorem HaveSameBorder.together (h₁ : HaveSameBorder S₁ S₁') (h₂ : HaveSameBorder S₂ S₂') :
    HaveSameBorder (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) (together S₁' S₂') where
  inr_eq u := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective u
    rw [together_apply, together_apply]
    exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg Prod.fst (h₁.inr_eq a))
      (congrArg Prod.fst (h₂.inr_eq b)))
        (congrArg (append q₁ q₂) (Prod.ext (h₁.snd_eq _) (h₂.snd_eq _)))
  snd_eq := fun ⟨x, u⟩ => by
    obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective u
    rw [together_apply, together_apply]
    exact congrArg (append q₁ q₂) (Prod.ext (h₁.snd_eq _) (h₂.snd_eq _))

end FurtherProofs.InstantonKnot
