/-
Equalisers of two maps with fibred ends.
-/
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Fibred equalisers

A map of diagrams is a fibred equaliser of two maps when it is their equaliser at every index and
the two maps together are a Kan fibration into the square of the target, as for the families over
a circle among the families over an interval, equalised by the evaluations at the two ends.
Homotopy fibre products and products of fibred equalisers are fibred equalisers, so spaces of
arrows of fibred equalisers are fibred equalisers.

## Main definitions and results

* `FusionFieldTheory.IsFibredEqualizer`: the condition, at one index.
* `FusionFieldTheory.IsFibredEqualizer.tensor`, `IsFibredEqualizer.hoPullback`: stability.
* `FusionFieldTheory.isFibredEqualizer_homSpaceMapOfEq`: spaces of arrows.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {P L X P' L' X' P'' L'' X'' : SSet.{u}}

/-- An equaliser of two maps to a Kan complex which are together a Kan fibration. -/
structure IsFibredEqualizer (r : P ⟶ L) (e₀ e₁ : L ⟶ X) : Prop where
  kan : SSet.KanComplex X
  w : r ≫ e₀ = r ≫ e₁
  mono : Mono r
  exists_lift : ∀ {T : SSet.{u}} (f : T ⟶ L), f ≫ e₀ = f ≫ e₁ → ∃ g, g ≫ r = f
  fibration : Fibration (lift e₀ e₁)

/-- The point is a fibred equaliser. -/
theorem isFibredEqualizer_stdSimplex_zero :
    IsFibredEqualizer (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 _) :=
  have := isIso_lift_id_stdSimplex_zero.{u}
  ⟨kanComplex_stdSimplex_zero, rfl, inferInstance, fun f _ ↦ ⟨f, Category.comp_id f⟩,
    inferInstance⟩

variable {r : P ⟶ L} {e₀ e₁ : L ⟶ X} {r' : P' ⟶ L'} {e₀' e₁' : L' ⟶ X'}

/-- A product of fibred equalisers is one. -/
theorem IsFibredEqualizer.tensor (h : IsFibredEqualizer r e₀ e₁)
    (h' : IsFibredEqualizer r' e₀' e₁') :
    IsFibredEqualizer (r ⊗ₘ r') (e₀ ⊗ₘ e₀') (e₁ ⊗ₘ e₁') where
  kan := have := h.kan; have := h'.kan; kanComplex_tensor X X'
  w := by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.w, h'.w]
  mono := by
    have := h.mono
    have := h'.mono
    refine ⟨fun a b e ↦ CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono r).1 ?_)
      ((cancel_mono r').1 ?_)⟩
    · simpa using congrArg (· ≫ fst _ _) e
    · simpa using congrArg (· ≫ snd _ _) e
  exists_lift f hf := by
    obtain ⟨a, ha⟩ := h.exists_lift (f ≫ fst _ _) (by simpa using congrArg (· ≫ fst _ _) hf)
    obtain ⟨b, hb⟩ := h'.exists_lift (f ≫ snd _ _) (by simpa using congrArg (· ≫ snd _ _) hf)
    exact ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _ (by simp [ha]) (by simp [hb])⟩
  fibration := by
    have := h.fibration
    have := h'.fibration
    have := fibration_tensorHom (lift e₀ e₁) (lift e₀' e₁')
    have hi : ∀ A B : SSet.{u}, IsIso (lift (fst A B) (snd A B)) := fun A B ↦ by
      rw [lift_fst_snd]
      infer_instance
    have := isIso_lift_tensorHom (fst X X) (snd X X) (fst X' X') (snd X' X') (hi X X) (hi X' X')
    have e : lift (e₀ ⊗ₘ e₀') (e₁ ⊗ₘ e₁') = (lift e₀ e₁ ⊗ₘ lift e₀' e₁') ≫
        lift (fst X X ⊗ₘ fst X' X') (snd X X ⊗ₘ snd X' X') := by
      ext : 1 <;> simp [tensorHom_comp_tensorHom]
    rw [e]
    infer_instance

variable {r'' : P'' ⟶ L''} {e₀'' e₁'' : L'' ⟶ X''}
  {fP : P ⟶ P''} {gP : P' ⟶ P''} {fL : L ⟶ L''} {gL : L' ⟶ L''} {fX : X ⟶ X''} {gX : X' ⟶ X''}

/-- A homotopy fibre product of fibred equalisers is one. -/
theorem IsFibredEqualizer.hoPullback (h : IsFibredEqualizer r e₀ e₁)
    (h' : IsFibredEqualizer r' e₀' e₁') (h'' : IsFibredEqualizer r'' e₀'' e₁'')
    (a : fP ≫ r'' = r ≫ fL) (a' : gP ≫ r'' = r' ≫ gL)
    (b₀ : fL ≫ e₀'' = e₀ ≫ fX) (b₀' : gL ≫ e₀'' = e₀' ≫ gX)
    (b₁ : fL ≫ e₁'' = e₁ ≫ fX) (b₁' : gL ≫ e₁'' = e₁' ≫ gX) :
    IsFibredEqualizer (hoPullback.map r r' r'' a a') (hoPullback.map e₀ e₀' e₀'' b₀ b₀')
      (hoPullback.map e₁ e₁' e₁'' b₁ b₁') where
  kan := have := h.kan; have := h'.kan; have := h''.kan; kanComplex_hoPullback fX gX
  w := hoPullback.hom_ext (by simp [h.w]) (by simp [h'.w])
    (by simp [← Functor.map_comp, h''.w])
  mono := by
    have := h.mono
    have := h'.mono
    have := h''.mono
    have : Mono ((ihom (Δ[1] : SSet.{u})).map r'') := inferInstance
    refine ⟨fun c d e ↦ hoPullback.hom_ext ((cancel_mono r).1 ?_) ((cancel_mono r').1 ?_)
      ((cancel_mono ((ihom _).map r'')).1 ?_)⟩
    · simpa using congrArg (· ≫ hoPullback.fst _ _) e
    · simpa using congrArg (· ≫ hoPullback.snd _ _) e
    · simpa using congrArg (· ≫ hoPullback.path _ _) e
  exists_lift f hf := by
    obtain ⟨a₁, ha₁⟩ := h.exists_lift (f ≫ hoPullback.fst _ _)
      (by simpa using congrArg (· ≫ hoPullback.fst _ _) hf)
    obtain ⟨a₂, ha₂⟩ := h'.exists_lift (f ≫ hoPullback.snd _ _)
      (by simpa using congrArg (· ≫ hoPullback.snd _ _) hf)
    obtain ⟨q, hq⟩ := h''.exists_lift (uncurry (f ≫ hoPullback.path _ _)) (by
      rw [← uncurry_natural_right, ← uncurry_natural_right]
      exact congrArg uncurry (by simpa using congrArg (· ≫ hoPullback.path _ _) hf))
    have hq' : curry q ≫ (ihom _).map r'' = f ≫ hoPullback.path _ _ := by
      rw [← curry_natural_right, hq, curry_uncurry]
    have := h''.mono
    refine ⟨hoPullback.mk a₁ a₂ (curry q) ((cancel_mono r'').1 ?_) ((cancel_mono r'').1 ?_),
      hoPullback.hom_ext ?_ ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, a, ← pathSpace.map_ev, reassoc_of% hq',
        ← hoPullback.condition₀, ← Category.assoc, ha₁, Category.assoc]
    · rw [Category.assoc, Category.assoc, a', ← pathSpace.map_ev, reassoc_of% hq',
        ← hoPullback.condition₁, ← Category.assoc, ha₂, Category.assoc]
    · simp [ha₁]
    · simp [ha₂]
    · simp [hq']
  fibration := by
    have := h.fibration
    have := h'.fibration
    have := h''.fibration
    have hf : fL ≫ lift e₀'' e₁'' = lift e₀ e₁ ≫ (fX ⊗ₘ fX) := by simp [b₀, b₁]
    have hg : gL ≫ lift e₀'' e₁'' = lift e₀' e₁' ≫ (gX ⊗ₘ gX) := by simp [b₀', b₁']
    have := fibration_hoPullback_map _ _ _ hf hg
    have hi : ∀ A : SSet.{u}, IsIso (lift (fst A A) (snd A A)) := fun A ↦ by
      rw [lift_fst_snd]
      infer_instance
    have := isIso_lift_hoPullback_map (fst X X) (fst X' X') (fst X'' X'')
      (f'' := fX ⊗ₘ fX) (g'' := gX ⊗ₘ gX) (f := fX) (g := gX) (tensorHom_fst _ _)
      (tensorHom_fst _ _) (snd X X) (snd X' X') (snd X'' X'') (f' := fX) (g' := gX)
      (tensorHom_snd _ _) (tensorHom_snd _ _) (hi X) (hi X') (hi X'')
    have e : lift (hoPullback.map e₀ e₀' e₀'' b₀ b₀') (hoPullback.map e₁ e₁' e₁'' b₁ b₁') =
        hoPullback.map _ _ _ hf hg ≫
          lift (hoPullback.map (fst X X) (fst X' X') (fst X'' X'') (f := fX ⊗ₘ fX)
              (g := gX ⊗ₘ gX) (f' := fX) (g' := gX) (tensorHom_fst _ _) (tensorHom_fst _ _))
            (hoPullback.map (snd X X) (snd X' X') (snd X'' X'') (f := fX ⊗ₘ fX)
              (g := gX ⊗ₘ gX) (f' := fX) (g' := gX) (tensorHom_snd _ _) (tensorHom_snd _ _)) := by
      rw [comp_lift, hoPullback.map_comp, hoPullback.map_comp]
      simp only [lift_fst, lift_snd]
    rw [e]
    infer_instance

section HomSpace

variable {n : ℕ} {P L X : NUpleSimplicialSpace.{u} (n + 1)} {r : P ⟶ L} {e₀ e₁ : L ⟶ X}

/-- **Spaces of arrows.** The spaces of arrows of a levelwise fibred equaliser form one. -/
theorem isFibredEqualizer_homSpaceMapOfEq
    (h : ∀ j, IsFibredEqualizer (r.app j) (e₀.app j) (e₁.app j)) {x y : P.Obj} {x' y' : L.Obj}
    {x'' y'' : X.Obj} (hx : objMap r x = x') (hy : objMap r y = y')
    (hx₀ : objMap e₀ x' = x'') (hy₀ : objMap e₀ y' = y'') (hx₁ : objMap e₁ x' = x'')
    (hy₁ : objMap e₁ y' = y'') (j : (Fin n → SimplexCategory)ᵒᵖ) :
    IsFibredEqualizer ((homSpaceMapOfEq r hx hy).app j) ((homSpaceMapOfEq e₀ hx₀ hy₀).app j)
      ((homSpaceMapOfEq e₁ hx₁ hy₁).app j) := by
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  exact IsFibredEqualizer.hoPullback (h _) isFibredEqualizer_stdSimplex_zero
    ((h _).tensor (h _)) _ _ _ _ _ _

end HomSpace

end FusionFieldTheory
