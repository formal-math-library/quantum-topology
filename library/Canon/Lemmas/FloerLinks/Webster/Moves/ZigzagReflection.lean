/-
Lemmas only: zigzags with the cup right of the cap from those with the cup left of it.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossedCaps

/-!
# The second kind of zigzag

Slide the cap of a zigzag with the cup right of the cap over the middle strand: the cup now has a
crossing of its ends and becomes the reversed cup, shifted.  The same shift comes from crossing
the ends of the cap, so the other slide leaves a zigzag with the cup left of the cap.  So one
kind of zigzag gives both, and no reflection of the rows is needed.

## Main results

* `FloerLinks.Webster.hasZigzags_of_leftZigzags`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D] (hfun : HasDiagramFunctors C k Q w D) (hzig : HasLeftZigzags C k Q w D)
  (hslide : HasRightCapSlides C k Q w D) (hslide' : HasLeftCupSlides C k Q w D)
  {a t : (I → ℕ) → ℤ} (hrev : HasReversedCups C k Q w D a t)
  (hcap : HasCrossedCaps C k Q w D a t)

include hfun hzig hslide hslide' hrev hcap in
/-- **A zigzag with the cup right of the cap is straight.** -/
theorem functorsAgree_zigzag_right {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool)
    (j j' : Fin (n + 1)) (hj : (j' : ℕ) + 1 = j) (h h') :
    FunctorsAgree C Q w D (.cup r j h (.cap r j' h' (.nil _))) (.nil (r ∘ gapSkip j)) := by
  have := j.isLt
  refine functorsAgree_of_eq hfun fun hr hs => ?_
  rw [diagramMor_cup, diagramMor_cap, diagramMor_nil, diagramMor_nil, Category.comp_id,
    Category.comp_id, Category.assoc]
  let i₁ : Fin (n + 2 - 1) := ⟨j, by omega⟩
  let i₂ : Fin (n + 2 - 1) := ⟨j', by omega⟩
  let r₁ := r ∘ ⇑(crossingPerm i₁)⁻¹
  let r₂ := r₁ ∘ ⇑(crossingPerm i₂)⁻¹
  let r₃ := r₂ ∘ ⇑(crossingPerm i₁)⁻¹
  obtain ⟨c, b, hc⟩ : ∃ c b, r j'.castSucc = (c, b) := ⟨_, _, rfl⟩
  have hmid : r j.castSucc = (c, !b) := by
    rw [show j.castSucc = j'.succ from Fin.ext (by simp; omega), h', hc]
  have htop : r j.succ = (c, b) := by rw [h, hmid]; simp
  have h₁ : ∀ y : Fin (n + 2), ((y : ℕ) = j ∨ (y : ℕ) = j') → r₁ y = (c, b) := by
    rintro y (hy | hy)
    · exact (swapped_apply_of_eq_lo r i₁ y hy).trans
        ((congrArg r (Fin.ext rfl : KLRAlgebra.hi i₁ = j.succ)).trans htop)
    · exact (swapped_apply_of_ne r i₁ y (by simp [i₁]; omega) (by simp [i₁]; omega)).trans
        ((congrArg r (Fin.ext hy : y = j'.castSucc)).trans hc)
  have e₂ : r₂ = r₁ := comp_crossingPerm_of_eq r₁ i₂
    ((h₁ (KLRAlgebra.lo i₂) (Or.inr rfl)).trans
      (h₁ (KLRAlgebra.hi i₂) (Or.inl (by simp [i₂]; omega))).symm)
  have e₃ : r₃ = r := (congrArg (· ∘ ⇑(crossingPerm i₁)⁻¹) e₂).trans (swapped_swapped r i₁)
  have hS : r₁ j.succ = ((r₁ j.castSucc).1, !(r₁ j.castSucc).2) := by
    have h₂ : r₁ j.succ = (c, !b) := (swapped_apply_of_eq_hi r i₁ j.succ rfl).trans
      ((congrArg r (Fin.ext rfl : KLRAlgebra.lo i₁ = j.castSucc)).trans hmid)
    rw [h₁ j.castSucc (Or.inl rfl), h₂]
  have hT : r₂ j.succ = ((r₂ j.castSucc).1, !(r₂ j.castSucc).2) := by rw [e₂]; exact hS
  have hU : r₃ j.succ = ((r₃ j.castSucc).1, !(r₃ j.castSucc).2) := by rw [e₃]; exact h
  have hU' : r₃ j'.succ = ((r₃ j'.castSucc).1, !(r₃ j'.castSucc).2) := by rw [e₃]; exact h'
  have hcolT : (r₂ j.castSucc).1 = c := by rw [e₂, h₁ j.castSucc (Or.inl rfl)]
  -- equal rows
  have p₁ : r ∘ gapSkip j = r₁ ∘ gapSkip j := (swapped_comp_gapSkip r i₁ j rfl).symm
  have p₂ : r₂ ∘ gapSkip j = r₁ ∘ gapSkip j := congrArg (· ∘ gapSkip j) e₂
  have p₃ : r₃ ∘ gapSkip j = r₂ ∘ gapSkip j := swapped_comp_gapSkip r₂ i₁ j rfl
  have p₄ : r₃ ∘ gapSkip j' = r ∘ gapSkip j' := congrArg (· ∘ gapSkip j') e₃
  have p₅ : r₃ ∘ gapSkip j' = r₃ ∘ gapSkip j := by rw [e₃]; exact hs
  -- the moves
  have hs' := (hslide r j' j i₁ i₂ (by simp [i₁]; omega) rfl (by omega) h'
    hT).diagramMor_comp_eqToHom hfun rfl (show r₂ ∘ gapSkip j = r ∘ gapSkip j' by
      rw [p₂, ← p₁]; exact hs.symm)
  have hu := (hslide' r₁ j j' i₂ i₁ (by simp [i₂]; omega) rfl (by omega) hS
    hU').diagramMor_comp_eqToHom hfun (p₂.symm.trans (p₃.symm.trans p₅.symm)) rfl
  have hz := (hzig r₃ j' j (by omega) hU' hU).diagramMor_comp_eqToHom hfun rfl p₅.symm
  have hr' := cupMor_crossMor hfun r j i₁ rfl (congrArg Prod.fst hmid) h hS hrev
  have hc' := crossMor_capMor hfun r₂ j i₁ rfl hcolT hT hU hcap
  simp only [diagramMor_cup, diagramMor_cap, diagramMor_positive, diagramMor_nil,
    Category.comp_id, eqToHom_refl, Category.id_comp] at hs' hu hz
  replace hs' : capMor hfun r j' h' =
      (crossMor hfun r i₁ ≫ crossMor hfun r₁ i₂ ≫ capMor hfun r₂ j hT) ≫
        eqToHom (congrArg (rowObj C Q w D) ((p₂.trans p₁.symm).trans hs.symm)) := hs'.symm
  replace hu : cupMor hfun r₁ j hS ≫ crossMor hfun r₁ i₂ ≫ crossMor hfun r₂ i₁ =
      eqToHom (congrArg (rowObj C Q w D) (p₂.symm.trans (p₃.symm.trans p₅.symm))) ≫
        cupMor hfun r₃ j' hU' := hu
  replace hz : cupMor hfun r₃ j' hU' ≫ capMor hfun r₃ j hU =
      eqToHom (congrArg (rowObj C Q w D) p₅) := by
    simpa using (comp_eqToHom_iff _ _ _).1 hz
  replace hc' : capMor hfun r₂ j hT ≫ shiftMor C Q w D (r₂ ∘ gapSkip j) (a c) (t c) =
      crossMor hfun r₂ i₁ ≫ capMor hfun r₃ j hU ≫
        eqToHom (congrArg (rowObj C Q w D) p₃) := by
    rw [← Category.assoc, hc']
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- the shifts move to the cap
  rw [hs']
  simp only [Category.assoc, eqToHom_trans]
  rw [reassoc_of% hr']
  have hmove : shiftMor C Q w D r₁ (a c) (t c) ≫ crossMor hfun r₁ i₂ ≫ capMor hfun r₂ j hT =
      crossMor hfun r₁ i₂ ≫ capMor hfun r₂ j hT ≫
        shiftMor C Q w D (r₂ ∘ gapSkip j) (a c) (t c) := by
    rw [shiftMor_capMor, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (shiftMor_natural hfun (.positive r₁ i₂ (.nil _)) _ _).symm
  rw [reassoc_of% hmove, reassoc_of% hc', reassoc_of% hu, reassoc_of% hz]
  simp only [eqToHom_trans]

include hfun hzig hslide hslide' hrev hcap in
/-- **Zigzags of both kinds are straight** if those with the cup left of the cap are. -/
theorem hasZigzags_of_leftZigzags : HasZigzags C k Q w D := by
  intro n r j j' hj h h'
  rcases hj with hj | hj
  · exact functorsAgree_zigzag_right hfun hzig hslide hslide' hrev hcap r j j' hj h h'
  · exact hzig r j j' hj h h'

end FloerLinks.Webster

end
