/-
Lemmas only: crossed caps from reversed cups.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CupCapReduction
import Canon.Lemmas.FloerLinks.Webster.Moves.CurlReduction

/-!
# A crossing below a cap

A positive crossing of the two ends of a cap is the cap of the pair before the crossing, shifted
as the reversed cup of the exchanged ends is.  Bend the right end: a zigzag puts a cup between
the ends, the crossing passes its cap and meets the cup, and the two slides move it to the ends
of a cup, where it is the shift.  So the value of a crossing on the module of a cap needs no
computation of its own.
Only zigzags with the cup left of the cap enter.

## Main definitions

* `FloerLinks.Webster.HasLeftZigzags`: a zigzag with the cup left of the cap is straight.
* `FloerLinks.Webster.HasLeftCupSlides`: a strand slides over a cup from its left.
* `FloerLinks.Webster.HasRightCapSlides`: a strand slides over a cap from its right.
* `FloerLinks.Webster.HasCrossingCapMoves`: a cap passes a distant crossing.
* `FloerLinks.Webster.HasCapCapMoves`: distant caps commute.

## Main results

* `FloerLinks.Webster.hasCrossedCaps_of_reversedCups`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I]

section Rows

variable {X : Type u} {n : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- Every row is what is left of a row with one more pair, of the two given ends, at a given
place. -/
theorem exists_comp_gapSkip_eq (r : Fin (n + 2) → X) (j : Fin (n + 3)) (x y : X) :
    ∃ R : Fin (n + 4) → X,
      r = R ∘ gapSkip (l := n + 2) j ∧ R j.castSucc = x ∧ R j.succ = y := by
  refine ⟨fun a => if ha : (a : ℕ) < j then r ⟨a, by omega⟩ else if (a : ℕ) = j then x
    else if (a : ℕ) = j + 1 then y else r ⟨a - 2, by omega⟩, funext fun a => ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, gapSkip_val]
    repeat' first | split
    all_goals first | omega | exact congrArg r (Fin.ext (by simp))
  all_goals simp

end Rows

variable (C : CartanDatum I) (k : Type v) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ) [NeZero D]

/-- A zigzag with the cup left of the cap is straight. -/
abbrev HasLeftZigzags : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (_hj : (j' : ℕ) = j + 1) (h h'),
    FunctorsAgree C Q w D (.cup r j h (.cap r j' h' (.nil _))) (.nil (r ∘ gapSkip j))

/-- A strand slides over a cup from its left. -/
abbrev HasLeftCupSlides : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (_hi₁ : (i₁ : ℕ) + 1 = j) (_hi₂ : (i₂ : ℕ) = j)
    (_hj : (j' : ℕ) + 1 = j) (h h'),
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))

/-- A strand slides over a cap from its right. -/
abbrev HasRightCapSlides : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (_hi₁ : (i₁ : ℕ) = j + 1) (_hi₂ : (i₂ : ℕ) = j)
    (_hj : (j' : ℕ) = j + 1) (h h'),
    FunctorsAgree C Q w D
      (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))
      (.cap r j h (.nil _))

/-- A cap passes a distant crossing. -/
abbrev HasCrossingCapMoves : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1))
    (_hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i)) (h h'),
    FunctorsAgree C Q w D (.cap r j h (.positive (r ∘ gapSkip j) i' (.nil _)))
      (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))

/-- Distant caps commute. -/
abbrev HasCapCapMoves : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool) (i j : Fin (n + 3)) (i₀ j₀ : Fin (n + 1))
    (_hij : (i : ℕ) + 2 ≤ j) (_hi : (i₀ : ℕ) = i) (_hj : (j₀ : ℕ) + 2 = j) (h₁ h₂ h₃ h₄),
    FunctorsAgree C Q w D
      (.cap (n := n + 2) r j h₁ (.cap (r ∘ gapSkip (l := n + 2) j) i₀ h₂ (.nil _)))
      (.cap (n := n + 2) r i h₃ (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₄ (.nil _)))

variable {C k Q w D} (hfun : HasDiagramFunctors C k Q w D)

/-- Agreeing diagrams have equal classes. -/
theorem FunctorsAgree.diagramMor_comp_eqToHom {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {s s' : Fin m → (I → ℕ) × Bool} {T : Diagram r s} {T' : Diagram r' s'}
    (h : FunctorsAgree C Q w D T T') (hr : r = r') (hs : s = s') :
    diagramMor hfun T ≫ eqToHom (congrArg (rowObj C Q w D) hs) =
      eqToHom (congrArg (rowObj C Q w D) hr) ≫ diagramMor hfun T' :=
  h.classOf_comp_eqToHom hr hs (hfun T).1.choose_spec (hfun T').1.choose_spec

/-- Crossings of equal rows. -/
theorem crossMor_congr {n : ℕ} {r r' : Fin n → (I → ℕ) × Bool} (e : r = r') (i : Fin (n - 1)) :
    crossMor hfun r i = eqToHom (congrArg (rowObj C Q w D) e) ≫ crossMor hfun r' i ≫
      eqToHom (congrArg (rowObj C Q w D) (congrArg (· ∘ ⇑(crossingPerm i)⁻¹) e.symm)) := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Caps at one place of equal rows. -/
theorem capMor_congr {n : ℕ} {r r' : Fin (n + 2) → (I → ℕ) × Bool} (e : r = r')
    (j : Fin (n + 1)) (h) (h') :
    capMor hfun r j h = eqToHom (congrArg (rowObj C Q w D) e) ≫ capMor hfun r' j h' ≫
      eqToHom (congrArg (rowObj C Q w D) (congrArg (· ∘ gapSkip j) e.symm)) := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

variable (hzig : HasLeftZigzags C k Q w D) (hslide : HasRightCapSlides C k Q w D)
  (hslide' : HasLeftCupSlides C k Q w D) (hpass : HasCrossingCapMoves C k Q w D)
  (hcaps : HasCapCapMoves C k Q w D) {a t : (I → ℕ) × Bool → ℤ}
  (hrev : HasOrientedReversedCups C k Q w D a t)

include hfun hzig hslide hslide' hpass hcaps hrev in
/-- **A positive crossing of the ends of a cap is the cap of the pair before it, shifted as the
reversed cup with the orientations exchanged is.** If the shifts of the reversed cups depend on
the colour alone, so do those of the crossed caps. -/
theorem hasCrossedCaps_of_reversedCups :
    HasOrientedCrossedCaps C k Q w D (fun x => a (x.1, !x.2)) fun x => t (x.1, !x.2) := by
  intro n r i j hi h h' e Φ Φ' hΦ hΦ'
  have hj := j.isLt
  -- the row with one more pair between the ends, for the zigzag
  let j₀ : Fin (n + 3) := ⟨j, by omega⟩
  let j₁ : Fin (n + 3) := ⟨(j : ℕ) + 1, by omega⟩
  let j₂ : Fin (n + 3) := ⟨(j : ℕ) + 2, by omega⟩
  let i₀ : Fin (n + 4 - 1) := ⟨j, by omega⟩
  let i₁ : Fin (n + 4 - 1) := ⟨(j : ℕ) + 1, by omega⟩
  obtain ⟨R, rfl, hR₁, hR₂⟩ := exists_comp_gapSkip_eq r j₁ (r j.succ) (r j.castSucc)
  obtain ⟨c, b, hc⟩ : ∃ c b, (R ∘ gapSkip (l := n + 2) j₁) j.castSucc = (c, b) :=
    ⟨_, _, rfl⟩
  have h₀ : (R ∘ gapSkip (l := n + 2) j₁) j.succ = (c, !b) := by rw [h, hc]
  rw [hc] at hR₂
  rw [h₀] at hR₁
  have heven : ∀ y : Fin (n + 4), (y : ℕ) = j ∨ (y : ℕ) = j + 2 → R y = (c, b) := by
    rintro y (hy | hy)
    · refine Eq.trans (congrArg R (Fin.ext ?_)) hc
      simp only [gapSkip_val, j₁]
      split_ifs <;> simp at * <;> omega
    · rw [show y = j₁.succ from Fin.ext hy, hR₂]
  have hodd : ∀ y : Fin (n + 4), (y : ℕ) = j + 1 ∨ (y : ℕ) = j + 3 → R y = (c, !b) := by
    rintro y (hy | hy)
    · rw [show y = j₁.castSucc from Fin.ext hy, hR₁]
    · refine Eq.trans (congrArg R (Fin.ext ?_)) h₀
      simp only [gapSkip_val, j₁]
      split_ifs <;> simp at * <;> omega
  let R₁ := R ∘ ⇑(crossingPerm i₀)⁻¹
  let R₂ := R₁ ∘ ⇑(crossingPerm i₁)⁻¹
  let R₃ := R₂ ∘ ⇑(crossingPerm i₀)⁻¹
  have hlo : ∀ y : Fin (n + 4), (y : ℕ) = j → R₁ y = (c, !b) := fun y hy =>
    (swapped_apply_of_eq_lo R i₀ y hy).trans (hodd _ (Or.inl rfl))
  have hhi : ∀ y : Fin (n + 4), (y : ℕ) = j + 1 → R₁ y = (c, b) := fun y hy =>
    (swapped_apply_of_eq_hi R i₀ y hy).trans (heven _ (Or.inl rfl))
  have hne : ∀ y : Fin (n + 4), (j : ℕ) + 2 ≤ y → R₁ y = R y := fun y hy =>
    swapped_apply_of_ne R i₀ y (by simp [i₀]; omega) (by simp [i₀]; omega)
  have e₂ : R₂ = R₁ :=
    comp_crossingPerm_of_eq R₁ i₁ ((hhi _ rfl).trans
      ((hne _ (le_refl ((j : ℕ) + 1 + 1))).trans (heven _ (Or.inr rfl))).symm)
  have e₃ : R₃ = R :=
    (congrArg (· ∘ ⇑(crossingPerm i₀)⁻¹) e₂).trans (swapped_swapped R i₀)
  -- the ends of the caps and cups
  have hR₁' : R j₁.succ = ((R j₁.castSucc).1, !(R j₁.castSucc).2) := by
    rw [hR₁, hR₂]
    simp
  have hR₂' : R j₂.succ = ((R j₂.castSucc).1, !(R j₂.castSucc).2) := by
    rw [hodd _ (by simp [j₂]), heven _ (by simp [j₂])]
  have hS₂ : R₁ j₂.succ = ((R₁ j₂.castSucc).1, !(R₁ j₂.castSucc).2) := by
    rw [hne _ (by simp [j₂]), hne _ (by simp [j₂]), hR₂']
  have hS₀ : R₁ j₀.succ = ((R₁ j₀.castSucc).1, !(R₁ j₀.castSucc).2) := by
    rw [hhi _ (by simp [j₀]), hlo _ (by simp [j₀])]
    simp
  have hT₀ : R₂ j₀.succ = ((R₂ j₀.castSucc).1, !(R₂ j₀.castSucc).2) := by rw [e₂]; exact hS₀
  have hU₀ : R₃ j₀.succ = ((R₃ j₀.castSucc).1, !(R₃ j₀.castSucc).2) := by
    rw [e₃, hodd _ (by simp [j₀]), heven _ (by simp [j₀])]
  have hU₁ : R₃ j₁.succ = ((R₃ j₁.castSucc).1, !(R₃ j₁.castSucc).2) := by rw [e₃]; exact hR₁'
  have hcol : R₂ j₀.castSucc = (c, !b) := by rw [e₂, hlo _ rfl]
  -- equal rows
  have p : R ∘ gapSkip (l := n + 2) j₁ = R ∘ gapSkip (l := n + 2) j₂ :=
    (comp_gapSkip_eq R j₁ j₂ rfl (by rw [hR₁, hodd _ (by simp [j₂])])).symm
  have p' : R ∘ gapSkip (l := n + 2) j₀ = R ∘ gapSkip (l := n + 2) j₁ :=
    (comp_gapSkip_eq R j₀ j₁ rfl (by rw [heven _ (by simp [j₀]), hR₂])).symm
  have hgap : R₁ ∘ gapSkip (l := n + 2) j₀ = R ∘ gapSkip (l := n + 2) j₀ :=
    swapped_comp_gapSkip R i₀ j₀ rfl
  have q : (R ∘ gapSkip (l := n + 2) j₁) ∘ ⇑(crossingPerm i)⁻¹ =
      R₁ ∘ gapSkip (l := n + 2) j₂ :=
    (congrArg (· ∘ ⇑(crossingPerm i)⁻¹) p).trans
      (swapped_comp_gapSkip_distant R j₂ i₀ i (Or.inl ⟨by simp [j₂, i₀], by simp [i₀, hi]⟩)).symm
  have g : R₃ ∘ gapSkip (l := n + 2) j₁ = R₁ ∘ gapSkip (l := n + 2) j₀ := by rw [e₃, hgap, p']
  have g' : R ∘ gapSkip (l := n + 2) j₁ = R₂ ∘ gapSkip (l := n + 2) j₀ := by rw [e₂, hgap, p']
  have f' : R₃ ∘ gapSkip (l := n + 2) j₀ = R₃ ∘ gapSkip (l := n + 2) j₁ := by rw [e₃, p']
  have d : R ∘ gapSkip (l := n + 2) j₁ = R₁ ∘ gapSkip (l := n + 2) j₀ := by rw [hgap, p']
  have o := (comp_gapSkip_comm R₁ j₀ j₂ j j (Or.inl ⟨le_rfl, rfl, rfl⟩)).symm
  have hκ : (R₁ ∘ gapSkip (l := n + 2) j₂) j.succ =
      (((R₁ ∘ gapSkip (l := n + 2) j₂) j.castSucc).1,
        !((R₁ ∘ gapSkip (l := n + 2) j₂) j.castSucc).2) := q ▸ h'
  have hκ' : (R₁ ∘ gapSkip (l := n + 2) j₀) j.succ =
      (((R₁ ∘ gapSkip (l := n + 2) j₀) j.castSucc).1,
        !((R₁ ∘ gapSkip (l := n + 2) j₀) j.castSucc).2) := by
    rw [← d, h]
  have hR₂'' : (R ∘ gapSkip (l := n + 2) j₂) j.succ =
      (((R ∘ gapSkip (l := n + 2) j₂) j.castSucc).1,
        !((R ∘ gapSkip (l := n + 2) j₂) j.castSucc).2) := by
    rw [← p, h]
  -- the moves
  have hz := (hzig R j₁ j₂ rfl hR₁' hR₂').diagramMor_comp_eqToHom hfun rfl p.symm
  have hx := (hpass R j₂ i₀ i (Or.inl ⟨by simp [j₂, i₀], by simp [i₀, hi]⟩) hR₂'
    hS₂).diagramMor_comp_eqToHom hfun rfl
      ((congrArg (· ∘ ⇑(crossingPerm i)⁻¹) p).symm.trans q)
  have hcc := (hcaps R₁ j₀ j₂ j j le_rfl rfl rfl hS₂ hκ hS₀ hκ').diagramMor_comp_eqToHom hfun
    rfl o.symm
  have hs := (hslide R₁ j₀ j₁ i₁ i₀ rfl rfl rfl hS₀ hU₁).diagramMor_comp_eqToHom hfun rfl g
  have hu := (hslide' R j₁ j₀ i₀ i₁ rfl rfl rfl hR₁' hT₀).diagramMor_comp_eqToHom hfun g' rfl
  have hr := cupMor_crossMor_of_oriented hfun R₂ j₀ i₀ rfl hT₀ hU₀ hrev
  rw [hcol] at hr
  have hz' := (hzig R₃ j₀ j₁ rfl hU₀ hU₁).diagramMor_comp_eqToHom hfun rfl f'.symm
  simp only [diagramMor_cup, diagramMor_cap, diagramMor_positive, diagramMor_nil,
    Category.comp_id, eqToHom_refl, Category.id_comp] at hz hx hcc hs hu hz'
  replace hx : capMor hfun R j₂ hR₂' ≫ crossMor hfun (R ∘ gapSkip (l := n + 2) j₂) i =
      (crossMor hfun R i₀ ≫ capMor hfun R₁ j₂ hS₂) ≫
        eqToHom (congrArg (rowObj C Q w D)
          ((congrArg (· ∘ ⇑(crossingPerm i)⁻¹) p).symm.trans q).symm) :=
    (comp_eqToHom_iff _ _ _).1 hx
  replace hcc : capMor hfun R₁ j₂ hS₂ ≫ capMor hfun (R₁ ∘ gapSkip (l := n + 2) j₂) j hκ =
      (capMor hfun R₁ j₀ hS₀ ≫ capMor hfun (R₁ ∘ gapSkip (l := n + 2) j₀) j hκ') ≫
        eqToHom (congrArg (rowObj C Q w D) o) := (comp_eqToHom_iff _ _ _).1 hcc
  replace hs : capMor hfun R₁ j₀ hS₀ =
      (crossMor hfun R₁ i₁ ≫ crossMor hfun R₂ i₀ ≫ capMor hfun R₃ j₁ hU₁) ≫
        eqToHom (congrArg (rowObj C Q w D) g) := hs.symm
  replace hu : cupMor hfun R j₁ hR₁' ≫ crossMor hfun R i₀ ≫ crossMor hfun R₁ i₁ =
      eqToHom (congrArg (rowObj C Q w D) g') ≫ cupMor hfun R₂ j₀ hT₀ := hu
  replace hz : cupMor hfun R j₁ hR₁' ≫ capMor hfun R j₂ hR₂' =
      eqToHom (congrArg (rowObj C Q w D) p) := by
    simpa using (comp_eqToHom_iff _ _ _).1 hz
  replace hz' : cupMor hfun R₃ j₀ hU₀ ≫ capMor hfun R₃ j₁ hU₁ =
      eqToHom (congrArg (rowObj C Q w D) f') := by
    simpa using (comp_eqToHom_iff _ _ _).1 hz'
  have hcr : crossMor hfun (R ∘ gapSkip (l := n + 2) j₁) i =
      eqToHom (congrArg (rowObj C Q w D) p) ≫ crossMor hfun (R ∘ gapSkip (l := n + 2) j₂) i ≫
        eqToHom (congrArg (rowObj C Q w D) (congrArg (· ∘ ⇑(crossingPerm i)⁻¹) p.symm)) :=
    crossMor_congr hfun p i
  have key : crossMor hfun (R ∘ gapSkip (l := n + 2) j₁) i ≫
        capMor hfun ((R ∘ gapSkip (l := n + 2) j₁) ∘ ⇑(crossingPerm i)⁻¹) j h' =
      capMor hfun (R ∘ gapSkip (l := n + 2) j₁) j h ≫
        eqToHom (congrArg (rowObj C Q w D) e) ≫
          shiftMor C Q w D (((R ∘ gapSkip (l := n + 2) j₁) ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j)
            (a (c, !b)) (t (c, !b)) := by
    calc crossMor hfun (R ∘ gapSkip (l := n + 2) j₁) i ≫ capMor hfun _ j h'
        = (cupMor hfun R j₁ hR₁' ≫ capMor hfun R j₂ hR₂') ≫
            crossMor hfun (R ∘ gapSkip (l := n + 2) j₂) i ≫
              eqToHom (congrArg (rowObj C Q w D)
                (congrArg (· ∘ ⇑(crossingPerm i)⁻¹) p.symm)) ≫ capMor hfun _ j h' := by
          rw [hz, hcr]
          simp only [Category.assoc]
      _ = cupMor hfun R j₁ hR₁' ≫ crossMor hfun R i₀ ≫ capMor hfun R₁ j₂ hS₂ ≫
              capMor hfun (R₁ ∘ gapSkip (l := n + 2) j₂) j hκ ≫
                eqToHom (congrArg (rowObj C Q w D) (congrArg (· ∘ gapSkip j) q.symm)) := by
          rw [Category.assoc, reassoc_of% hx, capMor_congr hfun q j h' hκ]
          simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = eqToHom (congrArg (rowObj C Q w D) g') ≫
            (cupMor hfun R₂ j₀ hT₀ ≫ crossMor hfun R₂ i₀) ≫ capMor hfun R₃ j₁ hU₁ ≫
              eqToHom (congrArg (rowObj C Q w D) g) ≫
                capMor hfun (R₁ ∘ gapSkip (l := n + 2) j₀) j hκ' ≫
                  eqToHom (congrArg (rowObj C Q w D)
                    (o.trans (congrArg (· ∘ gapSkip j) q.symm))) := by
          rw [reassoc_of% hcc, hs]
          simp only [Category.assoc, eqToHom_trans]
          rw [reassoc_of% hu]
      _ = _ := by
          rw [hr]
          simp only [Category.assoc]
          rw [← reassoc_of% (shiftMor_capMor hfun R₃ j₁ hU₁ (a (c, !b)) (t (c, !b)))]
          rw [reassoc_of% hz', capMor_congr hfun d j h hκ',
            reassoc_of% (shiftMor_eqToHom g (a (c, !b)) (t (c, !b))).symm]
          simp only [Category.assoc, eqToHom_trans_assoc]
          rw [← reassoc_of%
              (shiftMor_capMor hfun (R₁ ∘ gapSkip (l := n + 2) j₀) j hκ' (a (c, !b)) (t (c, !b))),
            ← shiftMor_eqToHom (o.trans (congrArg (· ∘ gapSkip j) q.symm))]
  rw [hc]
  refine classOf_eq_iff.1 ?_
  rw [diagramMor_eq hfun hΦ, diagramMor_positive, ← classOf_comp, ← classOf_comp,
    diagramMor_eq hfun hΦ', classOf_castFunctor]
  exact key

end FloerLinks.Webster

end
