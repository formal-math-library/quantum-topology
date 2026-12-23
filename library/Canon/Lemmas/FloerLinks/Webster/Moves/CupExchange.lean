/-
Lemmas only: crossings pass distant cups and caps at every place, from the left end of a row.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossingBraid
import Canon.Lemmas.FloerLinks.Webster.Moves.CupCapReduction
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagPosition

/-!
# A crossing passes a distant cup or cap

A slide writes a cup as a cup one place lower followed by two crossings.  A crossing distant from
all three passes them, and a crossing just under the cup is carried by the third move to the
other side of a cup two places lower.  So crossings pass distant cups at every place once they
pass the cup at the left end of a row.  A slide writes a cap at one place as two crossings and
a cap one place higher, so behind the invertible crossings caps are treated in the same way.

## Main definitions

* `FloerLinks.Webster.HasFirstCrossingCup`, `FloerLinks.Webster.HasFirstCrossingCap`: a
  crossing passes a cup, respectively a cap, on the first two ends.

## Main results

* `FloerLinks.Webster.functorsAgree_crossing_cup`
* `FloerLinks.Webster.functorsAgree_crossing_cap`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Rows

variable {X : Type u} {n : ℕ}

/-- Crossing twice at one place restores a row. -/
private theorem swapped_twice (r : Fin n → X) (i : Fin (n - 1)) :
    (r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ = r := by
  funext z
  simp [Equiv.swap_inv]

/-- Distant crossings commute on rows. -/
private theorem swapped_comm (r : Fin n → X) (i j : Fin (n - 1))
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm j)⁻¹ =
      (r ∘ ⇑(crossingPerm j)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ := by
  funext z
  refine congrArg r (Fin.ext ?_)
  simp only [crossingPerm_inv_val]
  split_ifs <;> omega

/-- The third move on rows. -/
private theorem swapped_braid (r : Fin n → X) (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1) :
    ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm j)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ =
      ((r ∘ ⇑(crossingPerm j)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm j)⁻¹ := by
  funext z
  have H := DFunLike.congr_fun (crossingPerm_braid h) z
  simpa [Equiv.swap_inv] using congrArg r H

variable {P : Type u}

/-- A distant crossing keeps the ends of an arc. -/
private theorem arc_distant {r s : Fin (n + 2) → P × Bool} {j : Fin (n + 1)}
    {i : Fin (n + 2 - 1)} (e : r ∘ ⇑(crossingPerm i)⁻¹ = s)
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    s j.succ = ((s j.castSucc).1, !(s j.castSucc).2) := by
  subst e
  refine arc_congr ?_ ?_ h <;> refine congrArg r (Fin.ext ?_) <;>
    simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc] <;> split_ifs <;> omega

/-- A slide moves an arc one place, in either direction. -/
private theorem arc_slide {a b c : Fin (n + 2) → P × Bool} {j j' : Fin (n + 1)}
    {x y : Fin (n + 2 - 1)} (hx : (x : ℕ) = j + 1) (hy : (y : ℕ) = j) (hj : (j' : ℕ) = j + 1)
    (ex : a ∘ ⇑(crossingPerm x)⁻¹ = b) (ey : b ∘ ⇑(crossingPerm y)⁻¹ = c) :
    a j.succ = ((a j.castSucc).1, !(a j.castSucc).2) ↔
      c j'.succ = ((c j'.castSucc).1, !(c j'.castSucc).2) := by
  subst ex ey
  constructor <;> intro h <;> refine arc_congr ?_ ?_ h
  · refine congrArg a (Fin.ext ?_)
    simp only [crossingPerm_inv_val, Fin.val_castSucc]
    split_ifs <;> omega
  · refine congrArg a (Fin.ext ?_)
    simp only [crossingPerm_inv_val, Fin.val_succ]
    split_ifs <;> omega
  · refine (congrArg a (Fin.ext ?_)).symm
    simp only [crossingPerm_inv_val, Fin.val_castSucc]
    split_ifs <;> omega
  · refine (congrArg a (Fin.ext ?_)).symm
    simp only [crossingPerm_inv_val, Fin.val_succ]
    split_ifs <;> omega

/-- The rows outside a slid arc are the same. -/
private theorem gap_slide {a b c : Fin (n + 2) → X} {j j' : Fin (n + 1)}
    {x y : Fin (n + 2 - 1)} (hx : (x : ℕ) = j + 1) (hy : (y : ℕ) = j) (hj : (j' : ℕ) = j + 1)
    (ex : a ∘ ⇑(crossingPerm x)⁻¹ = b) (ey : b ∘ ⇑(crossingPerm y)⁻¹ = c) :
    c ∘ gapSkip j' = a ∘ gapSkip j := by
  subst ex ey
  exact swapped_comp_gapSkip_slide a j j' x y hj hx hy

/-- The rows outside an arc after a distant crossing. -/
private theorem gap_distant {r s : Fin (n + 2) → X} {q q' : Fin n → X} {j : Fin (n + 1)}
    {i : Fin (n + 2 - 1)} {i' : Fin (n - 1)} (e : r ∘ ⇑(crossingPerm i)⁻¹ = s)
    (eq' : q ∘ ⇑(crossingPerm i')⁻¹ = q')
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i))
    (eg : r ∘ gapSkip j = q) : s ∘ gapSkip j = q' := by
  subst e eq' eg
  exact swapped_comp_gapSkip_distant r j i i' hij

end Rows

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

variable (C k Q w D) in
/-- A crossing passes a distant cup on the first two ends. -/
abbrev HasFirstCrossingCup : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)) (i : Fin (n + 2 - 1))
    (i' : Fin (n - 1)), (j : ℕ) = 0 → (i' : ℕ) + 2 = i → ∀ h h'
      (e : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = r ∘ gapSkip j ∘ ⇑(crossingPerm i')⁻¹),
    FunctorsAgree C Q w D (.cup r j h (.positive r i (.nil _)))
      (.positive (r ∘ gapSkip j) i'
        (castRows e rfl (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))))

variable (C k Q w D) in
/-- A crossing passes a distant cap on the first two ends. -/
abbrev HasFirstCrossingCap : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)) (i : Fin (n + 2 - 1))
    (i' : Fin (n - 1)), (j : ℕ) = 0 → (i' : ℕ) + 2 = i → ∀ h h',
    FunctorsAgree C Q w D (.cap r j h (.positive (r ∘ gapSkip j) i' (.nil _)))
      (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))

variable (hfun : HasDiagramFunctors C k Q w D)

section Classes

variable {n : ℕ} {q : Fin n → (I → ℕ) × Bool}

/-- The class of a crossing, to a given row. -/
private def crossTo {r s : Fin n → (I → ℕ) × Bool} (i : Fin (n - 1))
    (e : r ∘ ⇑(crossingPerm i)⁻¹ = s) :
    (⟨labels C w r⟩ : LabelRow C Q D) ⟶ ⟨labels C w s⟩ :=
  functorClass hfun (.positive r i (.nil _)) ≫
    eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) e)

/-- The class of a cup, from a given row. -/
private def cupTo {r : Fin (n + 2) → (I → ℕ) × Bool} (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (e : r ∘ gapSkip j = q) :
    (⟨labels C w q⟩ : LabelRow C Q D) ⟶ ⟨labels C w r⟩ :=
  eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) e.symm) ≫
    functorClass hfun (.cup r j h (.nil r))

/-- The class of a cap, to a given row. -/
private def capTo {r : Fin (n + 2) → (I → ℕ) × Bool} (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (e : r ∘ gapSkip j = q) :
    (⟨labels C w r⟩ : LabelRow C Q D) ⟶ ⟨labels C w q⟩ :=
  functorClass hfun (.cap r j h (.nil _)) ≫
    eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) e)

end Classes

variable
  (hxx : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)),
    (i : ℕ) + 2 ≤ j → FunctorsAgree C Q w D (.positive r j (.positive _ i (.nil _)))
      (.positive r i (.positive _ j (.nil _))))
  (hbraid : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)), (j : ℕ) = i + 1 →
    FunctorsAgree C Q w D (.positive r i (.positive _ j (.positive _ i (.nil _))))
      (.positive r j (.positive _ i (.positive _ j (.nil _)))))
  (hscup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)), (i₁ : ℕ) = j + 1 → (i₂ : ℕ) = j → (j' : ℕ) = j + 1 → ∀ h h',
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)))
  (hscap : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)), (i₁ : ℕ) = j + 1 → (i₂ : ℕ) = j → (j' : ℕ) = j + 1 → ∀ h h',
    FunctorsAgree C Q w D
      (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))
      (.cap r j h (.nil _)))

section Crossings

variable {n : ℕ} {r a a' b b' s : Fin n → (I → ℕ) × Bool} {i j : Fin (n - 1)}

include hxx in
/-- The classes of distant crossings commute. -/
private theorem crossTo_comm (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (e₁ : r ∘ ⇑(crossingPerm i)⁻¹ = a) (e₂ : a ∘ ⇑(crossingPerm j)⁻¹ = s)
    (e₃ : r ∘ ⇑(crossingPerm j)⁻¹ = b) (e₄ : b ∘ ⇑(crossingPerm i)⁻¹ = s) :
    crossTo hfun i e₁ ≫ crossTo hfun j e₂ = crossTo hfun j e₃ ≫ crossTo hfun i e₄ := by
  rcases h with h | h
  · subst e₁ e₂ e₃
    have H := functorClass_comp_of_agree hfun (hxx r i j h) rfl e₄
    rw [functorClass_positive_cons hfun r i (.positive _ j _),
      functorClass_positive_cons hfun r j (.positive _ i _)] at H
    simpa [crossTo] using H.symm
  · subst e₁ e₃ e₄
    have H := functorClass_comp_of_agree hfun (hxx r j i h) rfl e₂
    rw [functorClass_positive_cons hfun r i (.positive _ j _),
      functorClass_positive_cons hfun r j (.positive _ i _)] at H
    simpa [crossTo] using H

include hbraid in
/-- The third move on classes. -/
private theorem crossTo_braid (h : (j : ℕ) = i + 1)
    (e₁ : r ∘ ⇑(crossingPerm i)⁻¹ = a) (e₂ : a ∘ ⇑(crossingPerm j)⁻¹ = b)
    (e₃ : b ∘ ⇑(crossingPerm i)⁻¹ = s) (e₄ : r ∘ ⇑(crossingPerm j)⁻¹ = a')
    (e₅ : a' ∘ ⇑(crossingPerm i)⁻¹ = b') (e₆ : b' ∘ ⇑(crossingPerm j)⁻¹ = s) :
    crossTo hfun i e₁ ≫ crossTo hfun j e₂ ≫ crossTo hfun i e₃ =
      crossTo hfun j e₄ ≫ crossTo hfun i e₅ ≫ crossTo hfun j e₆ := by
  subst e₁ e₂ e₄ e₅ e₆
  have H := functorClass_comp_of_agree hfun (hbraid r i j h) rfl e₃
  rw [functorClass_positive_cons hfun r i, functorClass_positive_cons hfun r j,
    functorClass_positive_cons hfun _ j (.positive _ i _),
    functorClass_positive_cons hfun _ i (.positive _ j _)] at H
  simpa [crossTo] using H

end Crossings

section Cups

variable {n : ℕ} {q q' : Fin n → (I → ℕ) × Bool} {a b c : Fin (n + 2) → (I → ℕ) × Bool}
  {j j' : Fin (n + 1)}

include hscup in
/-- A cup followed by the two crossings of a slide. -/
private theorem cupTo_slide {x y : Fin (n + 2 - 1)} (hx : (x : ℕ) = j + 1) (hy : (y : ℕ) = j)
    (hj : (j' : ℕ) = j + 1) (h) (e : a ∘ gapSkip j = q) (ex : a ∘ ⇑(crossingPerm x)⁻¹ = b)
    (ey : b ∘ ⇑(crossingPerm y)⁻¹ = c) (h') (e' : c ∘ gapSkip j' = q) :
    cupTo hfun j h e ≫ crossTo hfun x ex ≫ crossTo hfun y ey = cupTo hfun j' h' e' := by
  subst e ex ey
  have H := functorClass_comp_of_agree hfun (hscup a j j' x y hx hy hj h h') e'.symm rfl
  rw [functorClass_cup_cons hfun a, functorClass_positive_cons hfun a] at H
  simpa [crossTo, cupTo] using H

variable (hfirst : HasFirstCrossingCup C k Q w D)

include hxx hbraid hscup hfirst in
/-- A crossing passes a distant cup, on classes. -/
private theorem cupTo_pass (m : ℕ) : ∀ {a b : Fin (n + 2) → (I → ℕ) × Bool}
    {q q' : Fin n → (I → ℕ) × Bool} (j : Fin (n + 1)) (i : Fin (n + 2 - 1)) (i' : Fin (n - 1)),
    (j : ℕ) = m →
    (((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i)) →
    ∀ (h) (e : a ∘ gapSkip j = q) (ex : a ∘ ⇑(crossingPerm i)⁻¹ = b)
      (eq' : q ∘ ⇑(crossingPerm i')⁻¹ = q') (h') (e' : b ∘ gapSkip j = q'),
    cupTo hfun j h e ≫ crossTo hfun i ex = crossTo hfun i' eq' ≫ cupTo hfun j h' e' := by
  induction m using Nat.strong_induction_on with
  | _ m ih => ?_
  intro r s q q' j i i' hm hij h e ex eq' h' e'
  by_cases hj0 : (j : ℕ) = 0
  · subst e ex eq'
    have H := functorClass_comp_of_agree hfun (hfirst r j i i' hj0 (by omega) h h' e') rfl rfl
    rw [functorClass_cup_cons hfun r, functorClass_positive_cons hfun (r ∘ gapSkip j),
      functorClass_castRows] at H
    simpa [crossTo, cupTo] using H
  have := j.isLt
  have := i.isLt
  have := i'.isLt
  by_cases hnear : (j : ℕ) ≠ i + 2
  -- all three pass the crossing
  · let j₁ : Fin (n + 1) := ⟨j - 1, by omega⟩
    let x : Fin (n + 2 - 1) := ⟨j, by omega⟩
    let y : Fin (n + 2 - 1) := ⟨j - 1, by omega⟩
    have hx : (x : ℕ) = j₁ + 1 := by simp only [x, j₁]; omega
    have hj : (j : ℕ) = j₁ + 1 := by simp only [j₁]; omega
    have hdy : (y : ℕ) + 2 ≤ i ∨ (i : ℕ) + 2 ≤ y := by simp only [y]; omega
    have hdx : (x : ℕ) + 2 ≤ i ∨ (i : ℕ) + 2 ≤ x := by simp only [x]; omega
    let b := r ∘ ⇑(crossingPerm y)⁻¹
    let a := b ∘ ⇑(crossingPerm x)⁻¹
    have exa : a ∘ ⇑(crossingPerm x)⁻¹ = b := swapped_twice b x
    have eyb : b ∘ ⇑(crossingPerm y)⁻¹ = r := swapped_twice r y
    have exa' : (a ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm x)⁻¹ = b ∘ ⇑(crossingPerm i)⁻¹ :=
      (swapped_comm a i x hdx.symm).trans (congrArg (· ∘ _) exa)
    have eyb' : (b ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm y)⁻¹ = s :=
      (swapped_comm b i y hdy.symm).trans ((congrArg (· ∘ _) eyb).trans ex)
    have ha : a j₁.succ = ((a j₁.castSucc).1, !(a j₁.castSucc).2) :=
      (arc_slide hx rfl hj exa eyb).2 h
    have ea : a ∘ gapSkip j₁ = q := (gap_slide hx rfl hj exa eyb).symm.trans e
    have hij₁ : ((i : ℕ) + 2 ≤ j₁ ∧ (i' : ℕ) = i) ∨ ((j₁ : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i) := by
      simp only [j₁]; omega
    have ha' := arc_distant (s := a ∘ ⇑(crossingPerm i)⁻¹) rfl (by omega) ha
    have ea' := gap_distant (s := a ∘ ⇑(crossingPerm i)⁻¹) rfl eq' hij₁ ea
    have IH := ih j₁ (by simp only [j₁]; omega) j₁ i i' rfl hij₁ ha ea rfl eq' ha' ea'
    rw [← cupTo_slide hfun @hscup hx rfl hj ha ea exa eyb h e, Category.assoc, Category.assoc,
      crossTo_comm hfun @hxx hdy eyb ex rfl eyb',
      reassoc_of% crossTo_comm hfun @hxx hdx exa rfl rfl exa', reassoc_of% IH,
      cupTo_slide hfun @hscup hx rfl hj ha' ea' exa' eyb' h' e']
  -- the crossing is just under the cup
  rw [ne_eq, not_not] at hnear
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1), (u : ℕ) = i := ⟨⟨i, by omega⟩, rfl⟩
  let v : Fin (n + 1) := ⟨i + 1, by omega⟩
  let B : Fin (n + 2 - 1) := ⟨i + 1, by omega⟩
  let W : Fin (n + 2 - 1) := ⟨i + 2, by omega⟩
  have hB : (B : ℕ) = i + 1 := rfl
  have hBu : (B : ℕ) = u + 1 := by rw [hu]
  have hvu : (v : ℕ) = u + 1 := by rw [hu]
  have hW : (W : ℕ) = B + 1 := rfl
  have hd : (i : ℕ) + 2 ≤ W ∨ (W : ℕ) + 2 ≤ i := .inl le_rfl
  -- the cup two places lower
  let b₁ := r ∘ ⇑(crossingPerm B)⁻¹
  let a₁ := b₁ ∘ ⇑(crossingPerm W)⁻¹
  let b₀ := a₁ ∘ ⇑(crossingPerm i)⁻¹
  let a₀ := b₀ ∘ ⇑(crossingPerm B)⁻¹
  have f₁ : a₀ ∘ ⇑(crossingPerm B)⁻¹ = b₀ := swapped_twice b₀ B
  have f₂ : b₀ ∘ ⇑(crossingPerm i)⁻¹ = a₁ := swapped_twice a₁ i
  have f₃ : a₁ ∘ ⇑(crossingPerm W)⁻¹ = b₁ := swapped_twice b₁ W
  have f₄ : b₁ ∘ ⇑(crossingPerm B)⁻¹ = r := swapped_twice r B
  have h₁ : a₁ v.succ = ((a₁ v.castSucc).1, !(a₁ v.castSucc).2) :=
    (arc_slide (j' := j) hW rfl hnear f₃ f₄).2 h
  have e₁ : a₁ ∘ gapSkip v = q := (gap_slide hW rfl hnear f₃ f₄).symm.trans e
  have h₀ : a₀ u.succ = ((a₀ u.castSucc).1, !(a₀ u.castSucc).2) :=
    (arc_slide hBu hu.symm hvu f₁ f₂).2 h₁
  have e₀ : a₀ ∘ gapSkip u = q := (gap_slide hBu hu.symm hvu f₁ f₂).symm.trans e₁
  -- the rows of the rewritten word
  let c₁ := b₀ ∘ ⇑(crossingPerm W)⁻¹
  let c₂ := c₁ ∘ ⇑(crossingPerm B)⁻¹
  let c₃ := c₂ ∘ ⇑(crossingPerm i)⁻¹
  let d₁ := a₀ ∘ ⇑(crossingPerm W)⁻¹
  let d₂ := d₁ ∘ ⇑(crossingPerm B)⁻¹
  let d₃ := d₂ ∘ ⇑(crossingPerm i)⁻¹
  have g₁ : c₁ ∘ ⇑(crossingPerm i)⁻¹ = b₁ :=
    (swapped_comm b₀ W i hd.symm).trans ((congrArg (· ∘ _) f₂).trans f₃)
  have g₂ : c₃ ∘ ⇑(crossingPerm B)⁻¹ = s :=
    (swapped_braid c₁ i B hB).symm.trans
      ((congrArg (fun f => (f ∘ _) ∘ _) g₁).trans ((congrArg (· ∘ _) f₄).trans ex))
  have g₃ : d₂ ∘ ⇑(crossingPerm W)⁻¹ = c₂ :=
    (swapped_braid a₀ B W hW).symm.trans (congrArg (fun f => (f ∘ _) ∘ _) f₁)
  have g₄ : d₃ ∘ ⇑(crossingPerm W)⁻¹ = c₃ :=
    (swapped_comm d₂ i W hd).trans (congrArg (· ∘ _) g₃)
  have hiu : ((W : ℕ) + 2 ≤ u ∧ (i' : ℕ) = W) ∨ ((u : ℕ) + 2 ≤ W ∧ (i' : ℕ) + 2 = W) :=
    .inr ⟨by simp only [W, hu]; omega, by simp only [W]; omega⟩
  have hd₁ : d₁ u.succ = ((d₁ u.castSucc).1, !(d₁ u.castSucc).2) :=
    arc_distant rfl (.inr (by simp only [W, hu]; omega)) h₀
  have ed₁ : d₁ ∘ gapSkip u = q' := gap_distant rfl eq' hiu e₀
  have hd₃ : d₃ v.succ = ((d₃ v.castSucc).1, !(d₃ v.castSucc).2) :=
    (arc_slide (b := d₂) hBu hu.symm hvu rfl rfl).1 hd₁
  have ed₃ : d₃ ∘ gapSkip v = q' :=
    (gap_slide (a := d₁) (b := d₂) (j := u) hBu hu.symm hvu rfl rfl).trans ed₁
  have IH := ih i (by omega) u W i' hu hiu h₀ e₀ rfl eq' hd₁ ed₁
  rw [← cupTo_slide hfun @hscup hW rfl hnear h₁ e₁ f₃ f₄ h e,
    ← cupTo_slide hfun @hscup hBu hu.symm hvu h₀ e₀ f₁ f₂ h₁ e₁]
  simp only [Category.assoc]
  rw [reassoc_of% crossTo_comm hfun @hxx hd f₂ f₃ rfl g₁,
    crossTo_braid hfun @hbraid hB g₁ f₄ ex rfl rfl g₂,
    reassoc_of% crossTo_braid hfun @hbraid hW f₁ rfl rfl rfl rfl g₃,
    reassoc_of% crossTo_comm hfun @hxx hd.symm g₃ rfl rfl g₄, reassoc_of% IH,
    reassoc_of% cupTo_slide hfun @hscup hBu hu.symm hvu hd₁ ed₁ rfl rfl hd₃ ed₃,
    cupTo_slide hfun @hscup hW rfl hnear hd₃ ed₃ g₄ g₂ h' e']

end Cups

section Caps

variable {n : ℕ} {q q' : Fin n → (I → ℕ) × Bool} {a b c : Fin (n + 2) → (I → ℕ) × Bool}
  {j j' : Fin (n + 1)}

include hscap in
/-- The two crossings of a slide followed by a cap. -/
private theorem capTo_slide {x y : Fin (n + 2 - 1)} (hx : (x : ℕ) = j + 1) (hy : (y : ℕ) = j)
    (hj : (j' : ℕ) = j + 1) (ex : a ∘ ⇑(crossingPerm x)⁻¹ = b)
    (ey : b ∘ ⇑(crossingPerm y)⁻¹ = c) (h') (e' : c ∘ gapSkip j' = q) (h)
    (e : a ∘ gapSkip j = q) :
    crossTo hfun x ex ≫ crossTo hfun y ey ≫ capTo hfun j' h' e' = capTo hfun j h e := by
  subst ex ey e
  have H := functorClass_comp_of_agree hfun (hscap a j j' x y hx hy hj h h') rfl e'
  rw [functorClass_positive_cons hfun a, functorClass_positive_cons hfun (a ∘ _)] at H
  simpa [crossTo, capTo] using H

variable (hequiv : HasCrossingEquivalences C k Q w D)

include hequiv in
/-- The class of a crossing is invertible. -/
private theorem isIso_crossTo {l : ℕ} {r s : Fin l → (I → ℕ) × Bool} (x : Fin (l - 1))
    (ex : r ∘ ⇑(crossingPerm x)⁻¹ = s) : IsIso (crossTo hfun x ex) := by
  have := isIso_functorClass_positive hfun hequiv r x
  unfold crossTo
  infer_instance

variable (hfirst : HasFirstCrossingCap C k Q w D)

include hxx hbraid hscap hfirst hequiv in
/-- A crossing passes a distant cap, on classes. -/
private theorem capTo_pass (m : ℕ) : ∀ {a b : Fin (n + 2) → (I → ℕ) × Bool}
    {q q' : Fin n → (I → ℕ) × Bool} (j : Fin (n + 1)) (i : Fin (n + 2 - 1)) (i' : Fin (n - 1)),
    (j : ℕ) = m →
    (((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i)) →
    ∀ (h) (e : a ∘ gapSkip j = q) (ex : a ∘ ⇑(crossingPerm i)⁻¹ = b)
      (eq' : q ∘ ⇑(crossingPerm i')⁻¹ = q') (h') (e' : b ∘ gapSkip j = q'),
    capTo hfun j h e ≫ crossTo hfun i' eq' = crossTo hfun i ex ≫ capTo hfun j h' e' := by
  induction m using Nat.strong_induction_on with
  | _ m ih => ?_
  intro r s q q' j i i' hm hij h e ex eq' h' e'
  by_cases hj0 : (j : ℕ) = 0
  · subst e ex e'
    have H := functorClass_comp_of_agree hfun (hfirst r j i i' hj0 (by omega) h h') rfl eq'
    rw [functorClass_cap_cons hfun r, functorClass_positive_cons hfun r] at H
    simpa [crossTo, capTo] using H
  have := j.isLt
  have := i.isLt
  have := i'.isLt
  by_cases hnear : (j : ℕ) ≠ i + 2
  -- all three pass the crossing
  · let j₁ : Fin (n + 1) := ⟨j - 1, by omega⟩
    let x : Fin (n + 2 - 1) := ⟨j, by omega⟩
    let y : Fin (n + 2 - 1) := ⟨j - 1, by omega⟩
    have hx : (x : ℕ) = j₁ + 1 := by simp only [x, j₁]; omega
    have hj : (j : ℕ) = j₁ + 1 := by simp only [j₁]; omega
    have hdy : (y : ℕ) + 2 ≤ i ∨ (i : ℕ) + 2 ≤ y := by simp only [y]; omega
    have hdx : (x : ℕ) + 2 ≤ i ∨ (i : ℕ) + 2 ≤ x := by simp only [x]; omega
    let b := r ∘ ⇑(crossingPerm y)⁻¹
    let a := b ∘ ⇑(crossingPerm x)⁻¹
    have exa : a ∘ ⇑(crossingPerm x)⁻¹ = b := swapped_twice b x
    have eyb : b ∘ ⇑(crossingPerm y)⁻¹ = r := swapped_twice r y
    have exa' : (a ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm x)⁻¹ = b ∘ ⇑(crossingPerm i)⁻¹ :=
      (swapped_comm a i x hdx.symm).trans (congrArg (· ∘ _) exa)
    have eyb' : (b ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm y)⁻¹ = s :=
      (swapped_comm b i y hdy.symm).trans ((congrArg (· ∘ _) eyb).trans ex)
    have ha : a j₁.succ = ((a j₁.castSucc).1, !(a j₁.castSucc).2) :=
      (arc_slide hx rfl hj exa eyb).2 h
    have ea : a ∘ gapSkip j₁ = q := (gap_slide hx rfl hj exa eyb).symm.trans e
    have hij₁ : ((i : ℕ) + 2 ≤ j₁ ∧ (i' : ℕ) = i) ∨ ((j₁ : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i) := by
      simp only [j₁]; omega
    have ha' := arc_distant (s := a ∘ ⇑(crossingPerm i)⁻¹) rfl (by omega) ha
    have ea' := gap_distant (s := a ∘ ⇑(crossingPerm i)⁻¹) rfl eq' hij₁ ea
    have IH := ih j₁ (by simp only [j₁]; omega) j₁ i i' rfl hij₁ ha ea rfl eq' ha' ea'
    have := isIso_crossTo hfun hequiv x exa
    have := isIso_crossTo hfun hequiv y eyb
    rw [← cancel_epi (crossTo hfun x exa ≫ crossTo hfun y eyb)]
    simp only [Category.assoc]
    rw [reassoc_of% capTo_slide hfun @hscap hx rfl hj exa eyb h e ha ea, IH,
      reassoc_of% crossTo_comm hfun @hxx hdy eyb ex rfl eyb',
      reassoc_of% crossTo_comm hfun @hxx hdx exa rfl rfl exa',
      capTo_slide hfun @hscap hx rfl hj exa' eyb' h' e' ha' ea']
  -- the crossing is just under the cap
  rw [ne_eq, not_not] at hnear
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1), (u : ℕ) = i := ⟨⟨i, by omega⟩, rfl⟩
  let v : Fin (n + 1) := ⟨i + 1, by omega⟩
  let B : Fin (n + 2 - 1) := ⟨i + 1, by omega⟩
  let W : Fin (n + 2 - 1) := ⟨i + 2, by omega⟩
  have hB : (B : ℕ) = i + 1 := rfl
  have hBu : (B : ℕ) = u + 1 := by rw [hu]
  have hvu : (v : ℕ) = u + 1 := by rw [hu]
  have hW : (W : ℕ) = B + 1 := rfl
  have hd : (i : ℕ) + 2 ≤ W ∨ (W : ℕ) + 2 ≤ i := .inl le_rfl
  -- the cap two places lower
  let b₁ := r ∘ ⇑(crossingPerm B)⁻¹
  let a₁ := b₁ ∘ ⇑(crossingPerm W)⁻¹
  let b₀ := a₁ ∘ ⇑(crossingPerm i)⁻¹
  let a₀ := b₀ ∘ ⇑(crossingPerm B)⁻¹
  have f₁ : a₀ ∘ ⇑(crossingPerm B)⁻¹ = b₀ := swapped_twice b₀ B
  have f₂ : b₀ ∘ ⇑(crossingPerm i)⁻¹ = a₁ := swapped_twice a₁ i
  have f₃ : a₁ ∘ ⇑(crossingPerm W)⁻¹ = b₁ := swapped_twice b₁ W
  have f₄ : b₁ ∘ ⇑(crossingPerm B)⁻¹ = r := swapped_twice r B
  have h₁ : a₁ v.succ = ((a₁ v.castSucc).1, !(a₁ v.castSucc).2) :=
    (arc_slide (j' := j) hW rfl hnear f₃ f₄).2 h
  have e₁ : a₁ ∘ gapSkip v = q := (gap_slide hW rfl hnear f₃ f₄).symm.trans e
  have h₀ : a₀ u.succ = ((a₀ u.castSucc).1, !(a₀ u.castSucc).2) :=
    (arc_slide hBu hu.symm hvu f₁ f₂).2 h₁
  have e₀ : a₀ ∘ gapSkip u = q := (gap_slide hBu hu.symm hvu f₁ f₂).symm.trans e₁
  -- the rows of the rewritten word
  let c₁ := b₀ ∘ ⇑(crossingPerm W)⁻¹
  let c₂ := c₁ ∘ ⇑(crossingPerm B)⁻¹
  let c₃ := c₂ ∘ ⇑(crossingPerm i)⁻¹
  let d₁ := a₀ ∘ ⇑(crossingPerm W)⁻¹
  let d₂ := d₁ ∘ ⇑(crossingPerm B)⁻¹
  let d₃ := d₂ ∘ ⇑(crossingPerm i)⁻¹
  have g₁ : c₁ ∘ ⇑(crossingPerm i)⁻¹ = b₁ :=
    (swapped_comm b₀ W i hd.symm).trans ((congrArg (· ∘ _) f₂).trans f₃)
  have g₂ : c₃ ∘ ⇑(crossingPerm B)⁻¹ = s :=
    (swapped_braid c₁ i B hB).symm.trans
      ((congrArg (fun f => (f ∘ _) ∘ _) g₁).trans ((congrArg (· ∘ _) f₄).trans ex))
  have g₃ : d₂ ∘ ⇑(crossingPerm W)⁻¹ = c₂ :=
    (swapped_braid a₀ B W hW).symm.trans (congrArg (fun f => (f ∘ _) ∘ _) f₁)
  have g₄ : d₃ ∘ ⇑(crossingPerm W)⁻¹ = c₃ :=
    (swapped_comm d₂ i W hd).trans (congrArg (· ∘ _) g₃)
  have hiu : ((W : ℕ) + 2 ≤ u ∧ (i' : ℕ) = W) ∨ ((u : ℕ) + 2 ≤ W ∧ (i' : ℕ) + 2 = W) :=
    .inr ⟨by simp only [W, hu]; omega, by simp only [W]; omega⟩
  have hd₁ : d₁ u.succ = ((d₁ u.castSucc).1, !(d₁ u.castSucc).2) :=
    arc_distant rfl (.inr (by simp only [W, hu]; omega)) h₀
  have ed₁ : d₁ ∘ gapSkip u = q' := gap_distant rfl eq' hiu e₀
  have hd₃ : d₃ v.succ = ((d₃ v.castSucc).1, !(d₃ v.castSucc).2) :=
    (arc_slide (b := d₂) hBu hu.symm hvu rfl rfl).1 hd₁
  have ed₃ : d₃ ∘ gapSkip v = q' :=
    (gap_slide (a := d₁) (b := d₂) (j := u) hBu hu.symm hvu rfl rfl).trans ed₁
  have IH := ih i (by omega) u W i' hu hiu h₀ e₀ rfl eq' hd₁ ed₁
  have := isIso_crossTo hfun hequiv B f₁
  have := isIso_crossTo hfun hequiv i f₂
  have := isIso_crossTo hfun hequiv W f₃
  have := isIso_crossTo hfun hequiv B f₄
  rw [← cancel_epi
    (crossTo hfun B f₁ ≫ crossTo hfun i f₂ ≫ crossTo hfun W f₃ ≫ crossTo hfun B f₄)]
  simp only [Category.assoc]
  rw [reassoc_of% capTo_slide hfun @hscap hW rfl hnear f₃ f₄ h e h₁ e₁,
    reassoc_of% capTo_slide hfun @hscap hBu hu.symm hvu f₁ f₂ h₁ e₁ h₀ e₀, IH,
    reassoc_of% crossTo_comm hfun @hxx hd f₂ f₃ rfl g₁,
    reassoc_of% crossTo_braid hfun @hbraid hB g₁ f₄ ex rfl rfl g₂,
    reassoc_of% crossTo_braid hfun @hbraid hW f₁ rfl rfl rfl rfl g₃,
    reassoc_of% crossTo_comm hfun @hxx hd.symm g₃ rfl rfl g₄,
    capTo_slide hfun @hscap hW rfl hnear g₄ g₂ h' e' hd₃ ed₃,
    capTo_slide hfun @hscap hBu hu.symm hvu rfl rfl hd₃ ed₃ hd₁ ed₁]

end Caps

section Moves

variable {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)) (i : Fin (n + 2 - 1))
  (i' : Fin (n - 1))
  (hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i))

include hfun hxx hbraid hscup hij in
/-- **A crossing passes a distant cup** if it passes one at the left end of a row. -/
theorem functorsAgree_crossing_cup (hfirst : HasFirstCrossingCup C k Q w D) (h h')
    (e : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = r ∘ gapSkip j ∘ ⇑(crossingPerm i')⁻¹) :
    FunctorsAgree C Q w D (.cup r j h (.positive r i (.nil _)))
      (.positive (r ∘ gapSkip j) i'
        (castRows e rfl (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))) := by
  intro hr hs Φ Φ' hΦ hΦ'
  have H := cupTo_pass hfun @hxx @hbraid @hscup @hfirst j j i i' rfl hij h rfl rfl rfl h' e
  refine classOf_eq_iff.1 ?_
  rw [← classOf_comp, ← classOf_comp, classOf_castFunctor, classOf_castFunctor,
    classOf_eq_functorClass hfun hΦ, classOf_eq_functorClass hfun hΦ',
    functorClass_cup_cons hfun r, functorClass_positive_cons hfun (r ∘ gapSkip j),
    functorClass_castRows]
  simpa [crossTo, cupTo] using H

include hfun hxx hbraid hscap hij in
/-- **A crossing passes a distant cap** if it passes one at the left end of a row. -/
theorem functorsAgree_crossing_cap (hequiv : HasCrossingEquivalences C k Q w D)
    (hfirst : HasFirstCrossingCap C k Q w D) (h h') :
    FunctorsAgree C Q w D (.cap r j h (.positive (r ∘ gapSkip j) i' (.nil _)))
      (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))) := by
  intro hr hs Φ Φ' hΦ hΦ'
  have H := capTo_pass hfun @hxx @hbraid @hscap hequiv @hfirst j j i i' rfl hij h rfl rfl hs h' rfl
  refine classOf_eq_iff.1 ?_
  rw [← classOf_comp, ← classOf_comp, classOf_castFunctor, classOf_castFunctor,
    classOf_eq_functorClass hfun hΦ, classOf_eq_functorClass hfun hΦ',
    functorClass_cap_cons hfun r, functorClass_positive_cons hfun r]
  simpa [crossTo, capTo] using H

end Moves

end FloerLinks.Webster

end
