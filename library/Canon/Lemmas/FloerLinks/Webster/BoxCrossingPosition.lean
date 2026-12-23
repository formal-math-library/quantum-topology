/-
A crossing of the ends of a cup anywhere in a row, from the left end of the row.
-/
import Canon.Lemmas.FloerLinks.Webster.BoxCrossing

/-!
# Crossing the ends of a cup at any place

A cup one place further to the right is a cup followed by two crossings that slide the strand on
its right over it. With the third move this takes a crossing of the ends of a cup to the same at
the place before, so Webster's Proposition 7.11 at the left end of a row gives it everywhere.

## Main definitions

* `FloerLinks.Webster.functorClass`: the class of the functor of a diagram.

## Main results

* `FloerLinks.Webster.hasReversedCups_of_first`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D] (hfun : HasDiagramFunctors C k Q w D)

/-- The class of the functors of a diagram, between the labels of its rows. -/
def functorClass {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) : (⟨labels C w r⟩ : LabelRow C Q D) ⟶ ⟨labels C w s⟩ :=
  classOf (hfun T).1.choose

variable {n m p : ℕ} {r r' : Fin n → (I → ℕ) × Bool} {s s' : Fin m → (I → ℕ) × Bool}

/-- Every functor of a diagram has this class. -/
theorem classOf_eq_functorClass {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) : classOf Φ = functorClass hfun T :=
  classOf_eq_iff.2 (nonempty_iso_of_isDiagramFunctor h (hfun T).1.choose_spec)

/-- The class of a stack is the composite of the classes. -/
theorem functorClass_append {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) :
    functorClass hfun (T.append T') = functorClass hfun T ≫ functorClass hfun T' :=
  ((classOf_comp _ _).trans (classOf_eq_functorClass hfun
    (isDiagramFunctor_append (hfun T).1.choose_spec (hfun T').1.choose_spec))).symm

/-- Agreeing diagrams have the same class, after the renaming of the rows. -/
theorem functorClass_comp_of_agree {T : Diagram r s} {T' : Diagram r' s'}
    (h : FunctorsAgree C Q w D T T') (hr : r = r') (hs : s = s') :
    functorClass hfun T ≫ eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hs) =
      eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hr) ≫
        functorClass hfun T' :=
  h.classOf_comp_eqToHom hr hs (hfun T).1.choose_spec (hfun T').1.choose_spec

/-- Cups at one place of equal rows have the same class. -/
theorem functorClass_cup_congr {l : ℕ} {r r' : Fin (l + 2) → (I → ℕ) × Bool} (hr : r = r')
    (j : Fin (l + 1)) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h' : r' j.succ = ((r' j.castSucc).1, !(r' j.castSucc).2)) :
    functorClass hfun (.cup r j h (.nil r)) ≫
        eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hr) =
      eqToHom (congrArg (fun x => (⟨labels C w (x ∘ gapSkip j)⟩ : LabelRow C Q D)) hr) ≫
        functorClass hfun (.cup r' j h' (.nil r')) := by
  subst hr
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Crossings at one place of equal rows have the same class. -/
theorem functorClass_positive_congr (hr : r = r') (i : Fin (n - 1)) :
    functorClass hfun (.positive r i (.nil _)) ≫
        eqToHom (congrArg (fun x => (⟨labels C w (x ∘ ⇑(crossingPerm i)⁻¹)⟩ : LabelRow C Q D))
          hr) =
      eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hr) ≫
        functorClass hfun (.positive r' i (.nil _)) := by
  subst hr
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- The shifts of equal rows have the same class. -/
theorem classOf_shiftAll_congr (hr : r = r') {a a' t t' : ℤ} (ha : a = a') (ht : t = t') :
    classOf (shiftAll C Q D (labels C w r) a t) ≫
        eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hr) =
      eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hr) ≫
        classOf (shiftAll C Q D (labels C w r') a' t') := by
  subst hr ha ht
  simp

/-- Shifts move past a crossing. -/
theorem classOf_shiftAll_comp_functorClass
    (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)) (a t : ℤ) :
    classOf (shiftAll C Q D (labels C w r) a t) ≫ functorClass hfun (.positive r i (.nil _)) =
      functorClass hfun (.positive r i (.nil _)) ≫
        classOf (shiftAll C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) a t) := by
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, ⟨e⟩⟩ := splitsFirst (hfun (.positive r i (.nil _))).1.choose_spec
  obtain ⟨e'⟩ := exists_splitsFirst_iso e hΦ₂
  obtain ⟨g⟩ := nonempty_shiftAll_comp_isPositiveCrossing_iso (fun ν => hres _ ν) hΦ₁ a t
  rw [functorClass, classOf_eq_iff.2 ⟨e'⟩]
  exact classOf_eq_iff.2 ⟨g⟩

section Position

omit [Fintype I] [DecidableEq I] in
/-- The algebra of the step: slides write both cups as cups one place to the left, and the third
move brings the crossing of their ends next to them. -/
private theorem eq_eqToHom_comp_of_step {L : Type*} [Category L]
    {A A' A₁ A₂ B B' R₀ R₁ R₂ S S₁ T T₁ T₂ U₁ : L} {v : B ⟶ S} {y : S ⟶ T} {v' : B' ⟶ T}
    {σ : T ⟶ T} {v₁ : A₁ ⟶ S₁} {y₁ : S₁ ⟶ T₁} {v₂ : A₂ ⟶ T₂} {u : A ⟶ R₀} {x₁ : R₀ ⟶ U₁}
    {x₂ : U₁ ⟶ S₁} {z₁ : R₀ ⟶ R₁} {z₂ : R₁ ⟶ R₂} {z₃ : R₂ ⟶ T₂} {u' : A' ⟶ R₁}
    {σ₀ : R₁ ⟶ R₁} {σ₁ : R₂ ⟶ R₂} {σ₂ : T₂ ⟶ T₂}
    (p₁ : S = S₁) (p₂ : T = T₁) (p₃ : T = T₂) (q₁ : B = A₁) (q₃ : B' = A₂) (g₁ : A = A₁)
    (g₂ : A' = A₂) (g₀ : A = A') (k : T₂ = T₁) (g : B = B')
    (hv : v ≫ eqToHom p₁ = eqToHom q₁ ≫ v₁) (hy : y ≫ eqToHom p₂ = eqToHom p₁ ≫ y₁)
    (hv' : v' ≫ eqToHom p₃ = eqToHom q₃ ≫ v₂) (hσ : σ ≫ eqToHom p₃ = eqToHom p₃ ≫ σ₂)
    (hs₁ : (u ≫ x₁ ≫ x₂) ≫ eqToHom rfl = eqToHom g₁ ≫ v₁)
    (hs₂ : (u' ≫ z₂ ≫ z₃) ≫ eqToHom rfl = eqToHom g₂ ≫ v₂)
    (hb : (z₁ ≫ z₂ ≫ z₃) ≫ eqToHom k = eqToHom rfl ≫ x₁ ≫ x₂ ≫ y₁)
    (hi : u ≫ z₁ = eqToHom g₀ ≫ u' ≫ σ₀) (hc₁ : σ₀ ≫ z₂ = z₂ ≫ σ₁)
    (hc₂ : σ₁ ≫ z₃ = z₃ ≫ σ₂) : v ≫ y = eqToHom g ≫ v' ≫ σ := by
  subst p₁ p₂ p₃ q₁ q₃ g₁ g₂ g₀
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hv hy hv' hσ hs₁ hs₂ hb hi ⊢
  subst hv hy hv' hσ hs₁ hs₂
  rw [Category.assoc, Category.assoc, ← hb, reassoc_of% hi, reassoc_of% hc₁, hc₂, Category.assoc,
    Category.assoc]

variable
  (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
  (hbraid : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)), (j : ℕ) = i + 1 →
    FunctorsAgree C Q w D (.positive r i (.positive _ j (.positive _ i (.nil _))))
      (.positive r j (.positive _ i (.positive _ j (.nil _)))))
  (hslide : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)), (i₁ : ℕ) = j + 1 → (i₂ : ℕ) = j → (j' : ℕ) = j + 1 → ∀ h h',
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)))

include hfun hres hbraid hslide in
/-- A crossing of the ends of a cup is the shifted reversed cup at every place, if it is at the
left end, strands slide over cups and the third move holds. -/
theorem hasReversedCups_of_first {a t : (I → ℕ) × Bool → ℤ}
    (h0 : HasOrientedReversedFirstCups C k Q w D a t) :
    HasOrientedReversedCups C k Q w D a t := by
  intro n r i j hi h h' e Φ Φ' hΦ hΦ'
  refine classOf_eq_iff.1 ?_
  rw [← classOf_comp, ← classOf_comp, classOf_castFunctor, classOf_eq_functorClass hfun hΦ,
    classOf_eq_functorClass hfun hΦ']
  clear hΦ hΦ' Φ Φ'
  obtain ⟨j, hj⟩ := j
  induction j generalizing r i with
  | zero =>
    obtain ⟨e₀⟩ := h0 r i ⟨0, hj⟩ hi rfl h h' e _ _ (hfun _).1.choose_spec (hfun _).1.choose_spec
    refine (classOf_eq_iff.2 ⟨e₀⟩).trans ?_
    rw [← classOf_comp, ← classOf_comp, classOf_castFunctor]
    rfl
  | succ j ih =>
    let j₀ : Fin (n + 1) := ⟨j, by omega⟩
    let i₀ : Fin (n + 2 - 1) := ⟨j, by omega⟩
    let r₀ := (r ∘ ⇑(crossingPerm i₀)⁻¹) ∘ ⇑(crossingPerm i)⁻¹
    have hlo : (KLRAlgebra.lo i : ℕ) = j + 1 := hi
    have hhi : (KLRAlgebra.hi i : ℕ) = j + 2 := congrArg (· + 1) hi
    have hlo₀ : (KLRAlgebra.lo i₀ : ℕ) = j := rfl
    have hhi₀ : (KLRAlgebra.hi i₀ : ℕ) = j + 1 := rfl
    -- the two sides of the third move exchange the same strands
    have hbr : ∀ a : Fin (n + 2), crossingPerm i₀ (crossingPerm i (crossingPerm i₀ a)) =
        crossingPerm i (crossingPerm i₀ (crossingPerm i a)) := fun a => by
      have hm : KLRAlgebra.hi i₀ = KLRAlgebra.lo i := Fin.ext (by omega)
      have h1 : crossingPerm i * crossingPerm i₀ * crossingPerm i =
          Equiv.swap (KLRAlgebra.hi i) (KLRAlgebra.lo i₀) := by
        rw [crossingPerm, crossingPerm, hm]
        exact Equiv.swap_mul_swap_mul_swap (Fin.ne_of_val_ne (by omega))
          (Fin.ne_of_val_ne (by omega))
      have h2 : crossingPerm i₀ * crossingPerm i * crossingPerm i₀ =
          Equiv.swap (KLRAlgebra.lo i₀) (KLRAlgebra.hi i) := by
        rw [crossingPerm, crossingPerm, hm, Equiv.swap_comm (KLRAlgebra.lo i₀) (KLRAlgebra.lo i),
          Equiv.swap_comm (KLRAlgebra.lo i) (KLRAlgebra.hi i)]
        exact Equiv.swap_mul_swap_mul_swap (Fin.ne_of_val_ne (by omega))
          (Fin.ne_of_val_ne (by omega))
      exact (congrArg (fun σ : Equiv.Perm (Fin (n + 2)) => σ a)
        (h2.trans ((Equiv.swap_comm _ _).trans h1.symm)))
    -- the three rows reached from `r₀`
    have e₁ : (r₀ ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹ = r := funext fun a => by
      simp only [r₀, Function.comp_apply, crossingPerm, Equiv.swap_inv, Equiv.swap_apply_self]
    have e₂ : ((r₀ ∘ ⇑(crossingPerm i₀)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹ =
        r ∘ ⇑(crossingPerm i)⁻¹ := funext fun a => by
      simp only [r₀, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      simp only [← hbr, Equiv.swap_apply_self]
    have eg : r₀ ∘ gapSkip j₀ = r ∘ gapSkip ⟨j + 1, hj⟩ := funext fun a => by
      simp only [r₀, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, gapSkip_val, hlo, hhi,
        hlo₀, hhi₀, j₀]
      split_ifs <;> omega
    -- the arcs of `r₀` and of its crossing
    have ha : ∀ (x : Fin (n + 2)) (y : Fin (n + 2)),
        ((y : ℕ) = if (x : ℕ) = j then j + 1 else j + 2) → ((x : ℕ) = j ∨ (x : ℕ) = j + 1) →
        r₀ x = r y := fun x y hy hx => by
      simp only [r₀, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, hlo, hhi, hlo₀, hhi₀, hy]
      split_ifs <;> omega
    have hr₀l : r₀ j₀.castSucc = r (Fin.castSucc ⟨j + 1, hj⟩) :=
      ha _ _ (by simp [j₀]) (.inl (by simp [j₀]))
    have hr₀r : r₀ j₀.succ = r (Fin.succ ⟨j + 1, hj⟩) :=
      ha _ _ (by simp [j₀]) (.inr (by simp [j₀]))
    have h₀ : r₀ j₀.succ = ((r₀ j₀.castSucc).1, !(r₀ j₀.castSucc).2) := by rw [hr₀l, hr₀r, h]
    have hxl : (r₀ ∘ ⇑(crossingPerm i₀)⁻¹) j₀.castSucc = r₀ j₀.succ :=
      (swapped_apply_of_eq_lo r₀ i₀ _ rfl).trans (congrArg r₀ (Fin.ext rfl))
    have hxr : (r₀ ∘ ⇑(crossingPerm i₀)⁻¹) j₀.succ = r₀ j₀.castSucc :=
      (swapped_apply_of_eq_hi r₀ i₀ _ rfl).trans (congrArg r₀ (Fin.ext rfl))
    have h₀' : (r₀ ∘ ⇑(crossingPerm i₀)⁻¹) j₀.succ = (((r₀ ∘ ⇑(crossingPerm i₀)⁻¹) j₀.castSucc).1,
        !((r₀ ∘ ⇑(crossingPerm i₀)⁻¹) j₀.castSucc).2) := by
      rw [hxl, hxr, hr₀l, hr₀r, h]
      simp
    have e₀ : r₀ ∘ gapSkip j₀ = (r₀ ∘ ⇑(crossingPerm i₀)⁻¹) ∘ gapSkip j₀ :=
      (swapped_comp_gapSkip r₀ i₀ j₀ rfl).symm
    have IH := ih r₀ i₀ (Nat.succ_lt_succ_iff.1 (Nat.lt_succ_of_lt hj)) rfl h₀ h₀' e₀
    -- slides write the cups one place to the right, the third move turns the crossings
    have eg' : r₀ ∘ gapSkip j₀ =
        ((r₀ ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹) ∘ gapSkip ⟨j + 1, hj⟩ := by
      rw [e₁]; exact eg
    have eg₂ : (r₀ ∘ ⇑(crossingPerm i₀)⁻¹) ∘ gapSkip j₀ =
        (((r₀ ∘ ⇑(crossingPerm i₀)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹) ∘
          gapSkip ⟨j + 1, hj⟩ := by
      rw [e₂, ← e₀, eg]; exact e
    have hk : ((r₀ ∘ ⇑(crossingPerm i₀)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹ =
        ((r₀ ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ := by
      rw [e₁]; exact e₂
    have hc₁ : ((r₀ ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹) (Fin.succ ⟨j + 1, hj⟩) =
        ((((r₀ ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹) (Fin.castSucc ⟨j + 1, hj⟩)).1,
          !(((r₀ ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i₀)⁻¹)
            (Fin.castSucc ⟨j + 1, hj⟩)).2) := by
      rw [e₁]; exact h
    have hc₂ := by
      have := h'
      rw [← e₂] at this
      exact this
    have s₁ := functorClass_comp_of_agree hfun (hslide r₀ j₀ ⟨j + 1, hj⟩ i i₀ (by simp [j₀, hi])
      rfl rfl h₀ hc₁) eg' rfl
    have s₂ := functorClass_comp_of_agree hfun (hslide (r₀ ∘ ⇑(crossingPerm i₀)⁻¹) j₀
      ⟨j + 1, hj⟩ i i₀ (by simp [j₀, hi]) rfl rfl h₀' hc₂) eg₂ rfl
    have b := functorClass_comp_of_agree hfun (hbraid r₀ i₀ i (by simp [i₀, hi])) rfl hk
    rw [show functorClass hfun (.cup r ⟨j + 1, hj⟩ h (.positive r i (.nil _))) =
      functorClass hfun (.cup r ⟨j + 1, hj⟩ h (.nil r)) ≫
        functorClass hfun (.positive r i (.nil _)) from functorClass_append hfun (.cup r _ h (.nil r))
          (.positive r i (.nil _))]
    have split₃ : ∀ {q : Fin (n + 2) → (I → ℕ) × Bool} (i₁ i₂ i₃ : Fin (n + 2 - 1)),
        functorClass hfun (.positive q i₁ (.positive _ i₂ (.positive _ i₃ (.nil _)))) =
          functorClass hfun (.positive q i₁ (.nil _)) ≫
            functorClass hfun (.positive _ i₂ (.nil _)) ≫
              functorClass hfun (.positive _ i₃ (.nil _)) := fun i₁ i₂ i₃ =>
      (functorClass_append hfun (.positive _ i₁ (.nil _))
        (.positive _ i₂ (.positive _ i₃ (.nil _)))).trans (congrArg (_ ≫ ·)
          (functorClass_append hfun (.positive _ i₂ (.nil _)) (.positive _ i₃ (.nil _))))
    have split₂ : ∀ {q : Fin (n + 2) → (I → ℕ) × Bool} (c : Fin (n + 1))
        (hq : q c.succ = ((q c.castSucc).1, !(q c.castSucc).2)) (i₁ i₂ : Fin (n + 2 - 1)),
        functorClass hfun (.cup q c hq (.positive q i₁ (.positive _ i₂ (.nil _)))) =
          functorClass hfun (.cup q c hq (.nil q)) ≫ functorClass hfun (.positive q i₁ (.nil _)) ≫
            functorClass hfun (.positive _ i₂ (.nil _)) := fun c hq i₁ i₂ =>
      (functorClass_append hfun (.cup _ c hq (.nil _))
        (.positive _ i₁ (.positive _ i₂ (.nil _)))).trans (congrArg (_ ≫ ·)
          (functorClass_append hfun (.positive _ i₁ (.nil _)) (.positive _ i₂ (.nil _))))
    rw [split₂] at s₁ s₂
    rw [split₃, split₃] at b
    refine eq_eqToHom_comp_of_step _ _ _ _ _ _ _
      (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) e₀) _ _
      (functorClass_cup_congr hfun e₁.symm ⟨j + 1, hj⟩ h hc₁)
      (functorClass_positive_congr hfun e₁.symm i)
      (functorClass_cup_congr hfun e₂.symm ⟨j + 1, hj⟩ h' hc₂)
      (classOf_shiftAll_congr e₂.symm (congrArg a hr₀l.symm) (congrArg t hr₀l.symm)) s₁ s₂ b ?_
      (classOf_shiftAll_comp_functorClass hfun hres _ i _ _)
      (classOf_shiftAll_comp_functorClass hfun hres _ i₀ _ _)
    exact ((functorClass_append hfun (.cup r₀ j₀ h₀ (.nil r₀)) (.positive r₀ i₀ (.nil _))).symm).trans
      IH

end Position

end FloerLinks.Webster
