/-
Lemmas only: zigzags at every place of a row from those at its left end.
-/
import Canon.Lemmas.FloerLinks.Webster.BoxCrossingPosition
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideZigzag
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagReflection

/-!
# Zigzags at any place

A strand on the left of a zigzag is brought to its right by crossings: it slides over the arc next
to it and passes the distant one.  So the zigzag one place to the right, behind a crossing, is
the zigzag before followed by that crossing.  As crossings are equivalences, zigzags at the left
end of a row with the cup left of the cap are straight everywhere, and with crossed cups they give
the zigzags with the cup right of the cap.

## Main results

* `FloerLinks.Webster.hasLeftZigzags_of_first`
* `FloerLinks.Webster.hasZigzags_of_straightZigzags`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D] (hfun : HasDiagramFunctors C k Q w D)

/-- A diagram without slices has the class of the identity. -/
theorem functorClass_nil {n : ℕ} (r : Fin n → (I → ℕ) × Bool) :
    functorClass hfun (Diagram.nil r) = 𝟙 _ :=
  (classOf_eq_functorClass hfun
    (IsDiagramFunctor.nil (C := C) (D := D) (Q := Q) (w := w) r (𝟭 _) (Iso.refl _))).symm

/-- A cup before a diagram. -/
theorem functorClass_cup_cons {n m : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) : functorClass hfun (.cup r j h T) =
      functorClass hfun (.cup r j h (.nil r)) ≫ functorClass hfun T :=
  functorClass_append hfun (.cup r j h (.nil r)) T

/-- A cap before a diagram. -/
theorem functorClass_cap_cons {n m : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram (r ∘ gapSkip j) s) : functorClass hfun (.cap r j h T) =
      functorClass hfun (.cap r j h (.nil _)) ≫ functorClass hfun T :=
  functorClass_append hfun (.cap r j h (.nil _)) T

/-- A positive crossing before a diagram. -/
theorem functorClass_positive_cons {n m : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    {s : Fin m → (I → ℕ) × Bool} (T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s) :
    functorClass hfun (.positive r i T) =
      functorClass hfun (.positive r i (.nil _)) ≫ functorClass hfun T :=
  functorClass_append hfun (.positive r i (.nil _)) T

/-- The class of a diagram with renamed rows. -/
theorem functorClass_castRows {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {s s' : Fin m → (I → ℕ) × Bool} (hr : r = r') (hs : s = s') (T : Diagram r s) :
    functorClass hfun (castRows hr hs T) =
      eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hr.symm) ≫
        functorClass hfun T ≫
          eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hs) := by
  subst hr hs
  simp [castRows]

/-- The classes of positive crossings are invertible when crossings are equivalences. -/
theorem isIso_functorClass_positive (hequiv : HasCrossingEquivalences C k Q w D) {n : ℕ}
    (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)) :
    IsIso (functorClass hfun (.positive r i (.nil _))) := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := splitsFirst (hfun (.positive r i (.nil _))).1.choose_spec
  obtain ⟨e'⟩ := exists_splitsFirst_iso e h₂
  have : Φ₁.IsEquivalence := hequiv r i Φ₁ h₁
  rw [functorClass, classOf_eq_iff.2 ⟨e'⟩]
  exact ⟨classOf Φ₁.inv, classOf_eq_iff.2 ⟨Φ₁.asEquivalence.unitIso.symm⟩,
    classOf_eq_iff.2 ⟨Φ₁.asEquivalence.counitIso⟩⟩

section Step

/-- A zigzag with its cup on the left, moved: `c` and `d` are the arcs before, `c'` and `d'` the
arcs after, `p` and `p'` the crossing of the small rows. -/
private theorem eq_eqToHom_of_step_left {L : Type*} [Category L]
    {A A' B B' A₀ A₁ Z Z' T R₁ R₂ R : L} {c : A ⟶ T} {d : T ⟶ A'} {x₃ : T ⟶ R₁}
    {c₁ : A₀ ⟶ R₁} {p : A ⟶ A₁} {x₂ : R₁ ⟶ R₂} {x₁ : R₂ ⟶ R} {c' : B ⟶ R} {d₂ : R₂ ⟶ Z}
    {p' : Z ⟶ Z'} {d' : R ⟶ B'} [Epi p] (g : A = A') (g₁ : A₁ = A₀) (g₂ : A₀ = B) (g₃ : Z = A')
    (g₄ : Z' = B') (g₅ : B = B') (g₆ : A = Z) (g₇ : A₁ = Z')
    (hIH : c ≫ d = eqToHom g) (hcx : c ≫ x₃ = p ≫ eqToHom g₁ ≫ c₁)
    (hsc : c₁ ≫ x₂ ≫ x₁ = eqToHom g₂ ≫ c') (hsd : (x₃ ≫ x₂ ≫ d₂) ≫ eqToHom g₃ = d)
    (hdx : (d₂ ≫ p') ≫ eqToHom g₄ = x₁ ≫ d') (hp : p ≫ eqToHom g₇ = eqToHom g₆ ≫ p') :
    c' ≫ d' = eqToHom g₅ := by
  subst g g₁ g₂ g₃ g₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hIH hcx hsc hsd hdx hp ⊢
  rw [← cancel_epi p]
  rw [← hsc, Category.assoc, Category.assoc, ← hdx, ← Category.assoc p, ← hcx, Category.assoc,
    ← Category.assoc x₂, ← Category.assoc x₃, hsd, ← Category.assoc, hIH, Category.id_comp]
  exact hp.symm

end Step

section Position

variable (hequiv : HasCrossingEquivalences C k Q w D)
  (hxcup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1)),
    ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i) → ∀ h h'
      (e : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = r ∘ gapSkip j ∘ ⇑(crossingPerm i')⁻¹),
    FunctorsAgree C Q w D (.cup r j h (.positive r i (.nil _)))
      (.positive (r ∘ gapSkip j) i'
        (castRows e rfl (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))))
  (hxcap : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1)),
    ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i) → ∀ h h',
    FunctorsAgree C Q w D (.cap r j h (.positive (r ∘ gapSkip j) i' (.nil _)))
      (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))))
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
  (hfirst : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1)),
    (j : ℕ) = 0 → (j' : ℕ) = 1 → ∀ h h',
    FunctorsAgree C Q w D (.cup r j h (.cap r j' h' (.nil _))) (.nil (r ∘ gapSkip j)))

include hfun hequiv hxcup hxcap hscup hscap hfirst in
/-- The class of a zigzag is that of the renaming of its rows. -/
private theorem functorClass_zigzag (b : ℕ) {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool)
    (j j' : Fin (n + 1)) (hb : (j : ℕ) = b) (hb' : (j' : ℕ) = b + 1)
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h' : r j'.succ = ((r j'.castSucc).1, !(r j'.castSucc).2))
    (e : r ∘ gapSkip j = r ∘ gapSkip j') :
    functorClass hfun (.cup r j h (.nil r)) ≫ functorClass hfun (.cap r j' h' (.nil _)) =
      eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) e) := by
  induction b generalizing r j j' with
  | zero =>
    have H := functorClass_comp_of_agree hfun (hfirst r j j' hb hb' h h') rfl e.symm
    rw [functorClass_nil, eqToHom_refl, Category.id_comp] at H
    rw [← functorClass_append hfun (.cup r j h (.nil r)) (.cap r j' h' (.nil _))]
    rw [← cancel_mono (eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) e.symm)),
      eqToHom_trans, eqToHom_refl]
    exact H
  | succ b ih =>
    obtain ⟨j, hjn⟩ := j
    obtain ⟨j', hjn'⟩ := j'
    obtain rfl : j = b + 1 := hb
    obtain rfl : j' = b + 2 := hb'
    have hn : b + 2 ≤ n := by omega
    let i₁ : Fin (n + 2 - 1) := ⟨b, by omega⟩
    let i₂ : Fin (n + 2 - 1) := ⟨b + 1, by omega⟩
    let i₃ : Fin (n + 2 - 1) := ⟨b + 2, by omega⟩
    let i' : Fin (n - 1) := ⟨b, by omega⟩
    -- the row before, in which the strand is on the right
    obtain ⟨q, rfl⟩ : ∃ q, r = ((q ∘ ⇑(crossingPerm i₃)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) ∘
        ⇑(crossingPerm i₁)⁻¹ :=
      ⟨((r ∘ ⇑(crossingPerm i₁)) ∘ ⇑(crossingPerm i₂)) ∘ ⇑(crossingPerm i₃),
        funext fun a => by simp⟩
    set r₁ := q ∘ ⇑(crossingPerm i₃)⁻¹ with hr₁
    set r₂ := r₁ ∘ ⇑(crossingPerm i₂)⁻¹ with hr₂
    set r := r₂ ∘ ⇑(crossingPerm i₁)⁻¹ with hr
    have hv : ∀ (x y : Fin (n + 2)), (x : ℕ) = b + 1 + ((y : ℕ) - b) → b ≤ (y : ℕ) →
        (y : ℕ) ≤ b + 2 → r x = q y := fun x y hx hy hy' => by
      simp only [hr, hr₂, hr₁, i₁, i₂, i₃, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, KLRAlgebra.lo_val,
        KLRAlgebra.hi_val]
      split_ifs <;> omega
    have hv₁ : ∀ (x : Fin (n + 2)), (x : ℕ) ≤ b + 1 → r₁ x = q x := fun x hx => by
      simp only [hr₁, i₃, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, KLRAlgebra.lo_val,
        KLRAlgebra.hi_val]
      split_ifs <;> omega
    have hv₂ : ∀ (x : Fin (n + 2)), b + 2 ≤ (x : ℕ) → r₂ x = r x := fun x hx => by
      simp only [hr, i₁, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, KLRAlgebra.lo_val,
        KLRAlgebra.hi_val]
      split_ifs <;> omega
    let a₀ : Fin (n + 1) := ⟨b, by omega⟩
    let a₁ : Fin (n + 1) := ⟨b + 1, by omega⟩
    let a₂ : Fin (n + 1) := ⟨b + 2, by omega⟩
    -- the small rows
    have e₁ : r₁ ∘ gapSkip a₀ = (q ∘ gapSkip a₀) ∘ ⇑(crossingPerm i')⁻¹ := funext fun a => by
      simp only [hr₁, i₃, i', a₀, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, gapSkip_val,
        KLRAlgebra.lo_val, KLRAlgebra.hi_val]
      split_ifs <;> omega
    have e₂ : r ∘ gapSkip a₁ = r₁ ∘ gapSkip a₀ := funext fun a => by
      simp only [hr, hr₂, i₁, i₂, a₀, a₁, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, gapSkip_val,
        KLRAlgebra.lo_val, KLRAlgebra.hi_val]
      split_ifs <;> omega
    have e₃ : r₂ ∘ gapSkip a₂ = q ∘ gapSkip a₁ := funext fun a => by
      simp only [hr₂, hr₁, i₂, i₃, a₁, a₂, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, gapSkip_val,
        KLRAlgebra.lo_val, KLRAlgebra.hi_val]
      split_ifs <;> omega
    have e₄ : r ∘ gapSkip a₂ = (r₂ ∘ gapSkip a₂) ∘ ⇑(crossingPerm i')⁻¹ := funext fun a => by
      simp only [hr, i₁, i', a₂, Function.comp_apply, crossingPerm, Equiv.swap_inv]
      congr 1
      refine Fin.ext ?_
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, gapSkip_val,
        KLRAlgebra.lo_val, KLRAlgebra.hi_val]
      split_ifs <;> omega
    have e₀ : q ∘ gapSkip a₀ = q ∘ gapSkip a₁ := by
      refine (crossingPerm i')⁻¹.surjective.injective_comp_right ?_
      show (q ∘ gapSkip a₀) ∘ _ = (q ∘ gapSkip a₁) ∘ _
      rw [← e₁, ← e₂, ← e₃, ← e₄]
      exact e
    -- the arcs before
    have q₀ : q a₀.succ = ((q a₀.castSucc).1, !(q a₀.castSucc).2) := by
      rw [← hv a₁.succ a₀.succ (by simp [a₀, a₁]) (by simp [a₀]) (by simp [a₀]),
        ← hv a₁.castSucc a₀.castSucc (by simp [a₀, a₁]) (by simp [a₀]) (by simp [a₀])]
      exact h
    have q₁ : q a₁.succ = ((q a₁.castSucc).1, !(q a₁.castSucc).2) := by
      rw [← hv a₂.succ a₁.succ (by simp [a₁, a₂]; omega) (by simp [a₁]; omega) (by simp [a₁]),
        ← hv a₂.castSucc a₁.castSucc (by simp [a₁, a₂]) (by simp [a₁]) (by simp [a₁])]
      exact h'
    have k₁ : r₁ a₀.succ = ((r₁ a₀.castSucc).1, !(r₁ a₀.castSucc).2) := by
      rw [hv₁ _ (by simp [a₀]), hv₁ _ (by simp [a₀]), q₀]
    have k₂ : r₂ a₂.succ = ((r₂ a₂.castSucc).1, !(r₂ a₂.castSucc).2) := by
      rw [hv₂ _ (by simp [a₂]), hv₂ _ (by simp [a₂])]
      exact h'
    have := isIso_functorClass_positive hfun hequiv (q ∘ gapSkip a₀) i'
    have := isIso_functorClass_positive hfun hequiv (r₂ ∘ gapSkip a₂) i'
    have hp := functorClass_positive_congr hfun (e₀.trans e₃.symm) i'
    have IH := ih q a₀ a₁ rfl rfl q₀ q₁ e₀
    have hcx := functorClass_comp_of_agree hfun (hxcup q a₀ i₃ i'
      (.inr ⟨le_refl (b + 2), rfl⟩) q₀ k₁ (e₁.trans rfl)) rfl rfl
    have hsc := functorClass_comp_of_agree hfun
      (hscup r₁ a₀ a₁ i₂ i₁ rfl rfl rfl k₁ h) e₂.symm rfl
    have hsd := functorClass_comp_of_agree hfun
      (hscap q a₁ a₂ i₃ i₂ rfl rfl rfl q₁ k₂) rfl e₃
    have hdx := functorClass_comp_of_agree hfun (hxcap r₂ a₂ i₁ i'
      (.inl ⟨le_refl (b + 2), rfl⟩) k₂ h') rfl e₄.symm
    rw [functorClass_cup_cons hfun q a₀, functorClass_positive_cons hfun (q ∘ gapSkip a₀),
      functorClass_castRows] at hcx
    rw [functorClass_cup_cons hfun r₁ a₀, functorClass_positive_cons hfun r₁] at hsc
    rw [functorClass_positive_cons hfun q, functorClass_positive_cons hfun r₁] at hsd
    rw [functorClass_cap_cons hfun r₂, functorClass_positive_cons hfun r₂ i₁] at hdx
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcx hsc hsd hdx
    exact eq_eqToHom_of_step_left _ _ _ _ _ _ _ _ IH hcx hsc hsd hdx hp

include hfun hequiv hxcup hxcap hscup hscap hfirst in
/-- **Zigzags with the cup left of the cap are straight at every place** if they are at the left
end, strands slide over arcs and pass distant ones, and crossings are equivalences. -/
theorem hasLeftZigzags_of_first : HasLeftZigzags C k Q w D := by
  intro n r j j' hj h h' hr hs Φ Φ' hΦ hΦ'
  refine classOf_eq_iff.1 ?_
  rw [← classOf_comp, ← classOf_comp, classOf_castFunctor, classOf_castFunctor,
    classOf_eq_functorClass hfun hΦ, classOf_eq_functorClass hfun hΦ', functorClass_nil,
    functorClass_cup_cons hfun r j h,
    functorClass_zigzag hfun hequiv @hxcup @hxcap @hscup @hscap @hfirst j r j j'
      rfl hj h h' hs.symm, eqToHom_trans, Category.comp_id]

include hfun hequiv hxcup hxcap hscup hscap in
/-- **The zigzag move** at every place, for both kinds, from the straight zigzags at the left
end and crossed cups. -/
theorem hasZigzags_of_straightZigzags
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hw : C.IsLongestWord w) (hZ : HasStraightZigzags C Q w D)
    (hscup' : HasLeftCupSlides C k Q w D) (hcaps : HasCapCapMoves C k Q w D)
    {a t : (I → ℕ) → ℤ} (hrev : HasReversedCups C k Q w D a t) : HasZigzags C k Q w D :=
  have hl : HasLeftZigzags C k Q w D := hasLeftZigzags_of_first hfun hequiv @hxcup @hxcap @hscup
    @hscap fun r j j' hj hj' => functorsAgree_zigzag hres hw r j j' hZ hj hj'
  have hc : HasCrossedCaps C k Q w D a t :=
    hasCrossedCaps_of_reversedCups (a := fun x => a x.1) (t := fun x => t x.1) hfun hl @hscap
      hscup' @hxcap hcaps hrev
  hasZigzags_of_leftZigzags (a := a) (t := t) hfun hl @hscap hscup' hrev hc

end Position

end FloerLinks.Webster
