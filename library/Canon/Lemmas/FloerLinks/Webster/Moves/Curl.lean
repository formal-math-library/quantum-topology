/-
The curls as shifts.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveDiagrams
import Canon.Lemmas.FloerLinks.Webster.Moves.ShiftPast
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose

/-!
# The curls are shifts

Slide the crossing of a curl across its cap: the cup is then followed by a crossing of its own
ends, which is the cup of the reversed pair shifted, and a zigzag is left.  So a positive curl is
a shift and a negative curl the opposite one, whatever the direction of the arc.  This is the
value of the ribbon functor once the shift of the reversed cup is known.

## Main definitions

* `FloerLinks.Webster.HasZigzags`: a zigzag of either direction is straight.
* `FloerLinks.Webster.HasOrientedReversedCups`, `FloerLinks.Webster.HasReversedCups`:
  crossing the ends of a cup reverses it, up to a shift.
* `FloerLinks.Webster.HasOrientedCrossedCaps`, `FloerLinks.Webster.HasCrossedCaps`:
  crossing the ends of a cap reverses it, up to a shift.
* `FloerLinks.Webster.HasCapSlides`: a strand slides over a cap from its left.

## Main results

* `FloerLinks.Webster.nonempty_iso_curlDiagram`
* `FloerLinks.Webster.nonempty_iso_curlInvDiagram`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I]

section Rows

variable {X : Type u} {n : ℕ} (r : Fin n → X) (i : Fin (n - 1)) (x : Fin n)

omit [Fintype I] [DecidableEq I] in
/-- A crossing puts the left end in the place of the right one. -/
theorem swapped_apply_of_eq_hi (hx : (x : ℕ) = i + 1) :
    (r ∘ ⇑(crossingPerm i)⁻¹) x = r (KLRAlgebra.lo i) := by
  obtain rfl : x = KLRAlgebra.hi i := Fin.ext hx
  simp [Equiv.swap_inv]

omit [Fintype I] [DecidableEq I] in
/-- A crossing puts the right end in the place of the left one. -/
theorem swapped_apply_of_eq_lo (hx : (x : ℕ) = i) :
    (r ∘ ⇑(crossingPerm i)⁻¹) x = r (KLRAlgebra.hi i) := by
  obtain rfl : x = KLRAlgebra.lo i := Fin.ext hx
  simp [Equiv.swap_inv]

omit [Fintype I] [DecidableEq I] in
/-- A crossing keeps the other ends. -/
theorem swapped_apply_of_ne (hx : (x : ℕ) ≠ i) (hx' : (x : ℕ) ≠ i + 1) :
    (r ∘ ⇑(crossingPerm i)⁻¹) x = r x := by
  rw [Function.comp_apply, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => hx (congrArg Fin.val h)
  · exact fun h => hx' (congrArg Fin.val h)

omit [Fintype I] [DecidableEq I] in
/-- Crossing twice restores the row. -/
theorem swapped_swapped : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ = r := by
  funext a
  simp [Equiv.swap_inv]

omit [Fintype I] [DecidableEq I] in
/-- Crossing two ends does not change the row without them. -/
theorem swapped_comp_gapSkip {n : ℕ} (r : Fin (n + 2) → X) (i : Fin (n + 2 - 1))
    (j : Fin (n + 1)) (hi : (i : ℕ) = j) :
    (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = r ∘ gapSkip j := by
  funext a
  refine swapped_apply_of_ne r i (gapSkip j a) ?_ ?_ <;> rw [gapSkip_val] <;> split_ifs <;> omega

omit [Fintype I] [DecidableEq I] in
/-- Where the outer of three ends agree, leaving out the left two and the right two give one
row. -/
theorem comp_gapSkip_eq {n : ℕ} (r : Fin (n + 2) → X) (j j' : Fin (n + 1))
    (hj : (j' : ℕ) = j + 1) (h : r j.castSucc = r j'.succ) :
    r ∘ gapSkip j' = r ∘ gapSkip j := by
  funext a
  by_cases ha : (a : ℕ) = j
  · have h1 : gapSkip j' a = j.castSucc := Fin.ext (by
      rw [gapSkip_val, Fin.val_castSucc]
      split_ifs <;> omega)
    have h2 : gapSkip j a = j'.succ := Fin.ext (by
      rw [gapSkip_val, Fin.val_succ]
      split_ifs <;> omega)
    rw [Function.comp_apply, Function.comp_apply, h1, h2, h]
  · refine congrArg r (Fin.ext ?_)
    rw [gapSkip_val, gapSkip_val]
    split_ifs <;> omega

end Rows

variable (C : CartanDatum I) (k : Type v) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ) [NeZero D]

/-- A zigzag of either direction is straight. -/
abbrev HasZigzags : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (_hj : (j' : ℕ) + 1 = j ∨ (j' : ℕ) = j + 1) (h h'),
    FunctorsAgree C Q w D (.cup r j h (.cap r j' h' (.nil _))) (.nil (r ∘ gapSkip j))

/-- A strand slides over a cap from its left. -/
abbrev HasCapSlides : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (_hi₁ : (i₁ : ℕ) + 1 = j) (_hi₂ : (i₂ : ℕ) = j)
    (_hj : (j' : ℕ) + 1 = j) (h h'),
    FunctorsAgree C Q w D
      (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))
      (.cap r j h (.nil _))

/-- A positive crossing of the ends of a cup gives the reversed cup, shifted by `(a x)[t x]` for
the left end `x`, a colour with an orientation. -/
abbrev HasOrientedReversedCups (a t : (I → ℕ) × Bool → ℤ) : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (_hi : (i : ℕ) = j) (h h')
    (e : r ∘ gapSkip j = (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j) Φ Φ',
    IsDiagramFunctor C D Q w (.cup r j h (.positive r i (.nil _))) Φ →
      IsDiagramFunctor C D Q w (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)) Φ' →
        Nonempty (Φ ≅ castFunctor (congrArg (labels C w) e) ⋙ Φ' ⋙
          shiftAll C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) (a (r j.castSucc))
            (t (r j.castSucc)))

/-- A positive crossing of the ends of a cap gives the reversed cap, shifted by `(a x)[t x]` for
the left end `x`, a colour with an orientation. -/
abbrev HasOrientedCrossedCaps (a t : (I → ℕ) × Bool → ℤ) : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (_hi : (i : ℕ) = j) (h h')
    (e : r ∘ gapSkip j = (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j) Φ Φ',
    IsDiagramFunctor C D Q w
      (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))) Φ →
      IsDiagramFunctor C D Q w (.cap r j h (.nil _)) Φ' →
        Nonempty (Φ ≅ Φ' ⋙ castFunctor (congrArg (labels C w) e) ⋙
          shiftAll C Q D (labels C w ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j)) (a (r j.castSucc))
            (t (r j.castSucc)))

/-- A positive crossing of the ends of a cup of colour `c` gives the reversed cup, shifted by
`(a c)[t c]`. -/
abbrev HasReversedCups (a t : (I → ℕ) → ℤ) : Prop :=
  HasOrientedReversedCups C k Q w D (fun x => a x.1) fun x => t x.1

/-- A positive crossing of the ends of a cap of colour `c` gives the reversed cap, shifted by
`(a c)[t c]`. -/
abbrev HasCrossedCaps (a t : (I → ℕ) → ℤ) : Prop :=
  HasOrientedCrossedCaps C k Q w D (fun x => a x.1) fun x => t x.1

variable {C k Q w D}

/-- Agreeing diagrams have equal classes. -/
theorem FunctorsAgree.classOf_comp_eqToHom {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {s s' : Fin m → (I → ℕ) × Bool} {T : Diagram r s} {T' : Diagram r' s'}
    (h : FunctorsAgree C Q w D T T') (hr : r = r') (hs : s = s') {Φ Φ'}
    (hΦ : IsDiagramFunctor C D Q w T Φ) (hΦ' : IsDiagramFunctor C D Q w T' Φ') :
    classOf Φ ≫ eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hs) =
      eqToHom (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hr) ≫ classOf Φ' := by
  subst hr hs
  obtain ⟨i⟩ := h rfl rfl Φ Φ' hΦ hΦ'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact classOf_eq_iff.2 ⟨Φ.rightUnitor.symm ≪≫ i ≪≫ Φ'.leftUnitor⟩

variable (hfun : HasDiagramFunctors C k Q w D) (hzig : HasZigzags C k Q w D)
  (hslide : HasCapSlides C k Q w D) {a t : (I → ℕ) → ℤ}
  (hrev : HasReversedCups C k Q w D a t)
  (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)

omit [Fintype I] [DecidableEq I] in
/-- The algebra of a curl: `φ = v ≫ σ₂ ≫ w` is a shift `N` when `u ≫ σ₁` is `v` shifted by `S`,
`σ₁ ≫ σ₂ ≫ w` is `w'`, `u ≫ w'` is straight and `N` undoes the shift moved to the end. -/
private theorem eq_eqToHom_comp_of_moves {L : Type*} [Category L] {A A₁ A₂ B R R₁ R₂ : L}
    {u : A ⟶ R} {w' : R ⟶ A₁} {s₁ : R ⟶ R₁} {s₂ : R₁ ⟶ R₂} {wc : R₂ ⟶ A₂} {v : B ⟶ R₁}
    {S : R₁ ⟶ R₁} {S' N : A₂ ⟶ A₂} {φ : B ⟶ A₂} (p : A₁ = A) (q : A₂ = A₁) (g : A = B)
    (hz : (u ≫ w') ≫ eqToHom p = eqToHom rfl ≫ 𝟙 A)
    (hs : (s₁ ≫ s₂ ≫ wc) ≫ eqToHom q = eqToHom rfl ≫ w')
    (hb : u ≫ s₁ = eqToHom g ≫ v ≫ S) (hcomm : S ≫ s₂ ≫ wc = s₂ ≫ wc ≫ S')
    (hN : S' ≫ N = 𝟙 A₂) (hφ : φ = v ≫ s₂ ≫ wc) :
    φ = eqToHom (g.symm.trans (q.trans p).symm) ≫ N := by
  subst p g q hφ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hz hs hb ⊢
  have h : (v ≫ s₂ ≫ wc) ≫ S' = 𝟙 _ := by
    simp only [Category.assoc, ← hcomm]
    rw [← reassoc_of% hb, hs, hz]
  calc v ≫ s₂ ≫ wc = (v ≫ s₂ ≫ wc) ≫ S' ≫ N := by rw [hN, Category.comp_id]
    _ = N := by rw [← Category.assoc, h, Category.id_comp]

/-- The functor of a slice followed by nothing is that of the slice. -/
theorem exists_splitsFirst_iso {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    {Ψ : Cat C Q D (labels C w s) ⥤ Cat C Q D (labels C w s)} {Φ' : _}
    (e : Φ' ≅ Φ ⋙ Ψ) (h : IsDiagramFunctor C D Q w (.nil s) Ψ) : Nonempty (Φ' ≅ Φ) := by
  obtain ⟨e'⟩ := splitsFirst h
  exact ⟨e ≪≫ Functor.isoWhiskerLeft Φ e' ≪≫ Φ.rightUnitor⟩

include hfun hzig hslide hrev hres in
/-- The positive curl in the row got by crossing the two left ends of `r`. -/
private theorem classOf_curl {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool)
    (m i : Fin (n + 2 - 1)) (j j₁ : Fin (n + 1)) (hm : (m : ℕ) = j) (hi : (i : ℕ) = j₁)
    (hj : (j₁ : ℕ) = j + 1) (h₀ : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h₁ : r j₁.succ = ((r j₁.castSucc).1, !(r j₁.castSucc).2)) (h h')
    (e : (r ∘ ⇑(crossingPerm m)⁻¹) ∘ gapSkip j =
      (r ∘ ⇑(crossingPerm m)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j)
    (hgap : r ∘ gapSkip j₁ = r ∘ gapSkip j)
    {Φ} (hΦ : IsDiagramFunctor C D Q w (curlDiagram (r ∘ ⇑(crossingPerm m)⁻¹) i j h h') Φ) :
    Nonempty (Φ ≅ castFunctor (congrArg (labels C w) e) ⋙
      shiftAll C Q D (labels C w ((r ∘ ⇑(crossingPerm m)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j))
        (-a (r j.castSucc).1) (-t (r j.castSucc).1)) := by
  obtain ⟨V, Φ₂, hV, hΦ₂, ⟨e₁⟩⟩ := splitsFirst hΦ
  obtain ⟨σ₂, Φ₃, hσ₂, hΦ₃, ⟨e₂⟩⟩ := splitsFirst hΦ₂
  obtain ⟨W, Φ₄, hW, hΦ₄, ⟨e₃⟩⟩ := splitsFirst hΦ₃
  obtain ⟨e₄⟩ := exists_splitsFirst_iso e₃ hΦ₄
  obtain ⟨U, _, hU, -, -⟩ := splitsFirst (hfun (.cup r j h₀ (.nil _))).1.choose_spec
  obtain ⟨σ₁, _, hσ₁, -, -⟩ := splitsFirst (hfun (.positive r m (.nil _))).1.choose_spec
  obtain ⟨W', _, hW', -, -⟩ := splitsFirst (hfun (.cap r j₁ h₁ (.nil _))).1.choose_spec
  have hgap' : ((r ∘ ⇑(crossingPerm m)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j =
      r ∘ gapSkip j₁ :=
    (e.symm.trans (swapped_comp_gapSkip r m j hm)).trans hgap.symm
  have hc : classOf Φ = classOf V ≫ classOf σ₂ ≫ classOf W := classOf_eq_iff.2
    ⟨e₁ ≪≫ Functor.isoWhiskerLeft V (e₂ ≪≫ Functor.isoWhiskerLeft σ₂ e₄)⟩
  -- the zigzag
  have hz := (hzig r j j₁ (Or.inr hj) h₀ h₁).classOf_comp_eqToHom rfl hgap
    (Φ := U ⋙ W')
    (.cup j h₀ _ U _ _ hU (.cap j₁ h₁ _ W' _ _ hW' (.nil _ _ (Iso.refl _)) W'.rightUnitor.symm)
      (Iso.refl _))
    (IsDiagramFunctor.nil _ (𝟭 _) (Iso.refl _))
  -- the slide
  have hs := (hslide r j₁ j m i (by omega) hi (by omega) h₁ h').classOf_comp_eqToHom rfl hgap'
    (Φ := σ₁ ⋙ σ₂ ⋙ W) (Φ' := W')
    (.positive m _ σ₁ _ _ hσ₁ (.positive i _ σ₂ _ _ hσ₂
      (.cap j h' _ W _ _ hW (.nil _ _ (Iso.refl _)) W.rightUnitor.symm) (Iso.refl _)) (Iso.refl _))
    (.cap j₁ h₁ _ W' _ _ hW' (.nil _ _ (Iso.refl _)) W'.rightUnitor.symm)
  -- the reversed cup
  obtain ⟨b⟩ := hrev r m j hm h₀ h (swapped_comp_gapSkip r m j hm).symm (U ⋙ σ₁) V
    (.cup j h₀ _ U _ _ hU (.positive m _ σ₁ _ _ hσ₁ (.nil _ _ (Iso.refl _)) σ₁.rightUnitor.symm)
      (Iso.refl _))
    (.cup j h _ V _ _ hV (.nil _ _ (Iso.refl _)) V.rightUnitor.symm)
  let S := shiftAll C Q D (labels C w (r ∘ ⇑(crossingPerm m)⁻¹)) (a (r j.castSucc).1)
    (t (r j.castSucc).1)
  let S' := shiftAll C Q D
    (labels C w ((r ∘ ⇑(crossingPerm m)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j))
    (a (r j.castSucc).1) (t (r j.castSucc).1)
  let N := shiftAll C Q D
    (labels C w ((r ∘ ⇑(crossingPerm m)⁻¹) ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j))
    (-a (r j.castSucc).1) (-t (r j.castSucc).1)
  have hb : classOf U ≫ classOf σ₁ = classOf (castFunctor (congrArg (labels C w)
      (swapped_comp_gapSkip r m j hm).symm)) ≫ classOf V ≫ classOf S := classOf_eq_iff.2 ⟨b⟩
  obtain ⟨g₁⟩ := nonempty_shiftAll_comp_isPositiveCrossing_iso (fun ν => hres _ ν) hσ₂
    (a (r j.castSucc).1) (t (r j.castSucc).1)
  obtain ⟨g₂⟩ := nonempty_shiftAll_comp_isCap_iso (fun ν => hres _ ν) hW
    (a (r j.castSucc).1) (t (r j.castSucc).1)
  have hcomm : classOf S ≫ classOf σ₂ ≫ classOf W = classOf σ₂ ≫ classOf W ≫ classOf S' :=
    classOf_eq_iff.2 ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight g₁ W ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft σ₂ g₂⟩
  have hN : classOf S' ≫ classOf N = 𝟙 _ :=
    (classOf_shiftAll_comp C Q D _ _ _ _).trans (by simp [classOf_shiftAll_zero])
  obtain h3 := classOf_eq_iff.1 ((eq_eqToHom_comp_of_moves
    (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hgap)
    (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hgap')
    (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) (swapped_comp_gapSkip r m j hm).symm)
    hz hs (hb.trans (congrArg (· ≫ _) (classOf_castFunctor _))) hcomm hN hc).trans
      (congrArg (· ≫ _) (classOf_castFunctor (C := C) (Q := Q) (D := D)
        (congrArg (labels C w) e)).symm))
  exact h3

include hfun hzig hslide hrev hres in
/-- **A positive curl is a shift.** -/
theorem nonempty_iso_curlDiagram {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool)
    (i : Fin (n + 2 - 1)) (j : Fin (n + 1)) (hi : (i : ℕ) = j + 1) (h h')
    (e : r ∘ gapSkip j = r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j) {Φ}
    (hΦ : IsDiagramFunctor C D Q w (curlDiagram r i j h h') Φ) :
    Nonempty (Φ ≅ castFunctor (congrArg (labels C w) e) ⋙
      shiftAll C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j))
        (-a (r j.castSucc).1) (-t (r j.castSucc).1)) := by
  have hlt := i.isLt
  let m : Fin (n + 2 - 1) := ⟨j, by omega⟩
  let j₁ : Fin (n + 1) := ⟨(j : ℕ) + 1, by omega⟩
  have h1 : (r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc = r j.castSucc :=
    swapped_apply_of_ne r i _ (by simp; omega) (by simp; omega)
  have h2 : (r ∘ ⇑(crossingPerm i)⁻¹) j.succ = r j₁.succ :=
    (swapped_apply_of_eq_lo r i _ (by simp; omega)).trans (congrArg r (Fin.ext (by simp [j₁, hi])))
  rw [h1, h2] at h'
  have hcol : (r j₁.succ).1 = (r j.castSucc).1 ∧ (r j₁.succ).2 = !(r j.castSucc).2 := by
    simp [h']
  obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ ∘ ⇑(crossingPerm m)⁻¹ :=
    ⟨_, (swapped_swapped r m).symm⟩
  have hlo : (r₀ ∘ ⇑(crossingPerm m)⁻¹) j.castSucc = r₀ j.succ :=
    (swapped_apply_of_eq_lo r₀ m _ rfl).trans (congrArg r₀ (Fin.ext rfl))
  have hhi : (r₀ ∘ ⇑(crossingPerm m)⁻¹) j.succ = r₀ j.castSucc :=
    (swapped_apply_of_eq_hi r₀ m _ (by simp [m])).trans (congrArg r₀ (Fin.ext rfl))
  have hout : (r₀ ∘ ⇑(crossingPerm m)⁻¹) j₁.succ = r₀ j₁.succ :=
    swapped_apply_of_ne r₀ m _ (by simp [m, j₁]; omega) (by simp [m, j₁])
  have hmid : r₀ j₁.castSucc = r₀ j.succ := congrArg r₀ (Fin.ext rfl)
  have hpair : r₀ j.castSucc = ((r₀ j.succ).1, !(r₀ j.succ).2) :=
    hhi.symm.trans (h.trans (by rw [hlo]))
  have houter : r₀ j₁.succ = ((r₀ j.succ).1, !(r₀ j.succ).2) := by
    rw [hlo, hout] at hcol
    exact Prod.ext hcol.1 hcol.2
  rw [← show (r₀ j.castSucc).1 = ((r₀ ∘ ⇑(crossingPerm m)⁻¹) j.castSucc).1 by rw [hlo, hpair]]
  exact classOf_curl hfun hzig hslide hrev hres r₀ m i j j₁ rfl (by simp [j₁, hi]) rfl
    (by rw [hpair]; simp) (by rw [houter, hmid]) h _ e
    (comp_gapSkip_eq r₀ j j₁ rfl (hpair.trans houter.symm)) hΦ

omit [Fintype I] [DecidableEq I] in
/-- The algebra of a negative curl: `φ = v ≫ ν ≫ w` is the shift `N`. -/
private theorem eq_eqToHom_comp_of_inverse_moves {L : Type*} [Category L]
    {A A₀ A₂ B R R₁ R₂ : L} {v : B ⟶ R₁} {ν : R₁ ⟶ R} {s₁ : R ⟶ R₁} {s₂ : R₁ ⟶ R₂}
    {wc : R ⟶ A₂} {w₀ : R₂ ⟶ A₀} {u : A ⟶ R₂} {S : R₂ ⟶ R₂} {S' : A₀ ⟶ A₀} {N : A₂ ⟶ A₂}
    {φ : B ⟶ A₂} (p : A₀ = A) (q : A₀ = A₂) (g : B = A) (hν : ν ≫ s₁ = 𝟙 R₁)
    (hz : (u ≫ w₀) ≫ eqToHom p = eqToHom rfl ≫ 𝟙 A)
    (hs : (s₁ ≫ s₂ ≫ w₀) ≫ eqToHom q = eqToHom rfl ≫ wc)
    (hb : v ≫ s₂ = eqToHom g ≫ u ≫ S) (hcomm : S ≫ w₀ = w₀ ≫ S')
    (hN : S' ≫ eqToHom q = eqToHom q ≫ N) (hφ : φ = v ≫ ν ≫ wc) :
    φ = eqToHom ((g.trans p.symm).trans q) ≫ N := by
  subst p q g hφ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hz hs hb hN ⊢
  rw [← hs, reassoc_of% hν, reassoc_of% hb, hcomm, reassoc_of% hz, hN]

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- A shift commutes with the identification of equal rows of labels. -/
theorem classOf_shiftAll_comp_eqToHom {l : ℕ} {ls ls' : Fin l → I → ℕ} (h : ls = ls') (x y : ℤ) :
    classOf (shiftAll C Q D ls x y) ≫ eqToHom (congrArg (fun z => (⟨z⟩ : LabelRow C Q D)) h) =
      eqToHom (congrArg (fun z => (⟨z⟩ : LabelRow C Q D)) h) ≫
        classOf (shiftAll C Q D ls' x y) := by
  subst h
  simp

variable (hequiv : HasCrossingEquivalences C k Q w D)

include hfun hzig hslide hrev hres hequiv in
/-- **A negative curl is the opposite shift.** -/
theorem nonempty_iso_curlInvDiagram {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool)
    (i : Fin (n + 2 - 1)) (j : Fin (n + 1)) (hi : (i : ℕ) + 1 = j) (h h')
    (e : r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j = r ∘ gapSkip j) {Φ}
    (hΦ : IsDiagramFunctor C D Q w (curlInvDiagram r i j h h') Φ) :
    Nonempty (Φ ≅ castFunctor (congrArg (labels C w) e) ⋙
      shiftAll C Q D (labels C w (r ∘ gapSkip j)) (a (r j.castSucc).1) (t (r j.castSucc).1)) := by
  have hlt := j.isLt
  let m : Fin (n + 2 - 1) := ⟨j, by omega⟩
  let j₀ : Fin (n + 1) := ⟨i, by omega⟩
  let r' := r ∘ ⇑(crossingPerm i)⁻¹
  let r'' := r' ∘ ⇑(crossingPerm m)⁻¹
  -- the ends
  have hout : r' j.succ = r j.succ :=
    swapped_apply_of_ne r i _ (by simp; omega) (by simp; omega)
  have hcol : (r' j.castSucc).1 = (r j.castSucc).1 ∧ (r' j.castSucc).2 = (r j.castSucc).2 := by
    have h2 : r' j.succ = ((r' j.castSucc).1, !(r' j.castSucc).2) := h
    rw [hout, h'] at h2
    simpa using (And.intro (congrArg Prod.fst h2).symm (congrArg Prod.snd h2).symm)
  have hlo : r'' j.castSucc = r' j.succ :=
    (swapped_apply_of_eq_lo r' m _ rfl).trans (congrArg r' (Fin.ext rfl))
  have hhi : r'' j.succ = r' j.castSucc :=
    (swapped_apply_of_eq_hi r' m _ (by simp [m])).trans (congrArg r' (Fin.ext rfl))
  have hleft : r'' j₀.castSucc = r j.castSucc :=
    (swapped_apply_of_ne r' m _ (by simp [m, j₀]; omega) (by simp [m, j₀]; omega)).trans
      ((swapped_apply_of_eq_lo r i _ rfl).trans (congrArg r (Fin.ext (by simp [hi]))))
  have hmid : r'' j₀.succ = r j.succ :=
    ((congrArg r'' (Fin.ext (by simp [j₀, hi]))).trans hlo).trans hout
  have hj : r'' j.succ = ((r'' j.castSucc).1, !(r'' j.castSucc).2) := by
    rw [hhi, hlo, show r' j.succ = _ from h]
    exact Prod.ext rfl (Bool.not_not _).symm
  have hj₀ : r'' j₀.succ = ((r'' j₀.castSucc).1, !(r'' j₀.castSucc).2) := by
    rw [hmid, hleft, h']
  have hgap : r'' ∘ gapSkip j₀ = r'' ∘ gapSkip j :=
    (comp_gapSkip_eq r'' j₀ j (by simp [j₀, hi]) (by
      rw [hleft, hhi]; exact (Prod.ext hcol.1 hcol.2).symm)).symm
  have hgap' : r'' ∘ gapSkip j₀ = r ∘ gapSkip j :=
    (hgap.trans (swapped_comp_gapSkip r' m j rfl)).trans e
  -- the functors
  obtain ⟨V, Φ₂, hV, hΦ₂, ⟨e₁⟩⟩ := splitsFirst hΦ
  obtain ⟨ν, Φ₃, hν, hΦ₃, ⟨e₂⟩⟩ := splitsFirst hΦ₂
  obtain ⟨W, Φ₄, hW, hΦ₄, ⟨e₃⟩⟩ := splitsFirst hΦ₃
  obtain ⟨e₄⟩ := exists_splitsFirst_iso e₃ hΦ₄
  obtain ⟨σ₂, _, hσ₂, -, -⟩ := splitsFirst (hfun (.positive r' m (.nil _))).1.choose_spec
  obtain ⟨W₀, _, hW₀, -, -⟩ := splitsFirst (hfun (.cap r'' j₀ hj₀ (.nil _))).1.choose_spec
  obtain ⟨U, _, hU, -, -⟩ := splitsFirst (hfun (.cup r'' j hj (.nil _))).1.choose_spec
  obtain ⟨σ₁, hσ₁, ⟨adj⟩⟩ := (id hν : IsNegativeCrossing C D Q (labels C w r) i ν)
  have : σ₁.IsEquivalence := hequiv r i σ₁ hσ₁
  have hinv : classOf ν ≫ classOf σ₁ = 𝟙 _ := classOf_eq_iff.2 ⟨asIso adj.counit⟩
  have hc : classOf Φ = classOf V ≫ classOf ν ≫ classOf W := classOf_eq_iff.2
    ⟨e₁ ≪≫ Functor.isoWhiskerLeft V (e₂ ≪≫ Functor.isoWhiskerLeft ν e₄)⟩
  -- the zigzag
  have hz := (hzig r'' j j₀ (Or.inl hi) hj hj₀).classOf_comp_eqToHom rfl hgap
    (Φ := U ⋙ W₀)
    (.cup j hj _ U _ _ hU (.cap j₀ hj₀ _ W₀ _ _ hW₀ (.nil _ _ (Iso.refl _)) W₀.rightUnitor.symm)
      (Iso.refl _))
    (IsDiagramFunctor.nil _ (𝟭 _) (Iso.refl _))
  -- the slide
  have hs := (hslide r j j₀ i m hi rfl hi h' hj₀).classOf_comp_eqToHom rfl hgap'
    (Φ := σ₁ ⋙ σ₂ ⋙ W₀) (Φ' := W)
    (.positive i _ σ₁ _ _ hσ₁ (.positive m _ σ₂ _ _ hσ₂
      (.cap j₀ hj₀ _ W₀ _ _ hW₀ (.nil _ _ (Iso.refl _)) W₀.rightUnitor.symm) (Iso.refl _))
        (Iso.refl _))
    (.cap j h' _ W _ _ hW (.nil _ _ (Iso.refl _)) W.rightUnitor.symm)
  -- the reversed cup
  obtain ⟨b⟩ := hrev r' m j rfl h hj (swapped_comp_gapSkip r' m j rfl).symm (V ⋙ σ₂) U
    (.cup j h _ V _ _ hV (.positive m _ σ₂ _ _ hσ₂ (.nil _ _ (Iso.refl _)) σ₂.rightUnitor.symm)
      (Iso.refl _))
    (.cup j hj _ U _ _ hU (.nil _ _ (Iso.refl _)) U.rightUnitor.symm)
  let c := (r' j.castSucc).1
  have hb : classOf V ≫ classOf σ₂ = classOf (castFunctor (congrArg (labels C w)
      (swapped_comp_gapSkip r' m j rfl).symm)) ≫ classOf U ≫
        classOf (shiftAll C Q D (labels C w r'') (a c) (t c)) := classOf_eq_iff.2 ⟨b⟩
  obtain ⟨g₂⟩ := nonempty_shiftAll_comp_isCap_iso (fun μ => hres _ μ) hW₀ (a c) (t c)
  have hcomm : classOf (shiftAll C Q D (labels C w r'') (a c) (t c)) ≫ classOf W₀ =
      classOf W₀ ≫ classOf (shiftAll C Q D (labels C w (r'' ∘ gapSkip j₀)) (a c) (t c)) :=
    classOf_eq_iff.2 ⟨g₂⟩
  rw [← show c = (r j.castSucc).1 from hcol.1]
  exact classOf_eq_iff.1 ((eq_eqToHom_comp_of_inverse_moves
    (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hgap)
    (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D)) hgap')
    (congrArg (fun x => (⟨labels C w x⟩ : LabelRow C Q D))
      (swapped_comp_gapSkip r' m j rfl).symm)
    hinv hz hs (hb.trans (congrArg (· ≫ _) (classOf_castFunctor _))) hcomm
    (classOf_shiftAll_comp_eqToHom (congrArg (labels C w) hgap') (a c) (t c)) hc).trans
      (congrArg (· ≫ _) (classOf_castFunctor (C := C) (Q := Q) (D := D)
        (congrArg (labels C w) e)).symm))

end FloerLinks.Webster

end
