/-
Lemmas only: the moves of curls and reversed cups and caps, from crossed cups and caps.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.Curl
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose

/-!
# Curls and reversed cups and caps

The six moves with curls compare composites of curls, crossed cups and crossed caps.  In the
category of classes of functors a curl is a shift, crossing the ends of a cup or of a cap
exchanges them up to the opposite shift, and shifts slide through every diagram, so the moves
hold.

## Main results

* `FloerLinks.Webster.functorsAgree_curl_curlInv`,
  `FloerLinks.Webster.functorsAgree_curlInv_curl`: the two curls cancel.
* `FloerLinks.Webster.functorsAgree_cupRev`, `FloerLinks.Webster.functorsAgree_cupRev'`,
  `FloerLinks.Webster.functorsAgree_capRev`, `FloerLinks.Webster.functorsAgree_capRev'`:
  the four formulas for the reversed cup and cap.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Rows

variable {P : Type u} {n : ℕ}

/-- A crossing of equal ends keeps the row. -/
theorem comp_crossingPerm_of_eq (r : Fin n → P) (i : Fin (n - 1))
    (h : r (KLRAlgebra.lo i) = r (KLRAlgebra.hi i)) : r ∘ ⇑(crossingPerm i)⁻¹ = r := by
  funext a
  simp only [Function.comp_apply, crossingPerm, Equiv.swap_inv, Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · rw [h₁, h]
  · rw [h₂, h]
  · rfl

/-- The value of a crossed row at a place. -/
theorem comp_crossingPerm_apply (r : Fin n → P) (i : Fin (n - 1)) (a b : Fin n)
    (h : (a : ℕ) = i ∧ (b : ℕ) = i + 1 ∨ (a : ℕ) = i + 1 ∧ (b : ℕ) = i ∨
      (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1 ∧ (b : ℕ) = a) :
    (r ∘ ⇑(crossingPerm i)⁻¹) a = r b := by
  have hlo : (KLRAlgebra.lo i : ℕ) = i := rfl
  have hhi : (KLRAlgebra.hi i : ℕ) = i + 1 := rfl
  refine congrArg r ?_
  simp only [crossingPerm, Equiv.swap_inv, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> omega

/-- The value of a row without two places at a place. -/
theorem comp_gapSkip_apply (r : Fin (n + 2) → P) (j : Fin (n + 1)) (a : Fin n) (b : Fin (n + 2))
    (h : (a : ℕ) < j ∧ (b : ℕ) = a ∨ (j : ℕ) ≤ a ∧ (b : ℕ) = a + 2) :
    (r ∘ gapSkip j) a = r b := by
  refine congrArg r (Fin.ext ?_)
  rw [gapSkip_val]
  split_ifs <;> omega

end Rows

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

variable (C Q w D) in
/-- The labels of a row, as an object of the category of classes of functors. -/
abbrev rowObj {n : ℕ} (r : Fin n → (I → ℕ) × Bool) : LabelRow C Q D :=
  ⟨labels C w r⟩

variable (hfun : HasDiagramFunctors C k Q w D) {n m p : ℕ}

/-- The class of the functors of a diagram, between the labels of its rows. -/
def diagramMor {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s) :
    rowObj C Q w D r ⟶ rowObj C Q w D s :=
  classOf (hfun T).1.choose

/-- Any functor of a diagram has this class. -/
theorem diagramMor_eq {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    {T : Diagram r s} {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) : classOf Φ = diagramMor hfun T :=
  classOf_eq_iff.2 (nonempty_iso_of_isDiagramFunctor h (hfun T).1.choose_spec)

/-- Stacking composes the classes. -/
theorem diagramMor_append {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) :
    diagramMor hfun (T.append T') = diagramMor hfun T ≫ diagramMor hfun T' :=
  (diagramMor_eq hfun
    (isDiagramFunctor_append (hfun T).1.choose_spec (hfun T').1.choose_spec)).symm

/-- No slice is the identity. -/
theorem diagramMor_nil (r : Fin n → (I → ℕ) × Bool) : diagramMor hfun (.nil r) = 𝟙 _ :=
  (diagramMor_eq hfun (.nil r (𝟭 _) (Iso.refl _))).symm

/-- Renamed rows rename the ends of the class. -/
theorem diagramMor_castRows {r r' : Fin n → (I → ℕ) × Bool} {s s' : Fin m → (I → ℕ) × Bool}
    (hr : r = r') (hs : s = s') (T : Diagram r s) :
    diagramMor hfun (castRows hr hs T) = eqToHom (congrArg (rowObj C Q w D) hr.symm) ≫
      diagramMor hfun T ≫ eqToHom (congrArg (rowObj C Q w D) hs) := by
  subst hr hs
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Diagrams agree where their classes do. -/
theorem functorsAgree_of_eq {r r' : Fin n → (I → ℕ) × Bool} {s s' : Fin m → (I → ℕ) × Bool}
    {T : Diagram r s} {T' : Diagram r' s'}
    (h : ∀ (hr : r = r') (hs : s = s'),
      diagramMor hfun T ≫ eqToHom (congrArg (rowObj C Q w D) hs) =
        eqToHom (congrArg (rowObj C Q w D) hr) ≫ diagramMor hfun T') :
    FunctorsAgree C Q w D T T' := by
  intro hr hs Φ Φ' hΦ hΦ'
  have e := h hr hs
  rw [← diagramMor_eq hfun hΦ, ← diagramMor_eq hfun hΦ'] at e
  refine classOf_eq_iff.1 ?_
  rw [← classOf_comp, ← classOf_comp, classOf_castFunctor, classOf_castFunctor]
  exact e

/-- The class of a positive crossing. -/
def crossMor (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)) :
    rowObj C Q w D r ⟶ rowObj C Q w D (r ∘ ⇑(crossingPerm i)⁻¹) :=
  diagramMor hfun (.positive r i (.nil _))

/-- The class of an opposite crossing. -/
def uncrossMor (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)) :
    rowObj C Q w D (r ∘ ⇑(crossingPerm i)⁻¹) ⟶ rowObj C Q w D r :=
  diagramMor hfun (.negative r i (.nil _))

/-- The class of a cup. -/
def cupMor (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    rowObj C Q w D (r ∘ gapSkip j) ⟶ rowObj C Q w D r :=
  diagramMor hfun (.cup r j h (.nil _))

/-- The class of a cap. -/
def capMor (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    rowObj C Q w D r ⟶ rowObj C Q w D (r ∘ gapSkip j) :=
  diagramMor hfun (.cap r j h (.nil _))

/-- A first positive crossing splits off. -/
theorem diagramMor_positive (r : Fin n → (I → ℕ) × Bool) {s : Fin m → (I → ℕ) × Bool}
    (i : Fin (n - 1)) (T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s) :
    diagramMor hfun (.positive r i T) = crossMor hfun r i ≫ diagramMor hfun T :=
  diagramMor_append hfun (.positive r i (.nil _)) T

/-- A first opposite crossing splits off. -/
theorem diagramMor_negative (r : Fin n → (I → ℕ) × Bool) {s : Fin m → (I → ℕ) × Bool}
    (i : Fin (n - 1)) (T : Diagram r s) :
    diagramMor hfun (.negative r i T) = uncrossMor hfun r i ≫ diagramMor hfun T :=
  diagramMor_append hfun (.negative r i (.nil _)) T

/-- A first cup splits off. -/
theorem diagramMor_cup (r : Fin (n + 2) → (I → ℕ) × Bool) {s : Fin m → (I → ℕ) × Bool}
    (j : Fin (n + 1)) (h) (T : Diagram r s) :
    diagramMor hfun (.cup r j h T) = cupMor hfun r j h ≫ diagramMor hfun T :=
  diagramMor_append hfun (.cup r j h (.nil _)) T

/-- A first cap splits off. -/
theorem diagramMor_cap (r : Fin (n + 2) → (I → ℕ) × Bool) {s : Fin m → (I → ℕ) × Bool}
    (j : Fin (n + 1)) (h) (T : Diagram (r ∘ gapSkip j) s) :
    diagramMor hfun (.cap r j h T) = capMor hfun r j h ≫ diagramMor hfun T :=
  diagramMor_append hfun (.cap r j h (.nil _)) T

/-- Cups of equal rows. -/
theorem cupMor_congr {r r' : Fin (n + 2) → (I → ℕ) × Bool} (e : r = r') (j : Fin (n + 1))
    (h) (h') :
    cupMor hfun r j h = eqToHom (congrArg (rowObj C Q w D) (congrArg (· ∘ gapSkip j) e)) ≫
      cupMor hfun r' j h' ≫ eqToHom (congrArg (rowObj C Q w D) e.symm) := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The class of a shift of a row. -/
abbrev shiftMor (C : CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ) (r : Fin n → (I → ℕ) × Bool)
    (a t : ℤ) : rowObj C Q w D r ⟶ rowObj C Q w D r :=
  classOf (shiftAll C Q D (labels C w r) a t)

/-- Shifts slide through every class. -/
theorem shiftMor_natural {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) (a t : ℤ) :
    diagramMor hfun T ≫ shiftMor C Q w D s a t = shiftMor C Q w D r a t ≫ diagramMor hfun T :=
  (classOf_shiftAll_natural ((hfun T).2 _ (hfun T).1.choose_spec) a t).symm

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Shifts slide through renamings. -/
theorem shiftMor_eqToHom {r s : Fin n → (I → ℕ) × Bool} (e : r = s) (a t : ℤ) :
    eqToHom (congrArg (rowObj C Q w D) e) ≫ shiftMor C Q w D s a t =
      shiftMor C Q w D r a t ≫ eqToHom (congrArg (rowObj C Q w D) e) :=
  (classOf_shiftAll_comp_eqToHom (congrArg (labels C w) e) a t).symm

/-- Shifts slide through caps. -/
theorem shiftMor_capMor (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)) (h) (a t : ℤ) :
    capMor hfun r j h ≫ shiftMor C Q w D (r ∘ gapSkip j) a t =
      shiftMor C Q w D r a t ≫ capMor hfun r j h :=
  shiftMor_natural hfun _ a t

/-- Shifts slide through opposite crossings. -/
theorem shiftMor_uncrossMor (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)) (a t : ℤ) :
    uncrossMor hfun r i ≫ shiftMor C Q w D r a t =
      shiftMor C Q w D (r ∘ ⇑(crossingPerm i)⁻¹) a t ≫ uncrossMor hfun r i :=
  shiftMor_natural hfun _ a t

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Opposite shifts cancel. -/
theorem shiftMor_neg (r : Fin n → (I → ℕ) × Bool) (a t : ℤ) :
    shiftMor C Q w D r a t ≫ shiftMor C Q w D r (-a) (-t) = 𝟙 _ ∧
      shiftMor C Q w D r (-a) (-t) ≫ shiftMor C Q w D r a t = 𝟙 _ := by
  constructor <;>
    exact (classOf_shiftAll_comp C Q D _ _ _ _).trans (by simp [classOf_shiftAll_zero])

variable (hequiv : HasCrossingEquivalences C k Q w D)

include hequiv in
/-- The two crossings of the same strands are inverse. -/
theorem crossMor_uncrossMor (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)) :
    crossMor hfun r i ≫ uncrossMor hfun r i = 𝟙 _ ∧
      uncrossMor hfun r i ≫ crossMor hfun r i = 𝟙 _ := by
  obtain ⟨h₁, h₂⟩ := diagramClass_crossing_inverse hfun hequiv r i
  simp only [diagramClass, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp] at h₁ h₂
  constructor
  · refine (cancel_epi (eqToHom (labelObj_rowList C Q w D r))).1
      ((cancel_mono (eqToHom (labelObj_rowList C Q w D r).symm)).1 ?_)
    simpa only [crossMor, uncrossMor, diagramMor, Category.assoc, Category.id_comp, eqToHom_trans,
      eqToHom_refl] using h₁
  · refine (cancel_epi (eqToHom (labelObj_rowList C Q w D _))).1
      ((cancel_mono (eqToHom (labelObj_rowList C Q w D _).symm)).1 ?_)
    simpa only [crossMor, uncrossMor, diagramMor, Category.assoc, Category.id_comp, eqToHom_trans,
      eqToHom_refl] using h₂

variable {b t : (I → ℕ) → ℤ} {c : I → ℕ}

section Crossed

variable (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1)) (i : Fin (n + 2 - 1))
  (hi : (i : ℕ) = j) (hc : (r j.castSucc).1 = c) (h) (h')

include hi in
/-- Crossing the ends of a cup, with shifts that may depend on the orientation. -/
theorem cupMor_crossMor_of_oriented {A T : (I → ℕ) × Bool → ℤ}
    (hcup : HasOrientedReversedCups C k Q w D A T) :
    cupMor hfun r j h ≫ crossMor hfun r i =
      eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi).symm) ≫
        cupMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' ≫
          shiftMor C Q w D (r ∘ ⇑(crossingPerm i)⁻¹) (A (r j.castSucc)) (T (r j.castSucc)) := by
  have e := classOf_eq_iff.2 (hcup r i j hi h h' (swapped_comp_gapSkip r i j hi).symm _ _
    (hfun (.cup r j h (.positive r i (.nil _)))).1.choose_spec
    (hfun (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))).1.choose_spec)
  rw [← classOf_comp, ← classOf_comp, classOf_castFunctor] at e
  exact (diagramMor_cup hfun r j h _).symm.trans e

include hi hc in
/-- Crossing the ends of a cup. -/
theorem cupMor_crossMor (hcup : HasReversedCups C k Q w D b t) :
    cupMor hfun r j h ≫ crossMor hfun r i =
      eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi).symm) ≫
        cupMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' ≫
          shiftMor C Q w D (r ∘ ⇑(crossingPerm i)⁻¹) (b c) (t c) := by
  subst hc
  exact cupMor_crossMor_of_oriented hfun r j i hi h h' (A := fun x => b x.1) (T := fun x => t x.1)
    hcup

include hi in
/-- Crossing the ends of a cap, with shifts that may depend on the orientation. -/
theorem crossMor_capMor_of_oriented {A T : (I → ℕ) × Bool → ℤ}
    (hcap : HasOrientedCrossedCaps C k Q w D A T) :
    crossMor hfun r i ≫ capMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' =
      capMor hfun r j h ≫
        shiftMor C Q w D (r ∘ gapSkip j) (A (r j.castSucc)) (T (r j.castSucc)) ≫
          eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi).symm) := by
  have e := classOf_eq_iff.2 (hcap r i j hi h h' (swapped_comp_gapSkip r i j hi).symm _ _
    (hfun (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))).1.choose_spec
    (hfun (.cap r j h (.nil _))).1.choose_spec)
  rw [← classOf_comp, ← classOf_comp, classOf_castFunctor] at e
  rw [← shiftMor_eqToHom (swapped_comp_gapSkip r i j hi).symm]
  exact (diagramMor_positive hfun r i _).symm.trans e

include hi hc in
/-- Crossing the ends of a cap. -/
theorem crossMor_capMor (hcap : HasCrossedCaps C k Q w D b t) :
    crossMor hfun r i ≫ capMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' =
      capMor hfun r j h ≫ shiftMor C Q w D (r ∘ gapSkip j) (b c) (t c) ≫
        eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi).symm) := by
  subst hc
  exact crossMor_capMor_of_oriented hfun r j i hi h h' (A := fun x => b x.1) (T := fun x => t x.1)
    hcap

include hequiv hi hc in
/-- An opposite crossing of the ends of a cup. -/
theorem cupMor_uncrossMor (hcup : HasReversedCups C k Q w D b t) :
    cupMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' ≫ uncrossMor hfun r i =
      eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi)) ≫
        cupMor hfun r j h ≫ shiftMor C Q w D r (-b c) (-t c) := by
  have e := cupMor_crossMor hfun r j i hi hc h h' hcup
  calc cupMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' ≫ uncrossMor hfun r i
      = cupMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' ≫
          (shiftMor C Q w D _ (b c) (t c) ≫ shiftMor C Q w D _ (-b c) (-t c)) ≫
            uncrossMor hfun r i := by rw [(shiftMor_neg _ _ _).1, Category.id_comp]
    _ = eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi)) ≫
          (cupMor hfun r j h ≫ crossMor hfun r i) ≫ uncrossMor hfun r i ≫
            shiftMor C Q w D r (-b c) (-t c) := by
        rw [e, shiftMor_uncrossMor]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    _ = _ := by
        rw [Category.assoc, reassoc_of% (crossMor_uncrossMor hfun hequiv r i).1]

include hequiv hi hc in
/-- An opposite crossing of the ends of a cap. -/
theorem uncrossMor_capMor (hcap : HasCrossedCaps C k Q w D b t) :
    uncrossMor hfun r i ≫ capMor hfun r j h =
      capMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h' ≫
        eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi)) ≫
          shiftMor C Q w D (r ∘ gapSkip j) (-b c) (-t c) := by
  have e := crossMor_capMor hfun r j i hi hc h h' hcap
  calc uncrossMor hfun r i ≫ capMor hfun r j h
      = uncrossMor hfun r i ≫ (capMor hfun r j h ≫ shiftMor C Q w D _ (b c) (t c) ≫
          eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi).symm)) ≫
            eqToHom (congrArg (rowObj C Q w D) (swapped_comp_gapSkip r i j hi)) ≫
              shiftMor C Q w D (r ∘ gapSkip j) (-b c) (-t c) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          (shiftMor_neg _ _ _).1, Category.comp_id]
    _ = _ := by
        rw [← e, Category.assoc, reassoc_of% (crossMor_uncrossMor hfun hequiv r i).2]

end Crossed

variable (hzig : HasZigzags C k Q w D) (hslide : HasCapSlides C k Q w D)
  (hcup : HasReversedCups C k Q w D b t)
  (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)

omit [Fintype I] [DecidableEq I] in
/-- The three ends at a positive curl have one colour. -/
theorem curl_ends (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j j' : Fin (n + 1))
    (hi : (i : ℕ) = j + 1) (hj : (j' : ℕ) = j + 1)
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h' : (r ∘ ⇑(crossingPerm i)⁻¹) j.succ = (((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1,
      !((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).2)) :
    r j'.succ = r j.succ := by
  rwa [comp_crossingPerm_apply r i j.succ j'.succ (by simp; omega),
    comp_crossingPerm_apply r i j.castSucc j.castSucc (by simp; omega), ← h] at h'

omit [Fintype I] [DecidableEq I] in
/-- The three ends at a negative curl have one colour. -/
theorem curlInv_ends (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j j₀ : Fin (n + 1))
    (hi : (i : ℕ) + 1 = j) (hj : (j₀ : ℕ) + 1 = j)
    (h : (r ∘ ⇑(crossingPerm i)⁻¹) j.succ = (((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1,
      !((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).2))
    (h' : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    r j₀.castSucc = r j.castSucc := by
  rw [comp_crossingPerm_apply r i j.succ j.succ (by simp; omega),
    comp_crossingPerm_apply r i j.castSucc j₀.castSucc (by simp; omega), h', Prod.mk.injEq,
    Bool.not_inj_iff] at h
  exact (Prod.ext h.1 h.2).symm

omit [Fintype I] [DecidableEq I] in
/-- The two bottoms of a positive curl are one row. -/
theorem curl_rows (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (hi : (i : ℕ) = j + 1) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (h' : (r ∘ ⇑(crossingPerm i)⁻¹) j.succ =
      (((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1,
        !((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).2)) :
    r ∘ gapSkip j = r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j := by
  have := i.isLt
  rw [← Function.comp_assoc, comp_crossingPerm_of_eq r i]
  rw [show KLRAlgebra.lo i = j.succ from Fin.ext hi,
    show KLRAlgebra.hi i = (⟨j + 1, by omega⟩ : Fin (n + 1)).succ from
      Fin.ext (by show (i : ℕ) + 1 = _; simp; omega),
    curl_ends r i j ⟨j + 1, by omega⟩ hi rfl h h']

omit [Fintype I] [DecidableEq I] in
/-- The two bottoms of a negative curl are one row. -/
theorem curlInv_rows (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1)) (j : Fin (n + 1))
    (hi : (i : ℕ) + 1 = j) (h : (r ∘ ⇑(crossingPerm i)⁻¹) j.succ =
      (((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1,
        !((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).2))
    (h' : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j = r ∘ gapSkip j := by
  rw [← Function.comp_assoc, comp_crossingPerm_of_eq r i]
  rw [show KLRAlgebra.lo i = (⟨i, by omega⟩ : Fin (n + 1)).castSucc from Fin.ext rfl,
    show KLRAlgebra.hi i = j.castSucc from Fin.ext hi,
    curlInv_ends r i j ⟨i, by omega⟩ hi hi h h']

include hzig hslide hcup hres in
/-- A positive curl is the shift opposite to that of crossed ends. -/
theorem diagramMor_curlDiagram (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1))
    (j : Fin (n + 1)) (hi : (i : ℕ) = j + 1) (hc : (r j.castSucc).1 = c) (h h')
    (e : r ∘ gapSkip j = r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j) :
    diagramMor hfun (curlDiagram r i j h h') =
      shiftMor C Q w D (r ∘ gapSkip j) (-b c) (-t c) ≫
        eqToHom (congrArg (rowObj C Q w D) e) := by
  have he := classOf_eq_iff.2 (nonempty_iso_curlDiagram hfun hzig hslide hcup hres r i j hi h h' e
    (hfun (curlDiagram r i j h h')).1.choose_spec)
  rw [← classOf_comp, classOf_castFunctor, hc] at he
  exact he.trans (shiftMor_eqToHom e _ _)

include hequiv hzig hslide hcup hres in
/-- A negative curl is the shift of crossed ends. -/
theorem diagramMor_curlInvDiagram (r : Fin (n + 2) → (I → ℕ) × Bool) (i : Fin (n + 2 - 1))
    (j : Fin (n + 1)) (hi : (i : ℕ) + 1 = j) (hc : (r j.castSucc).1 = c) (h h')
    (e : r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j = r ∘ gapSkip j) :
    diagramMor hfun (curlInvDiagram r i j h h') =
      shiftMor C Q w D (r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j) (b c) (t c) ≫
        eqToHom (congrArg (rowObj C Q w D) e) := by
  have he := classOf_eq_iff.2 (nonempty_iso_curlInvDiagram hfun hzig hslide hcup hres hequiv r i j
    hi h h' e (hfun (curlInvDiagram r i j h h')).1.choose_spec)
  rw [← classOf_comp, classOf_castFunctor, hc] at he
  exact he.trans (shiftMor_eqToHom e _ _)

include hfun hequiv hzig hslide hcup hres in
/-- The positive curl of an upward strand, then the negative one, is straight. -/
theorem functorsAgree_curl_curlInv (r r' : Fin (n + 2) → (I → ℕ) × Bool)
    (i i' : Fin (n + 2 - 1)) (j j' : Fin (n + 1)) (hi : (i : ℕ) = j + 1) (hi' : (i' : ℕ) + 1 = j')
    (hj : (j' : ℕ) = j + 1) (h₁ h₂ h₃ h₄)
    (e : r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip j' = r ∘ ⇑(crossingPerm i)⁻¹ ∘ gapSkip j) :
    FunctorsAgree C Q w D
      ((curlDiagram r i j h₁ h₂).append (castRows e rfl (curlInvDiagram r' i' j' h₃ h₄)))
      (.nil (r ∘ gapSkip j)) := by
  have := i.isLt
  have hc : (r' j'.castSucc).1 = (r j.castSucc).1 := by
    have e' := congrFun e (⟨j, by omega⟩ : Fin n)
    rw [← Function.comp_assoc, ← Function.comp_assoc,
      comp_gapSkip_apply _ j' _ ⟨j, by omega⟩ (by simp; omega),
      comp_gapSkip_apply _ j _ ⟨j + 2, by omega⟩ (by simp),
      comp_crossingPerm_apply r' i' _ j'.castSucc (by simp; omega),
      comp_crossingPerm_apply r i _ j.succ (by simp; omega), h₁] at e'
    rw [e']
  refine functorsAgree_of_eq hfun fun hr hs => ?_
  rw [diagramMor_append, diagramMor_castRows, diagramMor_nil,
    diagramMor_curlDiagram hfun hzig hslide hcup hres r i j hi rfl h₁ h₂
      (curl_rows r i j hi h₁ h₂),
    diagramMor_curlInvDiagram hfun hequiv hzig hslide hcup hres r' i' j' hi' hc h₃ h₄
      (curlInv_rows r' i' j' hi' h₃ h₄)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Category.comp_id]
  rw [← Category.assoc (eqToHom _) (shiftMor C Q w D _ _ _), shiftMor_eqToHom
    ((curl_rows r i j hi h₁ h₂).trans e.symm)]
  simp only [Category.assoc]
  rw [reassoc_of% (shiftMor_neg (C := C) (Q := Q) (w := w) (D := D) (r ∘ gapSkip j) _ _).2]
  simp only [eqToHom_trans, eqToHom_refl]

include hfun hequiv hzig hslide hcup hres in
/-- The negative curl of an upward strand, then the positive one, is straight. -/
theorem functorsAgree_curlInv_curl (r r' : Fin (n + 2) → (I → ℕ) × Bool)
    (i i' : Fin (n + 2 - 1)) (j j' : Fin (n + 1)) (hi : (i : ℕ) = j + 1) (hi' : (i' : ℕ) + 1 = j')
    (hj : (j' : ℕ) = j + 1) (h₁ h₂ h₃ h₄) (e : r ∘ gapSkip j = r' ∘ gapSkip j') :
    FunctorsAgree C Q w D
      ((curlInvDiagram r' i' j' h₃ h₄).append (castRows e rfl (curlDiagram r i j h₁ h₂)))
      (.nil (r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip j')) := by
  have := i.isLt
  have hc : (r j.castSucc).1 = (r' j'.castSucc).1 := by
    have e' := congrFun e (⟨j, by omega⟩ : Fin n)
    rw [comp_gapSkip_apply _ j _ (⟨j + 1, by omega⟩ : Fin (n + 1)).succ (by simp),
      comp_gapSkip_apply _ j' _ (⟨j, by omega⟩ : Fin (n + 1)).castSucc (by simp; omega),
      curl_ends r i j _ hi rfl h₁ h₂, curlInv_ends r' i' j' _ hi' (by simp; omega) h₃ h₄, h₁]
      at e'
    rw [← e']
  refine functorsAgree_of_eq hfun fun hr hs => ?_
  rw [diagramMor_append, diagramMor_castRows, diagramMor_nil,
    diagramMor_curlDiagram hfun hzig hslide hcup hres r i j hi hc h₁ h₂
      (curl_rows r i j hi h₁ h₂),
    diagramMor_curlInvDiagram hfun hequiv hzig hslide hcup hres r' i' j' hi' rfl h₃ h₄
      (curlInv_rows r' i' j' hi' h₃ h₄)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Category.comp_id]
  rw [← Category.assoc (eqToHom _) (shiftMor C Q w D _ _ _), shiftMor_eqToHom
    ((curlInv_rows r' i' j' hi' h₃ h₄).trans e.symm)]
  simp only [Category.assoc]
  rw [reassoc_of% (shiftMor_neg (C := C) (Q := Q) (w := w) (D := D)
    (r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip j') _ _).1]
  simp only [eqToHom_trans, eqToHom_refl]

include hfun hequiv hzig hslide hcup hres in
/-- The reversed cup is the elementary one, an opposite crossing and a negative curl. -/
theorem functorsAgree_cupRev (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j) (hj : (j' : ℕ) = j + 1)
    (h₀ h h₁ h₂) (e : r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip (l := n + 2) j' = r) :
    FunctorsAgree C Q w D (.cup r j h₀ (.nil r))
      ((Diagram.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h (.negative r i (.nil r))).append
        (castRows e rfl (curlInvDiagram (n := n + 2) r' i' j' h₁ h₂))) := by
  have hc : (r' j'.castSucc).1 = (r j.castSucc).1 := by
    have e' := congrFun e j.castSucc
    rw [← Function.comp_assoc,
      comp_gapSkip_apply _ j' _ (⟨j, by omega⟩ : Fin (n + 4)) (by simp; omega),
      comp_crossingPerm_apply r' i' _ j'.castSucc (by simp; omega)] at e'
    rw [e']
  refine functorsAgree_of_eq hfun fun hr hs => ?_
  rw [diagramMor_append, diagramMor_castRows, diagramMor_cup, diagramMor_cup, diagramMor_negative,
    diagramMor_nil, diagramMor_curlInvDiagram hfun hequiv hzig hslide hcup hres r' i' j' (by
      omega) hc
      h₁ h₂ (curlInv_rows (n := n + 2) r' i' j' (by omega) h₁ h₂)]
  simp only [Category.assoc, eqToHom_trans, Category.comp_id]
  rw [reassoc_of% (cupMor_uncrossMor hfun hequiv r j i hi rfl h₀ h hcup),
    ← Category.assoc (eqToHom _) (shiftMor C Q w D _ _ _), shiftMor_eqToHom e.symm]
  simp only [Category.assoc]
  rw [reassoc_of% (shiftMor_neg (C := C) (Q := Q) (w := w) (D := D) r _ _).2]
  simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

include hfun hzig hslide hcup hres in
/-- The reversed cup is the elementary one, a positive crossing and a positive curl. -/
theorem functorsAgree_cupRev' (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 1) (hj : (j' : ℕ) = j)
    (h₀ h h₁ h₂)
    (e : r' ∘ gapSkip (l := n + 2) j' = (r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) :
    FunctorsAgree C Q w D (.cup r j h₀ (.nil r))
      ((Diagram.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h (.positive _ i (.nil _))).append
        (castRows e rfl (curlDiagram (n := n + 2) r' i' j' h₁ h₂))) := by
  have htwice := swapped_swapped r i
  have hc₀ : ((r ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1 = (r j.castSucc).1 := by
    rw [comp_crossingPerm_apply r i _ j.succ (by simp; omega), h₀]
  have hc : (r' j'.castSucc).1 = (r j.castSucc).1 := by
    have e' := congrFun e j.castSucc
    rw [comp_gapSkip_apply _ j' _ (⟨j + 1, by omega⟩ : Fin (n + 3)).succ (by simp; omega),
      curl_ends (n := n + 2) r' i' j' _ (by omega) (by simp; omega) h₁ h₂, htwice, h₁] at e'
    rw [← e']
  have hflip : ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) j.succ =
      ((((r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).1,
        !(((r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) j.castSucc).2) := by
    rw [htwice, h₀]
  refine functorsAgree_of_eq hfun fun hr hs => ?_
  rw [diagramMor_append, diagramMor_castRows, diagramMor_cup, diagramMor_cup, diagramMor_positive,
    diagramMor_nil, diagramMor_nil, diagramMor_curlDiagram hfun hzig hslide hcup hres r' i' j'
      (by omega) hc h₁ h₂ (curl_rows (n := n + 2) r' i' j' (by omega) h₁ h₂)]
  simp only [Category.assoc, eqToHom_trans, Category.comp_id]
  rw [reassoc_of% (cupMor_crossMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j i hi hc₀ h hflip hcup),
    cupMor_congr hfun htwice j hflip h₀,
    ← Category.assoc (eqToHom _) (shiftMor C Q w D _ _ _), shiftMor_eqToHom e.symm]
  simp only [Category.assoc]
  rw [reassoc_of% (shiftMor_neg (C := C) (Q := Q) (w := w) (D := D)
    ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ ⇑(crossingPerm i)⁻¹) _ _).1]
  simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable (hcap : HasCrossedCaps C k Q w D b t)

include hfun hzig hslide hcup hres hcap in
/-- The reversed cap is a positive curl, a positive crossing and the elementary one. -/
theorem functorsAgree_capRev (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 2) (hj : (j' : ℕ) = j + 1)
    (h₀ h h₁ h₂) (e : r = r' ∘ ⇑(crossingPerm i')⁻¹ ∘ gapSkip (l := n + 2) j') :
    FunctorsAgree C Q w D (.cap r j h₀ (.nil _))
      ((curlDiagram (n := n + 2) r' i' j' h₁ h₂).append
        (castRows e rfl (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h (.nil _))))) := by
  have hc : (r' j'.castSucc).1 = (r j.castSucc).1 := by
    have e' := congrFun e j.succ
    rw [← Function.comp_assoc,
      comp_gapSkip_apply _ j' _ (⟨j + 3, by omega⟩ : Fin (n + 4)) (by simp; omega),
      comp_crossingPerm_apply r' i' _ j'.succ (by simp; omega), h₀, h₁] at e'
    exact (congrArg Prod.fst e').symm
  refine functorsAgree_of_eq hfun fun hr hs => ?_
  rw [diagramMor_append, diagramMor_castRows, diagramMor_cap, diagramMor_positive, diagramMor_cap,
    diagramMor_nil, diagramMor_nil, diagramMor_curlDiagram hfun hzig hslide hcup hres r' i' j'
      (by omega) hc h₁ h₂ (curl_rows (n := n + 2) r' i' j' (by omega) h₁ h₂)]
  simp only [Category.assoc, eqToHom_trans_assoc, Category.comp_id]
  rw [reassoc_of% (crossMor_capMor hfun r j i hi rfl h₀ h hcap),
    ← reassoc_of% (shiftMor_eqToHom (C := C) (Q := Q) (w := w) (D := D)
      ((curl_rows (n := n + 2) r' i' j' (by omega) h₁ h₂).trans e.symm)),
    ← reassoc_of% (shiftMor_capMor hfun r j h₀)]
  rw [reassoc_of% (shiftMor_neg (C := C) (Q := Q) (w := w) (D := D) (r ∘ gapSkip j) _ _).2]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

include hfun hequiv hzig hslide hcup hres hcap in
/-- The reversed cap is a negative curl, an opposite crossing and the elementary one. -/
theorem functorsAgree_capRev' (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (r' : Fin (n + 4) → (I → ℕ) × Bool) (i' : Fin (n + 4 - 1))
    (j' : Fin (n + 3)) (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 1) (hj : (j' : ℕ) = j + 2)
    (h₀ h h₁ h₂) (e : r ∘ ⇑(crossingPerm i)⁻¹ = r' ∘ gapSkip (l := n + 2) j') :
    FunctorsAgree C Q w D (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h₀ (.nil _))
      ((curlInvDiagram (n := n + 2) r' i' j' h₁ h₂).append
        (castRows e rfl (.negative r i (.cap r j h (.nil _))))) := by
  have hc : (r' j'.castSucc).1 = (r j.castSucc).1 := by
    have e' := congrFun e j.succ
    rw [comp_crossingPerm_apply r i _ j.castSucc (by simp; omega),
      comp_gapSkip_apply _ j' _ (⟨j + 1, by omega⟩ : Fin (n + 3)).castSucc (by simp; omega),
      curlInv_ends (n := n + 2) r' i' j' _ (by omega) (by simp; omega) h₁ h₂] at e'
    rw [e']
  refine functorsAgree_of_eq hfun fun hr hs => ?_
  rw [diagramMor_append, diagramMor_castRows, diagramMor_cap, diagramMor_negative, diagramMor_cap,
    diagramMor_nil, diagramMor_nil, diagramMor_curlInvDiagram hfun hequiv hzig hslide hcup hres
      r' i' j'
      (by omega) hc h₁ h₂ (curlInv_rows (n := n + 2) r' i' j' (by omega) h₁ h₂)]
  simp only [Category.assoc, eqToHom_trans_assoc, Category.comp_id]
  rw [reassoc_of% (uncrossMor_capMor hfun hequiv r j i hi rfl h h₀ hcap),
    ← reassoc_of% (shiftMor_eqToHom (C := C) (Q := Q) (w := w) (D := D)
      ((curlInv_rows (n := n + 2) r' i' j' (by omega) h₁ h₂).trans e.symm)),
    ← reassoc_of% (shiftMor_capMor hfun (r ∘ ⇑(crossingPerm i)⁻¹) j h₀),
    ← reassoc_of% (shiftMor_eqToHom (C := C) (Q := Q) (w := w) (D := D)
      (swapped_comp_gapSkip r i j hi))]
  rw [reassoc_of% (shiftMor_neg (C := C) (Q := Q) (w := w) (D := D) (r ∘ gapSkip j) _ _).1]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end FloerLinks.Webster

end
