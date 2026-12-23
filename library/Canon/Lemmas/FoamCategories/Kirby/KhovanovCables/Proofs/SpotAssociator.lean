/-
Rebracketing stacks of complexes keeps crossings and points.
-/
import Canon.FoamCategories.Kirby.LocalMove
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotCalculus
import Canon.Lemmas.FoamCategories.Kirby.StackComplexPentagon

/-!
# Crossings and points under the associator

The two bracketings of three stacked complexes have the same crossings and the same points.

## Main results

* `FoamCat.keepsState_stackAssociator_upper`, `FoamCat.keepsState_stackAssociator_middle`,
  `FoamCat.keepsState_stackAssociator_lower`: crossings.
* `FoamCat.carriesDot_stackAssociator`: points.
-/

open CategoryTheory BarNatan
open MatrixFactorization (familyDelta familyDelta_of_ne)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c d : ℕ}

section Labels

variable {T : Type} {X Y : TangleKom k n} {O : T → ShiftedDotted k n} {f : X.1 ⟶ Y.1}
  {ρ : Labelling X.1 O} {σ : Labelling Y.1 O}

/-- The entries of a map that matches two labellings. -/
theorem Matches.entry (hf : Matches f ρ σ) {i : ℤ} (x : (X.1.X i).ι) (y : (Y.1.X i).ι)
    (h₁ : ¬ Limits.IsZero (X.1.X i)) (h₂ : ¬ Limits.IsZero (Y.1.X i)) :
    f.f i x y ≫ (σ.iso ⟨⟨i, h₂⟩, y⟩).hom = (ρ.iso ⟨⟨i, h₁⟩, x⟩).hom ≫
      familyDelta O (ρ.label ⟨⟨i, h₁⟩, x⟩) (σ.label ⟨⟨i, h₂⟩, y⟩) := by
  have e : slotEntry (slotHom f) ⟨⟨i, h₁⟩, x⟩ ⟨⟨i, h₂⟩, y⟩ = f.f i x y :=
    congrFun (congrFun (slotHom_self f i) x) y
  exact (congrArg (· ≫ _) e).symm.trans (hf _ _)

/-- Maps that match two labellings keep functions of the labels. -/
theorem Matches.keepsState (hf : Matches f ρ σ) {s : SpotState X} {t : SpotState Y} (S : T → Bool)
    (hs : ∀ x : ComplexSummand X.1, s x.1 x.2 = S (ρ.label x))
    (ht : ∀ y : ComplexSummand Y.1, t y.1 y.2 = S (σ.label y)) : KeepsState f s t := by
  intro i x y h
  have h₁ : ¬ Limits.IsZero (X.1.X i) := fun h₁ => h ((Mat_.isZero_summand h₁ x).eq_of_src _ _)
  have h₂ : ¬ Limits.IsZero (Y.1.X i) := fun h₂ => h ((Mat_.isZero_summand h₂ y).eq_of_tgt _ _)
  refine (hs ⟨⟨i, h₁⟩, x⟩).trans (Eq.trans (congrArg S ?_) (ht ⟨⟨i, h₂⟩, y⟩).symm)
  by_contra hne
  have e := hf.entry x y h₁ h₂
  rw [familyDelta_of_ne O hne, Limits.comp_zero] at e
  exact h ((Preadditive.IsIso.comp_right_eq_zero _ _).1 e)

/-- Maps that match two labellings carry dots of the labels. -/
theorem Matches.carriesDot (hf : Matches f ρ σ) {A : SpotDot X} {B : SpotDot Y}
    (D : ∀ t, DottedCobordism (O t).smoothing (O t).smoothing)
    (hA : ∀ x : ComplexSummand X.1, Passes (A x.1 x.2) (D (ρ.label x)) (ρ.iso x).hom)
    (hB : ∀ y : ComplexSummand Y.1, Passes (B y.1 y.2) (D (σ.label y)) (σ.iso y).hom) :
    CarriesDot f A B := by
  intro i x y
  change Passes (A i x) (B i y) (f.f i x y)
  by_cases h₁ : Limits.IsZero (X.1.X i)
  · rw [(Mat_.isZero_summand h₁ x).eq_of_src (f.f i x y) 0]
    exact Passes.zero
  by_cases h₂ : Limits.IsZero (Y.1.X i)
  · rw [(Mat_.isZero_summand h₂ y).eq_of_tgt (f.f i x y) 0]
    exact Passes.zero
  refine Passes.of_comp_iso (e := σ.iso ⟨⟨i, h₂⟩, y⟩) ?_ (hB ⟨⟨i, h₂⟩, y⟩)
  rw [hf.entry x y h₁ h₂]
  refine (hA ⟨⟨i, h₁⟩, x⟩).comp ?_
  generalize ρ.label ⟨⟨i, h₁⟩, x⟩ = t
  generalize σ.label ⟨⟨i, h₂⟩, y⟩ = t'
  by_cases h : t = t'
  · subst h
    rw [familyDelta_of_eq O rfl]
    exact Passes.id _
  · rw [familyDelta_of_ne O h]
    exact Passes.zero

end Labels

/-- The associator of smoothings passes stacks of three dots. -/
theorem passes_stackAssoc {X : ShiftedDotted k (c + d)} {Y : ShiftedDotted k (b + c)}
    {Z : ShiftedDotted k (a + b)} (A : DottedCobordism X.smoothing X.smoothing)
    (B : DottedCobordism Y.smoothing Y.smoothing) (C : DottedCobordism Z.smoothing Z.smoothing) :
    Passes (stackDot A (stackDot B C)) (stackDot (stackDot A B) C) (stackAssoc X Y Z).hom := by
  obtain ⟨α, hα⟩ := exists_stackAssoc_lift (R := k) (a := a) (b := b) (c := c) (d := d)
  have h := α.natural (X, Y, Z) (X, Y, Z) (A, B, C)
  have e := hα (X, Y, Z)
  refine (congrArg (_ ≫ ·) e).trans (((Cob3Dotl.homMk_comp k _ _).trans ?_).trans
    (congrArg (· ≫ _) e).symm)
  exact (congrArg (Cob3Dotl.homMk k) h).symm.trans (Cob3Dotl.homMk_comp k _ _).symm

section Assoc

variable {P : TangleKom k (c + d)} {Q : TangleKom k (b + c)} {T : TangleKom k (a + b)}

variable (P Q T) in
/-- The associator of complexes, from the lower to the upper bracketing. -/
abbrev assocHom : (P.stack (Q.stack T)).1 ⟶ ((P.stack Q).stack T).1 :=
  (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 T.2).hom

theorem keepsState_assocHom_upper (s : SpotState P) :
    KeepsState (assocHom P Q T) (s.upper (Q.stack T)) ((s.upper Q).upper T) :=
  (matches_stackComplexAssocIso (.self P.1) (.self Q.1) (.self T.1)).keepsState
    (fun t => s t.1.1 t.1.2) (fun _ => rfl) fun _ => rfl

theorem keepsState_assocHom_middle (s : SpotState Q) :
    KeepsState (assocHom P Q T) (.lower P (s.upper T)) ((SpotState.lower P s).upper T) :=
  (matches_stackComplexAssocIso (.self P.1) (.self Q.1) (.self T.1)).keepsState
    (fun t => s t.2.1.1 t.2.1.2) (fun _ => rfl) fun _ => rfl

theorem keepsState_assocHom_lower (s : SpotState T) :
    KeepsState (assocHom P Q T) (.lower P (.lower Q s)) (.lower (P.stack Q) s) :=
  (matches_stackComplexAssocIso (.self P.1) (.self Q.1) (.self T.1)).keepsState
    (fun t => s t.2.2.1 t.2.2.2) (fun _ => rfl) fun _ => rfl

theorem carriesDot_assocHom (A : SpotDot P) (B : SpotDot Q) (C : SpotDot T) :
    CarriesDot (assocHom P Q T) (A.stack (B.stack C)) ((A.stack B).stack C) := by
  let D (t : ComplexSummand P.1 × ComplexSummand Q.1 × ComplexSummand T.1) :=
    stackDot (X := (P.1.X t.1.1).X t.1.2) (X' := (P.1.X t.1.1).X t.1.2)
      (Y := stackObj ((Q.1.X t.2.1.1).X t.2.1.2) ((T.1.X t.2.2.1).X t.2.2.2))
      (Y' := stackObj ((Q.1.X t.2.1.1).X t.2.1.2) ((T.1.X t.2.2.1).X t.2.2.2)) (A t.1.1 t.1.2)
      (stackDot (X := (Q.1.X t.2.1.1).X t.2.1.2) (X' := (Q.1.X t.2.1.1).X t.2.1.2)
        (Y := (T.1.X t.2.2.1).X t.2.2.2) (Y' := (T.1.X t.2.2.1).X t.2.2.2) (B t.2.1.1 t.2.1.2)
        (C t.2.2.1 t.2.2.2))
  refine (matches_stackComplexAssocIso (.self P.1) (.self Q.1) (.self T.1)).carriesDot D
    (fun z => ?_) fun z => ?_
  · refine (passes_stackSummandIso A (B.stack C) z.2).comp (Passes.stackMap (Passes.id _) ?_)
    exact (passes_stackSummandIso B C _).comp (Passes.stackMap (Passes.id _) (Passes.id _))
  · have h := Passes.inv (passes_stackAssoc (A _ (upperSummand (upperSummand z.2.1).2.1).2)
      (B _ (lowerSummand (upperSummand z.2.1).2.1).2) (C _ (lowerSummand z.2.1).2))
    have h' := (passes_stackSummandIso (A.stack B) C z.2).comp (Passes.stackMap
      ((passes_stackSummandIso A B (upperSummand z.2.1).2).comp
        (Passes.stackMap (Passes.id _) (Passes.id _))) (Passes.id _))
    exact h'.comp h

/-- The associator of local moves is that of complexes. -/
theorem stackAssociator_eq_assocIso (P : TangleKom k (c + d)) (Q : TangleKom k (b + c))
    (T : TangleKom k (a + b)) : stackAssociator k a b c d P Q T =
      (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 T.2).symm :=
  eq_stackComplexAssocIso_symm (existsUnique_rebracketing k).choose_spec.1.1
    (existsUnique_rebracketing k).choose_spec.1.2 P Q T

/-- Rebracketing keeps the crossings of the upper complex. -/
theorem keepsState_stackAssociator_upper (s : SpotState P) :
    KeepsState (stackAssociator k a b c d P Q T).hom ((s.upper Q).upper T)
      (s.upper (Q.stack T)) := by
  rw [stackAssociator_eq_assocIso]
  exact (keepsState_assocHom_upper s).inv

/-- Rebracketing keeps the crossings of the middle complex. -/
theorem keepsState_stackAssociator_middle (s : SpotState Q) :
    KeepsState (stackAssociator k a b c d P Q T).hom ((SpotState.lower P s).upper T)
      (.lower P (s.upper T)) := by
  rw [stackAssociator_eq_assocIso]
  exact (keepsState_assocHom_middle s).inv

/-- Rebracketing keeps the crossings of the lower complex. -/
theorem keepsState_stackAssociator_lower (s : SpotState T) :
    KeepsState (stackAssociator k a b c d P Q T).hom (.lower (P.stack Q) s)
      (.lower P (.lower Q s)) := by
  rw [stackAssociator_eq_assocIso]
  exact (keepsState_assocHom_lower s).inv

/-- Rebracketing keeps the points. -/
theorem carriesDot_stackAssociator (A : SpotDot P) (B : SpotDot Q) (C : SpotDot T) :
    CarriesDot (stackAssociator k a b c d P Q T).hom ((A.stack B).stack C)
      (A.stack (B.stack C)) := by
  rw [stackAssociator_eq_assocIso]
  exact (carriesDot_assocHom A B C).inv

end Assoc

end FoamCat

end
