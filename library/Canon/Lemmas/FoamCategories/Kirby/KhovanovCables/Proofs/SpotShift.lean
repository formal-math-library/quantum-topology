/-
Shifts of complexes keep crossings and points.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotUnits
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarStage
import Canon.Lemmas.FoamCategories.Kirby.Planar.SplitShift

/-!
# Shifts keep crossings and points

A chain map moved by a shift keeps what it keeps, and shifted factors stack to the shifted stack
with their crossings and their points.

## Main definitions

* `FoamCat.Spot.shift`: crossings and points of shifted complexes.

## Main results

* `FoamCat.Keeps.shiftHom`: shifted chain maps.
* `FoamCat.keeps_splitShiftIso_upper`, `FoamCat.keeps_splitShiftIso_lower`: shifted factors.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

/-- Renamings of the smoothings in the holes pass renamed dots. -/
theorem homMk_dotMap_comp_eqToHom {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks n) {O O' : ∀ i, Smoothing (ks i)} (h : O = O')
    {C : ∀ i, DottedCobordism (O i) (O i)} {C' : ∀ i, DottedCobordism (O' i) (O' i)}
    (hC : ∀ i, HEq (C i) (C' i))
    (e : Cob3Dotl.of k (D.smoothing O) = Cob3Dotl.of k (D.smoothing O')) :
    Cob3Dotl.homMk k (D.dotMap C) ≫ eqToHom e = eqToHom e ≫ Cob3Dotl.homMk k (D.dotMap C') := by
  subst h
  obtain rfl : C = C' := funext fun i => eq_of_heq (hC i)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Moved smoothings stack with their dots. -/
theorem passes_splitObjIso {q q' Q : ℤ} (eq : q + q' = Q) {P : ShiftedDotted k (b + c)}
    {P' : ShiftedDotted k (a + b)} (A : DottedCobordism P.smoothing P.smoothing)
    (B : DottedCobordism P'.smoothing P'.smoothing) :
    Passes (A := stackObj ((ShiftedDotted.shiftBy k (b + c) q).obj P)
        ((ShiftedDotted.shiftBy k (a + b) q').obj P'))
      (B := (ShiftedDotted.shiftBy k (a + c) Q).obj (stackObj P P'))
      (stackDot (X := (ShiftedDotted.shiftBy k (b + c) q).obj P)
        (X' := (ShiftedDotted.shiftBy k (b + c) q).obj P)
        (Y := (ShiftedDotted.shiftBy k (a + b) q').obj P')
        (Y' := (ShiftedDotted.shiftBy k (a + b) q').obj P') A B)
      (stackDot A B) (splitObjIso eq P P').hom := by
  obtain ⟨e, he⟩ := forget_splitObjIso eq P P'
  refine (congrArg (_ ≫ ·) he).trans (Eq.trans ?_ (congrArg (· ≫ _) he).symm)
  exact homMk_dotMap_comp_eqToHom (stackArcs a b c)
    (O := fun i => (stackSlots ((ShiftedDotted.shiftBy k (b + c) q).obj P)
      ((ShiftedDotted.shiftBy k (a + b) q').obj P') i).smoothing)
    (O' := fun i => (stackSlots P P' i).smoothing)
    (C := slotsCob (X := (ShiftedDotted.shiftBy k (b + c) q).obj P)
        (X' := (ShiftedDotted.shiftBy k (b + c) q).obj P)
        (Y := (ShiftedDotted.shiftBy k (a + b) q').obj P')
        (Y' := (ShiftedDotted.shiftBy k (a + b) q').obj P') A B) (C' := slotsCob A B)
    (funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl) (fun i => match i with
    | ⟨0, _⟩ => HEq.rfl
    | ⟨1, _⟩ => HEq.rfl) e

/-- Signs pass dots. -/
theorem Passes.signed {A B : ShiftedDotted k n} {C : DottedCobordism A.smoothing A.smoothing}
    {C' : DottedCobordism B.smoothing B.smoothing} {e : A ≅ B} (h : Passes C C' e.hom) (m : ℤ) :
    Passes C C' (signedIso m e).hom := by
  have e' : (signedIso m e).hom = (m.negOnePow : ℤ) • e.hom := rfl
  simp only [Passes, e', Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp] at *
  rw [h]

/-- Shifted morphisms pass dots. -/
theorem Passes.shiftBy {A B : ShiftedDotted k n} {C : DottedCobordism A.smoothing A.smoothing}
    {C' : DottedCobordism B.smoothing B.smoothing} {f : A ⟶ B} (h : Passes C C' f) (q : ℤ) :
    Passes (A := (ShiftedDotted.shiftBy k n q).obj A) (B := (ShiftedDotted.shiftBy k n q).obj B)
      C C' ((ShiftedDotted.shiftBy k n q).map f) :=
  h

/-- A crossing or a point of a complex with a shift. -/
def Spot.shift {X : TangleKom k n} (s : Spot X) (h q : ℤ) : Spot (X.shift h q) :=
  s.map (SpotState.shift · h q) (SpotDot.shift · h q)

variable {h h' H q q' Q : ℤ}

/-- The identification of a summand of shifted factors passes dots. -/
theorem passes_splitSummandIso {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    (A : SpotDot X) (B : SpotDot Y) (eh : h + h' = H) (eq : q + q' = Q) (r : ℤ)
    (z : (((X.shift h q).stack (Y.shift h' q')).1.X r).ι) :
    Passes (A := (((X.shift h q).stack (Y.shift h' q')).1.X r).X z)
      (B := sharedObj X Y H Q r (splitLabel X Y eh r z))
      ((A.shift h q).stack (B.shift h' q') r z)
      (((A.stack B).shift H Q) r (splitLabel X Y eh r z)) (splitSummandIso X Y eh eq r z).hom := by
  refine (passes_stackSummandIso (A.shift h q) (B.shift h' q') z).comp ?_
  refine Passes.comp ((passes_splitObjIso eq _ _).signed _) ?_
  exact Passes.shiftBy (passes_stackSummandIso A B (splitLabel X Y eh r z)).inv Q

theorem carriesDot_splitShiftIso {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    (A : SpotDot X) (B : SpotDot Y) (eh : h + h' = H) (eq : q + q' = Q) :
    CarriesDot (splitShiftIso X Y eh eq).hom ((A.shift h q).stack (B.shift h' q'))
      ((A.stack B).shift H Q) := by
  have h₁ : ∀ r (t : SharedSummand X Y H r), Passes (A := sharedObj X Y H Q r t)
      (B := sharedObj X Y H Q r t) (((A.stack B).shift H Q) r t) (((A.stack B).shift H Q) r t)
      (Iso.refl (sharedObj X Y H Q r t)).hom := fun r t => Passes.id _
  refine carriesDot_of_correspondence (T := SharedSummand X Y H) (O := sharedObj X Y H Q)
    (ρ := splitLabel X Y eh) (σ := fun _ t => t) (u := splitSummandIso X Y eh eq)
    (v := fun r t => Iso.refl (sharedObj X Y H Q r t)) (fun _ => rfl) ((A.stack B).shift H Q)
    ?_ ?_
  · exact passes_splitSummandIso A B eh eq
  · exact h₁

/-- Shifted factors stack with the crossings and points of the upper one. -/
theorem keeps_splitShiftIso_upper {X : TangleKom k (b + c)} (Y : TangleKom k (a + b))
    (eh : h + h' = H) (eq : q + q' = Q) : ∀ s : Spot X, Keeps (splitShiftIso X Y eh eq).hom
      ((s.shift h q).upper (Y.shift h' q')) ((s.upper Y).shift H Q)
  | .inl s => keepsState_of_correspondence (T := SharedSummand X Y H) (O := sharedObj X Y H Q)
      (ρ := splitLabel X Y eh) (σ := fun _ t => t) (u := splitSummandIso X Y eh eq)
      (v := fun _ _ => Iso.refl _) (fun _ => rfl) ((s.upper Y).shift H Q) (fun _ _ => rfl)
      fun _ _ => rfl
  | .inr A => carriesDot_splitShiftIso A (noDot Y) eh eq

/-- Shifted factors stack with the crossings and points of the lower one. -/
theorem keeps_splitShiftIso_lower (X : TangleKom k (b + c)) {Y : TangleKom k (a + b)}
    (eh : h + h' = H) (eq : q + q' = Q) : ∀ s : Spot Y, Keeps (splitShiftIso X Y eh eq).hom
      (.lower (X.shift h q) (s.shift h' q')) ((Spot.lower X s).shift H Q)
  | .inl s => keepsState_of_correspondence (T := SharedSummand X Y H) (O := sharedObj X Y H Q)
      (ρ := splitLabel X Y eh) (σ := fun _ t => t) (u := splitSummandIso X Y eh eq)
      (v := fun _ _ => Iso.refl _) (fun _ => rfl) ((SpotState.lower X s).shift H Q)
      (fun _ _ => rfl) fun _ _ => rfl
  | .inr A => carriesDot_splitShiftIso (noDot X) A eh eq

/-- A shifted chain map keeps what the map keeps. -/
theorem Keeps.shiftHom {X Y : TangleKom k n} {f : X.1 ⟶ Y.1} : ∀ {s : Spot X} {t : Spot Y},
    Keeps f s t → ∀ h q : ℤ, Keeps (FoamCat.shiftHom f h q) (s.shift h q) (t.shift h q)
  | .inl _, .inl _, hf, h, q => fun i x y h0 => hf (i - h) x y fun e => h0
      ((congrArg (ShiftedDotted.shiftBy k n q).map e).trans
        ((ShiftedDotted.shiftBy k n q).map_zero _ _))
  | .inr _, .inr _, hf, h, _ => fun i x y => hf (i - h) x y

end FoamCat

end
