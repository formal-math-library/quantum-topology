/-
Straight strands next to a complex keep its crossings and points.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LocalMoveSpots

/-!
# Straight strands keep crossings and points

Straight strands below a complex change nothing, and the isomorphism that removes them keeps its
crossings and its points.

## Main results

* `FoamCat.keepsState_of_correspondence`, `FoamCat.carriesDot_of_correspondence`: maps that join
  equal summands.
* `FoamCat.keeps_stackUnitBelowIso`: straight strands below.
-/

open CategoryTheory BarNatan
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat
variable {k : Type} [CommRing k] {n a b c : ℕ}

/-- Dots pass the class of a dotted cobordism that they pass. -/
theorem Passes.of_class {A B : ShiftedDotted k n} {f : A ⟶ B}
    {C : DottedCobordism A.smoothing A.smoothing} {C' : DottedCobordism B.smoothing B.smoothing}
    {M : DottedCobordism A.smoothing B.smoothing} (hf : f.hom = Cob3Dotl.homMk k M)
    (h : M.comp C' = C.comp M) : Passes C C' f :=
  (congrArg (_ ≫ ·) hf).trans (((Cob3Dotl.homMk_comp k C M).trans
    ((congrArg (Cob3Dotl.homMk k) h).symm.trans (Cob3Dotl.homMk_comp k M C').symm)).trans
      (congrArg (· ≫ Cob3Dotl.homMk k C') hf).symm)

/-- The radial diagram passes a dot. -/
theorem passes_radialObjIso {h : (ArcDiagram.radial n).IsDrawable} (X : ShiftedDotted k n)
    (A : DottedCobordism X.smoothing X.smoothing) :
    Passes (A := ((ArcDiagram.radial n).shiftedDotOp h).obj fun _ => X) (B := X)
      ((ArcDiagram.radial n).dotMap fun _ => A) A (radialObjIso (h := h) X).hom :=
  Passes.of_class (radialObjIso_hom_hom (h := h) X) (radialRen_natural A)

section Compose

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι'] {ks' : ι' → ℕ}

/-- Composite diagrams pass dots. -/
theorem passes_composeIso (D : ArcDiagram ι ks n) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (T : ArcDiagram ι' ks' n) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (ArcDiagram.joinEnd e h x) = ArcDiagram.joinEnd e h ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops) (O : ∀ x : Σ i, κ i, ShiftedDotted k (ls x.1 x.2))
    (C : ∀ x, DottedCobordism (O x).smoothing (O x).smoothing) :
    Passes (A := (D.shiftedDotOp hD).obj fun i => ((E i).shiftedDotOp (hE i)).obj fun j => O ⟨i, j⟩)
      (B := (T.shiftedDotOp hT).obj fun c => (ShiftedDotted.castShift k (h c)).obj (O (e.symm c)))
      (D.dotMap fun i => (E i).dotMap fun j => C ⟨i, j⟩)
      (T.dotMap fun c => castDot (h c) (C (e.symm c)))
      ((ArcDiagram.shiftedDotOpComposeIso k D hD E hE e h T hT hp hl).hom.app O) := by
  obtain ⟨α, hα⟩ := exists_composeIso_lift (R := k) D hD E hE e h T hT hp hl
  exact Passes.of_class (hα O).1 (α.natural O O C)

end Compose

/-- The identity passes every morphism. -/
theorem Passes.one {A B : ShiftedDotted k n} (f : A ⟶ B) :
    Passes (DottedCobordism.id A.smoothing) (DottedCobordism.id B.smoothing) f :=
  (congrArg (· ≫ f.hom) (Cob3Dotl.homMk_id k _)).trans ((Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg (f.hom ≫ ·) (Cob3Dotl.homMk_id k _)).symm))

/-- A closed diagram passes the identity. -/
theorem passes_closed (O : Smoothing n) {F : ∀ i : Fin 0, ShiftedDotted k (i.elim0 : ℕ)}
    (C : ∀ i : Fin 0, DottedCobordism (F i).smoothing (F i).smoothing) {B : ShiftedDotted k n}
    (f : (O.toArcDiagram.shiftedDotOp O.toArcDiagram_isDrawable).obj F ⟶ B) :
    Passes (A := (O.toArcDiagram.shiftedDotOp O.toArcDiagram_isDrawable).obj F) (B := B)
      (O.toArcDiagram.dotMap C) (DottedCobordism.id B.smoothing) f := by
  obtain rfl : C = fun i => DottedCobordism.id (F i).smoothing := funext fun i => i.elim0
  have e := O.toArcDiagram.dotMap_id O.toArcDiagram_isDrawable (O := fun i => (F i).smoothing)
  exact (congrArg (fun D => Passes (A := (O.toArcDiagram.shiftedDotOp
    O.toArcDiagram_isDrawable).obj F) (B := B) D (DottedCobordism.id B.smoothing) f) e).mpr
      (Passes.one f)

/-- Straight strands below a smoothing pass its dots. -/
theorem passes_summandUnitBelow (P : ShiftedDotted k (b + c))
    (A : DottedCobordism P.smoothing P.smoothing) :
    Passes (stackDot (Y := ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0)
      (Y' := ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) A
        (DottedCobordism.id (Smoothing.ofDiagram (Diagram.id b)))) A
      (summandUnitBelow P).hom := by
  let C : ∀ x, DottedCobordism ((botUnitFamily (R := k) b c).obj P x).smoothing
      ((botUnitFamily (R := k) b c).obj P x).smoothing := fun x => match x with
    | ⟨⟨0, _⟩, _⟩ => A
    | ⟨⟨1, _⟩, j⟩ => j.elim0
  have h₁ : Passes (A := (botUnitOp (R := k) b c).obj P)
      (B := stackObj P (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0))
      ((stackArcs b b c).dotMap fun i => (botUnitParts b c i).dotMap fun j => C ⟨i, j⟩)
      (stackDot (Y := ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0)
      (Y' := ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) A
        (DottedCobordism.id (Smoothing.ofDiagram (Diagram.id b))))
      ((stackBotUnitOpIso (R := k) (a := b) (b := c)).app P).hom :=
    Passes.map (stackArcs b b c) (isDrawable_stackArcs b b c) fun
      | ⟨0, _⟩ => passes_radialObjIso P A
      | ⟨1, _⟩ => passes_closed _ _ _
  have h₂ : Passes (A := (botUnitOp (R := k) b c).obj P) (B := P)
      ((stackArcs b b c).dotMap fun i => (botUnitParts b c i).dotMap fun j => C ⟨i, j⟩)
      A ((botUnitOpIso (R := k) b c).app P).hom :=
    (passes_composeIso (stackArcs b b c) (isDrawable_stackArcs b b c) (botUnitParts b c)
      (isDrawable_botUnitParts b c) botUnitSlot (botUnitSizes_eq b c) (ArcDiagram.radial (b + c))
      (ArcDiagram.isDrawable_radial (b + c)) (radial_pair_botUnit b c) (radial_loops_botUnit b c)
      ((botUnitFamily (R := k) b c).obj P) C).comp
        ((passes_radialObjIso P A).comp (Passes.id A))
  exact h₁.inv.comp h₂

section Correspondence

variable {X Y : TangleKom k n} {T : ℤ → Type} {O : ∀ r, T r → ShiftedDotted k n}
  {ρ : ∀ r, (X.1.X r).ι → T r} {σ : ∀ r, (Y.1.X r).ι → T r}
  {u : ∀ r a, (X.1.X r).X a ≅ O r (ρ r a)} {v : ∀ r b, (Y.1.X r).X b ≅ O r (σ r b)}
  {f : X.1 ⟶ Y.1}

/-- Maps that join equal summands keep functions of the summands. -/
theorem keepsState_of_correspondence
    (hf : ∀ r, f.f r = HomologicalComplex.correspondenceMat ρ σ u v r)
    {s : SpotState X} {t : SpotState Y} (S : ∀ r, T r → Bool) (hs : ∀ r a, s r a = S r (ρ r a))
    (ht : ∀ r b, t r b = S r (σ r b)) : KeepsState f s t := by
  intro r a b h
  rw [hf] at h
  by_cases e : ρ r a = σ r b
  · rw [hs, ht, e]
  · exact absurd (HomologicalComplex.correspondenceMat_apply_of_ne ρ σ u v e) h

/-- Maps that join equal summands carry dots on the summands. -/
theorem carriesDot_of_correspondence
    (hf : ∀ r, f.f r = HomologicalComplex.correspondenceMat ρ σ u v r)
    {A : SpotDot X} {B : SpotDot Y} (D : ∀ r t, DottedCobordism (O r t).smoothing (O r t).smoothing)
    (hA : ∀ r a, Passes (A r a) (D r (ρ r a)) (u r a).hom)
    (hB : ∀ r b, Passes (B r b) (D r (σ r b)) (v r b).hom) : CarriesDot f A B := by
  intro r a b
  change Passes (A r a) (B r b) (f.f r a b)
  rw [hf]
  by_cases e : ρ r a = σ r b
  · rw [HomologicalComplex.correspondenceMat_apply ρ σ u v e]
    refine (hA r a).comp (Passes.comp (C' := D r (σ r b)) ?_ (hB r b).inv)
    generalize σ r b = t at e
    subst e
    exact Passes.id _
  · rw [HomologicalComplex.correspondenceMat_apply_of_ne ρ σ u v e]
    exact Passes.zero

end Correspondence

section Units

/-- Straight strands below a complex keep its crossings and points. -/
theorem keeps_stackUnitBelowIso (X : TangleKom k (b + c)) : ∀ s : Spot X,
    Keeps (stackUnitBelowIso X).hom (s.upper (straightKom k b)) s
  | .inl s => keepsState_of_correspondence (T := fun r => {t : Σ p, (X.1.X p).ι // t.1 = r})
      (O := fun _ t => (X.1.X t.1.1).X t.1.2) (fun _ => rfl) (fun _ t => s t.1.1 t.1.2)
      (fun _ _ => rfl) fun _ _ => rfl
  | .inr A => carriesDot_of_correspondence (T := fun r => {t : Σ p, (X.1.X p).ι // t.1 = r})
      (O := fun _ t => (X.1.X t.1.1).X t.1.2) (fun _ => rfl) (fun _ t => A t.1.1 t.1.2)
      (fun _ z => (passes_stackSummandIso A (noDot _) z).comp (passes_summandUnitBelow _ _))
      fun _ _ => Passes.id _

end Units

end FoamCat

end
