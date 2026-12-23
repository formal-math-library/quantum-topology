/-
The associativity of stacking of shifted smoothings comes from dotted cobordisms, naturally.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackAssoc
import Canon.Lemmas.FoamCategories.Kirby.DottedRigidity

/-!
# The associator of stacking before the local relations

The associativity isomorphism of stacking of shifted smoothings is the class of an invertible
dotted cobordism, a renaming of loops, and these cobordisms are natural in dotted cobordisms
already before the local relations are imposed.

## Main results

* `FoamCat.stackDot`: two dotted cobordisms stacked.
* `FoamCat.exists_stackAssoc_lift`: the associator as a natural family of dotted cobordisms.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {R : Type} [CommRing R] {a b c d k : ℕ}

/-- Composites of inverse cobordisms are inverse. -/
theorem comp_inverse {O₁ O₂ O₃ : Smoothing k} {A : DottedCobordism O₁ O₂}
    {A' : DottedCobordism O₂ O₁} {B : DottedCobordism O₂ O₃} {B' : DottedCobordism O₃ O₂}
    (hA : A.comp A' = DottedCobordism.id O₁) (hB : B.comp B' = DottedCobordism.id O₂) :
    (A.comp B).comp (B'.comp A') = DottedCobordism.id O₁ := by
  rw [DottedCobordism.comp_assoc, ← DottedCobordism.comp_assoc B, hB, DottedCobordism.id_comp, hA]

/-- Two squares of cobordisms side by side. -/
theorem comp_square {O₁ O₂ O₃ O₁' O₂' O₃' : Smoothing k} {A : DottedCobordism O₁ O₂}
    {B : DottedCobordism O₂ O₃} {A' : DottedCobordism O₁' O₂'} {B' : DottedCobordism O₂' O₃'}
    {F : DottedCobordism O₁ O₁'} {G : DottedCobordism O₂ O₂'} {H : DottedCobordism O₃ O₃'}
    (hA : A.comp G = F.comp A') (hB : B.comp H = G.comp B') :
    (A.comp B).comp H = F.comp (A'.comp B') := by
  rw [DottedCobordism.comp_assoc, hB, ← DottedCobordism.comp_assoc, hA,
    DottedCobordism.comp_assoc]

/-- Renamings of loops are inverted by the inverse renamings. -/
theorem ofIso_inverse {O O' : Smoothing k} (r : O.Iso O') :
    (DottedCobordism.ofCobordism (Cobordism.ofIso r)).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso r.symm)) = DottedCobordism.id O ∧
      (DottedCobordism.ofCobordism (Cobordism.ofIso r.symm)).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso r)) = DottedCobordism.id O' :=
  ⟨(DottedCobordism.ofCobordism_comp _ _).symm.trans (congrArg DottedCobordism.ofCobordism
      (Cobordism.ofIso_comp_ofIso_symm _)),
    (DottedCobordism.ofCobordism_comp _ _).symm.trans (congrArg DottedCobordism.ofCobordism
      (Cobordism.ofIso_symm_comp_ofIso _))⟩

/-- Invertible dotted cobordisms between two families of smoothings that intertwine two actions
of one set of labels. -/
structure DotIso {ι : Type*} {μ : ι → ι → Type*} {P Q : ι → Smoothing k}
    (f : ∀ i j, μ i j → DottedCobordism (P i) (P j))
    (g : ∀ i j, μ i j → DottedCobordism (Q i) (Q j)) where
  /-- The cobordisms. -/
  hom : ∀ i, DottedCobordism (P i) (Q i)
  /-- Their inverses. -/
  inv : ∀ i, DottedCobordism (Q i) (P i)
  hom_inv : ∀ i, (hom i).comp (inv i) = DottedCobordism.id (P i)
  inv_hom : ∀ i, (inv i).comp (hom i) = DottedCobordism.id (Q i)
  natural : ∀ i j (u : μ i j), (hom i).comp (g i j u) = (f i j u).comp (hom j)

namespace DotIso

variable {ι : Type*} {μ : ι → ι → Type*} {P Q S : ι → Smoothing k}
  {f : ∀ i j, μ i j → DottedCobordism (P i) (P j)}
  {g : ∀ i j, μ i j → DottedCobordism (Q i) (Q j)}
  {e : ∀ i j, μ i j → DottedCobordism (S i) (S j)}

/-- The inverse family. -/
protected def symm (α : DotIso f g) : DotIso g f where
  hom := α.inv
  inv := α.hom
  hom_inv := α.inv_hom
  inv_hom := α.hom_inv
  natural i j u := by
    have h := congrArg (fun C => (α.inv i).comp (C.comp (α.inv j))) (α.natural i j u)
    simp only [← DottedCobordism.comp_assoc, α.inv_hom, DottedCobordism.id_comp] at h
    rw [h, DottedCobordism.comp_assoc _ (α.hom j), α.hom_inv, DottedCobordism.comp_id]

/-- The composite of two families. -/
protected def trans (α : DotIso f g) (β : DotIso g e) : DotIso f e where
  hom i := (α.hom i).comp (β.hom i)
  inv i := (β.inv i).comp (α.inv i)
  hom_inv i :=
    comp_inverse (α.hom_inv i) (β.hom_inv i)
  inv_hom i :=
    comp_inverse (β.inv_hom i) (α.inv_hom i)
  natural i j u :=
    comp_square (α.natural i j u) (β.natural i j u)

/-- A family read along a map of labels. -/
protected def pull (α : DotIso f g) {ι' : Type*} {μ' : ι' → ι' → Type*} (F : ι' → ι)
    (G : ∀ i j, μ' i j → μ (F i) (F j)) :
    DotIso (fun i j u => f (F i) (F j) (G i j u)) (fun i j u => g (F i) (F j) (G i j u)) where
  hom i := α.hom (F i)
  inv i := α.inv (F i)
  hom_inv i := α.hom_inv (F i)
  inv_hom i := α.inv_hom (F i)
  natural i j u := α.natural (F i) (F j) (G i j u)

end DotIso

/-- A square in every hole gives a square of the composed cobordisms. -/
theorem dotMap_square {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O₁ O₂ O₁' O₂' : ∀ i, Smoothing (ks i)}
    {A : ∀ i, DottedCobordism (O₁ i) (O₂ i)} {G : ∀ i, DottedCobordism (O₂ i) (O₂' i)}
    {F : ∀ i, DottedCobordism (O₁ i) (O₁' i)} {B : ∀ i, DottedCobordism (O₁' i) (O₂' i)}
    (h : ∀ i, (A i).comp (G i) = (F i).comp (B i)) :
    (D.dotMap A).comp (D.dotMap G) = (D.dotMap F).comp (D.dotMap B) :=
  (D.dotMap_comp hD A G).symm.trans ((congrArg D.dotMap (funext h)).trans (D.dotMap_comp hD F B))

/-- Inverses in every hole give an inverse of the composed cobordism. -/
theorem dotMap_inverse {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
    {A : ∀ i, DottedCobordism (O i) (O' i)} {B : ∀ i, DottedCobordism (O' i) (O i)}
    (h : ∀ i, (A i).comp (B i) = DottedCobordism.id (O i)) :
    (D.dotMap A).comp (D.dotMap B) = DottedCobordism.id (D.smoothing O) :=
  (D.dotMap_comp hD A B).symm.trans ((congrArg D.dotMap (funext h)).trans (D.dotMap_id hD))

/-- Two dotted cobordisms as the contents of the two holes of the stacking diagram. -/
def slotsCob {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
    (C : DottedCobordism X.smoothing X'.smoothing) (C' : DottedCobordism Y.smoothing Y'.smoothing) :
    ∀ i, DottedCobordism (stackSlots X Y i).smoothing (stackSlots X' Y' i).smoothing
  | ⟨0, _⟩ => C
  | ⟨1, _⟩ => C'

/-- Two dotted cobordisms stacked. -/
def stackDot {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
    (C : DottedCobordism X.smoothing X'.smoothing) (C' : DottedCobordism Y.smoothing Y'.smoothing) :
    DottedCobordism (stackObj X Y).smoothing (stackObj X' Y').smoothing :=
  (stackArcs a b c).dotMap (slotsCob C C')

/-- Product cobordisms stack to the product cobordism. -/
theorem stackDot_id (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    stackDot (DottedCobordism.id X.smoothing) (DottedCobordism.id Y.smoothing) =
      DottedCobordism.id (stackObj X Y).smoothing := by
  refine Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun i => ?_))
    ((stackArcs a b c).dotMap_id (isDrawable_stackArcs a b c))
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Stacked dotted cobordisms compose factor by factor. -/
theorem stackDot_comp {X X' X'' : ShiftedDotted R (b + c)} {Y Y' Y'' : ShiftedDotted R (a + b)}
    (C : DottedCobordism X.smoothing X'.smoothing) (C₁ : DottedCobordism X'.smoothing X''.smoothing)
    (C' : DottedCobordism Y.smoothing Y'.smoothing)
    (C₁' : DottedCobordism Y'.smoothing Y''.smoothing) :
    (stackDot C C').comp (stackDot C₁ C₁') = stackDot (C.comp C₁) (C'.comp C₁') := by
  refine ((stackArcs a b c).dotMap_comp (isDrawable_stackArcs a b c) _ _).symm.trans
    (congrArg (stackArcs a b c).dotMap (funext fun i => ?_))
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The stack of two classes of dotted cobordisms is the class of their stack. -/
theorem stackMap_hom_of_eq {X X' : ShiftedDotted R (b + c)} {Y Y' : ShiftedDotted R (a + b)}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {C : DottedCobordism X.smoothing X'.smoothing}
    {C' : DottedCobordism Y.smoothing Y'.smoothing} (hf : f.hom = Cob3Dotl.homMk R C)
    (hg : g.hom = Cob3Dotl.homMk R C') :
    (stackMap f g).hom = Cob3Dotl.homMk R (stackDot C C') := by
  refine Eq.trans (congrArg ((stackArcs a b c).dotlMap R (isDrawable_stackArcs a b c))
    (funext fun i => ?_)) ((stackArcs a b c).dotlMap_homMk R _ (slotsCob C C'))
  match i with
  | ⟨0, _⟩ => exact hf
  | ⟨1, _⟩ => exact hg

/-- A dotted cobordism between shifted smoothings with equally many points. -/
def castDot {p q : ℕ} (h : p = q) {X Y : ShiftedDotted R p}
    (C : DottedCobordism X.smoothing Y.smoothing) :
    DottedCobordism ((ShiftedDotted.castShift R h).obj X).smoothing
      ((ShiftedDotted.castShift R h).obj Y).smoothing := by
  subst h
  exact C

section Radial

/-- The renaming of the loops of a smoothing in the radial diagram. -/
def radialRen (O : Smoothing k) : DottedCobordism ((ArcDiagram.radial k).smoothing fun _ => O) O :=
  DottedCobordism.ofCobordism (Cobordism.ofIso (ArcDiagram.radialIso O))

/-- The inverse renaming. -/
def radialRenInv (O : Smoothing k) :
    DottedCobordism O ((ArcDiagram.radial k).smoothing fun _ => O) :=
  DottedCobordism.ofCobordism (Cobordism.ofIso (ArcDiagram.radialIso O).symm)

/-- The unit isomorphism of the radial diagram is the class of the renaming. -/
theorem radialObjIso_hom_hom {h : (ArcDiagram.radial k).IsDrawable} (X : ShiftedDotted R k) :
    (radialObjIso (h := h) X).hom.hom = Cob3Dotl.homMk R (radialRen X.smoothing) :=
  (show (radialObjIso (h := h) X).hom.hom = 𝟙 _ ≫ Cob3Dotl.homMk R (radialRen X.smoothing)
    from rfl).trans (Category.id_comp _)

/-- The renaming and its inverse. -/
theorem radialRen_inv (O : Smoothing k) :
    (radialRen O).comp (radialRenInv O) = DottedCobordism.id _ ∧
      (radialRenInv O).comp (radialRen O) = DottedCobordism.id _ :=
  ofIso_inverse _

/-- The renaming is natural. -/
theorem radialRen_natural {O O' : Smoothing k} (C : DottedCobordism O O') :
    (radialRen O).comp C = ((ArcDiagram.radial k).dotMap fun _ => C).comp (radialRen O') :=
  ArcDiagram.ofIso_radialIso_comp C

end Radial

section Compose

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι'] {ks' : ι' → ℕ}

/-- The comparison of a composite of operations with the operation of the composite diagram
comes from dotted cobordisms, natural before the local relations. -/
theorem exists_composeIso_lift (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (ArcDiagram.joinEnd e h x) = ArcDiagram.joinEnd e h ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops) :
    ∃ α : DotIso (ι := ∀ x : Σ i, κ i, ShiftedDotted R (ls x.1 x.2))
        (μ := fun O O' => ∀ x, DottedCobordism (O x).smoothing (O' x).smoothing)
        (P := fun O => D.smoothing fun i => (E i).smoothing fun j => (O ⟨i, j⟩).smoothing)
        (Q := fun O => T.smoothing fun c =>
          ((ShiftedDotted.castShift R (h c)).obj (O (e.symm c))).smoothing)
        (fun _ _ C => D.dotMap fun i => (E i).dotMap fun j => C ⟨i, j⟩)
        (fun _ _ C => T.dotMap fun c => castDot (h c) (C (e.symm c))),
      ∀ O, ((ArcDiagram.shiftedDotOpComposeIso R D hD E hE e h T hT hp hl).hom.app O).hom =
          Cob3Dotl.homMk R (α.hom O) ∧
        ((ArcDiagram.shiftedDotOpComposeIso R D hD E hE e h T hT hp hl).inv.app O).hom =
          Cob3Dotl.homMk R (α.inv O) := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  obtain rfl := ArcDiagram.eq_reindex_subst_of_joinEnd D E e T hp hl
  let n := fun O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2) =>
    ArcDiagram.nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
      (hD.subst hE).smoothing_pair O
  let r := fun O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2) =>
    (ArcDiagram.reindexIso e (D.subst E) O).symm
  refine ⟨{
    hom := fun O =>
      (DottedCobordism.ofCobordism (Cobordism.ofIso (n fun x => (O x).smoothing))).comp
      (DottedCobordism.ofCobordism (Cobordism.ofIso (r fun x => (O x).smoothing)))
    inv := fun O =>
      (DottedCobordism.ofCobordism (Cobordism.ofIso (r fun x => (O x).smoothing).symm)).comp
      (DottedCobordism.ofCobordism (Cobordism.ofIso (n fun x => (O x).smoothing).symm))
    hom_inv := fun O => comp_inverse (ofIso_inverse _).1 (ofIso_inverse _).1
    inv_hom := fun O => comp_inverse (ofIso_inverse _).2 (ofIso_inverse _).2
    natural := fun O O' C => ?_ }, fun O => ⟨?_, ?_⟩⟩
  · exact comp_square (ArcDiagram.ofIso_nestIso_comp D E hD hE C)
      (ArcDiagram.ofIso_reindexIso_symm_comp e (D.subst E) (hD.subst hE) C)
  · exact (Category.comp_id _).trans (Cob3Dotl.homMk_comp R _ _)
  · exact (Category.id_comp _).trans (Cob3Dotl.homMk_comp R _ _)

end Compose

section Assoc

variable (R a b c d)

/-- Three shifted smoothings one above the other, the upper one first. -/
abbrev StackTriple : Type 1 :=
  ShiftedDotted R (c + d) × ShiftedDotted R (b + c) × ShiftedDotted R (a + b)

variable {R a b c d}

/-- Three dotted cobordisms one above the other. -/
abbrev TripleDot (t t' : StackTriple R a b c d) : Type :=
  DottedCobordism t.1.smoothing t'.1.smoothing × DottedCobordism t.2.1.smoothing t'.2.1.smoothing ×
    DottedCobordism t.2.2.smoothing t'.2.2.smoothing

/-- Three dotted cobordisms as the contents of the holes of a triple stack. -/
def tripleDotSlots {t t' : StackTriple R a b c d} (u : TripleDot t t') :
    ∀ i, DottedCobordism (tripleSlots t.1 t.2.1 t.2.2 i).smoothing
      (tripleSlots t'.1 t'.2.1 t'.2.2 i).smoothing
  | ⟨0, _⟩ => u.1
  | ⟨1, _⟩ => u.2.1
  | ⟨2, _⟩ => u.2.2

/-- The contents of the holes of the order `X ⊗ (Y ⊗ Z)`. -/
abbrev lowerNestObjs (t : StackTriple R a b c d) :=
  (lowerFamily R a b c d).obj (tripleSlots t.1 t.2.1 t.2.2)

/-- The contents of the holes of the order `(X ⊗ Y) ⊗ Z`. -/
abbrev upperNestObjs (t : StackTriple R a b c d) :=
  (upperFamily R a b c d).obj (tripleSlots t.1 t.2.1 t.2.2)

/-- Three dotted cobordisms in the holes of the order `X ⊗ (Y ⊗ Z)`. -/
def lowerCobs {t t' : StackTriple R a b c d} (u : TripleDot t t') :
    ∀ x, DottedCobordism (lowerNestObjs t x).smoothing (lowerNestObjs t' x).smoothing
  | ⟨⟨0, _⟩, _⟩ => u.1
  | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => u.2.1
  | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => u.2.2

/-- Three dotted cobordisms in the holes of the order `(X ⊗ Y) ⊗ Z`. -/
def upperCobs {t t' : StackTriple R a b c d} (u : TripleDot t t') :
    ∀ x, DottedCobordism (upperNestObjs t x).smoothing (upperNestObjs t' x).smoothing
  | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => u.1
  | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => u.2.1
  | ⟨⟨1, _⟩, _⟩ => u.2.2

/-- The contents of the holes of the triple stack, renamed. -/
def lowerCast (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      ((ShiftedDotted.castShift R (lowerNestSizes_eq a b c d i)).obj
        (lowerNestObjs t (lowerNestSlots.symm i))).smoothing
      (tripleSlots t.1 t.2.1 t.2.2 i).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.1.smoothing
  | ⟨2, _⟩ => DottedCobordism.id t.2.2.smoothing

/-- The contents of the holes of the triple stack, renamed back. -/
def lowerCast' (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      (tripleSlots t.1 t.2.1 t.2.2 i).smoothing
      ((ShiftedDotted.castShift R (lowerNestSizes_eq a b c d i)).obj
        (lowerNestObjs t (lowerNestSlots.symm i))).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.1.smoothing
  | ⟨2, _⟩ => DottedCobordism.id t.2.2.smoothing

/-- The contents of the holes of the triple stack, renamed. -/
def upperCast (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      ((ShiftedDotted.castShift R (upperNestSizes_eq a b c d i)).obj
        (upperNestObjs t (upperNestSlots.symm i))).smoothing
      (tripleSlots t.1 t.2.1 t.2.2 i).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.1.smoothing
  | ⟨2, _⟩ => DottedCobordism.id t.2.2.smoothing

/-- The contents of the holes of the triple stack, renamed back. -/
def upperCast' (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      (tripleSlots t.1 t.2.1 t.2.2 i).smoothing
      ((ShiftedDotted.castShift R (upperNestSizes_eq a b c d i)).obj
        (upperNestObjs t (upperNestSlots.symm i))).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.1.smoothing
  | ⟨2, _⟩ => DottedCobordism.id t.2.2.smoothing

/-- The holes of the order `X ⊗ (Y ⊗ Z)` are those of the triple stack. -/
def lowerTripleDotIso :
    DotIso (ι := StackTriple R a b c d) (μ := TripleDot)
      (fun _ _ u => (tripleArcs a b c d).dotMap fun i => castDot (lowerNestSizes_eq a b c d i)
        (lowerCobs u (lowerNestSlots.symm i)))
      (fun _ _ u => (tripleArcs a b c d).dotMap (tripleDotSlots u)) :=
  { hom := fun t => (tripleArcs a b c d).dotMap (lowerCast t)
    inv := fun t => (tripleArcs a b c d).dotMap (lowerCast' t)
    hom_inv := fun _ => dotMap_inverse (tripleArcs a b c d)
      (isDrawable_tripleArcs a b c d) fun i => match i with
      | ⟨0, _⟩ => DottedCobordism.id_comp _
      | ⟨1, _⟩ => DottedCobordism.id_comp _
      | ⟨2, _⟩ => DottedCobordism.id_comp _
    inv_hom := fun _ => dotMap_inverse (tripleArcs a b c d)
      (isDrawable_tripleArcs a b c d) fun i => match i with
      | ⟨0, _⟩ => DottedCobordism.id_comp _
      | ⟨1, _⟩ => DottedCobordism.id_comp _
      | ⟨2, _⟩ => DottedCobordism.id_comp _
    natural := fun _ _ u => dotMap_square (tripleArcs a b c d)
      (isDrawable_tripleArcs a b c d) fun i => match i with
      | ⟨0, _⟩ => (DottedCobordism.id_comp u.1).trans (DottedCobordism.comp_id u.1).symm
      | ⟨1, _⟩ => (DottedCobordism.id_comp u.2.1).trans (DottedCobordism.comp_id u.2.1).symm
      | ⟨2, _⟩ => (DottedCobordism.id_comp u.2.2).trans (DottedCobordism.comp_id u.2.2).symm }

/-- The holes of the order `(X ⊗ Y) ⊗ Z` are those of the triple stack. -/
def upperTripleDotIso :
    DotIso (ι := StackTriple R a b c d) (μ := TripleDot)
      (fun _ _ u => (tripleArcs a b c d).dotMap fun i => castDot (upperNestSizes_eq a b c d i)
        (upperCobs u (upperNestSlots.symm i)))
      (fun _ _ u => (tripleArcs a b c d).dotMap (tripleDotSlots u)) :=
  { hom := fun t => (tripleArcs a b c d).dotMap (upperCast t)
    inv := fun t => (tripleArcs a b c d).dotMap (upperCast' t)
    hom_inv := fun _ => dotMap_inverse (tripleArcs a b c d)
      (isDrawable_tripleArcs a b c d) fun i => match i with
      | ⟨0, _⟩ => DottedCobordism.id_comp _
      | ⟨1, _⟩ => DottedCobordism.id_comp _
      | ⟨2, _⟩ => DottedCobordism.id_comp _
    inv_hom := fun _ => dotMap_inverse (tripleArcs a b c d)
      (isDrawable_tripleArcs a b c d) fun i => match i with
      | ⟨0, _⟩ => DottedCobordism.id_comp _
      | ⟨1, _⟩ => DottedCobordism.id_comp _
      | ⟨2, _⟩ => DottedCobordism.id_comp _
    natural := fun _ _ u => dotMap_square (tripleArcs a b c d)
      (isDrawable_tripleArcs a b c d) fun i => match i with
      | ⟨0, _⟩ => (DottedCobordism.id_comp u.1).trans (DottedCobordism.comp_id u.1).symm
      | ⟨1, _⟩ => (DottedCobordism.id_comp u.2.1).trans (DottedCobordism.comp_id u.2.1).symm
      | ⟨2, _⟩ => (DottedCobordism.id_comp u.2.2).trans (DottedCobordism.comp_id u.2.2).symm }

/-- The inner holes read as those of a stack. -/
def lowerInner (t : StackTriple R a b c d) : ∀ j, DottedCobordism
      (lowerNestObjs t ⟨1, j⟩).smoothing
      (stackSlots t.2.1 t.2.2 j).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.2.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.2.smoothing

/-- The inner holes read as those of a stack, backwards. -/
def lowerInner' (t : StackTriple R a b c d) : ∀ j, DottedCobordism
      (stackSlots t.2.1 t.2.2 j).smoothing
      (lowerNestObjs t ⟨1, j⟩).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.2.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.2.smoothing

/-- The holes of the order `X ⊗ (Y ⊗ Z)` read as those of that stack. -/
def lowerRadial (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      ((lowerNest a b c d i).smoothing fun j => (lowerNestObjs t ⟨i, j⟩).smoothing)
      (stackSlots t.1 (stackObj t.2.1 t.2.2) i).smoothing
  | ⟨0, _⟩ => radialRen t.1.smoothing
  | ⟨1, _⟩ => (stackArcs a b c).dotMap (lowerInner t)

/-- The holes of the order `X ⊗ (Y ⊗ Z)` read as those of that stack, backwards. -/
def lowerRadial' (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      (stackSlots t.1 (stackObj t.2.1 t.2.2) i).smoothing
      ((lowerNest a b c d i).smoothing fun j => (lowerNestObjs t ⟨i, j⟩).smoothing)
  | ⟨0, _⟩ => radialRenInv t.1.smoothing
  | ⟨1, _⟩ => (stackArcs a b c).dotMap (lowerInner' t)

/-- The order `X ⊗ (Y ⊗ Z)` read as that stack. -/
def lowerStackDotIso : DotIso (ι := StackTriple R a b c d) (μ := TripleDot)
    (fun _ _ u => (stackArcs a c d).dotMap fun i =>
      (lowerNest a b c d i).dotMap fun j => lowerCobs u ⟨i, j⟩)
    (fun _ _ u => stackDot u.1 (stackDot u.2.1 u.2.2)) where
  hom t := (stackArcs a c d).dotMap (lowerRadial t)
  inv t := (stackArcs a c d).dotMap (lowerRadial' t)
  hom_inv t := dotMap_inverse (stackArcs a c d) (isDrawable_stackArcs a c d)
      (A := lowerRadial t) (B := lowerRadial' t) fun i => match i with
        | ⟨0, _⟩ => (radialRen_inv t.1.smoothing).1
        | ⟨1, _⟩ => dotMap_inverse (stackArcs a b c) (isDrawable_stackArcs a b c)
          (A := lowerInner t) (B := lowerInner' t) fun j => match j with
          | ⟨0, _⟩ => DottedCobordism.id_comp _
          | ⟨1, _⟩ => DottedCobordism.id_comp _
  inv_hom t := dotMap_inverse (stackArcs a c d) (isDrawable_stackArcs a c d)
      (A := lowerRadial' t) (B := lowerRadial t) fun i => match i with
        | ⟨0, _⟩ => (radialRen_inv t.1.smoothing).2
        | ⟨1, _⟩ => dotMap_inverse (stackArcs a b c) (isDrawable_stackArcs a b c)
          (A := lowerInner' t) (B := lowerInner t) fun j => match j with
          | ⟨0, _⟩ => DottedCobordism.id_comp _
          | ⟨1, _⟩ => DottedCobordism.id_comp _
  natural t t' u := dotMap_square (stackArcs a c d) (isDrawable_stackArcs a c d)
      (A := lowerRadial t) (G := slotsCob u.1 (stackDot u.2.1 u.2.2))
      (F := fun i => (lowerNest a b c d i).dotMap fun j => lowerCobs u ⟨i, j⟩)
      (B := lowerRadial t') fun i => match i with
        | ⟨0, _⟩ => radialRen_natural u.1
        | ⟨1, _⟩ => dotMap_square (stackArcs a b c) (isDrawable_stackArcs a b c)
          (A := lowerInner t)
          (G := slotsCob u.2.1 u.2.2)
          (F := fun j => lowerCobs u ⟨(1 : Fin 2), j⟩)
          (B := lowerInner t')
          fun j => match j with
          | ⟨0, _⟩ => (DottedCobordism.id_comp u.2.1).trans (DottedCobordism.comp_id u.2.1).symm
          | ⟨1, _⟩ =>
            (DottedCobordism.id_comp u.2.2).trans (DottedCobordism.comp_id u.2.2).symm

/-- The inner holes read as those of a stack. -/
def upperInner (t : StackTriple R a b c d) : ∀ j, DottedCobordism
      (upperNestObjs t ⟨0, j⟩).smoothing
      (stackSlots t.1 t.2.1 j).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.1.smoothing

/-- The inner holes read as those of a stack, backwards. -/
def upperInner' (t : StackTriple R a b c d) : ∀ j, DottedCobordism
      (stackSlots t.1 t.2.1 j).smoothing
      (upperNestObjs t ⟨0, j⟩).smoothing
  | ⟨0, _⟩ => DottedCobordism.id t.1.smoothing
  | ⟨1, _⟩ => DottedCobordism.id t.2.1.smoothing

/-- The holes of the order `(X ⊗ Y) ⊗ Z` read as those of that stack. -/
def upperRadial (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      ((upperNest a b c d i).smoothing fun j => (upperNestObjs t ⟨i, j⟩).smoothing)
      (stackSlots (stackObj t.1 t.2.1) t.2.2 i).smoothing
  | ⟨0, _⟩ => (stackArcs b c d).dotMap (upperInner t)
  | ⟨1, _⟩ => radialRen t.2.2.smoothing

/-- The holes of the order `(X ⊗ Y) ⊗ Z` read as those of that stack, backwards. -/
def upperRadial' (t : StackTriple R a b c d) : ∀ i, DottedCobordism
      (stackSlots (stackObj t.1 t.2.1) t.2.2 i).smoothing
      ((upperNest a b c d i).smoothing fun j => (upperNestObjs t ⟨i, j⟩).smoothing)
  | ⟨0, _⟩ => (stackArcs b c d).dotMap (upperInner' t)
  | ⟨1, _⟩ => radialRenInv t.2.2.smoothing

/-- The order `(X ⊗ Y) ⊗ Z` read as that stack. -/
def upperStackDotIso : DotIso (ι := StackTriple R a b c d) (μ := TripleDot)
    (fun _ _ u => (stackArcs a b d).dotMap fun i =>
      (upperNest a b c d i).dotMap fun j => upperCobs u ⟨i, j⟩)
    (fun _ _ u => stackDot (stackDot u.1 u.2.1) u.2.2) where
  hom t := (stackArcs a b d).dotMap (upperRadial t)
  inv t := (stackArcs a b d).dotMap (upperRadial' t)
  hom_inv t := dotMap_inverse (stackArcs a b d) (isDrawable_stackArcs a b d)
      (A := upperRadial t) (B := upperRadial' t) fun i => match i with
        | ⟨0, _⟩ => dotMap_inverse (stackArcs b c d) (isDrawable_stackArcs b c d)
          (A := upperInner t) (B := upperInner' t) fun j => match j with
          | ⟨0, _⟩ => DottedCobordism.id_comp _
          | ⟨1, _⟩ => DottedCobordism.id_comp _
        | ⟨1, _⟩ => (radialRen_inv t.2.2.smoothing).1
  inv_hom t := dotMap_inverse (stackArcs a b d) (isDrawable_stackArcs a b d)
      (A := upperRadial' t) (B := upperRadial t) fun i => match i with
        | ⟨0, _⟩ => dotMap_inverse (stackArcs b c d) (isDrawable_stackArcs b c d)
          (A := upperInner' t) (B := upperInner t) fun j => match j with
          | ⟨0, _⟩ => DottedCobordism.id_comp _
          | ⟨1, _⟩ => DottedCobordism.id_comp _
        | ⟨1, _⟩ => (radialRen_inv t.2.2.smoothing).2
  natural t t' u := dotMap_square (stackArcs a b d) (isDrawable_stackArcs a b d)
      (A := upperRadial t) (G := slotsCob (stackDot u.1 u.2.1) u.2.2)
      (F := fun i => (upperNest a b c d i).dotMap fun j => upperCobs u ⟨i, j⟩)
      (B := upperRadial t') fun i => match i with
        | ⟨0, _⟩ => dotMap_square (stackArcs b c d) (isDrawable_stackArcs b c d)
          (A := upperInner t)
          (G := slotsCob u.1 u.2.1)
          (F := fun j => upperCobs u ⟨(0 : Fin 2), j⟩)
          (B := upperInner t')
          fun j => match j with
          | ⟨0, _⟩ => (DottedCobordism.id_comp u.1).trans (DottedCobordism.comp_id u.1).symm
          | ⟨1, _⟩ =>
            (DottedCobordism.id_comp u.2.1).trans (DottedCobordism.comp_id u.2.1).symm
        | ⟨1, _⟩ => radialRen_natural u.2.2

/-- The comparison of the order with the stack, as a class of dotted cobordisms. -/
theorem lowerNestObjIso_inv_hom (t : StackTriple R a b c d) :
    (lowerNestObjIso t.1 t.2.1 t.2.2).inv.hom =
      Cob3Dotl.homMk R (lowerStackDotIso.inv t) := by
  refine Eq.trans (congrArg ((stackArcs a c d).dotlMap R (isDrawable_stackArcs a c d))
    (funext fun i => ?_)) ((stackArcs a c d).dotlMap_homMk R _ (lowerRadial' t))
  match i with
  | ⟨0, _⟩ => exact Category.comp_id _
  | ⟨1, _⟩ => 
    refine Eq.trans (congrArg ((stackArcs a b c).dotlMap R (isDrawable_stackArcs a b c))
      (funext fun j => ?_)) ((stackArcs a b c).dotlMap_homMk R _ (lowerInner' t))
    match j with
    | ⟨0, _⟩ => exact (Cob3Dotl.homMk_id R _).symm
    | ⟨1, _⟩ => exact (Cob3Dotl.homMk_id R _).symm

/-- The comparison of the order with the stack, as a class of dotted cobordisms. -/
theorem upperNestObjIso_hom_hom (t : StackTriple R a b c d) :
    (upperNestObjIso t.1 t.2.1 t.2.2).hom.hom =
      Cob3Dotl.homMk R (upperStackDotIso.hom t) := by
  refine Eq.trans (congrArg ((stackArcs a b d).dotlMap R (isDrawable_stackArcs a b d))
    (funext fun i => ?_)) ((stackArcs a b d).dotlMap_homMk R _ (upperRadial t))
  match i with
  | ⟨0, _⟩ => 
    refine Eq.trans (congrArg ((stackArcs b c d).dotlMap R (isDrawable_stackArcs b c d))
      (funext fun j => ?_)) ((stackArcs b c d).dotlMap_homMk R _ (upperInner t))
    match j with
    | ⟨0, _⟩ => exact (Cob3Dotl.homMk_id R _).symm
    | ⟨1, _⟩ => exact (Cob3Dotl.homMk_id R _).symm
  | ⟨1, _⟩ => exact radialObjIso_hom_hom _

/-- The holes of the triple stack, renamed, as a class of dotted cobordisms. -/
theorem lowerCast_hom_eq (t : StackTriple R a b c d) :
    (((tripleArcs a b c d).shiftedDotOp (R := R) (isDrawable_tripleArcs a b c d)).map
      (X := fun i => (ShiftedDotted.castShift R (lowerNestSizes_eq a b c d i)).obj
        (lowerNestObjs t (lowerNestSlots.symm i)))
      (Y := fun i => tripleSlots t.1 t.2.1 t.2.2 i)
      fun i => match i with
        | ⟨0, _⟩ => 𝟙 t.1
        | ⟨1, _⟩ => 𝟙 t.2.1
        | ⟨2, _⟩ => 𝟙 t.2.2).hom =
      Cob3Dotl.homMk R ((tripleArcs a b c d).dotMap (lowerCast t)) := by
  refine Eq.trans (congrArg ((tripleArcs a b c d).dotlMap R (isDrawable_tripleArcs a b c d))
    (funext fun i => ?_)) ((tripleArcs a b c d).dotlMap_homMk R _ (lowerCast t))
  match i with
  | ⟨0, _⟩ => exact (Cob3Dotl.homMk_id R _).symm
  | ⟨1, _⟩ => exact (Cob3Dotl.homMk_id R _).symm
  | ⟨2, _⟩ => exact (Cob3Dotl.homMk_id R _).symm

/-- The holes of the triple stack, renamed, as a class of dotted cobordisms. -/
theorem upperCastBack_hom_eq (t : StackTriple R a b c d) :
    (((tripleArcs a b c d).shiftedDotOp (R := R) (isDrawable_tripleArcs a b c d)).map
      (X := fun i => tripleSlots t.1 t.2.1 t.2.2 i)
      (Y := fun i => (ShiftedDotted.castShift R (upperNestSizes_eq a b c d i)).obj
        (upperNestObjs t (upperNestSlots.symm i)))
      fun i => match i with
        | ⟨0, _⟩ => 𝟙 t.1
        | ⟨1, _⟩ => 𝟙 t.2.1
        | ⟨2, _⟩ => 𝟙 t.2.2).hom =
      Cob3Dotl.homMk R ((tripleArcs a b c d).dotMap (upperCast' t)) := by
  refine Eq.trans (congrArg ((tripleArcs a b c d).dotlMap R (isDrawable_tripleArcs a b c d))
    (funext fun i => ?_)) ((tripleArcs a b c d).dotlMap_homMk R _ (upperCast' t))
  match i with
  | ⟨0, _⟩ => exact (Cob3Dotl.homMk_id R _).symm
  | ⟨1, _⟩ => exact (Cob3Dotl.homMk_id R _).symm
  | ⟨2, _⟩ => exact (Cob3Dotl.homMk_id R _).symm

/-- Composites of classes of dotted cobordisms. -/
theorem hom_comp_eq {P Q S : ShiftedDotted R k} {f : P ⟶ Q} {g : Q ⟶ S}
    {C : DottedCobordism P.smoothing Q.smoothing} {C' : DottedCobordism Q.smoothing S.smoothing}
    (hf : f.hom = Cob3Dotl.homMk R C) (hg : g.hom = Cob3Dotl.homMk R C') :
    (f ≫ g).hom = Cob3Dotl.homMk R (C.comp C') :=
  (congrArg₂ (fun x y => x ≫ y) hf hg).trans (Cob3Dotl.homMk_comp R C C')

/-- The order `X ⊗ (Y ⊗ Z)` compared with the triple stack, as dotted cobordisms. -/
theorem lowerNestOpIso_hom_eq (t : StackTriple R a b c d)
    {C : DottedCobordism ((stackArcs a c d).smoothing fun i => (lowerNest a b c d i).smoothing
      fun j => (lowerNestObjs t ⟨i, j⟩).smoothing) _}
    (hC : ((ArcDiagram.shiftedDotOpComposeIso R (stackArcs a c d) (isDrawable_stackArcs a c d)
      (lowerNest a b c d) (isDrawable_lowerNest a b c d) lowerNestSlots (lowerNestSizes_eq a b c d)
      (tripleArcs a b c d) (isDrawable_tripleArcs a b c d) (tripleArcs_pair_lower a b c d)
      (tripleArcs_loops_lower a b c d)).hom.app (lowerNestObjs t)).hom = Cob3Dotl.homMk R C) :
    ((lowerNestOpIso R a b c d).hom.app (tripleSlots t.1 t.2.1 t.2.2)).hom = Cob3Dotl.homMk R
      (C.comp ((tripleArcs a b c d).dotMap (lowerCast t))) := by
  refine hom_comp_eq hC ?_
  refine Eq.trans ?_ (lowerCast_hom_eq t)
  refine Eq.trans (congrArg InducedWideCategory.Hom.hom
    ((Category.id_comp _).trans (Category.comp_id _))) ?_
  refine congrArg (fun ψ => (((tripleArcs a b c d).shiftedDotOp
    (isDrawable_tripleArcs a b c d)).map ψ).hom) (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- The order `(X ⊗ Y) ⊗ Z` compared with the triple stack, as dotted cobordisms. -/
theorem upperNestOpIso_inv_eq (t : StackTriple R a b c d)
    {C : DottedCobordism _ ((stackArcs a b d).smoothing fun i => (upperNest a b c d i).smoothing
      fun j => (upperNestObjs t ⟨i, j⟩).smoothing)}
    (hC : ((ArcDiagram.shiftedDotOpComposeIso R (stackArcs a b d) (isDrawable_stackArcs a b d)
      (upperNest a b c d) (isDrawable_upperNest a b c d) upperNestSlots (upperNestSizes_eq a b c d)
      (tripleArcs a b c d) (isDrawable_tripleArcs a b c d) (tripleArcs_pair_upper a b c d)
      (tripleArcs_loops_upper a b c d)).inv.app (upperNestObjs t)).hom = Cob3Dotl.homMk R C) :
    ((upperNestOpIso R a b c d).inv.app (tripleSlots t.1 t.2.1 t.2.2)).hom = Cob3Dotl.homMk R
      (((tripleArcs a b c d).dotMap (upperCast' t)).comp C) := by
  refine hom_comp_eq ?_ hC
  refine Eq.trans ?_ (upperCastBack_hom_eq t)
  change ((𝟙 _ ≫ ((tripleArcs a b c d).shiftedDotOp (isDrawable_tripleArcs a b c d)).map _) ≫
    𝟙 _).hom = _
  rw [Category.id_comp, Category.comp_id]
  refine congrArg (fun ψ => (((tripleArcs a b c d).shiftedDotOp
    (isDrawable_tripleArcs a b c d)).map ψ).hom) (funext fun i => ?_)
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl


/-- **The associator of stacking is a natural family of dotted cobordisms**: on every three
shifted smoothings it is the class of an invertible one, and these intertwine the two ways of
stacking three dotted cobordisms. -/
theorem exists_stackAssoc_lift :
    ∃ α : DotIso (ι := StackTriple R a b c d) (μ := TripleDot)
        (fun _ _ u => stackDot u.1 (stackDot u.2.1 u.2.2))
        (fun _ _ u => stackDot (stackDot u.1 u.2.1) u.2.2),
      ∀ t : StackTriple R a b c d,
        (stackAssoc t.1 t.2.1 t.2.2).hom.hom = Cob3Dotl.homMk R (α.hom t) := by
  obtain ⟨αL, hαL⟩ := exists_composeIso_lift (R := R) (stackArcs a c d) (isDrawable_stackArcs a c d)
    (lowerNest a b c d) (isDrawable_lowerNest a b c d) lowerNestSlots (lowerNestSizes_eq a b c d)
    (tripleArcs a b c d) (isDrawable_tripleArcs a b c d) (tripleArcs_pair_lower a b c d)
    (tripleArcs_loops_lower a b c d)
  obtain ⟨αU, hαU⟩ := exists_composeIso_lift (R := R) (stackArcs a b d) (isDrawable_stackArcs a b d)
    (upperNest a b c d) (isDrawable_upperNest a b c d) upperNestSlots (upperNestSizes_eq a b c d)
    (tripleArcs a b c d) (isDrawable_tripleArcs a b c d) (tripleArcs_pair_upper a b c d)
    (tripleArcs_loops_upper a b c d)
  refine ⟨lowerStackDotIso.symm.trans
    (((DotIso.trans (αL.pull lowerNestObjs fun _ _ u => lowerCobs u) lowerTripleDotIso).trans
      (upperTripleDotIso.symm.trans (αU.pull upperNestObjs fun _ _ u => upperCobs u).symm)).trans
      upperStackDotIso), fun t => ?_⟩
  have h := hom_comp_eq (lowerNestObjIso_inv_hom t) (hom_comp_eq (hom_comp_eq
    (lowerNestOpIso_hom_eq t (hαL _).1) (upperNestOpIso_inv_eq t (hαU _).2))
    (upperNestObjIso_hom_hom t))
  simp only [DotIso.trans, DotIso.symm, DotIso.pull, lowerTripleDotIso, upperTripleDotIso]
  exact h

end Assoc

end FoamCat

end
