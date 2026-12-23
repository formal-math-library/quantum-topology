/-
Dicategory objects with 1-morphisms composed in the other order.
-/
import Canon.Lemmas.FurtherNotions.DicategoryAssociator
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.TwoUnitorNaturality
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.UnitSystem

/-!
# Reversed composition in a dicategory object

The 1-cells of a dicategory object can be taken as 1-morphisms from their targets to their sources,
and composed in the other order. Then the inverses of the associators of 1-cells move the brackets
of a threefold composite to the right, the two unitors change their roles, and all axioms of a
tricategory hold.

## Main definitions

* `FurtherNotions.ReversedComposition.comp C`: the composition.
* `FurtherNotions.ReversedComposition.associatorCompanions C`: the associator, with its pentagonator.
* `FurtherNotions.ReversedComposition.unitCores C`: the 2-unitors.

## Main results

* `FurtherNotions.ReversedComposition.leftIso_naturality`,
  `FurtherNotions.ReversedComposition.middleIso_naturality`,
  `FurtherNotions.ReversedComposition.rightIso_naturality`: the 2-unitors are modifications.
-/

universe t s w v u v' u'

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions
open CategoryTheory.Bicategory hiding pasteNat idNat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherNotions.ReversedComposition

/-! ### Inverse squares -/

section Inverse

variable {B : Type u} [Bicategory.{w, v} B]

/-- The law of a modification for inverse squares. -/
theorem commutes_inverse {x x' y y' z z' : B} {f : x ⟶ y} {g : x' ⟶ y'} {h : z ⟶ z'} {k : x ⟶ z}
    {k' : y ⟶ z'} {l : x' ⟶ z} {l' : y' ⟶ z'} {p : x ⟶ x'} {q : y ⟶ y'} {p' : x' ⟶ x} {q' : y' ⟶ y}
    {c : f ≫ q ≅ p ≫ g} {c' : g ≫ q' ≅ p' ≫ f} {e : g ≫ l' ≅ l ≫ h} {n : f ≫ k' ≅ k ≫ h}
    {i : k ≅ p ≫ l} {j : k' ≅ q ≫ l'} {i' : l ≅ p' ≫ k} {j' : l' ≅ q' ≫ k'} {η : p' ≫ p ≅ 𝟙 x'}
    {θ : q' ≫ q ≅ 𝟙 y'} (hi : i'.hom ≫ p' ◁ i.hom = 𝟙 _ ⊗≫ η.inv ▷ l ⊗≫ 𝟙 _)
    (hj : j'.hom ≫ q' ◁ j.hom = 𝟙 _ ⊗≫ θ.inv ▷ l' ⊗≫ 𝟙 _)
    (hc : g ◁ θ.hom ≫ (idNat g).hom = (pasteNat c' c).hom ≫ η.hom ▷ g)
    (hn : Commutes n (pasteNat c e) i j) : Commutes e (pasteNat c' n) i' j' := by
  have hc' : (pasteNat c' c).hom = g ◁ θ.hom ≫ (idNat g).hom ≫ η.inv ▷ g := by
    rw [← Category.assoc, hc, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  unfold Commutes at *
  rw [← cancel_mono ((p' ◁ i.hom) ▷ h)]
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hn hc' ⊢
  calc
    _ = 𝟙 _ ⊗≫ g ◁ j'.hom ⊗≫ c'.hom ▷ k' ⊗≫ p' ◁ (n.hom ≫ i.hom ▷ h) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ j'.hom ⊗≫ (c'.hom ▷ k' ≫ (p' ≫ f) ◁ j.hom) ⊗≫ p' ◁ c.hom ▷ l' ⊗≫
          p' ◁ p ◁ e.hom ⊗≫ 𝟙 _ := by
        rw [← hn]
        bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (j'.hom ≫ q' ◁ j.hom) ⊗≫ ((α_ g q' q).inv ≫ c'.hom ▷ q ≫ (α_ p' f q).hom ≫
          p' ◁ c.hom ≫ (α_ p' p g).inv) ▷ l' ⊗≫ (p' ≫ p) ◁ e.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ g ◁ (θ.inv ≫ θ.hom) ▷ l' ⊗≫ (η.inv ▷ (g ≫ l') ≫ (p' ≫ p) ◁ e.hom) ⊗≫ 𝟙 _ := by
        rw [hj, hc']
        bicategory
    _ = e.hom ≫ (𝟙 _ ⊗≫ η.inv ▷ l ⊗≫ 𝟙 _) ▷ h := by
        rw [← whisker_exchange, θ.inv_hom_id]
        bicategory
    _ = _ := by
        rw [← hi]
        simp

variable {K : Companions.{t, s} B} {a a' b b' c : B}

/-- The squares of two inverse cores cancel. -/
theorem cell_inverse {f : a ⟶ b} {g : a' ⟶ b'} {φ : K.Tight a a'} {ψ : K.Tight b b'}
    {φ' : K.Tight a' a} {ψ' : K.Tight b' b} {m : K.Core f g} {m' : K.Core g f}
    (hm : K.IsOver φ ψ m) (hm' : K.IsOver φ' ψ' m') (hφ : K.trans φ' φ = K.refl a')
    (hψ : K.trans ψ' ψ = K.refl b') (h : K.transCore m' m = K.idCore g) :
    g ◁ (K.cancelIso hψ).hom ≫ (idNat g).hom =
      (pasteNat (K.cell φ' ψ' m' hm') (K.cell φ ψ m hm)).hom ≫ (K.cancelIso hφ).hom ▷ g :=
  (((K.isSquare_cell hm').paste (K.isSquare_cell hm)).congr h).modification (K.isSquare_idNat g)
    (K.cancelIso hφ).hom (K.cancelIso hψ).hom

/-- The isomorphisms of two inverse cores whose right sides are identities cancel. -/
theorem sideIso_inverse {k : a ⟶ c} {l : a' ⟶ c} {φ : K.Tight a a'} {φ' : K.Tight a' a}
    {p : K.Core k l} {p' : K.Core l k} (hp : K.IsOver φ (K.refl c) p)
    (hp' : K.IsOver φ' (K.refl c) p') (hφ : K.trans φ' φ = K.refl a')
    (h : K.transCore p' p = K.idCore l) :
    (K.sideIso hp').hom ≫ K.companion φ' ◁ (K.sideIso hp).hom =
      𝟙 _ ⊗≫ (K.cancelIso hφ).inv ▷ l ⊗≫ 𝟙 _ := by
  have e := (((Companions.isSquare_sideIso hp').paste (Companions.isSquare_sideIso hp)).congr
    h).modification (K.isSquare_idNat l) (K.cancelIso hφ).hom (λ_ (𝟙 c)).hom
  simp only [Bicategory.pasteNat, Bicategory.idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at e
  calc
    _ = 𝟙 _ ⊗≫ (K.sideIso hp').hom ⊗≫ K.companion φ' ◁ (K.sideIso hp).hom ⊗≫
          ((K.cancelIso hφ).hom ≫ (K.cancelIso hφ).inv) ▷ l ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (((α_ l (𝟙 c) (𝟙 c)).inv ≫ ((ρ_ l).hom ≫ (K.sideIso hp').hom) ▷ 𝟙 c ≫
          (α_ (K.companion φ') k (𝟙 c)).hom ≫ K.companion φ' ◁ ((ρ_ k).hom ≫ (K.sideIso hp).hom) ≫
            (α_ (K.companion φ') (K.companion φ) l).inv) ≫ (K.cancelIso hφ).hom ▷ l) ⊗≫
          (K.cancelIso hφ).inv ▷ l ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← e]
        bicategory

end Inverse

/-! ### Pseudofunctors of two variables -/

section Exchange

variable {A B E : Type u} [Bicategory.{w, v} A] [Bicategory.{w, v} B] [Bicategory.{w, v} E]

/-- A pseudofunctor of two variables, with the variables exchanged. -/
def exchange (T : A × B ⥤ᵖ E) : B × A ⥤ᵖ E where
  obj X := T.obj (X.2, X.1)
  map f := T.map (f.2 ×ₘ f.1)
  map₂ η := T.map₂ (η.2 ×ₘ η.1)
  map₂_id f := T.map₂_id (f.2 ×ₘ f.1)
  map₂_comp {_ _ f g h} η θ := T.map₂_comp (f := f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1)
    (h := h.2 ×ₘ h.1) (η.2 ×ₘ η.1) (θ.2 ×ₘ θ.1)
  mapId X := T.mapId (X.2, X.1)
  mapComp f g := T.mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1)
  map₂_whisker_left f g h η := T.map₂_whisker_left (f.2 ×ₘ f.1) (g := g.2 ×ₘ g.1)
    (h := h.2 ×ₘ h.1) (η.2 ×ₘ η.1)
  map₂_whisker_right {_ _ _ f g} η h := T.map₂_whisker_right (f := f.2 ×ₘ f.1)
    (g := g.2 ×ₘ g.1) (η.2 ×ₘ η.1) (h.2 ×ₘ h.1)
  map₂_associator f g h := T.map₂_associator (f.2 ×ₘ f.1) (g.2 ×ₘ g.1) (h.2 ×ₘ h.1)
  map₂_left_unitor f := T.map₂_left_unitor (f.2 ×ₘ f.1)
  map₂_right_unitor f := T.map₂_right_unitor (f.2 ×ₘ f.1)

variable {K₁ : Companions.{t, s} A} {K₂ : Companions.{t, s} B} {K₃ : Companions.{t, s} E}

/-- It is compatible with the companion systems, in the other order. -/
instance (T : A × B ⥤ᵖ E) [P : BifunctorCompanions K₁ K₂ K₃ T] :
    BifunctorCompanions K₂ K₁ K₃ (exchange T) where
  tight φ ψ := P.tight ψ φ
  tight_refl a b := P.tight_refl b a
  tight_trans φ φ' ψ ψ' := P.tight_trans ψ ψ' φ φ'
  iso φ ψ := P.iso ψ φ
  iso_id a b := P.iso_id b a
  iso_comp φ φ' ψ ψ' := P.iso_comp ψ ψ' φ φ'
  core p q := P.core q p
  isOver_core hp hq := P.isOver_core hq hp
  cell_core hp hq := P.cell_core hq hp

end Exchange

open FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory DicategoryAssociator

variable {K : ConcreteTwoCategory.{u', v'}}

/-! ### Inverse isomorphisms of 1-cells and of 2-cells -/

section Cells

variable {C : Dicategory K} {a b c : ZeroCell C} {D E D' E' D'' E'' D₃ E₃ : HomBicategory C a b}
  {F H F' H' : HomBicategory C b c} {f : D ⟶ E} {g : D' ⟶ E'} {h : D'' ⟶ E''} {k : D₃ ⟶ E₃}

/-- The inverse of an isomorphism of 1-cells over identities. -/
def tightInv (φ : Tight D E) : Tight E D :=
  ⟨φ.1.symm, φ.2.1.mapIsoInv, φ.2.2.mapIsoInv⟩

/-- It is an inverse. -/
theorem tightInv_trans (φ : Tight D E) : (tightInv φ).trans φ = Tight.refl E :=
  Subtype.ext (Iso.ext φ.1.inv_hom_id)

/-- The inverse of an isomorphism of 2-cells. -/
def coreInv : Core f g → Core g f :=
  Option.map Iso.symm

/-- It is an inverse. -/
theorem coreInv_trans (p : f.1 ≅ g.1) :
    Core.trans (f := g) (g := f) (h := g) (some p.symm) (some p) = some (Iso.refl g.1) :=
  congrArg some (Iso.ext p.inv_hom_id)

/-- The inverse of a composite. -/
theorem coreInv_comp (p : Core f g) (q : Core g h) :
    coreInv (p.trans q) = (coreInv q).trans (coreInv p) := by
  rcases p with _ | p <;> rcases q with _ | q <;> rfl

/-- Composition of isomorphisms of 2-cells is associative. -/
theorem core_assoc (p : Core f g) (q : Core g h) (r : Core h k) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  rcases p with _ | p <;> rcases q with _ | q <;> rcases r with _ | r
  all_goals first | rfl | exact congrArg some (Iso.ext (Category.assoc _ _ _))

/-- Two isomorphisms of 2-cells with a common end have inverses with a common end. -/
theorem isEqUpTo_inv {h h' k k' : C.C₂.carrier} {p : h ≅ h'} {q : k ≅ k'}
    (w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p.hom))
      (C.s₀.toFunctor.map (C.s₁.toFunctor.map q.hom))) :
    IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p.inv))
      (C.s₀.toFunctor.map (C.s₁.toFunctor.map q.inv)) :=
  IsEqUpTo.isoInv (i := C.t₀.toFunctor.mapIso (C.t₁.toFunctor.mapIso p))
    (j := C.s₀.toFunctor.mapIso (C.s₁.toFunctor.mapIso q)) w

/-- The inverse of two isomorphisms of 2-cells side by side. -/
theorem coreInv_beside {g : F ⟶ H} {f' : D' ⟶ E'} {g' : F' ⟶ H'} (p : Core f f') (q : Core g g') :
    coreInv (p.beside q) = (coreInv p).beside (coreInv q) := by
  rcases p with _ | p <;> rcases q with _ | q
  · rfl
  · rfl
  · rfl
  · by_cases w : IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p.hom))
        (C.s₀.toFunctor.map (C.s₁.toFunctor.map q.hom))
    · exact (congrArg coreInv (Core.beside_some p q w)).trans
        ((congrArg some (Iso.ext (Category.assoc _ _ _))).trans
          (Core.beside_some p.symm q.symm (isEqUpTo_inv w)).symm)
    · have e : Core.beside (some p.symm) (some q.symm) = none :=
        dif_neg fun h => w (isEqUpTo_inv (p := p.symm) (q := q.symm) h)
      exact (congrArg coreInv (dif_neg w)).trans e.symm

section

variable {A A' B B' G G' J J' L L' M M' : HomBicategory C a b} {p : A ⟶ A'} {q : B ⟶ B'}
  {r : G ⟶ G'} {s : J ⟶ J'} {t : L ⟶ L'} {k : M ⟶ M'} {x : Core p q} {y : Core q r} {z : Core r s}
  {x' : Core q p} {z' : Core s r}

/-- The inverse of a pentagon. -/
theorem coreInv_pentagon {u : Core p t} {v : Core t s} (hx : coreInv x = x') (hz : coreInv z = z')
    (h : x.trans (y.trans z) = u.trans v) :
    z'.trans ((coreInv y).trans x') = (coreInv v).trans (coreInv u) := by
  rw [← hx, ← hz, ← core_assoc, ← coreInv_comp, ← coreInv_comp, h, coreInv_comp]

/-- The inverse of a unit axiom. -/
theorem coreInv_prism {u : Core p t} {v : Core t k} {w : Core k s} {v' : Core k t}
    (hx : coreInv x = x') (hz : coreInv z = z') (hv : coreInv v = v')
    (h : x.trans (y.trans z) = u.trans (v.trans w)) :
    z'.trans ((coreInv y).trans x') = (coreInv w).trans (v'.trans (coreInv u)) := by
  rw [← hx, ← hz, ← hv, ← core_assoc, ← coreInv_comp, ← coreInv_comp, h, coreInv_comp,
    coreInv_comp, core_assoc]

end

/-- The inverse of an isomorphism of 2-cells is over the inverses of isomorphisms of 1-cells. -/
theorem isOver_inv {φ : Tight D D'} {ψ : Tight E E'} {m : f.1 ≅ g.1}
    (hm : IsOver φ.1.hom ψ.1.hom m.hom) :
    IsOver (tightInv φ).1.hom (tightInv ψ).1.hom m.symm.hom :=
  hm.inv

/-- The law of a modification for the inverses of isomorphisms of 2-cells. -/
theorem commutes_symm {X X' Y Y' Z Z' : HomBicategory C a b} {f : X ⟶ Y} {g : X' ⟶ Y'} {h : Z ⟶ Z'}
    {k : X ⟶ Z} {k' : Y ⟶ Z'} {l : X' ⟶ Z} {l' : Y' ⟶ Z'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {m : f.1 ≅ g.1} {p : k.1 ≅ l.1} {q : k'.1 ≅ l'.1} {e : g ≫ l' ≅ l ≫ h} {n : f ≫ k' ≅ k ≫ h}
    (hm : IsOver φ.1.hom ψ.1.hom m.hom) (hp : IsOver φ.1.hom (Tight.refl Z).1.hom p.hom)
    (hq : IsOver ψ.1.hom (Tight.refl Z').1.hom q.hom)
    (hn : Commutes n (pasteNat (companionCell φ ψ m hm) e)
      ((companions C a b).sideIso (φ := φ) (p := some p) ⟨rfl, hp⟩)
      ((companions C a b).sideIso (φ := ψ) (p := some q) ⟨rfl, hq⟩)) :
    Commutes e (pasteNat (companionCell (tightInv φ) (tightInv ψ) m.symm (isOver_inv hm)) n)
      ((companions C a b).sideIso (φ := tightInv φ) (p := some p.symm) ⟨rfl, isOver_inv hp⟩)
      ((companions C a b).sideIso (φ := tightInv ψ) (p := some q.symm) ⟨rfl, isOver_inv hq⟩) :=
  commutes_inverse
    (sideIso_inverse (K := companions C a b) (φ := φ) (φ' := tightInv φ) (p := some p)
      (p' := some p.symm) ⟨rfl, hp⟩ ⟨rfl, isOver_inv hp⟩ (tightInv_trans φ) (coreInv_trans p))
    (sideIso_inverse (K := companions C a b) (φ := ψ) (φ' := tightInv ψ) (p := some q)
      (p' := some q.symm) ⟨rfl, hq⟩ ⟨rfl, isOver_inv hq⟩ (tightInv_trans ψ) (coreInv_trans q))
    (cell_inverse (K := companions C a b) (φ := φ) (ψ := ψ) (φ' := tightInv φ) (ψ' := tightInv ψ)
      (m := some m) (m' := some m.symm) ⟨rfl, hm⟩ ⟨rfl, isOver_inv hm⟩ (tightInv_trans φ)
      (tightInv_trans ψ) (coreInv_trans m)) hn

end Cells

/-! ### The associator -/

variable (C : Dicategory K)

/-- Composition in the other order. -/
abbrev comp (a b c : ZeroCell C) :
    HomBicategory C b a × HomBicategory C c b ⥤ᵖ HomBicategory C c a :=
  exchange (composition C c b a)

/-- The squares of the associator. -/
def assocNatural (a b c d : ZeroCell C) : (companions C d a).Natural
    (assocSource (Hom := fun a b => HomBicategory C b a) (comp C) a b c d)
    (assocTarget (Hom := fun a b => HomBicategory C b a) (comp C) a b c d) where
  app X := inverseTight X.2 X.1.2 X.1.1
  core f := some (assocCell f.2 f.1.2 f.1.1).symm
  isOver f := ⟨rfl, isOver_assocCell_symm f.2 f.1.2 f.1.1⟩
  naturality₂ x := backSquare_naturality x.2 x.1.2 x.1.1
  naturality_id X := by
    have h := backSquare_id X.2 X.1.2 X.1.1
    rw [assocTarget_mapId] at h
    exact (congrArg (_ ≫ _ ◁ ·) (assocTarget_mapId (Hom := fun a b => HomBicategory C b a) (comp C)
      X.1.1 X.1.2 X.2)).trans h
  naturality_comp f g := by
    have h := backSquare_comp f.2 g.2 f.1.2 g.1.2 f.1.1 g.1.1
    rw [assocTarget_mapComp] at h
    exact (congrArg (_ ≫ _ ◁ ·) (assocTarget_mapComp (Hom := fun a b => HomBicategory C b a)
      (comp C) f.1.1 g.1.1 f.1.2 g.1.2 f.2 g.2)).trans h

/-- A square with two inverse sides. -/
theorem comm_inverse {A : Type*} [Category A] {x y z w : A} (i : x ≅ y) (j : z ≅ w) {f : x ⟶ z}
    {g : y ⟶ w} (h : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv = i.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The data of the associator. -/
def associatorCompanions : AssociatorCompanions (Hom := fun a b => HomBicategory C b a)
    (fun a b => companions C b a) (comp C) where
  assoc := assocNatural C
  exists_equivalence X := exists_equivalence_of_isIso (inverseTight X.2 X.1.2 X.1.1).companion
  assoc_canonical φ ψ χ := isCanonical_companionCell (mf := _) (mg := _) rfl _
    (comm_inverse (C.id₂.toFunctor.mapIso (assocTight _ _ _).1) (assocCell _ _ _)
      (markedArrow_comp_assocCell ((companions C _ _).companion χ) ((companions C _ _).companion ψ)
        ((companions C _ _).companion φ)))
  pentagon_app A B D E := (Tight.trans_assoc _ _ _).symm.trans
    (congrArg tightInv (assocTight_pentagon E D B A))
  pentagon_core f g h k :=
    coreInv_pentagon (coreInv_beside _ _) (coreInv_beside _ _) (core_pentagon k h g f)

/-! ### The 2-unitors -/

/-- The squares of the 2-unitors. -/
def unitCores : UnitCores (associatorCompanions C) (id := identity C)
    (fun a b => HomBicategory.rightUnitor C b a) (fun a b => HomBicategory.leftUnitor C b a) where
  left A B := some (rightCore B A).symm
  isOver_left A B := ⟨rfl, IsOver.inv (rightSquare B A).2⟩
  middle A B := some (middleCore B A).symm
  isOver_middle A B := ⟨rfl, IsOver.inv (middleSquare B A).2⟩
  right A B := some (leftCore B A).symm
  isOver_right A B := ⟨rfl, IsOver.inv (leftSquare B A).2⟩
  unit A B := some (toCellIso (besideOne B A))
  isTwoCell_unit _ _ := isTwoCell_some _
  unitInv A B := some (toCellIso (besideOne B A).symm)
  isTwoCell_unitInv _ _ := isTwoCell_some _
  left_prism A B D := coreInv_prism (coreInv_beside _ _) (coreInv_beside _ _) (coreInv_beside _ _)
    (core_prism_right D B A)
  right_prism A B D := coreInv_prism (coreInv_beside _ _) (coreInv_beside _ _) (coreInv_beside _ _)
    (core_prism_left D B A)

section Naturality

variable {C} {a b c : ZeroCell C} {A A' : HomBicategory C b a} {B B' : HomBicategory C c b}
  (f : A ⟶ A') (g : B ⟶ B')

/-- The left 2-unitor is a modification. -/
theorem leftIso_naturality : Commutes
    (pasteNat (backSquare g f (𝟙 (idOne C a))) (rightNat (beside g f)))
    (besideNat (idNat g) (rightNat f)) ((unitCores C).leftIso A B)
      ((unitCores C).leftIso A' B') := by
  have e (D : HomBicategory C c b) (F : HomBicategory C b a) :
      (companions C c a).sideIso ((HomBicategory.unitCores C).isOver_right D F) =
        rightSide D F ≪≫ whiskerLeftIso _ (idBeside D (rightOne F)).symm :=
    congrArg Iso.symm (rightIso_unitCores D F)
  have h := commutes_right g f
  rw [← e, ← e] at h
  exact (commutes_symm (isOver_assocCell g f (𝟙 (idOne C a))) (rightSquare B A).2
    (rightSquare B' A').2 h).symm

/-- The middle 2-unitor is a modification. -/
theorem middleIso_naturality : Commutes
    (pasteNat (backSquare g (𝟙 (idOne C b)) f) (besideNat (rightNat g) (idNat f)))
    (besideNat (idNat g) (leftNat f)) ((unitCores C).middleIso A B)
      ((unitCores C).middleIso A' B') := by
  have e (D : HomBicategory C c b) (F : HomBicategory C b a) :
      (companions C c a).sideIso ((HomBicategory.unitCores C).isOver_middle D F) =
        besideId (rightOne D) F ≪≫ middleSide D F ≪≫
          whiskerLeftIso _ (idBeside D (leftOne F)).symm :=
    congrArg Iso.symm (middleIso_unitCores D F)
  have h := commutes_middle g f
  rw [← e, ← e] at h
  exact (commutes_symm (isOver_assocCell g (𝟙 (idOne C b)) f) (middleSquare B A).2
    (middleSquare B' A').2 h).symm

/-- The right 2-unitor is a modification. -/
theorem rightIso_naturality : Commutes
    (pasteNat (backSquare (𝟙 (idOne C c)) g f) (besideNat (leftNat g) (idNat f)))
    (leftNat (beside g f)) ((unitCores C).rightIso A B) ((unitCores C).rightIso A' B') := by
  have e (D : HomBicategory C c b) (F : HomBicategory C b a) :
      (companions C c a).sideIso ((HomBicategory.unitCores C).isOver_left D F) =
        besideId (leftOne D) F ≪≫ leftSide D F :=
    congrArg Iso.symm (leftIso_unitCores D F)
  have h := commutes_left g f
  rw [← e, ← e] at h
  exact (commutes_symm (isOver_assocCell (𝟙 (idOne C c)) g f) (leftSquare B A).2
    (leftSquare B' A').2 h).symm

end Naturality

end FurtherNotions.ReversedComposition
