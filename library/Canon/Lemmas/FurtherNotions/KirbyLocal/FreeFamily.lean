/-
Families of parallels from which a bundle comes free.
-/
import Canon.Lemmas.FurtherNotions.AdjoinedStates.Form
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Free families

In a braided monoidal category let an endomorphism `r A` of every object `A` be given, the dotted
unknot around the bundle `A`.  A family of morphisms from `(L ⊗ A) ⊗ R` to `(L' ⊗ A) ⊗ R'` consists
of the parallels of a strand with others to its left and right.  It is free when a bundle which
fills a dotted unknot leaves the family: of the parallels `P ⊗ A` only `P` stays, and `A` runs
straight up in front of the strands on the right.  Free families are closed under composition, and
the elementary ones are free as soon as a few relations between `r` and the braiding hold.

## Main definitions

* `FurtherNotions.KirbyLocal.IsFree`: free families.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal

open AdjoinedStates renaming exchange → exit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A morphism on the bundle can be applied before or after the bundle leaves to the right. -/
@[reassoc]
theorem exit_bundle (L : C) {A A' : C} (g : A ⟶ A') (R : C) :
    (L ◁ g) ▷ R ≫ (exit L A' R).hom = (exit L A R).hom ≫ (L ⊗ R) ◁ g := by
  simp only [exit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whisker_assoc, Category.assoc,
    Iso.inv_hom_id_assoc, tensor_whiskerLeft]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_left]
  simp

/-- A morphism on the strands to the left can be applied before or after the bundle leaves. -/
@[reassoc]
theorem exit_left {L L' : C} (f : L ⟶ L') (A R : C) :
    (f ▷ A) ▷ R ≫ (exit L' A R).hom = (exit L A R).hom ≫ (f ▷ R) ▷ A := by
  simp only [exit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- A morphism on the strands to the right can be applied before or after the bundle leaves. -/
@[reassoc]
theorem exit_right (L A : C) {R R' : C} (h : R ⟶ R') :
    (L ⊗ A) ◁ h ≫ (exit L A R').hom = (exit L A R).hom ≫ (L ◁ h) ▷ A := by
  simp only [exit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whisker_assoc, Category.assoc,
    Iso.inv_hom_id_assoc, tensor_whiskerLeft]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right]
  simp

/-- Bundles which come free from an endomorphism after winding around it do so side by side. -/
theorem whiskerLeft_comp_monodromy {P Q A : C} (r : A ⟶ A)
    (hP : P ◁ r ≫ (β_ P A).hom ≫ (β_ A P).hom = P ◁ r)
    (hQ : Q ◁ r ≫ (β_ Q A).hom ≫ (β_ A Q).hom = Q ◁ r) :
    (P ⊗ Q) ◁ r ≫ (β_ (P ⊗ Q) A).hom ≫ (β_ A (P ⊗ Q)).hom = (P ⊗ Q) ◁ r := by
  have hn : Q ◁ r ≫ (β_ Q A).hom = (β_ Q A).hom ≫ r ▷ Q :=
    BraidedCategory.braiding_naturality_right _ _
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ P ◁ (Q ◁ r ≫ (β_ Q A).hom) ⊗≫
        ((β_ P A).hom ≫ (β_ A P).hom) ▷ Q ⊗≫ P ◁ (β_ A Q).hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q A).hom ⊗≫
        (P ◁ r ≫ (β_ P A).hom ≫ (β_ A P).hom) ▷ Q ⊗≫ P ◁ (β_ A Q).hom ⊗≫ 𝟙 _ := by
        rw [hn]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (((β_ Q A).hom ≫ r ▷ Q) ≫ (β_ A Q).hom) ⊗≫ 𝟙 _ := by
        rw [hP]
        monoidal
    _ = _ := by
        rw [← hn, Category.assoc, hQ]
        monoidal

/-- The family with `P` first parallels. -/
def shift {L R L' R' : C} (Φ : ∀ A : C, (L ⊗ A) ⊗ R ⟶ (L' ⊗ A) ⊗ R') (P A : C) :
    ((L ⊗ P) ⊗ A) ⊗ R ⟶ ((L' ⊗ P) ⊗ A) ⊗ R' :=
  (α_ L P A).hom ▷ R ≫ Φ (P ⊗ A) ≫ (α_ L' P A).inv ▷ R'

variable (r : ∀ A : C, A ⟶ A) {X : C} (e : ∀ A : C, (X ⊗ X) ⊗ A ⟶ A)

/-- The family `Φ` is free for `r` and `e`: a bundle `A` which fills a dotted unknot, given by
`r A`, leaves the parallels `P ⊗ A` and runs straight up in front of the strands on the right; and
the family passes the morphisms `e`, the maxima of two parallels. -/
structure IsFree {L R L' R' : C} (Φ : ∀ A : C, (L ⊗ A) ⊗ R ⟶ (L' ⊗ A) ⊗ R') : Prop where
  /-- A bundle which fills a dotted unknot leaves the family. -/
  leave (P A : C) : ((L ⊗ P) ◁ r A) ▷ R ≫ shift Φ P A =
    (exit (L ⊗ P) A R).hom ≫ Φ P ▷ A ≫ (exit (L' ⊗ P) A R').inv ≫ ((L' ⊗ P) ◁ r A) ▷ R'
  /-- The family passes the maxima of two parallels. -/
  cap (A : C) : (L ◁ e A) ▷ R ≫ Φ A = Φ _ ≫ (L' ◁ e A) ▷ R'

omit [BraidedCategory C] in
/-- With `P` first parallels, a composite of two families is the composite of the two with `P` first
parallels. -/
theorem shift_comp {L R L' R' L'' R'' : C} (Φ : ∀ A : C, (L ⊗ A) ⊗ R ⟶ (L' ⊗ A) ⊗ R')
    (Ψ : ∀ A : C, (L' ⊗ A) ⊗ R' ⟶ (L'' ⊗ A) ⊗ R'') (P A : C) :
    shift (fun A => Φ A ≫ Ψ A) P A = shift Φ P A ≫ shift Ψ P A := by
  simp [shift]

variable {r e}

/-- The composite of two free families is free. -/
theorem IsFree.comp {L R L' R' L'' R'' : C} {Φ : ∀ A : C, (L ⊗ A) ⊗ R ⟶ (L' ⊗ A) ⊗ R'}
    {Ψ : ∀ A : C, (L' ⊗ A) ⊗ R' ⟶ (L'' ⊗ A) ⊗ R''} (hΦ : IsFree r e Φ) (hΨ : IsFree r e Ψ) :
    IsFree r e fun A => Φ A ≫ Ψ A where
  leave P A := by
    rw [shift_comp, reassoc_of% hΦ.leave P A, hΨ.leave P A]
    simp
  cap A := by
    rw [reassoc_of% hΦ.cap A, hΨ.cap A, Category.assoc]

/-- A family which agrees with a free one on every bundle is free. -/
theorem IsFree.congr {L R L' R' : C} {Φ Ψ : ∀ A : C, (L ⊗ A) ⊗ R ⟶ (L' ⊗ A) ⊗ R'}
    (hΦ : IsFree r e Φ) (h : ∀ A, Φ A = Ψ A) : IsFree r e Ψ := by
  have e : Φ = Ψ := funext h
  rwa [← e]

variable (r e) in
/-- Morphisms on both sides of the bundle. -/
theorem isFree_side {L R L' R' : C} (f : L ⟶ L') (g : R ⟶ R') :
    IsFree r e fun A => ((f ▷ A) ⊗ₘ g) where
  leave P A := by
    have h : shift (fun A => ((f ▷ A) ⊗ₘ g)) P A = ((f ▷ P) ▷ A ⊗ₘ g) := by
      simp [shift, tensorHom_def]
    rw [h, tensorHom_def, tensorHom_def]
    rw [← cancel_mono (exit (L' ⊗ P) A R').hom]
    simp only [Category.assoc, exit_bundle, Iso.inv_hom_id_assoc, comp_whiskerRight]
    rw [exit_right, exit_left_assoc, exit_bundle_assoc]
    rw [whisker_exchange_assoc, ← whisker_exchange]
  cap A := by
    rw [tensorHom_def, tensorHom_def, ← comp_whiskerRight_assoc, whisker_exchange,
      comp_whiskerRight_assoc, Category.assoc, whisker_exchange]

variable (r e) in
/-- The bundle passes a neighbour on its right. -/
theorem isFree_passRight {Y : C} (L R : C) (c : ∀ A : C, A ⊗ Y ⟶ Y ⊗ A)
    (hc : ∀ P A, c (P ⊗ A) =
      (α_ P A Y).hom ≫ P ◁ c A ≫ (α_ P Y A).inv ≫ c P ▷ A ≫ (α_ Y P A).hom)
    (he : ∀ A, e A ▷ Y ≫ c A = c _ ≫ Y ◁ e A)
    (hr : ∀ A, r A ▷ Y ≫ c A = r A ▷ Y ≫ (β_ A Y).hom) :
    IsFree r e fun A =>
      (𝟙 ((L ⊗ A) ⊗ (Y ⊗ R)) ⊗≫ L ◁ c A ▷ R ⊗≫ 𝟙 (((L ⊗ Y) ⊗ A) ⊗ R)) where
  leave P A := by
    have h1 : (exit (L ⊗ P) A (Y ⊗ R)).hom = 𝟙 _ ⊗≫ (L ⊗ P) ◁ ((β_ A Y).hom ▷ R) ⊗≫
        ((L ⊗ P) ⊗ Y) ◁ (β_ A R).hom ⊗≫ 𝟙 _ := by
      simp only [exit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    have h2 : (exit ((L ⊗ Y) ⊗ P) A R).inv = 𝟙 _ ⊗≫ ((L ⊗ Y) ⊗ P) ◁ (β_ A R).inv ⊗≫ 𝟙 _ := by
      simp only [exit, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
      monoidal
    rw [h1, h2]
    simp only [shift, hc]
    symm
    calc _ = 𝟙 _ ⊗≫ (L ⊗ P) ◁ ((β_ A Y).hom ▷ R) ⊗≫
          (L ◁ ((P ⊗ Y) ◁ (β_ A R).hom ≫ c P ▷ (R ⊗ A))) ⊗≫
            ((L ⊗ Y) ⊗ P) ◁ (β_ A R).inv ⊗≫ (((L ⊗ Y) ⊗ P) ◁ r A) ▷ R := by monoidal
      _ = 𝟙 _ ⊗≫ (L ⊗ P) ◁ ((β_ A Y).hom ▷ R) ⊗≫
          L ◁ c P ▷ (A ⊗ R) ⊗≫ ((L ⊗ Y) ⊗ P) ◁ ((β_ A R).hom ≫ (β_ A R).inv) ⊗≫
            (((L ⊗ Y) ⊗ P) ◁ r A) ▷ R := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (L ⊗ P) ◁ ((β_ A Y).hom ▷ R) ⊗≫
          L ◁ (c P ▷ A ≫ (Y ⊗ P) ◁ r A) ▷ R ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]
          monoidal
      _ = 𝟙 _ ⊗≫ (L ⊗ P) ◁ (((β_ A Y).hom ≫ Y ◁ r A) ▷ R) ⊗≫
          L ◁ (c P ▷ A) ▷ R ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (L ⊗ P) ◁ ((r A ▷ Y ≫ c A) ▷ R) ⊗≫
          L ◁ (c P ▷ A) ▷ R ⊗≫ 𝟙 _ := by
          rw [← BraidedCategory.braiding_naturality_left, hr]
      _ = _ := by monoidal
  cap A := by
    calc _ = 𝟙 _ ⊗≫ L ◁ (e A ▷ Y ≫ c A) ▷ R ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [he]
        monoidal

variable (r e) in
/-- The bundle passes a neighbour on its left. -/
theorem isFree_passLeft {Y : C} (L R : C) (c : ∀ A : C, Y ⊗ A ⟶ A ⊗ Y)
    (hc : ∀ P A, c (P ⊗ A) =
      (α_ Y P A).inv ≫ c P ▷ A ≫ (α_ P Y A).hom ≫ P ◁ c A ≫ (α_ P A Y).inv)
    (he : ∀ A, Y ◁ e A ≫ c A = c _ ≫ e A ▷ Y)
    (hr : ∀ A, Y ◁ r A ≫ c A = Y ◁ r A ≫ (β_ A Y).inv) :
    IsFree r e fun A =>
      (𝟙 (((L ⊗ Y) ⊗ A) ⊗ R) ⊗≫ L ◁ c A ▷ R ⊗≫ 𝟙 ((L ⊗ A) ⊗ (Y ⊗ R))) where
  leave P A := by
    have h1 : (exit (L ⊗ P) A (Y ⊗ R)).inv = 𝟙 _ ⊗≫ ((L ⊗ P) ⊗ Y) ◁ (β_ A R).inv ⊗≫
        (L ⊗ P) ◁ ((β_ A Y).inv ▷ R) ⊗≫ 𝟙 _ := by
      simp only [exit, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    have h2 : (exit ((L ⊗ Y) ⊗ P) A R).hom = 𝟙 _ ⊗≫ ((L ⊗ Y) ⊗ P) ◁ (β_ A R).hom ⊗≫ 𝟙 _ := by
      simp only [exit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      monoidal
    rw [h1, h2]
    simp only [shift, hc]
    symm
    calc _ = 𝟙 _ ⊗≫ (L ◁ ((Y ⊗ P) ◁ (β_ A R).hom ≫ c P ▷ (R ⊗ A))) ⊗≫
          ((L ⊗ P) ⊗ Y) ◁ (β_ A R).inv ⊗≫ (L ⊗ P) ◁ ((β_ A Y).inv ▷ R) ⊗≫
            ((L ⊗ P) ◁ r A) ▷ (Y ⊗ R) := by monoidal
      _ = 𝟙 _ ⊗≫ L ◁ c P ▷ (A ⊗ R) ⊗≫
          ((L ⊗ P) ⊗ Y) ◁ ((β_ A R).hom ≫ (β_ A R).inv) ⊗≫
            (L ⊗ P) ◁ (((β_ A Y).inv ≫ r A ▷ Y) ▷ R) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ L ◁ (c P ▷ A ≫ (P ⊗ Y) ◁ r A) ▷ R ⊗≫
            (L ⊗ P) ◁ ((β_ A Y).inv ▷ R) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, ← BraidedCategory.braiding_inv_naturality_right]
          monoidal
      _ = 𝟙 _ ⊗≫ L ◁ (c P ▷ A) ▷ R ⊗≫
            (L ⊗ P) ◁ ((Y ◁ r A ≫ c A) ▷ R) ⊗≫ 𝟙 _ := by
          rw [hr]
          monoidal
      _ = 𝟙 _ ⊗≫ L ◁ (c P ▷ A ≫ (P ⊗ Y) ◁ r A) ▷ R ⊗≫
            (L ⊗ P) ◁ (c A ▷ R) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  cap A := by
    calc _ = 𝟙 _ ⊗≫ L ◁ (Y ◁ e A ≫ c A) ▷ R ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [he]
        monoidal

variable (r e) in
/-- The bundle is twisted. -/
theorem isFree_twist (L R : C) (t : ∀ A : C, A ⟶ A)
    (he : ∀ A, e A ≫ t A = t _ ≫ e A)
    (hr : ∀ P A, P ◁ r A ≫ t (P ⊗ A) = t P ▷ A ≫ P ◁ r A) :
    IsFree r e fun A => (L ◁ t A) ▷ R where
  leave P A := by
    rw [← exit_left_assoc, Iso.hom_inv_id_assoc]
    calc _ = 𝟙 _ ⊗≫ L ◁ (P ◁ r A ≫ t (P ⊗ A)) ▷ R ⊗≫ 𝟙 _ := by
          simp only [shift]
          monoidal
      _ = _ := by
          rw [hr]
          monoidal
  cap A := by
    simp only [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, he]

variable (r e) in
/-- A ring is put around the bundle and neighbours on both sides. -/
theorem isFree_ring (L I J R : C)
    (he : ∀ A, r ((I ⊗ _) ⊗ J) ≫ (I ◁ e A) ▷ J = (I ◁ e A) ▷ J ≫ r ((I ⊗ A) ⊗ J))
    (hx : ∀ P A, r ((I ⊗ (P ⊗ A)) ⊗ J) ≫ (α_ I P A).inv ▷ J ≫ (exit (I ⊗ P) A J).hom =
      ((α_ I P A).inv ▷ J ≫ (exit (I ⊗ P) A J).hom) ≫ r (((I ⊗ P) ⊗ J) ⊗ A))
    (hr : ∀ P A, P ◁ r A ≫ r (P ⊗ A) = r P ▷ A ≫ P ◁ r A) :
    IsFree r e fun A =>
      (𝟙 (((L ⊗ I) ⊗ A) ⊗ (J ⊗ R)) ⊗≫ L ◁ r ((I ⊗ A) ⊗ J) ▷ R ⊗≫
        𝟙 (((L ⊗ I) ⊗ A) ⊗ (J ⊗ R))) where
  leave P A := by
    have key : ((I ⊗ P) ◁ r A) ▷ J ≫ (α_ I P A).hom ▷ J ≫ r ((I ⊗ (P ⊗ A)) ⊗ J) ≫
        (α_ I P A).inv ▷ J = (exit (I ⊗ P) A J).hom ≫ r ((I ⊗ P) ⊗ J) ▷ A ≫
          (exit (I ⊗ P) A J).inv ≫ ((I ⊗ P) ◁ r A) ▷ J := by
      rw [← cancel_mono (exit (I ⊗ P) A J).hom]
      simp only [Category.assoc, hx, hom_inv_whiskerRight_assoc, exit_bundle_assoc, exit_bundle,
        Iso.inv_hom_id_assoc, hr]
    have h1 : (exit ((L ⊗ I) ⊗ P) A (J ⊗ R)).hom = 𝟙 _ ⊗≫ L ◁ (exit (I ⊗ P) A J).hom ▷ R ⊗≫
        (((L ⊗ I) ⊗ P) ⊗ J) ◁ (β_ A R).hom ⊗≫ 𝟙 _ := by
      simp only [exit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        BraidedCategory.braiding_tensor_right_hom]
      monoidal
    have h2 : (exit ((L ⊗ I) ⊗ P) A (J ⊗ R)).inv =
        𝟙 _ ⊗≫ (((L ⊗ I) ⊗ P) ⊗ J) ◁ (β_ A R).inv ⊗≫
          L ◁ (exit (I ⊗ P) A J).inv ▷ R ⊗≫ 𝟙 _ := by
      simp only [exit, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        BraidedCategory.braiding_tensor_right_inv]
      monoidal
    rw [h1, h2]
    simp only [shift]
    symm
    calc _ = 𝟙 _ ⊗≫ L ◁ (exit (I ⊗ P) A J).hom ▷ R ⊗≫
          L ◁ (((I ⊗ P) ⊗ J) ◁ (β_ A R).hom ≫ r ((I ⊗ P) ⊗ J) ▷ (R ⊗ A)) ⊗≫
            (((L ⊗ I) ⊗ P) ⊗ J) ◁ (β_ A R).inv ⊗≫
              L ◁ (exit (I ⊗ P) A J).inv ▷ R ⊗≫ (((L ⊗ I) ⊗ P) ◁ r A) ▷ (J ⊗ R) := by monoidal
      _ = 𝟙 _ ⊗≫ L ◁ (exit (I ⊗ P) A J).hom ▷ R ⊗≫
          L ◁ r ((I ⊗ P) ⊗ J) ▷ (A ⊗ R) ⊗≫
            (((L ⊗ I) ⊗ P) ⊗ J) ◁ ((β_ A R).hom ≫ (β_ A R).inv) ⊗≫
              L ◁ ((exit (I ⊗ P) A J).inv ≫ ((I ⊗ P) ◁ r A) ▷ J) ▷ R ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ L ◁ ((exit (I ⊗ P) A J).hom ≫ r ((I ⊗ P) ⊗ J) ▷ A ≫
          (exit (I ⊗ P) A J).inv ≫ ((I ⊗ P) ◁ r A) ▷ J) ▷ R ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]
          monoidal
      _ = _ := by
          rw [← key]
          monoidal
  cap A := by
    calc _ = 𝟙 _ ⊗≫ L ◁ ((I ◁ e A) ▷ J ≫ r ((I ⊗ A) ⊗ J)) ▷ R ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [← he]
        monoidal

/-- A free family without strands on the right, written without the unit there. -/
theorem IsFree.of_unit {L M : C} {Ψ : ∀ A : C, L ⊗ A ⟶ M ⊗ A}
    (h : IsFree r e fun A => (ρ_ (L ⊗ A)).hom ≫ Ψ A ≫ (ρ_ (M ⊗ A)).inv) :
    (∀ P A, L ◁ P ◁ r A ≫ Ψ (P ⊗ A) =
      (α_ L P A).inv ≫ Ψ P ▷ A ≫ (α_ M P A).hom ≫ M ◁ P ◁ r A) ∧
      ∀ A, L ◁ e A ≫ Ψ A = Ψ _ ≫ M ◁ e A := by
  refine ⟨fun P A => ?_, fun A => ?_⟩
  · have h' := h.leave P A
    have hx : ∀ N : C, exit N A (𝟙_ C) = α_ N A (𝟙_ C) ≪≫ whiskerLeftIso N (ρ_ A ≪≫ (λ_ A).symm) ≪≫
        (α_ N (𝟙_ C) A).symm := fun N => by
      ext
      simp [exit]
    rw [hx, hx] at h'
    calc _ = 𝟙 _ ⊗≫ (((L ⊗ P) ◁ r A) ▷ (𝟙_ C) ≫
          shift (fun A => (ρ_ (L ⊗ A)).hom ≫ Ψ A ≫ (ρ_ (M ⊗ A)).inv) P A) ⊗≫ 𝟙 _ := by
          simp only [shift]
          monoidal
      _ = _ := by
          rw [h']
          simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
            Iso.symm_hom, Iso.symm_inv]
          monoidal
  · have h' := h.cap A
    calc _ = 𝟙 _ ⊗≫ ((L ◁ e A) ▷ (𝟙_ C) ≫ (ρ_ (L ⊗ A)).hom ≫ Ψ A ≫ (ρ_ (M ⊗ A)).inv) ⊗≫
          𝟙 _ := by monoidal
      _ = _ := by
          rw [h']
          monoidal

end FurtherNotions.KirbyLocal
