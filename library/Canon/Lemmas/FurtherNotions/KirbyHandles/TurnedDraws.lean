/-
Framed tangles turned upside down and their undotted tangles.
-/
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.Pivotal.FullTwist
import Canon.Lemmas.FurtherNotions.KirbyHandles.Draws
import Canon.Lemmas.Tangle.FramedFlip
import Canon.Lemmas.Tangle.Ribbon.Generation

/-!
# Undotted tangles turned upside down

Nested minima and maxima make every bundle of undotted strands its own dual, so an undotted tangle
has a dual in the opposite direction.  It is drawn by the framed tangles that the given one draws,
turned by a half turn in the plane of the drawing.

## Main definitions

* `FurtherNotions.KirbyHandles.Undotted.turned`: an undotted tangle turned upside down.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.turned_comp`,
  `FurtherNotions.KirbyHandles.Undotted.turned_tensorHom`: composites and juxtapositions.
* `FurtherNotions.KirbyHandles.Undotted.Draws.turned`: what the turned tangle draws.
-/

open CategoryTheory MonoidalCategory Set
open CategoryTheory.PROB (Presented)
open TangleB (RibbonCat FT FramedHom)

noncomputable section

namespace FurtherNotions.KirbyHandles

section Flip

open FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
  {T : FramedTangleB a c}

/-- The framing of a reflected framed tangle. -/
theorem framing_flip (fx fz : Bool) (T : FramedTangleB a c) : (T.flip fx fz).framing =
    (fun q => (TangleB.flipPoint fx fz T.width T.height q.1, TangleB.flipVec fx fz q.2)) ''
      T.framing :=
  pairs_flip fx fz T

/-- A product of framed tangles turned upside down. -/
theorem isProduct_flip (h : T₁.IsProduct T₂ T) :
    (T₂.flip true true).IsProduct (T₁.flip true true) (T.flip true true) := by
  refine ⟨h.1.flip_true true, ?_⟩
  rw [framing_flip, framing_flip, framing_flip, h.2, image_union, image_image, image_image,
    union_comm, h.1.height_eq]
  congr 1 <;> refine image_congr fun q _ => Prod.ext ?_ rfl
  · rw [← h.1.width_left]
    simp [TangleB.flipPoint, TangleB.flipCoord]
  · rw [← h.1.width_right]
    simp [TangleB.flipPoint, TangleB.flipCoord, FramedTangleB.flip, TangleB.flip]
    ring

/-- A juxtaposition of framed tangles turned upside down. -/
theorem isTensor_flip (h : T₁.IsTensor T₂ T) :
    (T₂.flip true true).IsTensor (T₁.flip true true) (T.flip true true) := by
  refine ⟨h.1.flip_true true, ?_⟩
  rw [framing_flip, framing_flip, framing_flip, h.2, image_union, image_image, image_image,
    union_comm, h.1.width_eq]
  congr 1 <;> refine image_congr fun q _ => Prod.ext ?_ rfl
  · rw [← h.1.height_right]
    simp [TangleB.flipPoint, TangleB.flipCoord]
    ring
  · rw [← h.1.height_left]
    simp [TangleB.flipPoint, TangleB.flipCoord, FramedTangleB.flip, TangleB.flip]
    ring

/-- The ends of a flipped tangle are vertical. -/
theorem hasVerticalEnds_flip {T : TangleB a c} (h : T.HasVerticalEnds) (fx fz : Bool) :
    (T.flip fx fz).HasVerticalEnds := fun i => by
  obtain ⟨ε, hε, h⟩ := h i
  refine ⟨ε, hε, fun t ht => ?_⟩
  rw [TangleB.deriv_flip_arc]
  cases fx <;> simp [TangleB.flipVec, TangleB.negParam, h t ht]

/-- The ends of a flipped framed tangle have the blackboard framing. -/
theorem hasBlackboardEnds_flip (h : T.HasBlackboardEnds) (fx fz : Bool) :
    (T.flip fx fz).HasBlackboardEnds := fun i => by
  obtain ⟨ε, hε, h⟩ := h i
  exact ⟨ε, hε, fun t ht => (congrArg _ (h t ht)).trans (TangleB.flipVec_blackboard fx fz)⟩

end Flip

section Mates

variable {C : Type*} [Category* C] [MonoidalCategory C] (X X' X'' : C) [ExactPairing X X']
  [ExactPairing X' X'']

/-- A coevaluation turned upside down is an evaluation. -/
theorem rightMate_coevaluation :
    Pivotal.rightMate (𝟙_ C) (𝟙_ C) (X ⊗ X') (X'' ⊗ X') (η_ X X') = ε_ X' X'' := by
  refine (CenterInduction.eq_rightMate_of_coevaluation (𝟙_ C) (𝟙_ C) (X ⊗ X') (X'' ⊗ X') _ _
    ?_).symm
  rw [ExactPairing.tensor_coevaluation, show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl]
  calc
    _ = 𝟙 _ ⊗≫ η_ X X' ⊗≫ X ◁ (η_ X' X'' ▷ X' ⊗≫ X' ◁ ε_ X' X'') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- An evaluation turned upside down is a coevaluation. -/
theorem rightMate_evaluation :
    Pivotal.rightMate (X' ⊗ X) (X' ⊗ X'') (𝟙_ C) (𝟙_ C) (ε_ X X') = η_ X' X'' := by
  refine (CenterInduction.eq_rightMate_of_coevaluation (X' ⊗ X) (X' ⊗ X'') (𝟙_ C) (𝟙_ C) _ _
    ?_).symm
  rw [ExactPairing.tensor_coevaluation, show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl]
  symm
  calc
    _ = η_ X' X'' ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ▷ X'' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

end Mates

namespace Undotted

attribute [local instance] pairing

variable {A B V A' B' : Undotted}

/-- An undotted tangle turned upside down: its dual for the pairings of its rows of ends with
themselves. -/
def turned (T : A ⟶ B) : B ⟶ A :=
  Pivotal.rightMate (bundle A.rank) (bundle A.rank) (bundle B.rank) (bundle B.rank) T

/-- Straight strands turned upside down are straight strands. -/
theorem turned_id (A : Undotted) : turned (𝟙 A) = 𝟙 A :=
  CenterInduction.rightMate_id _ _

/-- A composite turned upside down is the composite of the turned tangles in the other order. -/
theorem turned_comp (T : A ⟶ B) (T' : B ⟶ V) : turned (T ≫ T') = turned T' ≫ turned T :=
  CenterInduction.rightMate_comp (X := bundle A.rank) (X' := bundle A.rank) (Y := bundle B.rank)
    (Y' := bundle B.rank) (Z := bundle V.rank) (Z' := bundle V.rank) T T'

/-- The nested minima of two bundles side by side. -/
theorem minima_tensor (a b : ℕ) : minima (a + b) =
    η_ (bundle a ⊗ bundle b) (bundle b ⊗ bundle a) ≫
      (bundle a ⊗ bundle b) ◁ eqToHom (congrArg Presented.mk (Nat.add_comm b a)) := by
  have e : η_ (bundle a ⊗ bundle b) (bundle b ⊗ bundle a) = η_ (bundle a) (bundle a) ≫
      bundle a ◁ ((λ_ (bundle a)).inv ≫ η_ (bundle b) (bundle b) ▷ bundle a) ≫
        bundle a ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  rw [minima_add, e]
  simp only [Category.assoc, Presented.associator_eq, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans]
  rfl

/-- The turned tangle in terms of the pairings of the parts of its rows of ends. -/
theorem turned_eq {a b a' b' : ℕ} (T : bundle a ⊗ bundle b ⟶ bundle a' ⊗ bundle b') : turned T =
    eqToHom (congrArg Presented.mk (Nat.add_comm a' b')) ≫
      Pivotal.rightMate (bundle a ⊗ bundle b) (bundle b ⊗ bundle a) (bundle a' ⊗ bundle b')
        (bundle b' ⊗ bundle a') T ≫ eqToHom (congrArg Presented.mk (Nat.add_comm b a)) := by
  refine (CenterInduction.eq_rightMate_of_coevaluation (bundle (a + b)) (bundle (a + b))
    (bundle (a' + b')) (bundle (a' + b')) _ _ ?_).symm
  change minima (a' + b') ≫ (bundle a' ⊗ bundle b') ◁ _ = minima (a + b) ≫ _ ▷ _
  rw [minima_tensor, minima_tensor, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    MonoidalCategory.whiskerLeft_comp, ← Category.assoc, Pivotal.coevaluation_rightMate,
    Category.assoc, whisker_exchange]

/-- Tangles side by side turned upside down. -/
theorem turned_tensorHom (T : A ⟶ B) (T' : A' ⟶ B') : turned (T ⊗ₘ T') =
    eqToHom (Presented.ext (Nat.add_comm _ _)) ≫ (turned T' ⊗ₘ turned T) ≫
      eqToHom (Presented.ext (Nat.add_comm _ _)) :=
  (turned_eq (T ⊗ₘ T')).trans (by rw [Pivotal.rightMate_tensorHom]; rfl)

/-- A crossing turned upside down is the same crossing. -/
theorem turned_braiding :
    turned (β_ (bundle 1) (bundle 1)).hom = (β_ (bundle 1) (bundle 1)).hom := by
  refine (turned_eq _).trans ?_
  rw [Pivotal.rightMate_braiding, eqToHom_refl, Category.id_comp]
  exact Category.comp_id _

/-- An inverse crossing turned upside down is the same inverse crossing. -/
theorem turned_braiding_inv :
    turned (β_ (bundle 1) (bundle 1)).inv = (β_ (bundle 1) (bundle 1)).inv := by
  have h := turned_comp (β_ (bundle 1) (bundle 1)).hom (β_ (bundle 1) (bundle 1)).inv
  rw [turned_braiding, Iso.hom_inv_id, turned_id] at h
  rw [← cancel_mono (β_ (bundle 1) (bundle 1)).hom, ← h, Iso.inv_hom_id]

/-- The nested minima of `n + n` strands are the coevaluation of two bundles with themselves. -/
theorem minima_double (n : ℕ) :
    minima (n + n) = η_ (bundle n ⊗ bundle n) (bundle n ⊗ bundle n) := by
  rw [minima_tensor, eqToHom_refl]
  erw [MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- A minimum turned upside down is a maximum. -/
theorem turned_cupOne : turned cupOne = capOne := by
  refine (CenterInduction.eq_rightMate_of_coevaluation (bundle 0) (bundle 0)
    (bundle (1 + 1)) (bundle (1 + 1)) _ _ ?_).symm
  have h := Pivotal.coevaluation_rightMate (𝟙_ Undotted) (𝟙_ Undotted) (bundle 1 ⊗ bundle 1)
    (bundle 1 ⊗ bundle 1) (η_ (bundle 1) (bundle 1))
  rw [rightMate_coevaluation] at h
  change minima (1 + 1) ≫ (bundle 1 ⊗ bundle 1) ◁ capOne = (ρ_ (𝟙_ Undotted)).inv ≫ cupOne ▷ _
  rw [minima_double, ← minima_one, ← maxima_one]
  exact h

/-- Nested maxima turned upside down are nested minima. -/
theorem turned_maxima (n : ℕ) : turned (maxima n) = minima n := by
  refine (CenterInduction.eq_rightMate_of_coevaluation (bundle (n + n)) (bundle (n + n))
    (bundle 0) (bundle 0) _ _ ?_).symm
  have h := Pivotal.coevaluation_rightMate (bundle n ⊗ bundle n) (bundle n ⊗ bundle n)
    (𝟙_ Undotted) (𝟙_ Undotted) (ε_ (bundle n) (bundle n))
  rw [rightMate_evaluation] at h
  change (ρ_ (𝟙_ Undotted)).inv ≫ 𝟙_ Undotted ◁ minima n = minima (n + n) ≫ maxima n ▷ _
  rw [minima_double]
  exact h

/-- A maximum turned upside down is a minimum. -/
theorem turned_capOne : turned capOne = cupOne := by
  rw [← maxima_one, turned_maxima, minima_one]

/-- Nested maxima between strands, turned upside down. -/
theorem turned_maxima_between (a n b : ℕ) : turned (bundle a ◁ maxima n ▷ bundle b) =
    eqToHom (congrArg Presented.mk (show a + (0 + b) = b + (0 + a) by omega)) ≫
      bundle b ◁ minima n ▷ bundle a ≫
        eqToHom (congrArg Presented.mk (show b + (n + n + a) = a + (n + n + b) by omega)) := by
  have e : (bundle b ◁ minima n) ▷ bundle a =
      (α_ _ _ _).hom ≫ bundle b ◁ minima n ▷ bundle a ≫ (α_ _ _ _).inv := by
    monoidal
  rw [← id_tensorHom, ← tensorHom_id, turned_tensorHom, turned_tensorHom, turned_id, turned_id,
    turned_maxima, tensorHom_id, comp_whiskerRight, comp_whiskerRight, id_tensorHom, e]
  simp only [Presented.associator_eq, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

variable {a c : ℕ} {v w : List Bool} {F : FramedHom v w} {T : A ⟶ B} {S : FramedTangleB a c}

/-- Equal rows of ends may be exchanged. -/
theorem Draws.conj (h : Draws T S) (e : A' = A) (e' : B = B') :
    Draws (eqToHom e ≫ T ≫ eqToHom e') S := by
  subst e e'
  rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The members of a class turned by a half turn are drawn by the turned undotted tangle. -/
def TurnsClass (F : FramedHom v w) : Prop :=
  ∀ {A B : Undotted} {T : A ⟶ B} {a c : ℕ} {S : FramedTangleB a c},
    DrawsClass T (F : FT.of v ⟶ FT.of w) → F.IsClassOf S → Draws (turned T) (S.flip true true)

/-- It is enough to turn one member of a class. -/
theorem turnsClass_of (h : Draws (turned T) (S.flip true true))
    (hT : DrawsClass T (F : FT.of v ⟶ FT.of w)) (hS : F.IsClassOf S) : TurnsClass F := by
  intro A' B' T' a' c' S' hT' hS'
  obtain rfl : A = A' := Presented.ext (hT.length_eq.1.symm.trans hT'.length_eq.1)
  obtain rfl : B = B' := Presented.ext (hT.length_eq.2.symm.trans hT'.length_eq.2)
  obtain rfl := hT.eq hT'
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hS hS'
  exact h.of_freeEndIsotopic ((FramedHom.IsClassOf.freeEndIsotopic hS hS').flip true true)

/-- If the turned members of two classes are drawn by the turned tangles, so are those of their
composite. -/
theorem TurnsClass.comp {u : List Bool} {G : FramedHom w u} (hF : TurnsClass F)
    (hG : TurnsClass G) : TurnsClass (FramedHom.comp F G) := by
  obtain ⟨T, hT⟩ := exists_drawsClass (F : FT.of v ⟶ FT.of w)
  obtain ⟨T', hT'⟩ := exists_drawsClass (G : FT.of w ⟶ FT.of u)
  obtain ⟨_, _, _, _, _, _, S, S', U, hS, hS', hU, hP⟩ := FramedHom.isComp_comp F G
  refine turnsClass_of ?_ (hT.comp hT') hU
  rw [turned_comp]
  exact (hG hT' hS').comp (hF hT hS) (isProduct_flip hP)

/-- If the turned members of two classes are drawn by the turned tangles, so are those of the two
side by side. -/
theorem TurnsClass.tensor {v' w' : List Bool} {G : FramedHom v' w'} (hF : TurnsClass F)
    (hG : TurnsClass G) : TurnsClass (FramedHom.tensor F G) := by
  obtain ⟨T, hT⟩ := exists_drawsClass (F : FT.of v ⟶ FT.of w)
  obtain ⟨T', hT'⟩ := exists_drawsClass (G : FT.of v' ⟶ FT.of w')
  obtain ⟨_, _, _, _, _, _, S, S', U, hS, hS', hU, hP⟩ := FramedHom.isTensor_tensor F G
  refine turnsClass_of ?_ (hT.tensor hT') hU
  rw [turned_tensorHom]
  exact ((hG hT' hS').tensor (hF hT hS) (isTensor_flip hP)).conj _ _

/-- Turned straight strands are drawn by the turned tangle. -/
theorem turnsClass_strands (v : List Bool) : TurnsClass (FramedHom.strands v) := by
  induction v with
  | nil =>
    refine turnsClass_of (S := FramedTangleB.strands []) ?_ (.id []) (FramedHom.isClassOf_mk _ _)
    rw [turned_id, show (FramedTangleB.strands []).flip true true = FramedTangleB.strands [] from
      FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i => i.elim0) fun j => j.elim0)
        (fun i => i.elim0) fun j => j.elim0]
    exact (DrawsClass.id []).draws (FramedHom.isClassOf_mk _ _)
  | cons s v ih =>
    rw [show FramedHom.strands (s :: v) = FramedHom.tensor (FramedHom.strands [s])
      (FramedHom.strands v) from (FramedHom.tensor_strands [s] v).symm]
    refine TurnsClass.tensor ?_ ih
    refine turnsClass_of (S := FramedTangleB.strands [s]) ?_ (.id [s]) (FramedHom.isClassOf_mk _ _)
    rw [turned_id, show (FramedTangleB.strands [s]).flip true true = FramedTangleB.strands [!s] from
      FramedTangleB.ext_of (TangleB.flip_true_strands_singleton true s)
        (fun _ _ => TangleB.flipVec_blackboard true true) fun j => j.elim0]
    exact (DrawsClass.id [!s]).draws (FramedHom.isClassOf_mk _ _)

/-- A crossing of two strands is its own turned tangle. -/
theorem exists_drawsClass_crossing (p : Bool) : ∃ T : bundle 1 ⊗ bundle 1 ⟶ bundle 1 ⊗ bundle 1,
    turned T = T ∧ ∀ s t : Bool,
      DrawsClass T (FramedHom.crossing p s t : FT.of [s, t] ⟶ FT.of [t, s]) := by
  have e : ∀ s t : Bool, β_ (FT.of [s]) (FT.of [t]) = FT.classFunctor.mapIso (RibbonCat.X s t) :=
    fun s t => Iso.ext ((FT.classFunctor_map_braiding_hom [s] [t]).symm.trans
      (congrArg (fun i : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
        FT.classFunctor.map i.hom) (RibbonCat.braiding_pt_pt s t)))
  cases p
  · refine ⟨_, turned_braiding_inv, fun s t => ?_⟩
    have h := DrawsClass.braiding_inv [t] [s]
    rw [e] at h
    exact FramedHom.stacking.real_X_inv t s ▸ h
  · refine ⟨_, turned_braiding, fun s t => ?_⟩
    have h := DrawsClass.braiding_hom [s] [t]
    rw [e] at h
    exact FramedHom.stacking.real_X_hom s t ▸ h

/-- The turned members of every class are drawn by the turned undotted tangle. -/
theorem turnsClass (F : FramedHom v w) : TurnsClass F := by
  induction FramedHom.isGenerated F with
  | strands v => exact turnsClass_strands v
  | crossing p s t =>
    obtain ⟨T, hT, h⟩ := exists_drawsClass_crossing p
    refine turnsClass_of (S := FramedTangleB.crossing p (!s) (!t)) ?_ (h s t)
      (FramedHom.isClassOf_mk _ _)
    rw [hT, show (FramedTangleB.crossing p (!s) (!t)).flip true true =
        FramedTangleB.crossing p (!!s) (!!t) from
      FramedTangleB.ext_of (TangleB.flip_true_true_crossing p _ _)
        (fun _ _ => TangleB.flipVec_blackboard true true) fun j => j.elim0]
    exact (h (!s) (!t)).draws (FramedHom.isClassOf_mk _ _)
  | cup s =>
    refine turnsClass_of (S := FramedTangleB.cup s) ?_ (.cup s) (FramedHom.isClassOf_mk _ _)
    rw [turned_cupOne, show (FramedTangleB.cup s).flip true true = FramedTangleB.cap !s from
      FramedTangleB.ext_of ((TangleB.flip_true_cup true s).trans (by cases s <;> rfl))
        (fun _ _ => TangleB.flipVec_blackboard true true) fun j => j.elim0]
    exact (DrawsClass.cap !s).draws (FramedHom.isClassOf_mk _ _)
  | cap s =>
    refine turnsClass_of (S := FramedTangleB.cap s) ?_ (.cap s) (FramedHom.isClassOf_mk _ _)
    rw [turned_capOne, show (FramedTangleB.cap s).flip true true = FramedTangleB.cup !s from
      FramedTangleB.ext_of ((TangleB.flip_true_cap true s).trans (by cases s <;> rfl))
        (fun _ _ => TangleB.flipVec_blackboard true true) fun j => j.elim0]
    exact (DrawsClass.cup !s).draws (FramedHom.isClassOf_mk _ _)
  | comp _ _ ih ih' => exact ih.comp ih'
  | tensor _ _ ih ih' => exact ih.tensor ih'

/-- **Framed tangles turned by a half turn** are drawn by the turned undotted tangle. -/
theorem Draws.turned (h : Draws T S) : Draws (turned T) (S.flip true true) := by
  obtain ⟨v, w, F, h, hS⟩ := h
  exact turnsClass F h hS

end Undotted

end FurtherNotions.KirbyHandles

end
