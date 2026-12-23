import Canon.Lemmas.FurtherTheory.Gray.Identification
import Canon.Lemmas.FurtherTheory.Gray.TriangulatorLaws

/-!
# Gray categories with duals with one object and one 1-morphism

A linear Gray category with one object and one 1-morphism is a braided category. It has duals
exactly if the daggers of its objects, with their evaluations and coevaluations, are a strictly
pivotal structure; the fold and the triangulator of the only 1-morphism are identities.

## Main results

* `FurtherTheory.GrayDuals.isLinearGrayCategoryWithDuals_iff_of_subsingleton`.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT

namespace FurtherTheory.GrayDuals

variable {k : Type uk} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}
  [hO : Fact O.toGrayOperations.IsCoherent]

open GrayOperations.IsCoherent
open scoped GrayOperations.IsCoherent

omit hO in
/-- A 2-morphism over a rewritten target. -/
theorem cast_eq_comp {a b : O.Obj} {f g g' : O.Hom₁ a b} [Fact O.toGrayOperations.IsCoherent]
    (h : g = g') (X : f ⟶ g) : cast (congrArg (O.Hom₂ f) h) X = X ≫ eqToHom h := by
  subst h; exact (Strict.comp_id X).symm

omit hO in
/-- A 2-morphism over a source rewritten inside a composite. -/
theorem cast_eq_comp_left {a b c : O.Obj} {f f' : O.Hom₁ a b} {g : O.Hom₁ b c} {l : O.Hom₁ a c}
    [Fact O.toGrayOperations.IsCoherent] (h : f = f') (X : O.comp₁ f g ⟶ l) :
    cast (congrArg (fun e => O.Hom₂ (O.comp₁ e g) l) h) X =
      eqToHom (congrArg (O.comp₁ · g) h.symm) ≫ X := by
  subst h; exact (Strict.id_comp X).symm

/-- The Z-shaped 2-morphism is that of the written-out laws. -/
theorem zorro_eq' (h : O.HasDualLaws) {a b : O.Obj} (f : O.Hom₁ a b) :
    O.zorro f = h.foldData.zorro f := by
  obtain ⟨h₁, h₂, h₃⟩ := O.zorro_eq f
  refine h₃.trans ((congrArg₂ (fun X Y => O.comp₂ X Y)
    (cast_eq_comp h₂ (O.lmapHom f (O.foldHom f))) (congrArg (fun X => O.box₂ X (O.id₂ f))
      (cast_eq_comp_left h₁ (O.daggerHom (O.foldHom (O.sharp f)))))).trans ?_)
  exact Strict.assoc (O.lmapHom f (O.foldHom f)) (eqToHom h₂)
    (O.rmapHom (eqToHom (congrArg (O.comp₁ · (O.sharp f)) h₁.symm) ≫
      O.daggerHom (O.foldHom (O.sharp f))) f)

omit hO in
/-- An identity 2-morphism over rewritten ends. -/
theorem cast_id {a b : O.Obj} {f g g' : O.Hom₁ a b} (h : f = g) (h' : f = g') :
    cast (congrArg₂ O.Hom₂ h h') (O.id₂ f) = eqToHom (h.symm.trans h') := by
  subst h h'; rfl

/-- The straight 2-morphism is that of the written-out laws. -/
theorem straight_eq' {a b : O.Obj} (f : O.Hom₁ a b) :
    O.straight f = GrayData.straight (G := grayData O.toGrayOperations) f := by
  obtain ⟨h₁, h₂, h₃⟩ := O.straight_eq f
  exact h₃.trans (cast_id h₁ h₂)

variable (h : O.HasDualLaws)
  (ht : ∀ a : O.Obj, HEq (O.triangulator (O.id₁ a)) (O.id₃ (O.id₂ (O.id₁ a))))
  (t : ∀ {a b : O.Obj} (f : O.Hom₁ a b), h.foldData.zorro f ≅
    GrayData.straight (G := grayData O.toGrayOperations) f)
  (ht' : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (t f).hom (O.triangulator f))

include ht ht' in
/-- An isomorphism equal to an identity triangulator identifies the Z with the straight
2-morphism. -/
theorem isIdentification_triangulator (a : O.Obj) : IsIdentification (t (O.id₁ a)).hom :=
  ⟨h.foldData.zorro_id a, eq_of_heq ((ht' _).trans ((ht a).trans
    ((grayData O.toGrayOperations).zorro_id_heq h.foldData a).symm))⟩

include ht in
/-- With one object and one 1-morphism, whose triangulator is the identity, the laws of the
triangulators hold. -/
theorem hasTriangulatorLaws_of_subsingleton [Subsingleton O.Obj]
    [∀ a b : O.Obj, Subsingleton (O.Hom₁ a b)] : GrayDualOperations.HasTriangulatorLaws h where
  zorro_eq := zorro_eq' h
  straight_eq := straight_eq'
  exists_iso {a b} f := by
    obtain rfl := Subsingleton.elim a b
    obtain rfl := Subsingleton.elim f (O.id₁ a)
    exact ⟨eqToIso (h.foldData.zorro_id a),
      ((grayData O.toGrayOperations).zorro_id_heq h.foldData a).trans (ht a).symm⟩
  triangulator_id := ht
  triangulator_comp t h' {a b c} f g := by
    obtain rfl := Subsingleton.elim a b
    obtain rfl := Subsingleton.elim a c
    obtain rfl := Subsingleton.elim f (O.id₁ a)
    obtain rfl := Subsingleton.elim g (O.id₁ a)
    have h₁ := isIdentification_triangulator h ht t h' a
    refine IsIdentification.eq ?_ (IsIdentification.compTriangulator h.foldData t h₁)
    rw [Subsingleton.elim (O.comp₁ (O.id₁ a) (O.id₁ a)) (O.id₁ a)]
    exact h₁
  untwist t h' {a b} f := by
    obtain rfl := Subsingleton.elim a b
    obtain rfl := Subsingleton.elim f (O.id₁ a)
    exact IsIdentification.eq (IsIdentification.twistLoop h.foldData t
      (isIdentification_triangulator h ht t h' a)) ⟨rfl, rfl⟩

omit hO in
/-- Daggers of equal 2-morphisms are equal. -/
theorem dagger_heq {a b : O.Obj} {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g')
    {X : O.Hom₂ f g} {X' : O.Hom₂ f' g'} (hX : HEq X X') : HEq (O.dagger X) (O.dagger X') := by
  subst hf hg; cases hX; rfl

/-- An adjunction with a rewritten left adjoint. -/
theorem exists_adjunction {B : Type*} [Bicategory B] {x y : B} {l l' : x ⟶ y} {r : y ⟶ x}
    (A : l ⊣ r) (h : l = l') {u : 𝟙 x ⟶ l' ≫ r} {e : r ≫ l' ⟶ 𝟙 y} (hu : HEq A.unit u)
    (he : HEq A.counit e) :
    ∃ A' : l' ⊣ r, A'.unit = u ∧ A'.counit = e := by
  subst h
  exact ⟨A, eq_of_heq hu, eq_of_heq he⟩

section Pivotal

variable {B : Type*} [Bicategory B] [Bicategory.Strict B] (P : StrictPivotal B)
  {d : ∀ {x y : B}, (x ⟶ y) → (y ⟶ x)} (hd : ∀ {x y : B} (X : x ⟶ y), P.dual X = d X)
  {u : ∀ {x y : B} (X : x ⟶ y), 𝟙 y ⟶ d X ≫ X}
  (hu : ∀ {x y : B} (X : x ⟶ y), HEq (P.adj X).unit (u X)) {x y z : B}

include hd

/-- Duals that are those of a strictly pivotal structure are an involution. -/
theorem dual_dual_of_dual_eq (X : x ⟶ y) : d (d X) = X := by
  rw [← hd, ← hd, P.dual_dual]

include hu

/-- The coevaluation of a composite, for duals that are those of a strictly pivotal structure. -/
theorem comp_unit_of_dual_eq (X : x ⟶ y) (Y : y ⟶ z) (e : 𝟙 y ≫ Y = Y) :
    HEq (u (X ≫ Y)) (u Y ≫ eqToHom (congrArg (d Y ≫ ·) e.symm) ≫ d Y ◁ u X ▷ Y) := by
  obtain rfl : @P.dual = @d := by
    funext x y X; exact hd X
  obtain rfl : (fun {x y} (X : x ⟶ y) => (P.adj X).unit) = @u := by
    funext x y X; exact eq_of_heq (hu X)
  exact unit_comp_heq P X Y

/-- Mates exist twice, for duals that are those of a strictly pivotal structure. -/
theorem exists_mate_of_dual_eq {X Y : x ⟶ y} (φ : X ⟶ Y) (hX : d (d X) = X) (hY : d (d Y) = Y) :
    ∃ ψ : d Y ⟶ d X, u X ≫ d X ◁ φ = u Y ≫ ψ ▷ Y ∧ u (d Y) ≫ d (d Y) ◁ ψ =
      u (d X) ≫ (eqToHom hX ≫ φ ≫ eqToHom hY.symm) ▷ d X := by
  obtain rfl : @P.dual = @d := by
    funext x y X; exact hd X
  obtain rfl : (fun {x y} (X : x ⟶ y) => (P.adj X).unit) = @u := by
    funext x y X; exact eq_of_heq (hu X)
  exact ⟨P.toRightDuals.mate φ, (unit_comp_eq_iff (P.adj X) (P.adj Y) _ φ).2 rfl,
    (unit_comp_eq_iff (P.adj (P.dual Y)) (P.adj (P.dual X)) _ _).2 (P.mate_mate φ)⟩

end Pivotal

section OneMorphism

/-- The product of two identifications. -/
theorem isIdentification_box {a b c : O.Obj}
    {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X : f ⟶ f'} {Y : g ⟶ g'} (hX : IsIdentification X)
    (hY : IsIdentification Y) :
    IsIdentification (show O.comp₁ f g ⟶ O.comp₁ f' g' from O.box₂ X Y) := by
  obtain ⟨rfl, rfl⟩ := hX
  obtain ⟨rfl, rfl⟩ := hY
  exact ⟨rfl, hO.out.box₂_id f g⟩

omit hO in
/-- In a 2-category with one object, an arrow equal to an identity is an identification. -/
theorem isIdentification_of_heq {C : Type*} [Category C] [Subsingleton C] {x y : C} {X : x ⟶ y}
    (h : HEq X (𝟙 x)) : IsIdentification X := by
  obtain rfl := Subsingleton.elim x y
  exact ⟨rfl, eq_of_heq h⟩

variable [Subsingleton O.Obj] [∀ a b : O.Obj, Subsingleton (O.Hom₁ a b)]

/-- A fold that is the identity is an identification. -/
theorem isIdentification_fold (hf : ∀ a : O.Obj, HEq (O.fold (O.id₁ a)) (O.id₂ (O.id₁ a)))
    {a b : O.Obj} (f : O.Hom₁ a b) : IsIdentification (O.foldHom f) := by
  obtain rfl := Subsingleton.elim a b
  obtain rfl := Subsingleton.elim f (O.id₁ a)
  exact isIdentification_of_heq (hf a)

/-- With one object and one 1-morphism, whose fold is the identity, a strictly pivotal structure
gives the laws of the dual operations. -/
theorem hasDualLaws_of_subsingleton (P : ∀ a b : O.Obj, StrictPivotal (O.Hom₁ a b))
    (hd : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g), (P a b).dual X = O.daggerHom X)
    (hu : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g), HEq ((P a b).adj X).unit (O.coevHom X))
    (hc : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : f ⟶ g), HEq ((P a b).adj X).counit (O.evHom X))
    (hf : ∀ a : O.Obj, HEq (O.fold (O.id₁ a)) (O.id₂ (O.id₁ a))) : O.HasDualLaws where
  dagger_id f := (hd _).symm.trans ((P _ _).dual_id f)
  dagger_comp X Y := by
    have h := (P _ _).dual_comp X Y
    rwa [hd, hd, hd] at h
  dagger_dagger X := dual_dual_of_dual_eq (P _ _) hd X
  dagger_rmapHom {a b c} f f' X g := by
    obtain rfl := Subsingleton.elim b c
    obtain rfl := Subsingleton.elim g (O.id₁ b)
    exact eq_of_heq ((dagger_heq (hO.out.comp₁_id _) (hO.out.comp₁_id _) (hO.out.box₂_id₁ X)).trans
      (hO.out.box₂_id₁ (O.dagger X)).symm)
  dagger_lmapHom {a b c} f g g' Y := by
    obtain rfl := Subsingleton.elim a b
    obtain rfl := Subsingleton.elim f (O.id₁ a)
    exact eq_of_heq ((dagger_heq (hO.out.id_comp₁ _) (hO.out.id_comp₁ _) (hO.out.id_box₂ Y)).trans
      (hO.out.id_box₂ (O.dagger Y)).symm)
  zigzag_dagger X := by
    obtain ⟨A, h, h'⟩ := exists_adjunction ((P _ _).adj X) (hd X) (hu X) (hc X)
    rw [← h, ← h']
    exact left_zigzag A
  zigzag X := by
    obtain ⟨A, h, h'⟩ := exists_adjunction ((P _ _).adj X) (hd X) (hu X) (hc X)
    rw [← h, ← h']
    exact right_zigzag A
  coev_id f := (hu _).symm.trans (unit_id_heq (P _ _) f)
  coev_comp {a b} _ _ _ X Y := comp_unit_of_dual_eq (P a b) hd hu X Y (Strict.id_comp Y)
  slide {a b} _ _ X Y φ := exists_mate_of_dual_eq (P a b) hd hu φ
    (dual_dual_of_dual_eq (P a b) hd X) (dual_dual_of_dual_eq (P a b) hd Y)
  sharp_sharp f := Subsingleton.elim _ _
  sharp_id a := Subsingleton.elim _ _
  fold_id := hf
  sharp_comp f g := Subsingleton.elim _ _
  fold_comp {a b c} f g := by
    obtain ⟨h₁, h₂⟩ := isIdentification_fold hf (O.comp₁ f g)
    obtain ⟨h₃, h₄⟩ := (isIdentification_fold hf g).comp ((IsIdentification.eqToHom
      (congrArg (O.comp₁ (O.sharp g)) (hO.out.id_comp₁ g).symm)).comp (isIdentification_box
        (X := O.id₂ (O.sharp g)) ⟨rfl, rfl⟩
        (isIdentification_box (isIdentification_fold hf f) (Y := O.id₂ g) ⟨rfl, rfl⟩)))
    refine (heq_of_eq h₂).trans (HEq.trans ?_ (heq_of_eq h₄).symm)
    exact GrayData.eqToHom_heq_eqToHom rfl (Subsingleton.elim _ _) _ _

omit hO in
/-- Operations with one object and one 1-morphism form a linear Gray category with duals exactly if
they form a linear Gray category, the daggers with their evaluations and coevaluations are a
strictly pivotal structure, and the fold and the triangulator are identities. -/
theorem isLinearGrayCategoryWithDuals_iff_of_subsingleton : O.IsLinearGrayCategoryWithDuals ↔
    ∃ _ : Fact O.toGrayOperations.IsCoherent,
      (∀ a b : O.Obj, ∃ P : StrictPivotal (O.Hom₁ a b), ∀ (f g : O.Hom₁ a b) (X : f ⟶ g),
        P.dual X = O.daggerHom X ∧ HEq (P.adj X).unit (O.coevHom X) ∧
          HEq (P.adj X).counit (O.evHom X)) ∧
      ∀ a : O.Obj, HEq (O.fold (O.id₁ a)) (O.id₂ (O.id₁ a)) ∧
        HEq (O.triangulator (O.id₁ a)) (O.id₃ (O.id₂ (O.id₁ a))) := by
  rw [isLinearGrayCategoryWithDuals_iff]
  constructor
  · rintro ⟨hO, h, T⟩
    exact ⟨hO, fun a b => ⟨h.pivotal a b, fun f g X => ⟨rfl, HEq.rfl, HEq.rfl⟩⟩,
      fun a => ⟨h.fold_id a, T.triangulator_id a⟩⟩
  · rintro ⟨hO, hP, h⟩
    choose P hP using hP
    exact ⟨hO, hasDualLaws_of_subsingleton P (fun X => (hP _ _ _ _ X).1)
      (fun X => (hP _ _ _ _ X).2.1) (fun X => (hP _ _ _ _ X).2.2) fun a => (h a).1,
      hasTriangulatorLaws_of_subsingleton _ fun a => (h a).2⟩

end OneMorphism

end FurtherTheory.GrayDuals
