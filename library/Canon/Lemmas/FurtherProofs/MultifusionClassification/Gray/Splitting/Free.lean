/-
The object of a separable monad splits the monad.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Inclusion
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# Splittings split monads

Free modules are left adjoint to the underlying objects of modules, and the counit of this
adjunction has a section if the monad is separable.  So an object added for a separable monad splits
the monad.

* `FurtherProofs.GrayCategories.Splitting.adjunction`: free modules and underlying objects.
* `FurtherProofs.GrayCategories.Splitting.splitsThrough_ofMonad`: the splitting of a separable
  monad.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

/-- A cast has the cell of its target. -/
theorem cell_eqToHom {B : Type*} [Bicategory B] {x y : B} {f g : x ⟶ y} (h : f = g) :
    cell (eqToHom h) = arr g := by
  subst h
  rfl

namespace Splitting

variable {B : LinearTwoCat.{w, u} k} (P : Splitting B)

/-- The 1-morphism from an object to a splitting: the free modules. -/
abbrev free : Hom (whole P.obj) P where
  head := 𝟙 P.obj
  tail := P.fn
  car := P.fn
  car_eq := (Strict.id_comp _).symm
  lft := P.fn
  lft_eq := (Strict.id_comp _).symm
  iso := Iso.refl _
  comm := isLeftLinear_whole rfl rfl _

/-- The 1-morphism from a splitting to its object: the underlying objects of modules. -/
abbrev forget : Hom P (whole P.obj) where
  head := P.fn
  tail := 𝟙 P.obj
  car := P.fn
  car_eq := (Strict.comp_id _).symm
  lft := P.fn
  lft_eq := (Strict.comp_id _).symm
  iso := Iso.refl _
  comm := by
    have h : cell ((whole P.obj).rightAction (f := P.fn) (g := P.fn) (Strict.comp_id _).symm
        (Iso.refl _)) = arr P.fn := by
      refine (cell_rightAction (Q := whole P.obj) (f := P.fn) (Strict.comp_id _).symm
        (Iso.refl P.fn)).trans ?_
      change (arr P.fn * arr (𝟙 P.obj)) ++ ((arr P.fn * arr (𝟙 P.obj)) ++ arr P.fn) = _
      rw [horiz_arr_id, vert_arr, vert_arr]
    rw [IsLeftLinear, h, Strict.comp_id, horiz_arr_id, ← arr_comp, arr_vert_of P.sq_eq.symm,
      vert_arr]

/-- A cast of bimodules has the cell of its target. -/
theorem cell_eqToHom_val {Q R : Splitting B} {F F' : Hom Q R} (h : F = F') :
    cell (eqToHom h).1 = arr F.car := by
  subst h
  rfl

/-- The isomorphism of the free modules over the underlying objects. -/
theorem cell_forget_free_hom : cell (P.forget.comp P.free).iso.hom = arr (P.fn ≫ P.fn) := by
  rw [Hom.cell_compIso_hom]
  change (arr P.fn * arr P.fn) ++ (arr P.fn * arr P.fn) = _
  rw [← arr_comp, vert_arr]

/-- The inverse isomorphism of the free modules over the underlying objects. -/
theorem cell_forget_free_inv : cell (P.forget.comp P.free).iso.inv = arr (P.fn ≫ P.fn) :=
  cell_inv (e' := Iso.refl _) P.cell_forget_free_hom

/-- The counit: the action on a free module. -/
def counit : P.forget.comp P.free ⟶ Hom.one P :=
  ⟨eqToHom P.sq_eq.symm ≫ P.mul, by
    rw [IsRightLinear, cell_eqToHom_comp]
    change (_ * _) ++ (arr P.one * _) = (arr (P.fn ≫ 𝟙 P.obj) * _) ++ _
    rw [Strict.comp_id, P.one_eq, arr_id_horiz, P.mul_mul], by
    rw [IsLeftLinear, Category.assoc, cell_comp, cell_forget_free_hom]
    change (_ * (_ ++ cell (_ ≫ P.mul ≫ 𝟙 P.fn))) ++ (_ * arr P.one) =
      (_ * arr (𝟙 P.obj ≫ P.fn)) ++ (_ ++ cell (_ ≫ P.mul ≫ 𝟙 P.fn))
    rw [Category.comp_id, cell_eqToHom_comp, Strict.id_comp, P.one_eq, horiz_arr_id,
      arr_vert_of P.sq_eq.symm, P.mul_mul]⟩

/-- The unit: the unit of the monad. -/
def unitHom : Hom.one (whole P.obj) ⟶ P.free.comp P.forget :=
  ⟨eqToHom P.one_eq.symm ≫ P.unit ≫ eqToHom (Strict.id_comp _).symm,
    isRightLinear_whole rfl rfl _, isLeftLinear_whole rfl rfl _⟩

/-- The counit has a section. -/
theorem exists_section : ∃ s : Hom.one P ⟶ P.forget.comp P.free, s ≫ P.counit = 𝟙 _ := by
  obtain ⟨s, h₁, h₂, h₃⟩ := P.separable
  refine ⟨⟨s ≫ eqToHom P.sq_eq, ?_, ?_⟩, Subtype.ext (cell_injective ?_)⟩
  · rw [IsRightLinear, cell_comp_eqToHom]
    change (_ * _) ++ (arr (P.fn ≫ 𝟙 P.obj) * _) = (arr P.one * _) ++ _
    rw [Strict.comp_id, P.one_eq, arr_id_horiz, h₃]
  · have h : cell ((Hom.one P).iso.hom ≫ (s ≫ eqToHom P.sq_eq) ≫
        (P.forget.comp P.free).iso.inv) = cell s := by
      rw [cell_comp, cell_comp, cell_forget_free_inv, cell_comp_eqToHom,
        vert_arr_of P.sq_eq.symm]
      exact arr_vert _
    rw [IsLeftLinear, h]
    change (_ * _) ++ (_ * arr (𝟙 P.obj ≫ P.fn)) = (_ * arr P.one) ++ _
    rw [Strict.id_comp, P.one_eq, horiz_arr_id, h₂]
  · change cell ((s ≫ eqToHom P.sq_eq) ≫ eqToHom P.sq_eq.symm ≫ P.mul) = arr P.fn
    rw [cell_comp, cell_comp_eqToHom, cell_eqToHom_comp, h₁]

/-- The cell of the unit followed by free modules. -/
theorem cell_unit_free : cell (Hom.whiskerRight P.unitHom P.free).1 = cell P.unit * arr P.fn := by
  rw [Hom.whiskerRight_cell]
  change (arr (𝟙 P.obj) * arr P.fn) ++ ((cell (_ ≫ P.unit ≫ _) * arr P.fn) ++
    (arr (𝟙 P.obj ≫ P.fn) * arr P.fn)) = _
  rw [cell_eqToHom_comp, cell_comp_eqToHom, arr_id_horiz, Strict.id_comp, ← arr_comp,
    ← cell_whiskerRight, vert_arr, arr_vert_of (by rw [P.one_eq, Strict.id_comp])]

/-- The cell of the counit followed by underlying objects. -/
theorem cell_counit_forget : cell (Hom.whiskerRight P.counit P.forget).1 = cell P.mul := by
  rw [Hom.whiskerRight_cell]
  change (arr (P.fn ≫ 𝟙 P.obj) * arr P.fn) ++ ((cell (_ ≫ P.mul) * arr (𝟙 P.obj)) ++
    (arr P.one * arr P.fn)) = _
  rw [cell_eqToHom_comp, horiz_arr_id, Strict.comp_id, P.one_eq, arr_id_horiz, ← arr_comp,
    vert_arr, arr_vert_of P.sq_eq.symm]

/-- The cell of a composite of three 2-morphisms of splittings with a cast in the middle. -/
theorem cell_zigzag {Q R : Splitting B} {F G G' H : Hom Q R} (θ : F ⟶ G) (h : G = G')
    (κ : G' ⟶ H) : cell (θ ≫ eqToHom h ≫ κ).1 = cell θ.1 ++ cell κ.1 := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Hom.comp_cell]

/-- The left zigzag without coherence. -/
theorem leftZigzag_eq {C : Type*} [Bicategory C] {a b : C} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  rw [leftZigzag]
  bicategory

/-- The right zigzag without coherence. -/
theorem rightZigzag_eq {C : Type*} [Bicategory C] {a b : C} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  rw [rightZigzag]
  bicategory

/-- Free modules are left adjoint to the underlying objects. -/
def adjunction : Bicategory.Adjunction (B := (core B).toTwoCat) (a := whole P.obj) (b := P)
    P.free P.forget where
  unit := P.unitHom
  counit := P.counit
  left_triangle := by
    refine (leftZigzag_eq (C := (core B).toTwoCat) (a := whole P.obj) (b := P) (f := P.free)
      (g := P.forget) P.unitHom P.counit).trans (Subtype.ext (cell_injective ?_))
    refine (cell_zigzag (Hom.whiskerRight P.unitHom P.free) (Hom.comp_assoc _ _ _)
      (Hom.whiskerLeft P.free P.counit)).trans ?_
    rw [cell_unit_free]
    change _ ++ cell (𝟙 P.obj ◁ _) =
      cell (eqToHom (Hom.one_comp P.free) ≫ eqToHom (Hom.comp_one P.free).symm).1
    rw [eqToHom_trans, cell_eqToHom_val, cell_whiskerLeft, arr_id_horiz]
    change _ ++ cell (_ ≫ _) = arr (𝟙 P.obj ≫ P.fn)
    rw [cell_eqToHom_comp, P.unit_mul, Strict.id_comp]
  right_triangle := by
    refine (rightZigzag_eq (C := (core B).toTwoCat) (a := whole P.obj) (b := P) (f := P.free)
      (g := P.forget) P.unitHom P.counit).trans (Subtype.ext (cell_injective ?_))
    refine (cell_zigzag (Hom.whiskerLeft P.forget P.unitHom) (Hom.comp_assoc _ _ _).symm
      (Hom.whiskerRight P.counit P.forget)).trans ?_
    rw [cell_counit_forget]
    change cell (P.fn ◁ _) ++ _ =
      cell (eqToHom (Hom.comp_one P.forget) ≫ eqToHom (Hom.one_comp P.forget).symm).1
    rw [eqToHom_trans, cell_eqToHom_val, cell_whiskerLeft]
    change (_ * cell (_ ≫ _ ≫ _)) ++ _ = arr (P.fn ≫ 𝟙 P.obj)
    rw [cell_eqToHom_comp, cell_comp_eqToHom, P.mul_unit, Strict.comp_id]

/-- The free modules, as objects, are the values of the monad. -/
theorem free_comp_forget : P.free.comp P.forget = Hom.whole P.fn :=
  Hom.ext_cell (Strict.id_comp _) (Strict.comp_id _) (by
    rw [Hom.cell_compIso_hom]
    change (arr P.fn * arr (𝟙 P.obj)) ++ (arr (𝟙 P.obj) * arr P.fn) = arr P.fn
    rw [horiz_arr_id, arr_id_horiz, vert_arr])

/-- The multiplication of the monad of the adjunction. -/
theorem cell_adjunctionMul : cell (adjunctionMul P.adjunction).1 = cell P.mul := by
  have h {F : Hom (whole P.obj) P} {G G' : Hom P (whole P.obj)} (e : G = G') :
      Hom.whiskerLeft F (eqToHom e) = eqToHom (congrArg F.comp e) := (core B).left_eqToHom F e
  change cell (eqToHom (Hom.comp_assoc _ _ _) ≫
    Hom.whiskerLeft P.free (eqToHom (Hom.comp_assoc _ _ _).symm) ≫
      Hom.whiskerLeft P.free (Hom.whiskerRight P.counit P.forget) ≫
        Hom.whiskerLeft P.free (eqToHom (Hom.one_comp _))).1 = _
  have h' : cell (Hom.whiskerLeft P.free (Hom.whiskerRight P.counit P.forget)).1 = cell P.mul := by
    change cell (𝟙 P.obj ◁ _) = _
    rw [cell_whiskerLeft, arr_id_horiz, cell_counit_forget]
  rw [h, h, Hom.comp_cell, Hom.comp_cell, Hom.comp_cell, cell_eqToHom_val, cell_eqToHom_val,
    cell_eqToHom_val, h']
  change arr ((𝟙 P.obj ≫ P.fn) ≫ 𝟙 P.obj ≫ P.fn) ++ (arr (𝟙 P.obj ≫ P.fn ≫ 𝟙 P.obj ≫ P.fn) ++
    (_ ++ arr (𝟙 P.obj ≫ P.one ≫ P.fn))) = _
  simp only [P.one_eq, Strict.id_comp, vert_arr, arr_vert_of P.sq_eq.symm]

/-- A separable monad as a splitting. -/
abbrev ofMonad {x : B} (q : x ⟶ x) [MonObj q] (h : IsSeparableMonad q) : Splitting B where
  obj := x
  one := 𝟙 x
  one_eq := rfl
  fn := q
  sq := q ≫ q
  sq_eq := rfl
  unit := monadUnit q
  mul := monadMul q
  unit_mul := by
    have h : monadUnit q ▷ q ≫ monadMul q = (λ_ q).hom := MonObj.one_mul q
    rw [← cell_whiskerRight, ← cell_comp, h, Strict.leftUnitor_eqToIso, eqToIso.hom, cell_eqToHom]
  mul_unit := by
    have h : q ◁ monadUnit q ≫ monadMul q = (ρ_ q).hom := MonObj.mul_one q
    rw [← cell_whiskerLeft, ← cell_comp, h, Strict.rightUnitor_eqToIso, eqToIso.hom, cell_eqToHom]
  mul_mul := by
    have h : monadMul q ▷ q ≫ monadMul q = (α_ q q q).hom ≫ q ◁ monadMul q ≫ monadMul q :=
      MonObj.mul_assoc q
    rw [← cell_whiskerLeft, ← cell_whiskerRight, ← cell_comp, ← cell_comp, h,
      Strict.associator_eqToIso, eqToIso.hom, cell_eqToHom_comp]
  separable := by
    obtain ⟨c, h₁, h₂, h₃⟩ := h
    rw [Strict.associator_eqToIso] at h₁ h₂
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [← cell_comp]
      exact congrArg cell h₃
    · have h := congrArg cell h₁
      rw [cell_comp, eqToIso.inv, cell_comp_eqToHom_comp, cell_whiskerLeft, cell_whiskerRight] at h
      exact h.symm
    · have h := congrArg cell h₂
      rw [cell_comp, eqToIso.hom, cell_comp_eqToHom_comp, cell_whiskerLeft, cell_whiskerRight] at h
      exact h.symm

/-- Casts respect equal multiplications. -/
theorem mul_comp_eqToHom {C : Type*} [Bicategory C] {a : C} {t t' : a ⟶ a} (e : t = t')
    {m : t ≫ t ⟶ t} {m' : t' ≫ t' ⟶ t'} (h : m ≍ m') :
    m ≫ eqToHom e = eqToHom e ▷ t ≫ t' ◁ eqToHom e ≫ m' := by
  subst e
  simp [eq_of_heq h]

/-- The image of the multiplication of a monad. -/
theorem cell_mapMul {x : B} (q : x ⟶ x) [MonObj q] :
    cell (mapMul (ShortProofs.WeakEquivalence.toPseudofunctor (wholeFun B)) (monadMul q)).1 =
      cell (monadMul q) := by
  refine (Hom.comp_cell (eqToHom (Hom.whole_comp q q).symm)
    ((wholeFunctor x x).map (monadMul q))).trans ?_
  rw [cell_eqToHom_val]
  exact arr_vert _

/-- A separable monad splits through the object that it gives. -/
theorem splitsThrough_ofMonad {x : B} (q : x ⟶ x) [MonObj q] (h : IsSeparableMonad q) :
    SplitsThrough ((ShortProofs.WeakEquivalence.toPseudofunctor (wholeFun B)).map q)
      (mapMul (ShortProofs.WeakEquivalence.toPseudofunctor (wholeFun B)) (monadMul q))
        (ofMonad q h) := by
  let P := ofMonad q h
  have e := P.free_comp_forget
  exact ⟨P.free, P.forget, P.adjunction, P.exists_section, eqToIso e,
    mul_comp_eqToHom (C := (core B).toTwoCat) e (Hom.heq_of_cell (congrArg₂ Hom.comp e e) e
      (P.cell_adjunctionMul.trans (cell_mapMul q).symm))⟩

end Splitting

end FurtherProofs.GrayCategories
