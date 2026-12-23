/-
Any two categories of framed tangles are equivalent.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.CrossingIsotopy
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.CupIsotopy
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Units
import Canon.Lemmas.FurtherTheorems.NormalTangle.Retract
import Canon.Lemmas.Pivotal.Functors
import Canon.FurtherTheorems.NormalTangle.Representatives

/-!
# Comparison of two categories of framed tangles

Let two categories with duals be described as that of framed tangles.  Then the functor between them
that keeps tangles as they are respects the whole structure.

## Main definitions

* `FurtherTheorems.TangleModel.hom`: the morphism of a tangle between objects with the right points.
* `FurtherTheorems.TangleModel.functor`: the functor that keeps tangles as they are.

## Main statements

* `FurtherTheorems.TangleModel.isFunctor_functor`: it respects the structure.
* `FurtherTheorems.TangleModel.isFreeOn`: if one category of framed tangles is free on the positive
  point, then so is every other.
-/

open Set CategoryTheory MonoidalCategory

universe v u v₁ u₁ v₂ u₂

noncomputable section

namespace FurtherTheorems.TangleModel

open FramedCurves

variable {k : ℕ} {a b c d e f : List Bool}

section Hom

variable {C : CategoryWithDuals.{v, u} k} (T : TangleModel C) {X Y Z W : C}

/-- Every object is a tensor product of single points. -/
theorem induction_on {P : C → Prop} (X : C) (unit : P (𝟙_ C))
    (point : ∀ X, (T.signs X).length = 1 → P X) (tensor : ∀ X Y, P X → P Y → P (X ⊗ Y)) : P X := by
  induction h : T.signs X generalizing X with
  | nil => rwa [T.signs.injective (h.trans T.signs_tensorUnit.symm)]
  | cons s l ih =>
    rw [T.signs.injective (show T.signs X = T.signs (T.signs.symm [s] ⊗ T.signs.symm l) by
      simp [h, T.signs_tensorObj])]
    exact tensor _ _ (point _ (by simp)) (ih _ (by simp))

/-- The morphism that a tangle stands for whose ends are the points of `X` and `Y`. -/
def hom (M : FramedCurves k a b) (hX : T.signs X = a) (hY : T.signs Y = b) : X ⟶ Y :=
  T.homOf (cast (by rw [hX, hY]) M)

theorem exists_hom (hX : T.signs X = a) (hY : T.signs Y = b) (f : X ⟶ Y) :
    ∃ M, T.hom M hX hY = f := by
  subst hX hY
  obtain ⟨-, M, -, hM, -⟩ := T.exists_isStack f (𝟙 Y)
  exact ⟨M, hM⟩

variable {T} {hX : T.signs X = a} {hY : T.signs Y = b} {hZ : T.signs Z = c} {hW : T.signs W = d}

theorem hom_eq_iff {M N : FramedCurves k a b} :
    T.hom M hX hY = T.hom N hX hY ↔ M.IsIsotopic N := by
  subst hX hY
  exact T.homOf_eq_iff M N

theorem hom_of_isStack {L : FramedCurves k a c} {M : FramedCurves k a b} {N : FramedCurves k b c}
    (h : L.IsStack M N) : T.hom L hX hZ = T.hom M hX hY ≫ T.hom N hY hZ := by
  subst hX hY hZ
  obtain ⟨L', M', N', hM, hN, hL, h'⟩ := T.exists_isStack (T.homOf M) (T.homOf N)
  exact ((T.homOf_eq_iff L L').2 (h.isIsotopic h' ((T.homOf_eq_iff _ _).1 hM.symm)
    ((T.homOf_eq_iff _ _).1 hN.symm))).trans hL

theorem hom_of_isMirror {M : FramedCurves k b a} {N : FramedCurves k a b} (h : M.IsMirror N) :
    T.hom M hY hX = (T.hom N hX hY)† := by
  subst hX hY
  obtain ⟨M', N', hN, hM, h'⟩ := T.exists_isMirror (T.homOf N)
  exact ((T.homOf_eq_iff M M').2 (h.isIsotopic h' ((T.homOf_eq_iff _ _).1 hN.symm))).trans hM

theorem hom_of_isBeside {L : FramedCurves k e f} {M : FramedCurves k a b} {N : FramedCurves k c d}
    (h : L.IsBeside M N) {he : T.signs (X ⊗ Z) = e} {hf : T.signs (Y ⊗ W) = f} :
    T.hom L he hf = T.hom M hX hY ⊗ₘ T.hom N hZ hW := by
  subst hX hY hZ hW he hf
  obtain ⟨L', M', N', hM, hN, hL, h'⟩ := T.exists_isBeside (T.homOf M) (T.homOf N)
  refine ((T.homOf_eq_iff L L').2 ?_).trans hL
  have h1 := T.signs_tensorObj X Z
  have h2 := T.signs_tensorObj Y W
  clear hL
  revert L L'
  rw [h1, h2]
  exact fun h _ h' => h.isIsotopic h' ((T.homOf_eq_iff _ _).1 hM.symm)
    ((T.homOf_eq_iff _ _).1 hN.symm)

theorem hom_eq_of_isUpright {M : FramedCurves k a b} (hM : M.framing.IsUpright univ)
    {N : FramedCurves k (T.signs X) (T.signs Y)} (hN : N.framing.IsUpright univ) (hab : a = b) :
    T.hom M hX hY = T.homOf N := by
  subst hX hY
  have key : ∀ {a b} (_ : a = b) {M N : FramedCurves k a b}, M.framing.IsUpright univ →
      N.framing.IsUpright univ → M.IsIsotopic N := by
    rintro _ _ rfl _ _ hM hN
    exact isIsotopic_of_isUpright hM hN
  exact (T.homOf_eq_iff M N).2 (key hab hM hN)

theorem hom_eq_of_isCup {M : FramedCurves k a b} (hM : M.IsCup)
    {N : FramedCurves k (T.signs X) (T.signs Y)} (hN : N.IsCup) (ha : a = []) :
    T.hom M hX hY = T.homOf N := by
  subst hX hY
  have key : ∀ {a b} (_ : a = []) {M N : FramedCurves k a b}, M.IsCup → N.IsCup →
      M.IsIsotopic N := by
    rintro _ b rfl M N hM hN
    obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 hM.length_eq
    exact hM.isIsotopic hN
  exact (T.homOf_eq_iff M N).2 (key ha hM hN)

theorem hom_eq_of_isCrossing {M : FramedCurves k a b} (hM : M.IsCrossing)
    {N : FramedCurves k (T.signs X) (T.signs Y)} (hN : N.IsCrossing) :
    T.hom M hX hY = T.homOf N := by
  subst hX hY
  exact (T.homOf_eq_iff M N).2 (hM.isIsotopic hN)

end Hom

variable {C : CategoryWithDuals.{v, u} k} (T : TangleModel C) {X Y Z W : C}
  {D : CategoryWithDuals.{v₁, u₁} k} (S : TangleModel D) {X' Y' Z' W' : D}

/-- The morphism of `D` that stands for the same tangles as a morphism of `C`. -/
def carry (hX : S.signs X' = T.signs X) (hY : S.signs Y' = T.signs Y) (f : X ⟶ Y) : X' ⟶ Y' :=
  S.hom (T.exists_hom rfl rfl f).choose hX hY

section Carry

variable {T S}

theorem signs_tensor (hX : S.signs X' = T.signs X) (hY : S.signs Y' = T.signs Y) :
    S.signs (X' ⊗ Y') = T.signs (X ⊗ Y) := by
  rw [S.signs_tensorObj, T.signs_tensorObj, hX, hY]

variable (T S) in
theorem signs_unit : S.signs (𝟙_ D) = T.signs (𝟙_ C) :=
  S.signs_tensorUnit.trans T.signs_tensorUnit.symm

theorem signs_leftDual (hX : S.signs X' = T.signs X) : S.signs (ᘁX' : D) = T.signs (ᘁX : C) := by
  rw [S.signs_dual, T.signs_dual, hX]

theorem carry_hom {M : FramedCurves k a b} {hX : T.signs X = a} {hY : T.signs Y = b}
    (hX' : S.signs X' = T.signs X) (hY' : S.signs Y' = T.signs Y) :
    T.carry S hX' hY' (T.hom M hX hY) = S.hom M (hX'.trans hX) (hY'.trans hY) := by
  subst hX hY
  exact hom_eq_iff.2 ((T.homOf_eq_iff _ _).1 (T.exists_hom rfl rfl (T.homOf M)).choose_spec)

theorem carry_homOf (hX : S.signs X' = T.signs X) (hY : S.signs Y' = T.signs Y)
    (M : FramedCurves k (T.signs X) (T.signs Y)) :
    T.carry S hX hY (T.homOf M) = S.hom M hX hY :=
  carry_hom (hX := rfl) (hY := rfl) hX hY

variable {hX : S.signs X' = T.signs X} {hY : S.signs Y' = T.signs Y}
  {hZ : S.signs Z' = T.signs Z} {hW : S.signs W' = T.signs W}

theorem carry_carry {A B : D} (f : A ⟶ B) {hX : T.signs X = S.signs A} {hY : T.signs Y = S.signs B}
    (hX' : S.signs X' = T.signs X) (hY' : S.signs Y' = T.signs Y) :
    T.carry S hX' hY' (S.carry T hX hY f) = S.carry S (hX'.trans hX) (hY'.trans hY) f := by
  obtain ⟨M, rfl⟩ := S.exists_hom rfl rfl f
  rw [carry_hom, carry_hom, carry_hom]

variable (T) in
theorem carry_self (f : X ⟶ Y) : T.carry T rfl rfl f = f := by
  obtain ⟨M, rfl⟩ := T.exists_hom rfl rfl f
  exact carry_hom rfl rfl

theorem carry_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.carry S hX hZ (f ≫ g) = T.carry S hX hY f ≫ T.carry S hY hZ g := by
  obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := T.exists_isStack f g
  rw [← hL, carry_homOf, carry_homOf, carry_homOf, hom_of_isStack h]

theorem carry_id : T.carry S hX hX (𝟙 X) = 𝟙 X' := by
  obtain ⟨M, hM⟩ := S.exists_hom hX hX (𝟙 X')
  rw [← Category.comp_id (T.carry S hX hX (𝟙 X)), ← hM, ← carry_homOf, ← carry_comp,
    Category.id_comp]

theorem carry_dagger (f : X ⟶ Y) : T.carry S hY hX f† = (T.carry S hX hY f)† := by
  obtain ⟨M, N, rfl, hM, h⟩ := T.exists_isMirror f
  rw [← hM, carry_homOf, carry_homOf, hom_of_isMirror h]

theorem carry_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) :
    T.carry S (signs_tensor hX hZ) (signs_tensor hY hW) (f ⊗ₘ g) =
      T.carry S hX hY f ⊗ₘ T.carry S hZ hW g := by
  obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := T.exists_isBeside f g
  rw [← hL, carry_homOf, carry_homOf, carry_homOf, hom_of_isBeside h]

theorem carry_whiskerRight (hZ : S.signs Z' = T.signs Z) (f : X ⟶ Y) :
    T.carry S (signs_tensor hX hZ) (signs_tensor hY hZ) (f ▷ Z) = T.carry S hX hY f ▷ Z' := by
  rw [← tensorHom_id, carry_tensorHom (hX := hX) (hY := hY) (hZ := hZ) (hW := hZ), carry_id,
    tensorHom_id]

theorem carry_whiskerLeft (hZ : S.signs Z' = T.signs Z) (f : X ⟶ Y) :
    T.carry S (signs_tensor hZ hX) (signs_tensor hZ hY) (Z ◁ f) = Z' ◁ T.carry S hX hY f := by
  rw [← id_tensorHom, carry_tensorHom (hX := hZ) (hY := hZ) (hZ := hX) (hW := hY), carry_id,
    id_tensorHom]

theorem carry_inv {e : X ≅ Y} {e' : X' ≅ Y'} (h : T.carry S hX hY e.hom = e'.hom) :
    T.carry S hY hX e.inv = e'.inv := by
  rw [← cancel_epi e'.hom, e'.hom_inv_id, ← h, ← carry_comp, e.hom_inv_id, carry_id]

theorem carry_associator (hX : S.signs X' = T.signs X) (hY : S.signs Y' = T.signs Y)
    (hZ : S.signs Z' = T.signs Z) : T.carry S (signs_tensor (signs_tensor hX hY) hZ)
      (signs_tensor hX (signs_tensor hY hZ)) (α_ X Y Z).hom = (α_ X' Y' Z').hom := by
  obtain ⟨M, hM, hM'⟩ := T.exists_associator X Y Z
  obtain ⟨N, hN, hN'⟩ := S.exists_associator X' Y' Z'
  rw [← hM, ← hN, carry_homOf]
  exact hom_eq_of_isUpright hM' hN' (by simp [T.signs_tensorObj])

theorem carry_leftUnitor (hX : S.signs X' = T.signs X) :
    T.carry S (signs_tensor (signs_unit T S) hX) hX (λ_ X).hom = (λ_ X').hom := by
  obtain ⟨M, hM, hM'⟩ := T.exists_leftUnitor X
  obtain ⟨N, hN, hN'⟩ := S.exists_leftUnitor X'
  rw [← hM, ← hN, carry_homOf]
  exact hom_eq_of_isUpright hM' hN' (by simp [T.signs_tensorObj, T.signs_tensorUnit])

theorem carry_rightUnitor (hX : S.signs X' = T.signs X) :
    T.carry S (signs_tensor hX (signs_unit T S)) hX (ρ_ X).hom = (ρ_ X').hom := by
  obtain ⟨M, hM, hM'⟩ := T.exists_rightUnitor X
  obtain ⟨N, hN, hN'⟩ := S.exists_rightUnitor X'
  rw [← hM, ← hN, carry_homOf]
  exact hom_eq_of_isUpright hM' hN' (by simp [T.signs_tensorObj, T.signs_tensorUnit])

theorem carry_coevaluation (hX : S.signs X' = T.signs X) (h1 : (T.signs X).length = 1) :
    T.carry S (signs_unit T S) (signs_tensor (signs_leftDual hX) hX) (η_ (ᘁX : C) X) =
      η_ (ᘁX' : D) X' := by
  obtain ⟨M, hM, hM'⟩ := T.exists_isCup X h1
  obtain ⟨N, hN, hN'⟩ := S.exists_isCup X' (hX ▸ h1)
  rw [← hM, ← hN, carry_homOf]
  exact hom_eq_of_isCup hM' hN' T.signs_tensorUnit

end Carry

/-- The object of `D` with the same points as an object of `C`. -/
def obj (X : C) : D := S.signs.symm (T.signs X)

theorem signs_obj (X : C) : S.signs (T.obj S X) = T.signs X := S.signs.apply_symm_apply _

/-- The functor that keeps tangles as they are. -/
abbrev functor : C ⥤ D where
  obj := T.obj S
  map f := T.carry S (signs_obj T S _) (signs_obj T S _) f
  map_id _ := carry_id
  map_comp f g := carry_comp f g

/-- Two objects with the same points. -/
@[simps]
def sameIso {A B : D} (hA : S.signs A = T.signs X) (hB : S.signs B = T.signs X) : A ≅ B where
  hom := T.carry S hA hB (𝟙 X)
  inv := T.carry S hB hA (𝟙 X)
  hom_inv_id := by rw [← carry_comp, Category.comp_id, carry_id]
  inv_hom_id := by rw [← carry_comp, Category.comp_id, carry_id]

theorem isUnitary_sameIso {A B : D} (hA : S.signs A = T.signs X) (hB : S.signs B = T.signs X) :
    IsUnitary (T.sameIso S hA hB).hom := by
  have h : (T.sameIso S hA hB).hom† = (T.sameIso S hA hB).inv := by
    rw [sameIso_hom, ← carry_dagger, DaggerCategory.dagger_id, sameIso_inv]
  exact ⟨by rw [h, Iso.hom_inv_id], by rw [h, Iso.inv_hom_id]⟩

instance : (T.functor S).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := T.sameIso S (signs_unit T S) (signs_obj T S _)
    μIso X Y := T.sameIso S (signs_tensor (signs_obj T S X) (signs_obj T S Y)) (signs_obj T S _)
    μIso_hom_natural_left f X := by
      rw [← carry_whiskerRight (signs_obj T S X), sameIso_hom, sameIso_hom, ← carry_comp,
        ← carry_comp, Category.comp_id, Category.id_comp]
    μIso_hom_natural_right X f := by
      rw [← carry_whiskerLeft (signs_obj T S X), sameIso_hom, sameIso_hom, ← carry_comp,
        ← carry_comp, Category.comp_id, Category.id_comp]
    associativity X Y Z := by
      rw [sameIso_hom, sameIso_hom, sameIso_hom, sameIso_hom,
        ← carry_whiskerRight (signs_obj T S Z), ← carry_whiskerLeft (signs_obj T S X),
        ← carry_associator (signs_obj T S X) (signs_obj T S Y) (signs_obj T S Z), ← carry_comp,
        ← carry_comp, ← carry_comp, ← carry_comp]
      simp
    left_unitality X := by
      rw [sameIso_hom, sameIso_hom, ← carry_whiskerRight (signs_obj T S X),
        ← carry_leftUnitor (signs_obj T S X), ← carry_comp, ← carry_comp]
      simp
    right_unitality X := by
      rw [sameIso_hom, sameIso_hom, ← carry_whiskerLeft (signs_obj T S X),
        ← carry_rightUnitor (signs_obj T S X), ← carry_comp, ← carry_comp]
      simp }

open Functor.LaxMonoidal Functor.OplaxMonoidal PivotalUnit PivotalWord

theorem ε_functor : ε (T.functor S) = T.carry S (signs_unit T S) (signs_obj T S _) (𝟙 _) := rfl

theorem η_functor : η (T.functor S) = T.carry S (signs_obj T S _) (signs_unit T S) (𝟙 _) := rfl

theorem μ_functor (X Y : C) : μ (T.functor S) X Y =
    T.carry S (signs_tensor (signs_obj T S X) (signs_obj T S Y)) (signs_obj T S _) (𝟙 _) := rfl

theorem δ_functor (X Y : C) : δ (T.functor S) X Y =
    T.carry S (signs_obj T S _) (signs_tensor (signs_obj T S X) (signs_obj T S Y)) (𝟙 _) := rfl

theorem fe_functor (Y : C) (hY : (T.signs Y).length = 1) :
    fe ((T.functor S).mapExactPairing (ᘁY : C) Y) = μ (T.functor S) (ᘁY : C) Y ≫
      (T.functor S).map (fe (inferInstance : ExactPairing (ᘁY : C) Y)) ≫ η (T.functor S) := by
  let G := (T.functor S).mapExactPairing (ᘁY : C) Y
  let i := T.sameIso S (signs_obj T S (ᘁY : C)) (signs_leftDual (signs_obj T S Y))
  have h1 : η_ (T.obj S (ᘁY : C)) (T.obj S Y) ≫ (i.hom ⊗ₘ 𝟙 (T.obj S Y)) =
      η_ (ᘁ(T.obj S Y) : D) (T.obj S Y) := by
    change (ε (T.functor S) ≫ (T.functor S).map (η_ (ᘁY : C) Y) ≫ δ (T.functor S) _ _) ≫ _ = _
    rw [← carry_coevaluation (signs_obj T S Y) hY, tensorHom_id, ε_functor, δ_functor, sameIso_hom,
      ← carry_whiskerRight (signs_obj T S Y), ← carry_comp, ← carry_comp, ← carry_comp]
    simp
  have h2 : (ExactPairing.rightMateIso i : T.obj S Y ≅ T.obj S Y) = Iso.refl _ := by
    rw [← Iso.symm_eq_iff]
    ext
    exact (Category.comp_id _).symm.trans (ExactPairing.rightMate_comp_hom _ _ h1)
  have h3 := ExactPairing.rightMateIso_comp_evaluation (B := T.obj S Y) (B' := T.obj S Y) i
  rw [h2, Iso.refl_hom, id_tensorHom] at h3
  have h4 : pe Y = (η_ (ᘁY : C) Y)† := (IsDaggerPivotal.dagger_coevaluation Y).symm
  have h5 : pe (T.obj S Y) = (η_ (ᘁ(T.obj S Y) : D) (T.obj S Y))† :=
    (IsDaggerPivotal.dagger_coevaluation _).symm
  rw [fe_leftDual, fe, leftDualIso_hom_eq _ _ _ h3, h4, h5,
    ← carry_coevaluation (signs_obj T S Y) hY, ← carry_dagger, μ_functor, η_functor, sameIso_hom,
    ← carry_whiskerRight (signs_obj T S Y), ← carry_comp, ← carry_comp, ← carry_comp]
  simp

theorem isPivotal_functor : (T.functor S).IsPivotal := by
  refine Functor.isPivotal_of_fe_map _ fun Y => ?_
  induction Y using T.induction_on with
  | unit => exact ⟨_, exactPairingUnit, Functor.fe_map_unit _⟩
  | point Y hY => exact ⟨_, _, T.fe_functor S Y hY⟩
  | tensor X Y hX hY =>
    obtain ⟨_, p, hp⟩ := hX
    obtain ⟨_, q, hq⟩ := hY
    exact ⟨_, _, Functor.fe_map_tensor _ q p hq hp⟩

theorem carry_braiding (hk : 0 < k) (X Y : C) :
    let _ := C.braidedCategory hk
    let _ := D.braidedCategory hk
    ∀ (X' Y' : D) (hX : S.signs X' = T.signs X) (hY : S.signs Y' = T.signs Y),
      T.carry S (signs_tensor hX hY) (signs_tensor hY hX) (β_ X Y).hom = (β_ X' Y').hom := by
  intro _ _
  induction X using T.induction_on with
  | unit =>
    intro X' Y' hX hY
    obtain rfl : X' = 𝟙_ D := S.signs.injective (hX.trans (signs_unit T S).symm)
    rw [braiding_tensorUnit_left, braiding_tensorUnit_left, ← carry_leftUnitor hY,
      ← carry_inv (carry_rightUnitor hY), ← carry_comp]
  | point X h1 =>
    induction Y using T.induction_on with
    | unit =>
      intro X' Y' hX hY
      obtain rfl : Y' = 𝟙_ D := S.signs.injective (hY.trans (signs_unit T S).symm)
      rw [braiding_tensorUnit_right, braiding_tensorUnit_right, ← carry_rightUnitor hX,
        ← carry_inv (carry_leftUnitor hX), ← carry_comp]
    | point Y h2 =>
      intro X' Y' hX hY
      obtain ⟨M, hM, hM'⟩ := T.exists_isCrossing hk X Y h1 h2
      obtain ⟨N, hN, hN'⟩ := S.exists_isCrossing hk X' Y' (hX ▸ h1) (hY ▸ h2)
      rw [← hM, ← hN, carry_homOf, hom_eq_of_isCrossing hM' hN']
    | tensor Y₁ Y₂ h₁ h₂ =>
      intro X' Y' hX hY
      have e₁ := signs_obj T S Y₁
      have e₂ := signs_obj T S Y₂
      obtain rfl : Y' = T.obj S Y₁ ⊗ T.obj S Y₂ :=
        S.signs.injective (hY.trans (signs_tensor e₁ e₂).symm)
      rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom,
        ← h₁ _ _ hX e₁, ← h₂ _ _ hX e₂, ← carry_inv (carry_associator hX e₁ e₂),
        ← carry_associator e₁ hX e₂, ← carry_inv (carry_associator e₁ e₂ hX),
        ← carry_whiskerRight e₂, ← carry_whiskerLeft e₁, ← carry_comp, ← carry_comp, ← carry_comp,
        ← carry_comp]
  | tensor X₁ X₂ h₁ h₂ =>
    intro X' Y' hX hY
    have e₁ := signs_obj T S X₁
    have e₂ := signs_obj T S X₂
    obtain rfl : X' = T.obj S X₁ ⊗ T.obj S X₂ :=
      S.signs.injective (hX.trans (signs_tensor e₁ e₂).symm)
    rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom,
      ← h₁ _ _ e₁ hY, ← h₂ _ _ e₂ hY, ← carry_associator e₁ e₂ hY,
      ← carry_inv (carry_associator e₁ hY e₂), ← carry_associator hY e₁ e₂,
      ← carry_whiskerRight e₂, ← carry_whiskerLeft e₁, ← carry_comp, ← carry_comp, ← carry_comp,
      ← carry_comp]

/-- The functor that keeps tangles as they are respects the structure. -/
theorem isFunctor_functor : C.IsFunctor D (T.functor S) := by
  refine ⟨fun f => carry_dagger (hX := signs_obj T S _) (hY := signs_obj T S _) f,
    T.isUnitary_sameIso S (signs_unit T S) (signs_obj T S _), fun X Y =>
      T.isUnitary_sameIso S (signs_tensor (signs_obj T S X) (signs_obj T S Y)) (signs_obj T S _),
    T.isPivotal_functor S, fun hk X Y => ?_⟩
  intro _ _
  rw [μ_functor, μ_functor, ← T.carry_braiding S hk X Y _ _ (signs_obj T S X) (signs_obj T S Y),
    ← carry_comp, ← carry_comp, Category.comp_id, Category.id_comp]

theorem signs_obj_obj (X : D) : S.signs (T.obj S (S.obj T X)) = S.signs X :=
  (signs_obj T S _).trans (signs_obj S T X)

/-- To keep tangles as they are on the way there and back changes nothing. -/
def backIso : S.functor T ⋙ T.functor S ≅ 𝟭 D :=
  NatIso.ofComponents (fun X => S.sameIso S (signs_obj_obj T S X) rfl) fun {X Y} f => by
    change T.carry S (signs_obj T S _) (signs_obj T S _) (S.carry T (signs_obj S T _)
      (signs_obj S T _) f) ≫ S.carry S (signs_obj_obj T S Y) rfl _ =
        S.carry S (signs_obj_obj T S X) rfl _ ≫ f
    conv_rhs => rw [← S.carry_self f]
    rw [carry_carry, ← carry_comp, ← carry_comp, Category.id_comp, Category.comp_id]

variable {T S} in
theorem carry_one {A : D} (hA : T.signs X = S.signs A) (hX : S.signs X' = T.signs X)
    (hY : S.signs Y' = T.signs X) :
    T.carry S hX hY (𝟙 X) = S.carry S (hX.trans hA) (hY.trans hA) (𝟙 A) := by
  rw [← carry_id (hX := hA), carry_carry]

instance : NatTrans.IsMonoidal (T.backIso S).hom where
  unit := by
    rw [comp_ε]
    change (T.carry S (signs_unit T S) (signs_obj T S _) (𝟙 _) ≫ T.carry S (signs_obj T S _)
      (signs_obj T S _) (S.carry T (signs_unit S T) (signs_obj S T _) (𝟙 _))) ≫
      S.carry S (signs_obj_obj T S _) rfl (𝟙 _) = 𝟙 _
    rw [carry_one (signs_unit S T), carry_carry, ← carry_comp, ← carry_comp, Category.comp_id,
      Category.comp_id, carry_self]
  tensor X Y := by
    have h := signs_tensor (signs_obj S T X) (signs_obj S T Y)
    rw [comp_μ]
    change (T.carry S (signs_tensor (signs_obj T S _) (signs_obj T S _)) (signs_obj T S _) (𝟙 _) ≫
      T.carry S (signs_obj T S _) (signs_obj T S _) (S.carry T h (signs_obj S T _) (𝟙 _))) ≫
      S.carry S (signs_obj_obj T S _) rfl (𝟙 _) = (S.carry S (signs_obj_obj T S _) rfl (𝟙 _) ⊗ₘ
        S.carry S (signs_obj_obj T S _) rfl (𝟙 _)) ≫ 𝟙 _
    rw [carry_one h, carry_carry, ← carry_comp, ← carry_comp, Category.comp_id, Category.comp_id,
      Category.comp_id, ← carry_tensorHom, id_tensorHom_id]

/-- If one category of framed tangles is free on the positive point, then so is every other. -/
theorem isFreeOn (h : C.IsFreeOn.{v, u, v₂, u₂} (T.signs.symm [true])) :
    D.IsFreeOn.{v₁, u₁, v₂, u₂} (S.signs.symm [true]) :=
  h.of_retract (T.isFunctor_functor S) (S.isFunctor_functor T) (T.backIso S)
    (fun X => S.isUnitary_sameIso S (signs_obj_obj T S X) rfl)
    (S.sameIso T (X := S.signs.symm [true]) (signs_obj S T _) (by simp))
    (S.isUnitary_sameIso T (signs_obj S T _) (by simp))

end FurtherTheorems.TangleModel
