/-
A nondegenerate braiding of rational 2-vector spaces graded by three degrees.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectHexagon
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# A nondegenerate braided 2-category that is not `2Vect`

On `2Vect_{ℤ/3}` over the rationals, scale both hexagonators by `2` to the power of a degree times
the carry of the other two.  As `2` is no cube in `ℚ`, an object of the centre lives in degree zero
and has one trivialisation only, so the centre is `2Vect`, while the 2-category has three classes
of lines.

## Main results

* `HigherFusion.GradedTwoVect.forgetCarry_isLinearBiequivalence`: the centre is `2Vect`.
* `HigherFusion.GradedTwoVect.not_areLinearlyBiequivalent_three`: the 2-category is not.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

/-- The degrees. -/
abbrev Three : Type := Multiplicative (ZMod 3)

/-- A degree as a number below three. -/
def natDeg (x : Three) : ℕ := (Multiplicative.toAdd x).val

/-- The exponent of the scalar: a degree times the carry of two further ones. -/
def carryExp (a b c : Three) : ℕ := natDeg a * ((natDeg b + natDeg c) / 3)

/-- The number two as a unit. -/
def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

theorem carryExp_shuffle : ∀ a b c d : Three,
    carryExp a c d + carryExp a b (c * d) = carryExp a (b * c) d + carryExp a b c ∧
      carryExp (a * b) c d + carryExp c a b + carryExp d a b =
        carryExp (c * d) a b + carryExp a c d + carryExp b c d := by
  unfold carryExp natDeg
  decide

theorem carryExp_comm (a b c : Three) : carryExp a b c = carryExp a c b := by
  unfold carryExp
  rw [Nat.add_comm (natDeg b)]

/-- The scalars of the carry. -/
def carryScalars : HexagonScalars ℚ Three where
  r a b c := twoUnit ^ carryExp a b c
  s a b c := twoUnit ^ carryExp c a b
  shuffleOneThree a b c d := by
    simp only [← pow_add]
    rw [(carryExp_shuffle a b c d).1]
  shuffleThreeOne a b c d := by
    simp only [← pow_add]
    exact congrArg (twoUnit ^ ·) (by have := (carryExp_shuffle d a b c).1; omega)
  shuffleTwoTwo a b c d := by
    simp only [← pow_add]
    rw [(carryExp_shuffle a b c d).2]
  breen a b c := by
    simp only [← pow_add]
    rw [carryExp_comm a c b, carryExp_comm c b a]

/-- The braided monoidal 2-category of the carry. -/
abbrev carryBraided := carryScalars.braided

/-! ### Trivialisations -/

theorem eq_one_of_carry (g : Three) (t : Three → ℚ) (ht : ∀ a, t a ≠ 0)
    (h : ∀ a b, t (a * b) = 2 ^ (2 * carryExp g a b) * t b * t a) :
    g = 1 ∧ ∀ a, t a = 1 := by
  have h1 : t 1 = 1 := by
    have := h 1 1
    rw [mul_one, (by unfold carryExp natDeg; decide : ∀ g : Three, carryExp g 1 1 = 0) g] at this
    exact mul_left_cancel₀ (ht 1) (by simpa using this.symm)
  have h2 : t (Multiplicative.ofAdd 2) = t (Multiplicative.ofAdd 1) ^ 2 := by
    rw [show (Multiplicative.ofAdd 2 : Three) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
      from rfl, h, (by unfold carryExp natDeg; decide : ∀ g : Three,
        carryExp g (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 0) g]
    ring
  have hc : (1 : ℚ) = 2 ^ (2 * natDeg g) * t (Multiplicative.ofAdd 1) ^ 3 := by
    have := h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
    rw [show (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 2 : Three) = 1 from rfl, h1, h2,
      (by unfold carryExp natDeg; decide : ∀ g : Three,
        carryExp g (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) = natDeg g) g] at this
    linarith [this]
  have hv := congrArg (padicValRat 2) hc
  have ht1 := ht (Multiplicative.ofAdd 1)
  rw [padicValRat.one, padicValRat.mul (by positivity) (pow_ne_zero _ ht1), padicValRat.pow,
    padicValRat.pow, (by simpa using padicValRat.self (p := 2) one_lt_two :
      padicValRat 2 (2 : ℚ) = 1)] at hv
  have hg : natDeg g = 0 := by
    have : natDeg g < 3 := ZMod.val_lt _
    push_cast at hv
    omega
  refine ⟨(by unfold natDeg; decide : ∀ g : Three, natDeg g = 0 → g = 1) g hg, fun a => ?_⟩
  rw [hg] at hc
  have hone : t (Multiplicative.ofAdd 1) = 1 :=
    ((by decide : Odd 3).strictMono_pow (R := ℚ)).injective (by simpa using hc.symm)
  rcases (by decide : ∀ a : Three, a = 1 ∨ a = Multiplicative.ofAdd 1 ∨
    a = Multiplicative.ofAdd 2) a with rfl | rfl | rfl
  · exact h1
  · exact hone
  · rw [h2, hone, one_pow]

variable (X : SyllepticCentre carryBraided)

/-- The trivialisation at a degree. -/
def carryTriv (i : X.obj.ι) (a : Three) : ℚ :=
  (X.trivialisation ⟨Unit, fun _ => a⟩).hom.mat
    ((doubleEquiv X.obj ⟨Unit, fun _ => a⟩).symm (i, ())) (i, ())

theorem scalesBy_carryTriv (W : GradedTwoVect ℚ Three) :
    ScalesBy (X.trivialisation W).hom fun x => carryTriv X x.1 (W.deg x.2) := by
  let τ : ∀ W, (swapBraiding ℚ Three).bApp X.obj W ≫ (swapBraiding ℚ Three).bApp W X.obj ≅
      𝟙 ((tensorAssociator ℚ Three).tensorObj X.obj W) := X.trivialisation
  refine ⟨doubleEquiv X.obj W, doubleEquiv_src X.obj W, doubleEquiv_tgt X.obj W,
    (eq_monoHom_of_injective (doubleEquiv X.obj W) (doubleEquiv_src X.obj W)
      (doubleEquiv_tgt X.obj W) Function.injective_id (τ W).hom).trans
      (monoHom_congr (fun _ => rfl) fun p => ?_)⟩
  obtain ⟨x, rfl⟩ := (doubleEquiv X.obj W).symm.surjective p
  let g : (⟨Unit, fun _ => W.deg x.2⟩ : GradedTwoVect ℚ Three) ⟶ W :=
    ⟨Unit, id, fun _ => x.2, fun _ => rfl⟩
  exact (coeff_eq_of_commutesWith (η := τ _) (η' := τ W) (𝟙 X.obj) g
    (X.natural g) x.1 ()).symm

theorem carryTriv_ne_zero (i : X.obj.ι) (a : Three) : carryTriv X i a ≠ 0 := by
  obtain ⟨e, hs, ht, he⟩ := scalesBy_carryTriv X ⟨Unit, fun _ => a⟩
  exact coeff_ne_zero (X.trivialisation _) he
    ((doubleEquiv X.obj ⟨Unit, fun _ => a⟩).symm (i, ()))

theorem carryTriv_mul (i : X.obj.ι) (a b : Three) : carryTriv X i (a * b) =
    2 ^ (2 * carryExp (X.obj.deg i) a b) * carryTriv X i b * carryTriv X i a := by
  have h₁ := HexagonScalars.scalesBy_trivialiseTensor (scalesBy_carryTriv X) ⟨Unit, fun _ => a⟩
    ⟨Unit, fun _ => b⟩
  have h₂ := carryScalars.scalesBy_trivialiseFactors (scalesBy_carryTriv X) ⟨Unit, fun _ => a⟩
    ⟨Unit, fun _ => b⟩
  have e := X.tensor ⟨Unit, fun _ => a⟩ ⟨Unit, fun _ => b⟩
  have hb := ScalesBy.weight_eq h₁ (cast (congrArg (fun η => ScalesBy η _) e.symm) h₂)
    (Meet.mk ((i, ()), ()) (Meet.mk (Meet.mk (i, ((), ())) (((), ()), i) rfl)
      (i, ((), ())) rfl) rfl) (carryTriv_ne_zero X i _)
  change carryTriv X i (a * b) = (carryScalars.r (X.obj.deg i) a b : ℚ) *
    carryScalars.s a b (X.obj.deg i) * carryTriv X i b * carryTriv X i a at hb
  rw [hb, two_mul, pow_add]
  rfl

theorem deg_eq_one (i : X.obj.ι) : X.obj.deg i = 1 :=
  (eq_one_of_carry (X.obj.deg i) (carryTriv X i) (carryTriv_ne_zero X i) (carryTriv_mul X i)).1

theorem trivialisation_eq_plainTriv (W : GradedTwoVect ℚ Three) :
    (X.trivialisation W).hom = (plainTriv X.obj W).hom :=
  (scalesBy_carryTriv X W).eq Function.injective_id
    (ScalesBy.of_isPlain (hη := isPlain_plainTriv X.obj W) (plainTriv X.obj W).hom) fun x =>
    (eq_one_of_carry (X.obj.deg x.1) (carryTriv X x.1) (carryTriv_ne_zero X x.1)
      (carryTriv_mul X x.1)).2 _

/-- Every 1-morphism between objects of the centre lies in it. -/
theorem isCompatible_carry (a b : SyllepticCentre carryBraided) (f : a.obj ⟶ b.obj) :
    SyllepticCentre.IsCompatible a b f := fun y => by
  have h := commutesWith_plainTriv f (𝟙 y)
  rwa [← Iso.ext (trivialisation_eq_plainTriv a y), ← Iso.ext (trivialisation_eq_plainTriv b y)]
    at h

/-- A finite set of summands of degree zero, in the centre. -/
def carryCentreOf (ι : Type) [Fintype ι] : SyllepticCentre carryBraided where
  obj := ⟨ι, fun _ => 1⟩
  trivialisation := plainTriv _
  natural g := commutesWith_plainTriv _ g
  tensor Y Z := by
    refine (HexagonScalars.scalesBy_trivialiseTensor (t := fun _ _ => 1)
      (fun W => ScalesBy.of_isPlain _) Y Z).eq Function.injective_id
      (carryScalars.scalesBy_trivialiseFactors (t := fun _ _ => 1)
        (fun W => ScalesBy.of_isPlain _) Y Z) fun x => ?_
    change (1 : ℚ) = (twoUnit ^ carryExp 1 (Y.deg x.1.2) (Z.deg x.2) : ℚˣ) *
      (twoUnit ^ carryExp 1 (Y.deg x.1.2) (Z.deg x.2) : ℚˣ) * 1 * 1
    simp [carryExp, natDeg]

/-- The homomorphism that forgets trivialisations and degrees. -/
def forgetCarry : SyllepticCentre carryBraided ⥤ᵖ GradedTwoVect ℚ PUnit.{1} where
  obj X := ⟨X.obj.ι, fun _ => PUnit.unit⟩
  map f := ⟨f.1.basis, f.1.src, f.1.tgt, fun _ => rfl⟩
  map₂ η := ⟨η.hom.1, η.hom.2⟩
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv]
    erw [Category.id_comp, Category.comp_id]
    rfl
  map₂_whisker_right _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv]
    erw [Category.id_comp, Category.comp_id]
    rfl
  map₂_associator f g h := by
    simp only [Iso.refl_hom, Iso.refl_inv]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]
    rfl
  map₂_left_unitor f := by
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  map₂_right_unitor f := by
    simp only [Iso.refl_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

/-- The centre of the carry braiding is `2Vect`. -/
theorem forgetCarry_isLinearBiequivalence : IsLinearBiequivalence ℚ forgetCarry := by
  refine ⟨⟨fun _ _ => { map_add := rfl }, fun _ _ => { map_smul := fun _ _ => rfl }⟩,
    Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _
      (fun Y => ⟨carryCentreOf Y.ι, 𝟙 Y, 𝟙 Y, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩) fun a b => ?_⟩
  exact {
    faithful := ⟨fun h => ObjectProperty.hom_ext _ (Subtype.ext (congrArg Subtype.val h))⟩
    full := ⟨fun η => ⟨ObjectProperty.homMk ⟨η.1, η.2⟩, rfl⟩⟩
    essSurj := ⟨fun f => ⟨⟨⟨f.basis, f.src, f.tgt, fun p =>
        (deg_eq_one b (f.tgt p)).trans (deg_eq_one a (f.src p)).symm⟩, isCompatible_carry a b _⟩,
      ⟨Iso.refl _⟩⟩⟩ }

/-- The 2-category of three degrees is not `2Vect`. -/
theorem not_areLinearlyBiequivalent_three :
    ¬ AreLinearlyBiequivalent ℚ (GradedTwoVect ℚ Three) (GradedTwoVect ℚ PUnit.{1}) :=
  not_areLinearlyBiequivalent_of_forall_isZero (not_isZero_id_line (k := ℚ) (1 : Three))
    (not_isZero_id_line (k := ℚ) (Multiplicative.ofAdd 1))
    (isZero_of_deg_ne (by decide))

end HigherFusion.GradedTwoVect

end
