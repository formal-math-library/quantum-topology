/-
The semion evaluation of the Hecke category at N = 2 and level one.
-/
import Canon.Lemmas.Hecke.PermBraid
import Canon.Skein.Hecke.Category
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Hecke category at `N = 2`, level one

Let `x ^ 4 - x ^ 2 + 1 = 0` and `c = x ^ 3`, so `c ^ 2 = -1`.  A special ribbon graph for `N = 2`
keeps the number of points, counted with sign, modulo two, and the powers of `c` given by that
number are an evaluation of such graphs: a crossing of rows of charges `a`, `b` has the value
`c ^ (a * b)`, a full twist `c ^ (a * a)`, and a juxtaposition multiplies by
`c ^ (a * (b' - b))`, the sign of a pointed category with the non-trivial associator on the group
with two elements (the semion).  The evaluation kills every relator of the Hecke category, so at
`N = 2` and the parameter of Andersen and Ueno of level one no identity of the category is zero,
the twist of a point is not the identity and the crossing is not the identity.

## Main results

* `Homfly.HeckeCategory.Semion.map_ne_zero`: a combination of non-zero value is not zero in the
  Hecke category.
* `Homfly.HeckeCategory.Semion.nondegenerate_andersenUeno`: the non-degeneracy at `N = 2`, `K = 1`.
-/

noncomputable section

namespace Homfly.HeckeCategory.Semion

open CategoryTheory MonoidalCategory RibbonDiagramB HeckeAlgebra

universe w

variable {k : Type w} [Field k]

/-- The points of a row counted with their signs. -/
def charge : FreeMonoidalCategory (BandColour × Bool) → ℤ
  | .of a => if a.2 then 1 else -1
  | .unit => 0
  | .tensor X Y => charge X + charge Y

/-- A rebracketing keeps the charge. -/
theorem charge_eq_of_struct {X Y : FreeMonoidalCategory (BandColour × Bool)} (s : X ⟶ Y) :
    charge X = charge Y := by
  induction s using Quotient.inductionOn with
  | h s => induction s <;> simp_all [charge, add_assoc]

/-- The charge of a juxtaposition is the sum of the charges. -/
@[simp]
theorem charge_tensorObj (X Y : FreeMonoidalCategory (BandColour × Bool)) :
    charge (X ⊗ Y) = charge X + charge Y := rfl

/-- The charge of the empty row is zero. -/
@[simp]
theorem charge_tensorUnit : charge (𝟙_ (FreeMonoidalCategory (BandColour × Bool))) = 0 := rfl

/-- Powers of a square root of `-1` with exponents equal modulo four agree. -/
theorem zpow_congr {c : k} (hc : c ^ 2 = -1) {m n : ℤ} (h : (4 : ℤ) ∣ m - n) : c ^ m = c ^ n := by
  have h0 : c ≠ 0 := fun e => one_ne_zero (α := k) (by
    rw [e, zero_pow two_ne_zero] at hc
    linear_combination hc)
  obtain ⟨q, hq⟩ := h
  have h4 : c ^ (4 : ℤ) = 1 := by
    rw [show c ^ (4 : ℤ) = c ^ 2 * c ^ 2 by rw [zpow_ofNat]; ring, hc]
    ring
  rw [show m = 4 * q + n by omega, zpow_add₀ h0, zpow_mul, h4, one_zpow, one_mul]

/-- The value of a diagram. -/
def value (c : k) : {X Y : FreeMonoidalCategory (BandColour × Bool)} →
    RibbonDiagramB BandColour X Y → k
  | _, _, RibbonDiagramB.comp f g => value c f * value c g
  | _, _, @RibbonDiagramB.tensor _ _ _ _ X₁ _ X₂ Y₂ f g =>
      value c f * value c g * c ^ (charge X₁ * (charge Y₂ - charge X₂))
  | _, _, RibbonDiagramB.crossing X Y => c ^ (charge X * charge Y)
  | _, _, RibbonDiagramB.crossingInv X Y => c ^ (-(charge X * charge Y))
  | _, _, RibbonDiagramB.twist X => c ^ (charge X * charge X)
  | _, _, RibbonDiagramB.twistInv X => c ^ (-(charge X * charge X))
  | _, _, RibbonDiagramB.coupon X Y _ => if (2 : ℤ) ∣ charge Y - charge X then 1 else 0
  | _, _, _ => 1

/-- A diagram that changes the parity of the charge has the value zero. -/
theorem value_eq_zero_or (c : k) : {X Y : FreeMonoidalCategory (BandColour × Bool)} →
    (T : RibbonDiagramB BandColour X Y) → value c T = 0 ∨ (2 : ℤ) ∣ charge Y - charge X
  | _, _, RibbonDiagramB.id X => .inr (by simp)
  | _, _, RibbonDiagramB.comp f g => by
    rcases value_eq_zero_or c f with h | h
    · exact .inl (by simp [value, h])
    rcases value_eq_zero_or c g with h' | h'
    · exact .inl (by simp [value, h'])
    exact .inr (by omega)
  | _, _, RibbonDiagramB.tensor f g => by
    rcases value_eq_zero_or c f with h | h
    · exact .inl (by simp [value, h])
    rcases value_eq_zero_or c g with h' | h'
    · exact .inl (by simp [value, h'])
    exact .inr (by simp only [charge]; omega)
  | _, _, RibbonDiagramB.struct s => .inr (by simp [charge_eq_of_struct s])
  | _, _, RibbonDiagramB.crossing X Y => .inr (by simp [charge, add_comm])
  | _, _, RibbonDiagramB.crossingInv X Y => .inr (by simp [charge, add_comm])
  | _, _, RibbonDiagramB.twist X => .inr (by simp)
  | _, _, RibbonDiagramB.twistInv X => .inr (by simp)
  | _, _, RibbonDiagramB.cup V => .inr (by simp [charge])
  | _, _, RibbonDiagramB.cap V => .inr (by simp [charge])
  | _, _, RibbonDiagramB.coupon X Y f => by
    by_cases h : (2 : ℤ) ∣ charge Y - charge X
    · exact .inr h
    · exact .inl (by simp [value, h])

variable {c : k} (hc : c ^ 2 = -1)

include hc in
/-- The value is an isotopy invariant. -/
theorem value_isotopic {X Y : FreeMonoidalCategory (BandColour × Bool)}
    {f g : RibbonDiagramB BandColour X Y} (h : IsotopicB f g) : value c f = value c g := by
  have h0 : c ≠ 0 := fun e => one_ne_zero (α := k) (by
    rw [e, zero_pow two_ne_zero] at hc
    linear_combination hc)
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => simp [value, ih, ih']
  | tensor _ _ ih ih' => simp [value, ih, ih']
  | id_comp f => simp [value]
  | comp_id f => simp [value]
  | assoc f g h => simp [value, mul_assoc]
  | tensor_id => simp [value]
  | tensor_comp f₁ g₁ f₂ g₂ =>
    rcases value_eq_zero_or c f₁ with h | h
    · simp [value, h]
    rcases value_eq_zero_or c g₂ with h' | h'
    · simp [value, h']
    simp only [value]
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    rename_i X₁ Y₁ Z₁ X₂ Y₂ Z₂
    rw [zpow_congr hc (m := charge X₁ * (charge Z₂ - charge X₂))
      (n := charge X₁ * (charge Y₂ - charge X₂) + charge Y₁ * (charge Z₂ - charge Y₂))
      ⟨-(a * b), by
        rw [show charge Y₁ = charge X₁ + 2 * a by omega,
          show charge Z₂ = charge Y₂ + 2 * b by omega]
        ring⟩, zpow_add₀ h0]
    ring
  | struct_id => simp [value]
  | struct_comp => simp [value]
  | struct_tensor s s' => simp [value, charge_eq_of_struct s']
  | alpha_naturality f g h =>
    simp only [value, charge, charge_tensorObj, mul_one, one_mul, mul_add, add_mul, mul_sub,
      zpow_add₀ h0, zpow_sub₀ h0]
    field_simp
  | lambda_naturality f => simp [value, charge]
  | rho_naturality f => simp [value, charge]
  | coupon_struct s f s' =>
    simp [value, charge_eq_of_struct s, ← charge_eq_of_struct s']
  | crossing_crossingInv => simp [value, zpow_ne_zero, h0]
  | crossingInv_crossing => simp [value, zpow_ne_zero, h0]
  | crossing_naturality f g =>
    rcases value_eq_zero_or c f with h | h
    · simp [value, h]
    rcases value_eq_zero_or c g with h' | h'
    · simp [value, h']
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    rename_i X₁ Y₁ X₂ Y₂
    simp only [value]
    rw [mul_assoc (value c f * value c g), ← zpow_add₀ h0,
      mul_left_comm (c ^ (charge X₁ * charge X₂)), ← zpow_add₀ h0,
      zpow_congr hc (m := charge X₁ * (charge Y₂ - charge X₂) + charge Y₁ * charge Y₂)
        (n := charge X₁ * charge X₂ + charge X₂ * (charge Y₁ - charge X₁))
        ⟨(charge X₁ + a) * b, by
          rw [show charge Y₁ = charge X₁ + 2 * a by omega,
            show charge Y₂ = charge X₂ + 2 * b by omega]
          ring⟩]
    ring
  | hexagon_forward X Y Z =>
    simp [value, charge, ← zpow_add₀ h0, mul_add]
    ring_nf
  | hexagon_reverse X Y Z =>
    simp [value, charge, ← zpow_add₀ h0, add_mul]
    ring_nf
  | twist_twistInv => simp [value, zpow_ne_zero, h0]
  | twistInv_twist => simp [value, zpow_ne_zero, h0]
  | twist_naturality f =>
    rcases value_eq_zero_or c f with h | h
    · simp [value, h]
    obtain ⟨a, ha⟩ := h
    rename_i X Y
    simp only [value]
    rw [mul_comm, zpow_congr hc (m := charge Y * charge Y) (n := charge X * charge X)
      ⟨a * (charge X + a), by
        rw [show charge Y = charge X + 2 * a by omega]
        ring⟩]
  | twist_tensor X Y =>
    simp only [value, charge, sub_self, mul_zero, zpow_zero, mul_one, ← zpow_add₀ h0]
    congr 1
    ring
  | cup_cap => simp [value, charge]
  | cap_cup => simp [value, charge]
  | twist_cup => simp [value, charge]

/-- The value of a class. -/
def classValue {X Y : Row BandColour} (f : X ⟶ Y) : k :=
  Quotient.liftOn (s := isotopicSetoid X Y) f (value c) fun _ _ h => value_isotopic hc h

/-- The linear extension of the value. -/
def linearValue (X Y : FreeLinear k (SpecialGraphCat 2)) : (X ⟶ Y) →ₗ[k] k :=
  Finsupp.linearCombination k fun f : X.obj ⟶ Y.obj => classValue hc f.hom

/-- The charge of an object of the linear category. -/
abbrev objCharge (X : FreeLinear k (SpecialGraphCat 2)) : ℤ := charge X.obj.obj

theorem linearValue_single {X Y : FreeLinear k (SpecialGraphCat 2)} (f : X.obj ⟶ Y.obj) :
    linearValue hc X Y (FreeLinear.single f) = classValue hc f.hom :=
  (Finsupp.linearCombination_single k 1 f).trans (one_mul _)

theorem classValue_comp {X Y Z : Row BandColour} (f : X ⟶ Y) (g : Y ⟶ Z) :
    classValue hc (f ≫ g) = classValue hc f * classValue hc g := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  obtain ⟨g, rfl⟩ := Row.mk_surjective g
  rfl

theorem classValue_tensor {X Y X' Y' : Row BandColour} (f : X ⟶ Y) (g : X' ⟶ Y') :
    classValue hc (f ⊗ₘ g) =
      classValue hc f * classValue hc g * c ^ (charge X * (charge Y' - charge X')) := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  obtain ⟨g, rfl⟩ := Row.mk_surjective g
  rfl

theorem classValue_whiskerLeft (Z : Row BandColour) {X Y : Row BandColour} (f : X ⟶ Y) :
    classValue hc (Z ◁ f) = classValue hc f * c ^ (charge Z * (charge Y - charge X)) := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  exact congrArg (· * _) (one_mul _)

theorem classValue_whiskerRight {X Y : Row BandColour} (f : X ⟶ Y) (Z : Row BandColour) :
    classValue hc (f ▷ Z) = classValue hc f := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  exact (show value c f * 1 * c ^ (charge X * (charge Z - charge Z)) = value c f by simp)

theorem linearValue_comp {X Y Z : FreeLinear k (SpecialGraphCat 2)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    linearValue hc X Z (f ≫ g) = linearValue hc X Y f * linearValue hc Y Z g := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | hsingle g =>
      simp only [FreeLinear.single_comp_single, linearValue_single]
      exact classValue_comp hc f.hom g.hom
    | _ => simp_all [mul_add, mul_left_comm]
  | _ => simp_all [add_mul, mul_assoc]

theorem linearValue_id (X : FreeLinear k (SpecialGraphCat 2)) :
    linearValue hc X X (𝟙 X) = 1 :=
  (linearValue_single hc (X := X) (Y := X) (𝟙 X.obj)).trans rfl

theorem linearValue_whiskerLeft (X : FreeLinear k (SpecialGraphCat 2))
    {Y Z : FreeLinear k (SpecialGraphCat 2)} (f : Y ⟶ Z) :
    linearValue hc _ _ (X ◁ f) =
      linearValue hc Y Z f * c ^ (objCharge X * (objCharge Z - objCharge Y)) := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    simp only [FreeLinear.whiskerLeft_single, linearValue_single]
    exact classValue_whiskerLeft hc X.obj.obj f.hom
  | _ => simp_all [add_mul, mul_assoc]

theorem linearValue_whiskerRight {X Y : FreeLinear k (SpecialGraphCat 2)} (f : X ⟶ Y)
    (Z : FreeLinear k (SpecialGraphCat 2)) :
    linearValue hc _ _ (f ▷ Z) = linearValue hc X Y f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    simp only [FreeLinear.single_whiskerRight, linearValue_single]
    exact classValue_whiskerRight hc f.hom Z.obj.obj
  | _ => simp_all

/-- The combinations of value zero. -/
def valueIdeal : TensorIdeal k (FreeLinear k (SpecialGraphCat 2)) where
  hom X Y := LinearMap.ker (linearValue hc X Y)
  comp_mem {X Y Z α} hα β γ := by
    rw [LinearMap.mem_ker] at hα
    simp [LinearMap.mem_ker, linearValue_comp, hα]
  tensor_mem {X Y Z T α} hα β := by
    rw [LinearMap.mem_ker] at hα
    simp [LinearMap.mem_ker, MonoidalCategory.tensorHom_def, linearValue_comp,
      linearValue_whiskerLeft, linearValue_whiskerRight, hα]

section Relators

variable {x : kˣ} (hx : (x : k) ^ 4 - (x : k) ^ 2 + 1 = 0)

include hx in
/-- The cube of the parameter is a square root of `-1`. -/
theorem cube_sq : ((x : k) ^ 3) ^ 2 = -1 := by
  linear_combination ((x : k) ^ 2 + 1) * hx

/-- The two coupons have the value one. -/
theorem value_couponCut : classValue hc (couponCut 2).hom = 1 := by
  exact (show (if (2 : ℤ) ∣ 0 - (1 + (1 + 0)) then (1 : k) else 0) *
    (if (2 : ℤ) ∣ (1 + (1 + 0)) - 0 then (1 : k) else 0) = 1 by
      rw [if_pos (by norm_num), if_pos (by norm_num), one_mul])

/-- The generator of the braids of two strands has the value of the crossing. -/
theorem value_gen (i : Fin 1) :
    classValue hc (BraidRep.gen (positivePoint 2) 1 i).hom.hom = c := by
  fin_cases i
  exact (show 1 * (c ^ ((1 : ℤ) * 1) * 1 * c ^ (((1 : ℤ) + 1) * (0 - 0)) * 1) = c by simp)

/-- The positive braid of a word is the power of the crossing by the length of the word. -/
theorem value_positiveBraid (w : List (Fin (2 - 1))) :
    classValue hc (positiveBraid (N := 2) w).hom = c ^ w.length := by
  induction w with
  | nil =>
    have e : positiveBraid (N := 2) [] = 𝟙 _ := by
      simp only [positiveBraid, List.map_nil, List.prod_nil, map_one]
      rfl
    rw [e]
    exact Eq.trans (b := (1 : k)) rfl (pow_zero c).symm
  | cons i w ih =>
    have e : positiveBraid (N := 2) (i :: w) =
        positiveBraid (N := 2) w ≫ (BraidRep.gen (positivePoint 2) 1 i).hom := by
      simp only [positiveBraid, List.map_cons, List.prod_cons, map_mul]
      rw [show BraidRep.rep (positivePoint 2) 2 (Braid.BraidGroup.σ i) =
        BraidRep.gen (positivePoint 2) 1 i from Braid.BraidGroup.lift_σ _
          (BraidRep.gen_comm _ 1) (BraidRep.gen_braid _ 1) i]
      rfl
    rw [e, List.length_cons, pow_succ]
    exact (classValue_comp hc _ _).trans (congrArg₂ (· * ·) ih (value_gen hc i))

include hx in
/-- The symmetriser has the value one. -/
theorem value_symmetriser :
    linearValue (cube_sq hx) _ _ (symmetriser x 2) = 1 := by
  have hy0 : (x : k) ≠ 0 := x.ne_zero
  have hq : quantumFactorial x 2 2 = 1 := by
    simp only [quantumFactorial, quantumInt, Finset.prod_range_succ, Finset.prod_range_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, Units.val_zpow_eq_zpow_val]
    norm_num
    field_simp
    linear_combination hx
  simp only [symmetriser, map_sum, map_smul, linearValue_single, value_positiveBraid, smul_eq_mul]
  have hlen : ∀ π : Equiv.Perm (Fin 2), (reducedWord π).length = permLength π := fun π => by
    obtain ⟨w, hw, -⟩ := Garside.Perm.exists_isReduced (m := 1) π
    exact (reducedWord_spec π w hw).1
  simp only [hlen, jonesWenzlCoeff, hq, permLength_eq_invCount]
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    show Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 by decide,
    show Garside.Perm.invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 by decide]
  simp only [Units.val_zpow_eq_zpow_val]
  norm_num
  field_simp
  linear_combination -hx

include hx in
/-- Every relator of the Hecke category has the value zero. -/
theorem relator_mem {X Y : FreeLinear k (SpecialGraphCat 2)} {f : X ⟶ Y}
    (h : ⟨X, Y, f⟩ ∈ heckeRelators x 2) : linearValue (cube_sq hx) X Y f = 0 := by
  have hy0 : (x : k) ≠ 0 := x.ne_zero
  rcases h with h | h | h | h | h | h
  all_goals cases h
  · simp only [map_sub, map_smul, linearValue_single, linearValue_id, smul_eq_mul]
    change (x : k) * ((x : k) ^ 3) ^ ((1 : ℤ) * 1) -
      (↑x⁻¹ : k) * ((x : k) ^ 3) ^ (-((1 : ℤ) * 1)) - _ * 1 = 0
    simp
    field_simp
    grind
  · rw [map_sub, map_smul, linearValue_single, smul_eq_mul]
    erw [linearValue_id]
    change ((x : k) ^ 3) ^ ((1 : ℤ) * 1) - _ * 1 = 0
    simp
  · rw [map_sub, map_smul, linearValue_single, smul_eq_mul]
    erw [linearValue_id]
    change ((x : k) ^ 3) ^ (-((1 : ℤ) * 1)) - _ * 1 = 0
    simp
  · simp only [map_sub, map_smul, linearValue_single, linearValue_id, smul_eq_mul]
    have e : classValue (cube_sq hx)
        (TensorCat.ribbonDim (specialTwist 2) (positivePoint 2)).hom = 1 := by
      simp [TensorCat.ribbonDim, TensorCat.ribbonTrace, TensorCat.drinfeldMorphism, quantumTraceB,
        classValue_comp, classValue_whiskerRight]
      repeat erw [classValue_whiskerLeft]
      repeat erw [classValue_whiskerRight]
      have cup_value : classValue (cube_sq hx)
          (η_ (positivePoint 2) ((positivePoint 2)ᘁ)).hom = 1 := rfl
      have cap_value : classValue (cube_sq hx)
          (ε_ (positivePoint 2) ((positivePoint 2)ᘁ)).hom = 1 := rfl
      have twist_value : classValue (cube_sq hx)
          ((specialTwist 2).hom.app (positivePoint 2)).hom = ((x : k) ^ 3) ^ ((1 : ℤ) * 1) := rfl
      have crossing_value : classValue (cube_sq hx)
          (β_ (positivePoint 2) ((positivePoint 2)ᘁ)).hom.hom = ((x : k) ^ 3) ^ ((1 : ℤ) * -1) :=
        rfl
      have cup_value' : classValue (cube_sq hx)
          (η_ ((positivePoint 2)ᘁ) (((positivePoint 2)ᘁ : SpecialGraphCat 2)ᘁ)).hom =
          (1 * ((x : k) ^ 3) ^ (-((-1 : ℤ) * 1))) *
            (1 * ((x : k) ^ 3) ^ (-((1 : ℤ) * 1)) * ((x : k) ^ 3) ^ ((-1 : ℤ) * (1 - 1))) := rfl
      have cap_value' : classValue (cube_sq hx)
          (ε_ ((positivePoint 2)ᘁ) (((positivePoint 2)ᘁ : SpecialGraphCat 2)ᘁ)).hom =
          ((x : k) ^ 3) ^ ((1 : ℤ) * 1) * 1 * ((x : k) ^ 3) ^ ((1 : ℤ) * (-1 - -1)) *
            (((x : k) ^ 3) ^ ((1 : ℤ) * -1) * 1) := rfl
      have dual_row : ((positivePoint 2)ᘁ : SpecialGraphCat 2).obj =
          FreeMonoidalCategory.of (bandColour, false) := rfl
      have dual_row' : (((positivePoint 2)ᘁ : SpecialGraphCat 2)ᘁ : SpecialGraphCat 2).obj =
          FreeMonoidalCategory.of (bandColour, true) := rfl
      rw [cup_value, cap_value, twist_value, crossing_value, cup_value', cap_value']
      simp [dual_row, dual_row', charge, hy0]
      change (x : k) ^ 3 * (1 * (1 * (((x : k) ^ 3) ^ ((-1 + 1 + -1 : ℤ) - (0 + -1)) *
        (1 * (1 * (((x : k) ^ 3)⁻¹ * (1 * 1))))))) = 1
      simp [hy0]
    rw [e]
    simp only [quantumInt, Finset.sum_range_succ, Finset.sum_range_zero,
      Units.val_zpow_eq_zpow_val]
    norm_num
    field_simp
    grind
  · rw [map_sub, linearValue_single, value_symmetriser hx]
    exact sub_eq_zero.2 (value_couponCut _)
  · have e : linearValue (cube_sq hx) _ _
        (FreeLinear.single (X := graphObj k (BraidRep.tensorPow (positivePoint 2) 2))
          (Y := graphObj k (BraidRep.tensorPow (positivePoint 2) 2)) (couponCut 2) -
            symmetriser x 2 :
          graphObj k (BraidRep.tensorPow (positivePoint 2) 2) ⟶
            graphObj k (BraidRep.tensorPow (positivePoint 2) 2)) = 0 := by
      rw [map_sub, linearValue_single, value_symmetriser hx]
      exact sub_eq_zero.2 (value_couponCut _)
    rw [rightAdjointMate]
    simp only [linearValue_comp, linearValue_whiskerLeft, linearValue_whiskerRight, e, mul_zero,
      zero_mul]

include hx in
/-- A combination of non-zero value is not zero in the Hecke category. -/
theorem map_ne_zero {X Y : FreeLinear k (SpecialGraphCat 2)} (f : X ⟶ Y)
    (h : linearValue (cube_sq hx) X Y f ≠ 0) :
    (heckeIdeal x 2).quotientFunctor.map f ≠ 0 := fun e =>
  h (TensorIdeal.generate_le (I := valueIdeal (cube_sq hx))
    (fun _ _ _ hg => relator_mem hx hg) X Y
    (((heckeIdeal x 2).quotientFunctor_map_eq_zero_iff f).1 e))

include hx in
/-- No identity is zero, the coupons do not vanish, and neither the kink nor the crossing is the
identity. -/
theorem nondegenerate (h2 : (2 : k) ≠ 0) :
    (∀ A : SpecialGraphCat 2, 𝟙 (obj x 2 A) ≠ 0) ∧ mk x 2 (couponCut 2) ≠ 0 ∧
      mk x 2 ((specialTwist 2).hom.app (positivePoint 2)) ≠ 𝟙 (obj x 2 (positivePoint 2)) ∧
      mk x 2 (β_ (positivePoint 2) (positivePoint 2)).hom ≠ 𝟙 (obj x 2 (twoPoints 2)) := by
  have hc := cube_sq hx
  have h1 : (x : k) ^ 3 ≠ 1 := fun e => by
    exact h2 (by linear_combination hc - ((x : k) ^ 3 + 1) * e)
  refine ⟨fun A e => map_ne_zero hx (𝟙 (graphObj k A))
      (by rw [linearValue_id]; exact one_ne_zero)
      ((CategoryTheory.Functor.map_id _ _).trans e),
    map_ne_zero hx _ ?_, fun e => map_ne_zero hx
      (FreeLinear.single (X := graphObj k (positivePoint 2)) (Y := graphObj k (positivePoint 2))
        ((specialTwist 2).hom.app (positivePoint 2)) - 𝟙 (graphObj k (positivePoint 2))) ?_ ?_,
    fun e => map_ne_zero hx
      (FreeLinear.single (X := graphObj k (twoPoints 2)) (Y := graphObj k (twoPoints 2))
        (β_ (positivePoint 2) (positivePoint 2)).hom - 𝟙 (graphObj k (twoPoints 2))) ?_ ?_⟩
  · rw [linearValue_single, value_couponCut]
    exact one_ne_zero
  · rw [map_sub, linearValue_single, linearValue_id, sub_ne_zero]
    change ((x : k) ^ 3) ^ ((1 : ℤ) * 1) ≠ 1
    simpa using h1
  · rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_eq_zero.2 e
  · rw [map_sub, linearValue_single, linearValue_id, sub_ne_zero]
    change ((x : k) ^ 3) ^ ((1 : ℤ) * 1) ≠ 1
    simpa using h1
  · rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_eq_zero.2 e

end Relators

/-- The parameter of Andersen and Ueno for `N = 2`, level one, is such a parameter. -/
theorem andersenUeno_two_one :
    ((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 4 -
      ((andersenUenoParameter 2 1 : ℂˣ) : ℂ) ^ 2 + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 12 (by norm_num))
  have e : ((andersenUenoParameter 2 1 : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ)) := by
    rw [andersenUenoParameter, Units.val_mk0]
    norm_num
  rw [e]
  set y := Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ))
  have h12 : y ^ 12 = 1 := h.pow_eq_one
  have h6 : y ^ 6 = -1 := by
    have : (y ^ 6 - 1) * (y ^ 6 + 1) = 0 := by linear_combination h12
    rcases mul_eq_zero.1 this with a | a
    · exact absurd (sub_eq_zero.1 a) (h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    · exact eq_neg_of_add_eq_zero_left a
  have : (y ^ 4 - y ^ 2 + 1) * (y ^ 2 + 1) = 0 := by linear_combination h6
  rcases mul_eq_zero.1 this with a | a
  · exact a
  · exact absurd (show y ^ 4 = 1 by linear_combination (y ^ 2 - 1) * a)
      (h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))

/-- At `N = 2`, level one, over `ℂ`, no identity of the Hecke category is zero, the coupons do
not vanish, the kink is not the identity and the crossing is not the identity. -/
theorem nondegenerate_andersenUeno :
    (∀ A : SpecialGraphCat 2, 𝟙 (obj (andersenUenoParameter 2 1) 2 A) ≠ 0) ∧
      mk (andersenUenoParameter 2 1) 2 (couponCut 2) ≠ 0 ∧
      mk (andersenUenoParameter 2 1) 2 ((specialTwist 2).hom.app (positivePoint 2)) ≠
        𝟙 (obj (andersenUenoParameter 2 1) 2 (positivePoint 2)) ∧
      mk (andersenUenoParameter 2 1) 2 (β_ (positivePoint 2) (positivePoint 2)).hom ≠
        𝟙 (obj (andersenUenoParameter 2 1) 2 (twoPoints 2)) :=
  nondegenerate andersenUeno_two_one two_ne_zero

end Homfly.HeckeCategory.Semion

end
