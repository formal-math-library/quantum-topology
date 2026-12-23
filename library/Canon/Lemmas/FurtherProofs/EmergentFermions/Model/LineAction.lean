import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Absorption
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.TwoActions

/-!
# Objects on which the lines of a fermion act

Let the lines of a fermion act on an object up to a power of the imaginary unit. Products of the
object and the lines absorb a line when their factors do.

## Main definitions

* `FurtherProofs.EmergentFermions.LineAction`: the actions.
* `FurtherProofs.EmergentFermions.LineAction.ofIso`: an action from that of the fermion.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]

theorem AbsorbsTensor.of_iso {G G' H X Y Z : M} {n : G' ⊗ G ⟶ H} {w : X ⊗ G ⟶ X} {u : Y ⊗ G' ⟶ Y}
    {v : (X ⊗ Y) ⊗ H ⟶ X ⊗ Y} (m : X ⊗ Y ≅ Z) {z : Z ⊗ H ⟶ Z} (hz : m.hom ▷ H ≫ z = v ≫ m.hom)
    (h : m.hom ▷ (G' ⊗ G) ≫ Z ◁ n ≫ z = (α_ X Y (G' ⊗ G)).hom ≫
      X ◁ ((α_ Y G' G).inv ≫ u ▷ G ≫ (β_ Y G).hom) ≫ (α_ X G Y).inv ≫ w ▷ Y ≫ m.hom) :
    AbsorbsTensor n w u v := by
  rw [AbsorbsTensor, ← cancel_mono m.hom, Category.assoc, ← hz, whisker_exchange_assoc, h]
  simp

variable [Preadditive M] [Linear ℂ M]

/-- The product of the fermion with itself. -/
def FermionLines.square (F : FermionLines M) : F.line 1 ⊗ F.line 1 ≅ 𝟙_ M :=
  F.mul (CharTwo.add_self_eq_zero 1) ≪≫ F.unit.symm

theorem FermionLines.square_whiskerRight (F : FermionLines M) :
    F.square.hom ▷ F.line 1 ≫ (λ_ (F.line 1)).hom =
      (α_ _ _ _).hom ≫ F.line 1 ◁ F.square.hom ≫ (ρ_ (F.line 1)).hom := by
  have h := F.mul_assoc (CharTwo.add_self_eq_zero 1) (zero_add 1) (CharTwo.add_self_eq_zero 1)
    (add_zero 1)
  rw [F.mul_zero_left, F.mul_zero_right] at h
  simpa [square] using h

theorem FermionLines.braiding_one_one (F : FermionLines M) :
    (β_ (F.line 1) (F.line 1)).hom = (-1 : ℂ) • 𝟙 (F.line 1 ⊗ F.line 1) := by
  have h := F.braiding (CharTwo.add_self_eq_zero 1) (CharTwo.add_self_eq_zero 1)
  rw [← cancel_mono (F.mul (CharTwo.add_self_eq_zero 1)).hom, h, mul_one, sign_one,
    Linear.smul_comp, Category.id_comp]

/-- Two objects on which the fermion acts absorb it, one after the other, by an endomorphism of
their product. -/
theorem absorbsTensor_object_object (F : FermionLines M) {X Y : M} (t : X ⊗ F.line 1 ⟶ X)
    (u : Y ⊗ F.line 1 ⟶ Y) :
    AbsorbsTensor (F.mul (CharTwo.add_self_eq_zero 1)).hom t u ((X ⊗ Y) ◁ F.unit.inv ≫
      (ρ_ (X ⊗ Y)).hom ≫ actTwice F.square (actSecond X u) (actFirst t Y)) := by
  calc
    _ = (X ⊗ Y) ◁ F.square.hom ≫ (ρ_ (X ⊗ Y)).hom ≫
        actTwice F.square (actSecond X u) (actFirst t Y) := by
      simp [FermionLines.square]
    _ = (α_ _ _ _).inv ≫ actSecond X u ▷ F.line 1 ≫ actFirst t Y := by
      simp [actTwice]
    _ = _ := by
      simp only [actSecond, actFirst]
      monoidal

/-- The lines of a fermion act on an object up to a power of the imaginary unit. -/
structure LineAction (F : FermionLines M) (σ : M) where
  /-- The action of the line of `a`. -/
  act (a : ZMod 2) : σ ⊗ F.line a ≅ σ
  act_zero : (act 0).hom = σ ◁ F.unit.inv ≫ (ρ_ σ).hom
  act_act {a b c : ZMod 2} (h : a + b = c) : (act a).hom ▷ F.line b ≫ (act b).hom =
    (if a * b = 0 then 1 else Complex.I) • (α_ σ _ _).hom ≫ σ ◁ (F.mul h).hom ≫ (act c).hom

variable {F : FermionLines M} {σ : M}

theorem LineAction.act_one_act_one (A : LineAction F σ) :
    (A.act 1).hom ▷ F.line 1 ≫ (A.act 1).hom =
      Complex.I • (α_ σ _ _).hom ≫ σ ◁ F.square.hom ≫ (ρ_ σ).hom := by
  rw [A.act_act (CharTwo.add_self_eq_zero 1), A.act_zero]
  simp [FermionLines.square]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- An action from that of the fermion. -/
def LineAction.ofIso (t : σ ⊗ F.line 1 ≅ σ) (ht : t.hom ▷ F.line 1 ≫ t.hom =
    Complex.I • (α_ σ _ _).hom ≫ σ ◁ F.square.hom ≫ (ρ_ σ).hom) : LineAction F σ where
  act
    | ⟨0, _⟩ => whiskerLeftIso σ F.unit.symm ≪≫ ρ_ σ
    | ⟨1, _⟩ => t
  act_zero := rfl
  act_act {a b c} h := match a, b, c, h with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _ => by
      change (σ ◁ F.unit.inv ≫ (ρ_ σ).hom) ▷ F.line 0 ≫ σ ◁ F.unit.inv ≫ (ρ_ σ).hom =
        (1 : ℂ) • (α_ σ _ _).hom ≫ σ ◁ (F.mul (zero_add 0)).hom ≫ σ ◁ F.unit.inv ≫ (ρ_ σ).hom
      rw [← F.associator_inv_mul_zero]
      simp
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _ => by
      change (σ ◁ F.unit.inv ≫ (ρ_ σ).hom) ▷ F.line 1 ≫ t.hom =
        (1 : ℂ) • (α_ σ _ _).hom ≫ σ ◁ (F.mul (zero_add 1)).hom ≫ t.hom
      rw [← F.associator_inv_mul_zero]
      simp
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, _ => by
      change t.hom ▷ F.line 0 ≫ σ ◁ F.unit.inv ≫ (ρ_ σ).hom =
        (1 : ℂ) • (α_ σ _ _).hom ≫ σ ◁ (F.mul (add_zero 1)).hom ≫ t.hom
      rw [F.mul_zero_right, ← whisker_exchange_assoc]
      simp
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _ => by
      change t.hom ▷ F.line 1 ≫ t.hom = Complex.I • (α_ σ _ _).hom ≫
        σ ◁ (F.mul (CharTwo.add_self_eq_zero 1)).hom ≫ σ ◁ F.unit.inv ≫ (ρ_ σ).hom
      rw [ht]
      simp [FermionLines.square]

/-- The first factor absorbs nothing. -/
theorem absorbsTensor_zero (F : FermionLines M) (X : M) {Y : M} {b : ZMod 2} (x : ℂ)
    (u : Y ⊗ F.line b ⟶ Y) :
    AbsorbsTensor (F.mul (add_zero b)).hom (x • (X ◁ F.unit.inv ≫ (ρ_ X).hom)) u
      (x • (α_ X Y _).hom ≫ X ◁ u) := by
  have h1 : (β_ Y (F.line 0)).hom ≫ F.unit.inv ▷ Y ≫ (λ_ Y).hom =
      Y ◁ F.unit.inv ≫ (ρ_ Y).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    simp
  calc
    _ = x • (α_ _ _ _).hom ≫ X ◁ (Y ◁ (F.mul (add_zero b)).hom ≫ u) := by
      simp
    _ = x • (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).inv ≫ u ▷ F.line 0 ≫ Y ◁ F.unit.inv ≫
        (ρ_ Y).hom) := by
      rw [F.mul_zero_right, ← whisker_exchange_assoc]
      simp
    _ = x • (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).inv ≫ u ▷ F.line 0 ≫ (β_ Y (F.line 0)).hom ≫
        F.unit.inv ▷ Y ≫ (λ_ Y).hom) := by
      rw [h1]
    _ = _ := by
      simp

theorem absorbsTensor_line_line {x y : ℂ} {c d s : ZMod 2} (hs : c + d = s)
    {v : (F.line c ⊗ F.line d) ⊗ F.line 0 ⟶ F.line c ⊗ F.line d}
    (hv : (F.mul hs).hom ▷ F.line 0 ≫ ((x * y) • (F.mul (add_zero s)).hom) = v ≫ (F.mul hs).hom) :
    AbsorbsTensor (F.mul (add_zero 0)).hom (x • (F.mul (add_zero c)).hom)
      (y • (F.mul (add_zero d)).hom) v := by
  have h1 := F.mul_assoc hs (add_zero s) (add_zero d) hs
  have h2 : v = x • (α_ _ _ _).hom ≫ F.line c ◁ (y • (F.mul (add_zero d)).hom) := by
    rw [← cancel_mono (F.mul hs).hom, ← hv, Linear.comp_smul, h1]
    simp [smul_smul]
  rw [h2, F.mul_zero_right c]
  exact absorbsTensor_zero F _ _ _

theorem absorbsTensor_line_object (A : LineAction F σ) {b c : ZMod 2}
    {v : (F.line c ⊗ σ) ⊗ F.line b ⟶ F.line c ⊗ σ}
    (hv : ((β_ (F.line c) σ).hom ≫ (A.act c).hom) ▷ F.line b ≫ (A.act b).hom =
      v ≫ (β_ (F.line c) σ).hom ≫ (A.act c).hom) :
    AbsorbsTensor (F.mul (add_zero b)).hom (sign (b * c) • (F.mul (add_zero c)).hom)
      (A.act b).hom v := by
  have h1 := A.act_act (add_comm c b)
  have h2 := A.act_act (a := b) (b := c) rfl
  rw [mul_comm c b] at h1
  have h3 : v = sign (b * c) • (α_ _ _ _).hom ≫ F.line c ◁ (A.act b).hom := by
    rw [← cancel_mono ((β_ (F.line c) σ).hom ≫ (A.act c).hom), ← hv, comp_whiskerRight,
      Category.assoc, h1]
    generalize (if b * c = 0 then 1 else Complex.I) = z at h2 ⊢
    symm
    calc
      _ = sign (b * c) • (α_ _ _ _).hom ≫ (β_ (F.line c) (σ ⊗ F.line b)).hom ≫
          (A.act b).hom ▷ F.line c ≫ (A.act c).hom := by
        rw [← BraidedCategory.braiding_naturality_right_assoc]
        simp
      _ = z • (β_ (F.line c) σ).hom ▷ F.line b ≫ (α_ _ _ _).hom ≫ σ ◁ (sign (b * c) •
          (β_ (F.line c) (F.line b)).hom ≫ (F.mul rfl).hom) ≫ (A.act (b + c)).hom := by
        rw [h2, BraidedCategory.braiding_tensor_right_hom]
        simp [smul_smul, mul_comm]
      _ = _ := by
        rw [F.braiding (add_comm c b) rfl, smul_smul, mul_comm c b, sign_mul_self, one_smul]
        simp
  rw [h3, F.mul_zero_right c]
  exact absorbsTensor_zero F _ _ _

theorem absorbsTensor_object_line (A : LineAction F σ) {b d : ZMod 2}
    {v : (σ ⊗ F.line d) ⊗ F.line b ⟶ σ ⊗ F.line d}
    (hv : (A.act d).hom ▷ F.line b ≫ (A.act b).hom = v ≫ (A.act d).hom) :
    AbsorbsTensor (F.mul (zero_add b)).hom (A.act b).hom
      (sign (b * d) • (F.mul (add_zero d)).hom) v := by
  have h1 := F.mul_assoc (add_zero d) (c := b) rfl (zero_add b) rfl
  have h2 := A.act_act (add_comm b d)
  rw [mul_comm b d] at h2 ⊢
  refine .of_iso (A.act d) hv ?_
  rw [← whisker_exchange_assoc, A.act_act rfl, h2]
  generalize (if d * b = 0 then 1 else Complex.I) = z
  calc
    _ = z • (α_ _ _ _).hom ≫ σ ◁ (F.line d ◁ (F.mul (zero_add b)).hom ≫ (F.mul rfl).hom) ≫
        (A.act (d + b)).hom := by
      simp
    _ = z • (α_ _ _ _).hom ≫ σ ◁ ((α_ _ _ _).inv ≫ (F.mul (add_zero d)).hom ▷ F.line b ≫
        (F.mul rfl).hom) ≫ (A.act (d + b)).hom := by
      rw [h1, Iso.inv_hom_id_assoc]
    _ = z • (α_ _ _ _).hom ≫ σ ◁ ((α_ _ _ _).inv ≫ (F.mul (add_zero d)).hom ▷ F.line b ≫
        (sign (d * b) • (β_ (F.line d) (F.line b)).hom ≫ (F.mul (add_comm b d)).hom)) ≫
          (A.act (d + b)).hom := by
      rw [F.braiding rfl (add_comm b d), smul_smul, sign_mul_self, one_smul]
    _ = _ := by
      simp [smul_smul, mul_comm]

end FurtherProofs.EmergentFermions
