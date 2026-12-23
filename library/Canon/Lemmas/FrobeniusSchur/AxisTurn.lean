/-
Rotations of tensor powers around an axis strand: the two families of operators of the proof of
the congruence subgroup theorem and their powers.
-/
import Canon.Lemmas.FrobeniusSchur.Cabling
import Canon.Lemmas.Pivotal.AxisFubini

/-!
# Turning a tensor power around an axis

Let `θ` be a ribbon structure on a braided monoidal category with duals, `V` an object and
`V^{⊗m}` its tensor powers (`BraidRep.tensorPow`).  All duals are the right duals `Yᘁ` with the
pairings twisted by `θ` (`TensorCat.twistedPairing`).

* `FrobeniusSchur.leftTurn θ X V m`, an endomorphism of `X ⊗ V^{⊗m}`: one strand `V` leaves
  `V^{⊗m}` on the left, runs once around the axis `X`, and comes back as the last strand.
  Its `l`-th power is the loop of `V^{⊗l}` around `X` through the reassociation
  `FrobeniusSchur.regroup V l m : V^{⊗l} ⊗ V^{⊗m} ⟶ V^{⊗m} ⊗ V^{⊗l}`
  (`FrobeniusSchur.leftAxisLoop_regroup`), and its `m`-th power is the full turn
  `θ_{X ⊗ V^{⊗m}} ∘ (θ_X⁻¹ ⊗ V^{⊗m})` (`FrobeniusSchur.leftTurn_pow_self_eq`).
* `FrobeniusSchur.rightTurn θ A V l`, an endomorphism of `V^{⊗l} ⊗ A`: the mirror image for
  an axis `A` on the right, with `FrobeniusSchur.rightAxisLoop_regroup` and
  `FrobeniusSchur.rightTurn_pow_self`.

The full turns say that the modular `T`-matrix shifts each family of matrices of traces of
these powers on the spaces of morphisms from simple objects; through the two regrouping
lemmas, the exchange of the two loops (`TensorCat.IsRibbon.ribbonTrace_leftAxisLoop_comp_encircle`)
says that the S-matrix exchanges the two families.  These are the graphical steps of the
proof, inside a modular category, of the theorem of Ng and Schauenburg that the kernel of the
projective modular representation is a congruence subgroup.
-/

open CategoryTheory MonoidalCategory BraidedCategory BraidRep

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- For a twist `θ`, the component `θ_L` on the first factor of `L ⊗ A` followed by the double
braiding of `L` and `A` is `θ_{L ⊗ A}` followed by the inverse of `θ_A` on the second
factor. -/
theorem IsTwist.whiskerRight_app_comp_monodromy {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (L A : C) :
    θ.hom.app L ▷ A ≫ Pivotal.monodromy L A = θ.hom.app (L ⊗ A) ≫ L ◁ θ.inv.app A := by
  have h2 : (θ.hom.app L ⊗ₘ θ.hom.app A) ≫ L ◁ θ.inv.app A = θ.hom.app L ▷ A := by
    simp [tensorHom_def, ← MonoidalCategory.whiskerLeft_comp]
  calc
    _ = Pivotal.monodromy L A ≫ θ.hom.app L ▷ A :=
      Pivotal.monodromy_naturality_left (θ.hom.app L) A
    _ = _ := by
      rw [hθ L A, Category.assoc, Category.assoc, h2, Pivotal.monodromy, Category.assoc]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a ribbon structure `θ`, the left partial trace of the braiding of `V` with itself,
for the chosen dual and the twisted pairing, is `θ_V`. -/
theorem IsRibbon.leftPartialTrace_braiding_self (h : IsRibbon θ) (V : C) :
    @Pivotal.leftPartialTrace C _ _ V Vᘁ _ (twistedPairing θ V) V V (β_ V V).hom =
      θ.hom.app V :=
  Pivotal.leftPartialTrace_braiding_self V Vᘁ (θ.app V)
    (Pivotal.braiding_inv_comp_evaluation_of_twist V Vᘁ (θ.app V) (θ.hom.app Vᘁ)
      (h.1.whiskerRight_app_comp_monodromy_comp_evaluation V Vᘁ)
      (h.whiskerRight_app_comp_evaluation V Vᘁ))

/-- Composition of loops around an axis on the left, for the chosen duals and the pairings
twisted by a twist `θ`: the loop of `L₁ ⊗ L₂` through `Pivotal.coupleLeft g₁ g₂` is the loop of
`L₂` through `g₂` followed by the loop of `L₁` through `g₁`. -/
theorem IsTwist.leftAxisLoop_coupleLeft (hθ : IsTwist θ) (X : C) {P L₁ L₂ : C}
    (g₁ : L₁ ⊗ P ⟶ P ⊗ L₁) (g₂ : L₂ ⊗ P ⟶ P ⊗ L₂) :
    @Pivotal.leftAxisLoop C _ _ _ X P (L₁ ⊗ L₂) (L₁ ⊗ L₂)ᘁ _ (twistedPairing θ (L₁ ⊗ L₂))
        (Pivotal.coupleLeft g₁ g₂) =
      @Pivotal.leftAxisLoop C _ _ _ X P L₂ L₂ᘁ _ (twistedPairing θ L₂) g₂ ≫
        @Pivotal.leftAxisLoop C _ _ _ X P L₁ L₁ᘁ _ (twistedPairing θ L₁) g₁ := by
  let _ := twistedPairing θ L₁
  let _ := twistedPairing θ L₂
  rw [← Pivotal.leftAxisLoop_coupleLeft X L₁ L₁ᘁ L₂ L₂ᘁ g₁ g₂]
  exact @Pivotal.leftPartialTrace_eq_of_matesAgree C _ _ (L₁ ⊗ L₂) (L₁ ⊗ L₂)ᘁ (L₂ᘁ ⊗ L₁ᘁ) _
    (twistedPairing θ (L₁ ⊗ L₂)) _ _ (matesAgree_twistedPairing_tensor hθ L₁ L₂) _ _ _

/-- Composition of loops around an axis on the right, for the chosen duals and the pairings
twisted by a twist `θ`: the loop of `P₁ ⊗ P₂` through `Pivotal.coupleRight g₁ g₂` is the loop
of `P₁` through `g₁` followed by the loop of `P₂` through `g₂`. -/
theorem IsTwist.rightAxisLoop_coupleRight (hθ : IsTwist θ) (A : C) {L P₁ P₂ : C}
    (g₁ : L ⊗ P₁ ⟶ P₁ ⊗ L) (g₂ : L ⊗ P₂ ⟶ P₂ ⊗ L) :
    @Pivotal.rightAxisLoop C _ _ _ A L (P₁ ⊗ P₂) (P₁ ⊗ P₂)ᘁ _ (twistedPairing θ (P₁ ⊗ P₂))
        (Pivotal.coupleRight g₁ g₂) =
      @Pivotal.rightAxisLoop C _ _ _ A L P₁ P₁ᘁ _ (twistedPairing θ P₁) g₁ ≫
        @Pivotal.rightAxisLoop C _ _ _ A L P₂ P₂ᘁ _ (twistedPairing θ P₂) g₂ := by
  let _ := twistedPairing θ P₁
  let _ := twistedPairing θ P₂
  rw [← Pivotal.rightAxisLoop_coupleRight A P₁ P₁ᘁ P₂ P₂ᘁ g₁ g₂]
  exact @Pivotal.rightPartialTrace_eq_of_matesAgree C _ _ (P₁ ⊗ P₂) (P₁ ⊗ P₂)ᘁ (P₂ᘁ ⊗ P₁ᘁ) _
    (twistedPairing θ (P₁ ⊗ P₂)) _ _ (matesAgree_twistedPairing_tensor hθ P₁ P₂) _ _ _

/-- A full turn around an axis on the left, for a ribbon structure `θ`: the loop of `P` itself
through the identity of `P ⊗ P` is `θ_P` followed by the double braiding of `X` and `P`. -/
theorem IsRibbon.leftAxisLoop_id (hθ : IsRibbon θ) (X P : C) :
    @Pivotal.leftAxisLoop C _ _ _ X P P Pᘁ _ (twistedPairing θ P) (𝟙 (P ⊗ P)) =
      X ◁ θ.hom.app P ≫ Pivotal.monodromy X P := by
  let _ := twistedPairing θ P
  rw [Pivotal.leftAxisLoop_id, hθ.leftPartialTrace_braiding_self]

/-- A full turn around an axis on the right, for the pairing twisted by `θ`: the loop of `L`
itself through the identity of `L ⊗ L` is `θ_L` followed by the double braiding of `L` and
`A`. -/
theorem rightAxisLoop_id_twistedPairing (θ : 𝟭 C ≅ 𝟭 C) (A L : C) :
    @Pivotal.rightAxisLoop C _ _ _ A L L Lᘁ _ (twistedPairing θ L) (𝟙 (L ⊗ L)) =
      θ.hom.app L ▷ A ≫ Pivotal.monodromy L A := by
  let _ := twistedPairing θ L
  rw [Pivotal.rightAxisLoop_id]
  exact congrArg (fun f => f ▷ A ≫ Pivotal.monodromy L A)
    (Pivotal.rightPartialTrace_braiding_self L Lᘁ (θ.app L))

/-- For a ribbon structure, the loop of the unit object around an axis on the left, through
the unitors, is the identity (the unit object has dimension `𝟙`).  The dual of the unit object
is the one chosen by the rigid structure. -/
theorem IsRibbon.leftAxisLoop_unit (hθ : IsRibbon θ) (X P : C) :
    @Pivotal.leftAxisLoop C _ _ _ X P (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact
        (twistedPairing θ (𝟙_ C)) ((λ_ P).hom ≫ (ρ_ P).inv) = 𝟙 (X ⊗ P) := by
  let _ := twistedPairing θ (𝟙_ C)
  let _ := (RightRigidCategory.rightDual (𝟙_ C)).exact
  rw [Pivotal.leftAxisLoop_unit, hθ.leftTrace_id, ribbonDim_unit θ hθ.1.app_unit]
  monoidal

/-- For a twist, the loop of the unit object around an axis on the right, through the
unitors, is the identity.  The dual of the unit object is the one chosen by the rigid
structure. -/
theorem IsTwist.rightAxisLoop_unit (hθ : IsTwist θ) (A L : C) :
    @Pivotal.rightAxisLoop C _ _ _ A L (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact
        (twistedPairing θ (𝟙_ C)) ((ρ_ L).hom ≫ (λ_ L).inv) = 𝟙 (L ⊗ A) := by
  let _ := twistedPairing θ (𝟙_ C)
  let _ := (RightRigidCategory.rightDual (𝟙_ C)).exact
  have h : @Pivotal.rightTrace C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact
      (twistedPairing θ (𝟙_ C)) (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) :=
    (ribbonTrace_eq_rightTrace θ (𝟙 (𝟙_ C))).symm.trans (ribbonDim_unit θ hθ.app_unit)
  rw [Pivotal.rightAxisLoop_unit, h]
  monoidal

end TensorCat

namespace FrobeniusSchur

open TensorCat

section Regroup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The reassociation `V^{⊗l} ⊗ V^{⊗m} ⟶ V^{⊗m} ⊗ V^{⊗l}` of tensor powers (made of
associators and unitors; no braiding), by recursion on `l`: the first strand of `V^{⊗(l+1)}`
is moved behind `V^{⊗m}` by `tensorPowShift` after the other `l` strands. -/
def regroup (V : C) : (l m : ℕ) → (tensorPow V l ⊗ tensorPow V m ⟶ tensorPow V m ⊗ tensorPow V l)
  | 0, m => (λ_ (tensorPow V m)).hom ≫ (ρ_ (tensorPow V m)).inv
  | l + 1, m => Pivotal.coupleLeft (tensorPowShift V m).inv (regroup V l m)

/-- The reassociation for `l = 0` is made of the unitors. -/
theorem regroup_zero_left (V : C) (m : ℕ) :
    regroup V 0 m = (λ_ (tensorPow V m)).hom ≫ (ρ_ (tensorPow V m)).inv := rfl

/-- The recursion on the first exponent. -/
theorem regroup_succ_left (V : C) (l m : ℕ) :
    regroup V (l + 1) m = Pivotal.coupleLeft (tensorPowShift V m).inv (regroup V l m) := rfl

/-- The reassociation for `m = 0` is made of the unitors. -/
theorem regroup_zero_right (V : C) (l : ℕ) :
    regroup V l 0 = (ρ_ (tensorPow V l)).hom ≫ (λ_ (tensorPow V l)).inv := by
  induction l with
  | zero =>
    change (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
    monoidal
  | succ l ih =>
    rw [regroup_succ_left, ih]
    change Pivotal.coupleLeft (λ_ V ≪≫ (ρ_ V).symm).inv
        ((ρ_ (tensorPow V l)).hom ≫ (λ_ (tensorPow V l)).inv) =
      (ρ_ (V ⊗ tensorPow V l)).hom ≫ (λ_ (V ⊗ tensorPow V l)).inv
    dsimp only [Pivotal.coupleLeft, Iso.trans_inv, Iso.symm_inv]
    monoidal

/-- The recursion on the second exponent: the first strand of `V^{⊗(m+1)}` is moved in front
of `V^{⊗l}` by `tensorPowShift` before the other `m` strands. -/
theorem regroup_succ_right (V : C) (l m : ℕ) :
    regroup V l (m + 1) = Pivotal.coupleRight (tensorPowShift V l).hom (regroup V l m) := by
  induction l with
  | zero =>
    change (λ_ (V ⊗ tensorPow V m)).hom ≫ (ρ_ (V ⊗ tensorPow V m)).inv =
      Pivotal.coupleRight (λ_ V ≪≫ (ρ_ V).symm).hom
        ((λ_ (tensorPow V m)).hom ≫ (ρ_ (tensorPow V m)).inv)
    dsimp only [Pivotal.coupleRight, Iso.trans_hom, Iso.symm_hom]
    monoidal
  | succ l ih =>
    rw [regroup_succ_left, ih, regroup_succ_left]
    exact Pivotal.coupleLeft_coupleRight (tensorPowShift V l).hom (tensorPowShift V m).inv
      (regroup V l m)

/-- For equal exponents the reassociation is the identity. -/
theorem regroup_self (V : C) (m : ℕ) : regroup V m m = 𝟙 (tensorPow V m ⊗ tensorPow V m) := by
  induction m with
  | zero =>
    change (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C)
    monoidal
  | succ m ih =>
    rw [regroup_succ_left, regroup_succ_right, ih]
    exact Pivotal.coupleLeft_coupleRight_id (tensorPowShift V m)

end Regroup

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The turn of `V^{⊗m}` around an axis `X` on the left: the endomorphism of `X ⊗ V^{⊗m}` in
which one strand `V` runs once around `X` and crosses `V^{⊗m}` by the reassociation
`V ⊗ V^{⊗m} ≅ V^{⊗m} ⊗ V`; the strand is closed with the chosen dual of `V` and the pairing
twisted by `θ`. -/
def leftTurn (θ : 𝟭 C ≅ 𝟭 C) (X V : C) (m : ℕ) : End (X ⊗ tensorPow V m) :=
  @Pivotal.leftAxisLoop C _ _ _ X (tensorPow V m) V Vᘁ _ (twistedPairing θ V)
    (tensorPowShift V m).inv

/-- The turn of `V^{⊗l}` around an axis `A` on the right: the endomorphism of `V^{⊗l} ⊗ A` in
which one strand `V` runs once around `A` and crosses `V^{⊗l}` by the reassociation
`V^{⊗l} ⊗ V ≅ V ⊗ V^{⊗l}`; the strand is closed with the chosen dual of `V` and the pairing
twisted by `θ`. -/
def rightTurn (θ : 𝟭 C ≅ 𝟭 C) (A V : C) (l : ℕ) : End (tensorPow V l ⊗ A) :=
  @Pivotal.rightAxisLoop C _ _ _ A (tensorPow V l) V Vᘁ _ (twistedPairing θ V)
    (tensorPowShift V l).hom

/-- For a ribbon structure, the loop of `V^{⊗l}` around the axis `X` through the reassociation
with `V^{⊗m}` is the `l`-th power of the turn of `V^{⊗m}` around `X`. -/
theorem leftAxisLoop_regroup (hθ : IsRibbon θ) (X V : C) (l m : ℕ) :
    @Pivotal.leftAxisLoop C _ _ _ X (tensorPow V m) (tensorPow V l) (tensorPow V l)ᘁ _
      (twistedPairing θ (tensorPow V l)) (regroup V l m) = leftTurn θ X V m ^ l := by
  induction l with
  | zero =>
    rw [pow_zero]
    exact hθ.leftAxisLoop_unit X (tensorPow V m)
  | succ l ih =>
    rw [pow_succ', End.mul_def, ← ih]
    exact hθ.1.leftAxisLoop_coupleLeft X (tensorPowShift V m).inv (regroup V l m)

/-- For a twist, the loop of `V^{⊗m}` around the axis `A` through the reassociation with
`V^{⊗l}` is the `m`-th power of the turn of `V^{⊗l}` around `A`. -/
theorem rightAxisLoop_regroup (hθ : IsTwist θ) (A V : C) (l m : ℕ) :
    @Pivotal.rightAxisLoop C _ _ _ A (tensorPow V l) (tensorPow V m) (tensorPow V m)ᘁ _
      (twistedPairing θ (tensorPow V m)) (regroup V l m) = rightTurn θ A V l ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, regroup_zero_right]
    exact hθ.rightAxisLoop_unit A (tensorPow V l)
  | succ m ih =>
    rw [pow_succ, End.mul_def, ← ih, regroup_succ_right]
    exact hθ.rightAxisLoop_coupleRight A (tensorPowShift V l).hom (regroup V l m)

/-- For a ribbon structure, the `m`-th power of the turn of `V^{⊗m}` around `X` is the full
turn: `θ` on `V^{⊗m}` followed by the double braiding of `X` and `V^{⊗m}`. -/
theorem leftTurn_pow_self (hθ : IsRibbon θ) (X V : C) (m : ℕ) :
    leftTurn θ X V m ^ m = twistedMonodromy θ X (tensorPow V m) := by
  rw [← leftAxisLoop_regroup hθ, regroup_self]
  exact hθ.leftAxisLoop_id X (tensorPow V m)

/-- For a ribbon structure, the `m`-th power of the turn of `V^{⊗m}` around `X` is
`θ_{X ⊗ V^{⊗m}} ∘ (θ_X⁻¹ ⊗ V^{⊗m})`. -/
theorem leftTurn_pow_self_eq (hθ : IsRibbon θ) (X V : C) (m : ℕ) :
    leftTurn θ X V m ^ m = θ.hom.app (X ⊗ tensorPow V m) ≫ θ.inv.app X ▷ tensorPow V m :=
  (leftTurn_pow_self hθ X V m).trans (twistedMonodromy_eq hθ.1 X _)

/-- For a twist, the `l`-th power of the turn of `V^{⊗l}` around `A` is
`θ_{V^{⊗l} ⊗ A} ∘ (V^{⊗l} ⊗ θ_A⁻¹)`. -/
theorem rightTurn_pow_self (hθ : IsTwist θ) (A V : C) (l : ℕ) :
    rightTurn θ A V l ^ l = θ.hom.app (tensorPow V l ⊗ A) ≫ tensorPow V l ◁ θ.inv.app A := by
  rw [← rightAxisLoop_regroup hθ, regroup_self, rightAxisLoop_id_twistedPairing]
  exact hθ.whiskerRight_app_comp_monodromy _ _

end Turn

end FrobeniusSchur
