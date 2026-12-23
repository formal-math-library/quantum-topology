/-
The rule for integrals with values in the unit object, as integrals of any type.
-/
import Canon.Lemmas.Supplements.Kuperberg.TypedSystem
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Integrals with values in the unit object, as integrals of any type

Let `P` be a system of integrals `H ⟶ 𝟙_ C` and cointegrals `𝟙_ C ⟶ H`, and let `Q` be a system of
integrals of type `𝟙_ C` with the same right integral and the same right cointegral. The phase
elements, twisted integrals and twisted cointegrals of `Q` are those of `P`, and the contraction of
the code of a diagram, an endomorphism of a tensor power of the unit object, is the endomorphism
`Kuperberg.Integrals.IsDiagramValue.contraction` of the unit object.

## Main results

* `Kuperberg.TypedIntegrals.contraction_unit`: the two contractions.
* `Kuperberg.TypedIntegrals.contraction_eq_smul_iff`: a scalar is the contraction in one sense if
  and only if it is in the other.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg

/-- The tensor powers of the unit object are the unit object. -/
def unitPow (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (n : ℕ) → (tensorPow (𝟙_ C) n ≅ 𝟙_ C)
  | 0 => Iso.refl _
  | n + 1 => λ_ (tensorPow (𝟙_ C) n) ≪≫ unitPow C n

/-- The identification of equal tensor powers of the unit object. -/
theorem unitPow_hom_inv {C : Type u} [Category.{v} C] [MonoidalCategory C] {n m : ℕ} (h : n = m) :
    (unitPow C n).hom ≫ (unitPow C m).inv = eqToHom (congrArg (tensorPow (𝟙_ C)) h) := by
  subst h
  simp

/-- A morphism between equal tensor powers of the unit object is `z` times the identity if and only
if it is so as an endomorphism of the unit object. -/
theorem eq_smul_eqToHom_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    {k : Type*} [Semiring k] [Linear k C] {n m : ℕ} (hl : n = m)
    (h : tensorPow (𝟙_ C) n = tensorPow (𝟙_ C) m) (f : tensorPow (𝟙_ C) n ⟶ tensorPow (𝟙_ C) m)
    (z : k) : f = z • eqToHom h ↔
      z • 𝟙 (𝟙_ C) = (unitPow C n).inv ≫ f ≫ (unitPow C m).hom := by
  rw [← Category.assoc, ← Iso.comp_inv_eq, Iso.eq_inv_comp, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, unitPow_hom_inv hl]
  exact eq_comm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H]

namespace Integrals

variable (P : Integrals H) {X : Type w}

/-- The morphism of the lower circles, from the unit object and from its tensor power. -/
theorem lowerHom_eq_typed (f : X → (H ⟶ H)) (lower : List (ℤ × List X)) :
    P.lowerHom f lower =
      (unitPow C lower.length).inv ≫ TypedIntegrals.lowerHom P.twistedCointegral f lower := by
  induction lower with
  | nil => exact (Category.id_comp _).symm
  | cons c cs ih =>
    show (λ_ (𝟙_ C)).inv ≫ (_ ⊗ₘ P.lowerHom f cs) ≫ _ =
      ((unitPow C cs.length).inv ≫ (λ_ _).inv) ≫ (_ ⊗ₘ _) ≫ _
    rw [ih, Category.assoc, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The morphism of the upper circles, to the unit object and to its tensor power. -/
theorem upperHom_eq_typed (upper : List (ℤ × List X)) :
    P.upperHom upper =
      TypedIntegrals.upperHom P.twistedIntegral upper ≫ (unitPow C upper.length).hom := by
  induction upper with
  | nil => exact (Category.id_comp _).symm
  | cons c cs ih =>
    show _ ≫ (_ ⊗ₘ P.upperHom cs) ≫ (λ_ (𝟙_ C)).hom =
      (_ ≫ (_ ⊗ₘ _)) ≫ (λ_ _).hom ≫ (unitPow C cs.length).hom
    rw [ih, Category.assoc, ← leftUnitor_naturality, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]

end Integrals

namespace TypedIntegrals

variable {P : Integrals H} {Q : TypedIntegrals H (𝟙_ C)}
  (hμ : Q.rightIntegral = P.rightIntegral)

include hμ in
/-- The twisted integrals of `Q` are those of `P`. -/
theorem twistedIntegral_unit (m : ℤ) : Q.twistedIntegral P.phase m = P.twistedIntegral m := by
  rw [twistedIntegral, hμ]
  cases m <;> rfl

variable (he : Q.rightCointegral = P.rightCointegral)

include he in
/-- The twisted cointegrals of `Q` are those of `P`. -/
theorem twistedCointegral_unit (m : ℤ) :
    Q.twistedCointegral P.dualPhase m = P.twistedCointegral m := by
  rw [twistedCointegral, he]
  cases m <;> rfl

include hμ he

/-- The phase element of `Q` is that of `P`. -/
theorem isPhase_unit_iff (a : 𝟙_ C ⟶ H) : Q.IsPhase a ↔ a = P.phase := by
  rw [IsPhase, Integrals.phase, hμ, he, ← cancel_mono (ρ_ H).hom]
  simp only [Category.assoc, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  exact eq_comm

/-- The dual phase element of `Q` is that of `P`. -/
theorem isDualPhase_unit_iff (α : H ⟶ 𝟙_ C) : Q.IsDualPhase α ↔ α = P.dualPhase := by
  rw [IsDualPhase, Integrals.dualPhase, hμ, he, ← cancel_epi (ρ_ H).inv]
  simp only [unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  exact eq_comm

variable {X : Type w}

/-- The morphisms of the lower and of the upper circles with any morphism `g` between them, from the
unit object to itself and between its tensor powers. -/
theorem lowerHom_comp_upperHom_unit (f : X → (H ⟶ H)) (lower upper : List (ℤ × List X))
    (g : tensorPow H (lower.flatMap Prod.snd).length ⟶
      tensorPow H (upper.flatMap Prod.snd).length) :
    P.lowerHom f lower ≫ g ≫ P.upperHom upper = (unitPow C lower.length).inv ≫
      (lowerHom (Q.twistedCointegral P.dualPhase) f lower ≫ g ≫
        upperHom (Q.twistedIntegral P.phase) upper) ≫ (unitPow C upper.length).hom := by
  rw [P.lowerHom_eq_typed, P.upperHom_eq_typed, funext (twistedIntegral_unit hμ),
    funext (twistedCointegral_unit he)]
  simp only [Category.assoc]

variable [Preadditive C] [DecidableEq X] {S T : Aut H} (hS : S.hom = 𝒮)
  (hT : T.hom = coadjointEnd P.dualPhase (𝒮 ≫ P.dualPhase) ≫ (S ^ (-2 : ℤ)).hom)

include hS hT

/-- The contraction of a code for integrals `H ⟶ 𝟙_ C`, as an endomorphism of the unit object and as
a morphism between tensor powers of it, with the antipode `S` and the tilt `T`. -/
theorem contraction_unit {lower upper : List (ℤ × List X)}
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P lower upper n t = (unitPow C lower.length).inv ≫
      Q.contraction P.phase P.dualPhase (fun x => (T ^ t x).hom ≫ (S ^ n x).hom) lower upper h ≫
        (unitPow C upper.length).hom := by
  have h1 := lowerHom_comp_upperHom_unit hμ he (fun x => P.crossing (n x) (t x)) lower upper
    (swapWord H _ (sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0) ≫
      eqToHom (congrArg (tensorPow H) h.length_eq))
  rw [Integrals.IsDiagramValue.contraction, dif_pos h, contraction,
    funext fun x => Supplements.TypedSystem.zpow_tilt_comp_zpow_antipode hS hT (n x) (t x)]
  simp only [Category.assoc] at h1 ⊢
  exact h1

/-- A scalar multiple of the identity is the contraction of a code as a morphism between tensor
powers of the unit object if and only if it is the contraction as an endomorphism of the unit
object. -/
theorem contraction_eq_smul_iff {k : Type*} [Semiring k] [Linear k C]
    {lower upper : List (ℤ × List X)}
    (hp : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (h : tensorPow (𝟙_ C) lower.length = tensorPow (𝟙_ C) upper.length)
    (hl : lower.length = upper.length) (n t : X → ℤ) (z : k) :
    Q.contraction P.phase P.dualPhase (fun x => (T ^ t x).hom ≫ (S ^ n x).hom) lower upper hp =
        z • eqToHom h ↔
      z • 𝟙 (𝟙_ C) = Integrals.IsDiagramValue.contraction P lower upper n t := by
  rw [contraction_unit hμ he hS hT hp]
  exact eq_smul_eqToHom_iff hl h _ z

end TypedIntegrals

end Kuperberg
