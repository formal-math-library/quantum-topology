/-
Kuperberg's rule for a Hopf object on codes with one and with two crossings, and an explicit
system of integrals of Sweedler's algebra.
-/
import Canon.Kuperberg.HopfObject
import Canon.Kuperberg.Phase
import Canon.Lemmas.Hopf.FGObject
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.SweedlerIntegral
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Small codes for a Hopf object, and Sweedler's algebra

* `Kuperberg.Integrals.contraction_crossing`: the contraction of a code with one lower circle,
  one upper circle and one crossing is the twisted cointegral, the map of the crossing and the
  twisted integral, composed.
* `Kuperberg.Integrals.contraction_crossings_reverse`: one lower circle whose coproduct factors go
  to the crossings `1`, `0` and one upper circle which multiplies the factors of the crossings
  `0`, `1`: the symmetry exchanges the two factors.
* `Kuperberg.sweedlerIntegrals k`: the system of integrals of the Hopf object of Sweedler's
  algebra with the right integral minus the coordinate along `g x`, the left integral the
  coordinate along `x`, the right cointegral `x - g x` and the left cointegral `-(x + g x)`;
  its twisted integrals and cointegrals of the indices `0` and `1`, and the scalars of its
  small codes.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] (P : Integrals H)

/-- The twisted integral of index `0` is the right integral. -/
theorem Integrals.twistedIntegral_zero_eq : P.twistedIntegral 0 = P.rightIntegral := by
  change (ρ_ H).inv ≫ H ◁ η ≫ μ ≫ P.rightIntegral = _
  rw [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- The twisted cointegral of index `0` is the right cointegral. -/
theorem Integrals.twistedCointegral_zero_eq : P.twistedCointegral 0 = P.rightCointegral := by
  change P.rightCointegral ≫ Δ ≫ H ◁ ε ≫ (ρ_ H).hom = _
  rw [ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The twisted integral of index `1` is the form `x ↦ μ_R(x a)` for the phase element `a`. -/
theorem Integrals.twistedIntegral_one_eq :
    P.twistedIntegral 1 = (ρ_ H).inv ≫ H ◁ P.phase ≫ μ ≫ P.rightIntegral := by
  have h : elementPow P.phase 1 = P.phase := by
    change (λ_ (𝟙_ C)).inv ≫ (P.phase ⊗ₘ η) ≫ μ = P.phase
    rw [tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality,
      unitors_inv_equal, Iso.inv_hom_id_assoc]
  change (ρ_ H).inv ≫ H ◁ elementPow P.phase 1 ≫ μ ≫ P.rightIntegral = _
  rw [h]

/-- The twisted cointegral of index `1` is the vector `e₁ α(e₂)` for the right cointegral `e`
and the dual phase element `α`. -/
theorem Integrals.twistedCointegral_one_eq :
    P.twistedCointegral 1 = P.rightCointegral ≫ Δ ≫ H ◁ P.dualPhase ≫ (ρ_ H).hom := by
  have h : formPow P.dualPhase 1 = P.dualPhase := by
    change Δ ≫ (P.dualPhase ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom = P.dualPhase
    rw [tensorHom_def', ← Category.assoc, ← Category.assoc, ComonObj.comul_counit,
      Category.assoc, ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id]
  change P.rightCointegral ≫ Δ ≫ H ◁ formPow P.dualPhase 1 ≫ (ρ_ H).hom = _
  rw [h]

variable [Preadditive C]

/-- The crossing with both exponents `0` carries the identity. -/
theorem Integrals.crossing_zero_zero_eq : P.crossing 0 0 = 𝟙 H := by
  have h1 : endZPow (𝒮 : End H) 0 = 1 := pow_zero _
  have h2 : endZPow P.tilt 0 = 1 := pow_zero _
  change (endZPow 𝒮 0 : End H) * endZPow P.tilt 0 = 1
  rw [h1, h2, one_mul]

/-- The crossing with the exponents `1` and `0` carries the antipode. -/
theorem Integrals.crossing_one_zero_eq : P.crossing 1 0 = 𝒮 := by
  have h1 : endZPow (𝒮 : End H) 1 = 𝒮 := pow_one _
  have h2 : endZPow P.tilt 0 = 1 := pow_zero _
  change (endZPow 𝒮 1 : End H) * endZPow P.tilt 0 = 𝒮
  rw [h1, h2]
  exact mul_one _

/-- The code without circles gives the identity of the unit object. -/
theorem Integrals.contraction_nil_nil {X : Type w} [DecidableEq X] (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P ([] : List (ℤ × List X)) [] n t = 𝟙 (𝟙_ C) := by
  rw [Integrals.IsDiagramValue.contraction, dif_pos (List.Perm.refl _)]
  change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
  simp

/-- One lower circle and one upper circle with one crossing: the twisted cointegral of the
lower circle, the map of the crossing, and the twisted integral of the upper circle. -/
theorem Integrals.contraction_crossing {X : Type w} [DecidableEq X] (m m' : ℤ) (x : X)
    (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, [x])] [(m', [x])] n t =
      P.twistedCointegral m ≫ P.crossing (n x) (t x) ≫ P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, [x])]).Perm (List.flatMap Prod.snd [(m', [x])]) :=
    List.Perm.refl [x]
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m, [x])].flatMap Prod.snd) ([(m', [x])].flatMap Prod.snd) 0 = [] := by
    simp [sortWord]
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ (Δ ≫ H ◁ ε) ≫
      (P.crossing (n x) (t x) ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ η ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  simp only [Category.id_comp, Category.assoc, tensorHom_id, Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  simp [unitors_equal, unitors_inv_equal]

/-- The same for circles given as families over `Fin 1`, as the rule for framed diagrams reads
them: if the one lower circle and the one upper circle meet exactly the crossing `x`, the
contraction is the twisted cointegral of the lower circle, the map of the crossing, and the
twisted integral of the upper circle. -/
theorem Integrals.contraction_ofFn_crossing {X : Type w} [DecidableEq X] (el mu : Fin 1 → ℤ)
    (L U : Fin 1 → List X) (x : X) (hL : L 0 = [x]) (hU : U 0 = [x]) (n t : X → ℤ) :
    Integrals.IsDiagramValue.contraction P (List.ofFn fun i => (el i, L i))
        (List.ofFn fun j => (mu j, U j)) n t =
      P.twistedCointegral (el 0) ≫ P.crossing (n x) (t x) ≫ P.twistedIntegral (mu 0) := by
  have h1 : (List.ofFn fun i => (el i, L i)) = [(el 0, [x])] := by
    simp [List.ofFn_succ, hL]
  have h2 : (List.ofFn fun j => (mu j, U j)) = [(mu 0, [x])] := by
    simp [List.ofFn_succ, hU]
  rw [h1, h2, Integrals.contraction_crossing]

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- The negative powers of an endomorphism with a two-sided inverse `g` are the powers of
`g`. -/
theorem endZPow_neg_of_mul_eq_one {Y : C} {f g : End Y} (h1 : f * g = 1) (h2 : g * f = 1)
    (m : ℕ) : endZPow f (-(m + 1 : ℕ)) = g ^ (m + 1) := by
  have h : Ring.inverse f = g := Ring.inverse_unit (Units.mk f g h1 h2)
  change Ring.inverse f ^ (m + 1) = _
  rw [h]

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- All integer powers of the identity endomorphism are the identity. -/
theorem endZPow_one_eq {Y : C} (m : ℤ) : endZPow (1 : End Y) m = 1 := by
  cases m with
  | ofNat m => exact one_pow m
  | negSucc m =>
    change Ring.inverse (1 : End Y) ^ (m + 1) = 1
    rw [Ring.inverse_one, one_pow]

/-- One lower circle and one upper circle with two crossings, the first factor of the coproduct
going to the crossing `0` and the product taking the crossing `0` first: the twisted
cointegral, the coproduct, the maps of the two crossings side by side, the product, and the
twisted integral. -/
theorem Integrals.contraction_crossings (m m' : ℤ) (n t : Fin 2 → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, [(0 : Fin 2), 1])] [(m', [0, 1])] n t =
      P.twistedCointegral m ≫ Δ ≫ (P.crossing (n 0) (t 0) ⊗ₘ P.crossing (n 1) (t 1)) ≫ μ ≫
        P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, [(0 : Fin 2), 1])]).Perm
      (List.flatMap Prod.snd [(m', [(0 : Fin 2), 1])]) := List.Perm.refl [0, 1]
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m, [(0 : Fin 2), 1])].flatMap Prod.snd)
      ([(m', [(0 : Fin 2), 1])].flatMap Prod.snd) 0 = [] :=
    (by decide : sortWord [(0 : Fin 2), 1] [0, 1] 0 = [])
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ (Δ ≫ H ◁ (Δ ≫ H ◁ ε)) ≫
      (P.crossing (n 0) (t 0) ⊗ₘ (P.crossing (n 1) (t 1) ⊗ₘ 𝟙 (𝟙_ C)))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ H ◁ ((α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom)) ≫
      𝟙 _ ≫ 𝟙 _ ≫
      ((H ◁ (H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
          (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ (H ◁ η ≫ μ) ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  obtain ⟨f0, hf0⟩ : ∃ f0 : H ⟶ H, P.crossing (n 0) (t 0) = f0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : H ⟶ H, P.crossing (n 1) (t 1) = f1 := ⟨_, rfl⟩
  rw [hf0, hf1]
  monoidal

/-- One lower circle and one upper circle with two crossings, the first factor of the coproduct
going to the crossing `1` and the product taking the crossing `0` first: the symmetry of the
category exchanges the two factors between the coproduct and the product. -/
theorem Integrals.contraction_crossings_reverse (m m' : ℤ) (n t : Fin 2 → ℤ) :
    Integrals.IsDiagramValue.contraction P [(m, [(1 : Fin 2), 0])] [(m', [0, 1])] n t =
      P.twistedCointegral m ≫ Δ ≫ (P.crossing (n 1) (t 1) ⊗ₘ P.crossing (n 0) (t 0)) ≫
        (β_ H H).hom ≫ μ ≫ P.twistedIntegral m' := by
  have hp : (List.flatMap Prod.snd [(m, [(1 : Fin 2), 0])]).Perm
      (List.flatMap Prod.snd [(m', [(0 : Fin 2), 1])]) := List.Perm.swap 0 1 []
  rw [Integrals.IsDiagramValue.contraction, dif_pos hp]
  have hw : sortWord ([(m, [(1 : Fin 2), 0])].flatMap Prod.snd)
      ([(m', [(0 : Fin 2), 1])].flatMap Prod.snd) 0 = [0] :=
    (by decide : sortWord [(1 : Fin 2), 0] [0, 1] 0 = [0])
  rw [hw]
  change ((λ_ (𝟙_ C)).inv ≫ ((P.twistedCointegral m ≫ (Δ ≫ H ◁ (Δ ≫ H ◁ ε)) ≫
      (P.crossing (n 1) (t 1) ⊗ₘ (P.crossing (n 0) (t 0) ⊗ₘ 𝟙 (𝟙_ C)))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ H ◁ ((α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom)) ≫
      (((α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      ((H ◁ (H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
          (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ (H ◁ η ≫ μ) ≫ μ) ≫ P.twistedIntegral m') ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  obtain ⟨f0, hf0⟩ : ∃ f0 : H ⟶ H, P.crossing (n 0) (t 0) = f0 := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : H ⟶ H, P.crossing (n 1) (t 1) = f1 := ⟨_, rfl⟩
  rw [hf0, hf1]
  monoidal

end General

section FG

open Hopf

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- On the Hopf object of a Hopf algebra, the form `y ↦ f(y e)` attached to a linear form `f`
and an element `e`. -/
theorem whiskerLeft_fgVector_mul_fgForm (e : A) (f : A →ₗ[k] k) :
    (ρ_ (fgObject k A).X).inv ≫ (fgObject k A).X ◁ fgVector e ≫ μ[(fgObject k A).X] ≫
      fgForm f = fgForm (f ∘ₗ LinearMap.mulRight k e) := by
  ext : 1
  refine LinearMap.ext fun (y : A) => ?_
  change f (y * ((1 : k) • e)) = f (y * e)
  rw [one_smul]

/-- On the Hopf object of a Hopf algebra, the vector `e₁ f(e₂)` attached to an element `e` and
a linear form `f`. -/
theorem fgVector_comul_whiskerLeft_fgForm (e : A) (f : A →ₗ[k] k) :
    fgVector e ≫ Δ[(fgObject k A).X] ≫ (fgObject k A).X ◁ fgForm f ≫
      (ρ_ (fgObject k A).X).hom =
      fgVector (TensorProduct.rid k A (f.lTensor A (Coalgebra.comul e))) := by
  ext : 1
  refine LinearMap.ext_ring ?_
  change TensorProduct.rid k A (f.lTensor A (Coalgebra.comul ((1 : k) • e))) =
    (1 : k) • TensorProduct.rid k A (f.lTensor A (Coalgebra.comul e))
  rw [one_smul, one_smul]

/-- On the Hopf object of a Hopf algebra, the scalar `f(e₂ e₁)` attached to an element `e` and
a linear form `f`: the coproduct, the symmetry, the product and the form. -/
theorem fgVector_comul_braiding_mul_fgForm (e : A) (f : A →ₗ[k] k) :
    fgVector e ≫ Δ[(fgObject k A).X] ≫ (β_ (fgObject k A).X (fgObject k A).X).hom ≫
      μ[(fgObject k A).X] ≫ fgForm f =
      f (LinearMap.mul' k A (TensorProduct.comm k A A (Coalgebra.comul e))) •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change f (LinearMap.mul' k A (TensorProduct.comm k A A (Coalgebra.comul ((1 : k) • e)))) =
    f (LinearMap.mul' k A (TensorProduct.comm k A A (Coalgebra.comul e))) • (1 : k)
  rw [one_smul, smul_eq_mul, mul_one]

/-- On the Hopf object of a Hopf algebra, the scalar `f(e₁ e₂)` attached to an element `e` and
a linear form `f`: the coproduct, the product and the form. -/
theorem fgVector_comul_mul_fgForm (e : A) (f : A →ₗ[k] k) :
    fgVector e ≫ Δ[(fgObject k A).X] ≫ μ[(fgObject k A).X] ≫ fgForm f =
      f (LinearMap.mul' k A (Coalgebra.comul e)) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change f (LinearMap.mul' k A (Coalgebra.comul ((1 : k) • e))) =
    f (LinearMap.mul' k A (Coalgebra.comul e)) • (1 : k)
  rw [one_smul, smul_eq_mul, mul_one]

end FG

section Sweedler

open Hopf Hopf.Sweedler

variable (k : Type u) [Field k]

/-- The system of integrals of the Hopf object of Sweedler's algebra with the right integral
minus the coordinate along `g x`, the left integral the coordinate along `x`, the right
cointegral `x - g x` and the left cointegral `-(x + g x)`. -/
noncomputable def sweedlerIntegrals : Integrals (Hopf.fgObject k (Sweedler k)).X where
  rightIntegral := fgForm (-coeffGXLin)
  leftIntegral := fgForm coeffXLin
  rightCointegral := fgVector (x - gx)
  leftCointegral := fgVector (-(x + gx))
  comul_rightIntegral := (comul_fgForm_whiskerRight_iff _).2 fun a => by
    have h1 := lid_rTensor_coeffGXLin_comul (R := k) a
    simp only [LinearMap.rTensor_neg, LinearMap.neg_apply, map_neg, h1, neg_smul]
  comul_leftIntegral := (comul_whiskerLeft_fgForm_iff _).2 fun a =>
    rid_lTensor_coeffXLin_comul a
  rightCointegral_mul := (fgVector_whiskerRight_mul_iff _).2 fun a => x_sub_gx_mul a
  leftCointegral_mul := (whiskerLeft_fgVector_mul_iff _).2 fun a => by
    rw [mul_neg, mul_x_add_gx, smul_neg]
  rightCointegral_rightIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)
  leftCointegral_rightIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)
  rightCointegral_leftIntegral := (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)

/-- The phase element of the system of Sweedler's algebra is the group-like element `g`. -/
theorem sweedlerIntegrals_phase : (sweedlerIntegrals k).phase = fgVector g := by
  change fgVector (x - gx : Sweedler k) ≫ Δ ≫ _ ◁ fgForm (-coeffGXLin) ≫ (ρ_ _).hom = _
  rw [fgVector_comul_whiskerLeft_fgForm]
  congr 1
  simp [map_sub]

/-- The dual phase element of the system of Sweedler's algebra is the character with the value
`-1` at `g` and `0` at `x`. -/
theorem sweedlerIntegrals_dualPhase :
    (sweedlerIntegrals k).dualPhase = fgForm (coeffOneLin - coeffGLin) := by
  change (ρ_ _).inv ≫ _ ◁ fgVector (x - gx : Sweedler k) ≫ μ ≫ fgForm (-coeffGXLin) = _
  rw [whiskerLeft_fgVector_mul_fgForm]
  congr 1
  ext <;> simp

/-- The twisted integral of index `1` of the system of Sweedler's algebra is its left integral,
the coordinate along `x`. -/
theorem sweedlerIntegrals_twistedIntegral_one :
    (sweedlerIntegrals k).twistedIntegral 1 = fgForm coeffXLin := by
  rw [Integrals.twistedIntegral_one_eq, sweedlerIntegrals_phase]
  change (ρ_ _).inv ≫ _ ◁ fgVector (g : Sweedler k) ≫ μ ≫ fgForm (-coeffGXLin) = _
  rw [whiskerLeft_fgVector_mul_fgForm]
  congr 1
  ext <;> simp

/-- The twisted cointegral of index `1` of the system of Sweedler's algebra is its left
cointegral `-(x + g x)`. -/
theorem sweedlerIntegrals_twistedCointegral_one :
    (sweedlerIntegrals k).twistedCointegral 1 = fgVector (-(x + gx)) := by
  rw [Integrals.twistedCointegral_one_eq, sweedlerIntegrals_dualPhase]
  change fgVector (x - gx : Sweedler k) ≫ Δ ≫ _ ◁ fgForm (coeffOneLin - coeffGLin) ≫
    (ρ_ _).hom = _
  rw [fgVector_comul_whiskerLeft_fgForm]
  congr 1
  simp [map_sub]
  abel

/-- For the system of Sweedler's algebra, the left cointegral, a crossing without exponents and
the right integral give `μ_R(e_L) = 1`. -/
theorem sweedlerIntegrals_left_right :
    (sweedlerIntegrals k).twistedCointegral 1 ≫ (sweedlerIntegrals k).crossing 0 0 ≫
      (sweedlerIntegrals k).twistedIntegral 0 = 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [Integrals.crossing_zero_zero_eq, Category.id_comp, sweedlerIntegrals_twistedCointegral_one,
    Integrals.twistedIntegral_zero_eq]
  exact (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)

/-- For the system of Sweedler's algebra, the right cointegral, a crossing without exponents
and the left integral give `μ_L(e_R) = 1`. -/
theorem sweedlerIntegrals_right_left :
    (sweedlerIntegrals k).twistedCointegral 0 ≫ (sweedlerIntegrals k).crossing 0 0 ≫
      (sweedlerIntegrals k).twistedIntegral 1 = 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [Integrals.crossing_zero_zero_eq, Category.id_comp, sweedlerIntegrals_twistedIntegral_one,
    Integrals.twistedCointegral_zero_eq]
  exact (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp)

/-- For the system of Sweedler's algebra, the right cointegral, a crossing with the antipode
and the right integral give `μ_R(S(e_R)) = -1`. -/
theorem sweedlerIntegrals_right_antipode_right :
    (sweedlerIntegrals k).twistedCointegral 0 ≫ (sweedlerIntegrals k).crossing 1 0 ≫
      (sweedlerIntegrals k).twistedIntegral 0 = (-1 : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [Integrals.crossing_one_zero_eq, Integrals.twistedCointegral_zero_eq,
    Integrals.twistedIntegral_zero_eq]
  change fgVector (x - gx : Sweedler k) ≫ fgEnd (HopfAlgebra.antipode k) ≫
    fgForm (-coeffGXLin) = _
  rw [← Category.assoc, fgVector_comp_fgEnd, fgVector_comp_fgForm]
  congr 1
  simp [map_sub]

/-- On Sweedler's algebra the fourth power of the antipode is the identity. -/
theorem antipode_pow_four_sweedler :
    (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k ∘ₗ
      HopfAlgebra.antipode k : Sweedler k →ₗ[k] Sweedler k) = LinearMap.id := by
  ext <;> simp

/-- On the Hopf object of Sweedler's algebra the negative powers of the antipode are the powers
of its cube. -/
theorem endZPow_antipode_neg_sweedler (m : ℕ) :
    endZPow (Y := (Hopf.fgObject k (Sweedler k)).X) 𝒮 (-(m + 1 : ℕ)) =
      fgEnd (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) ^
        (m + 1) := by
  refine endZPow_neg_of_mul_eq_one ?_ ?_ m
  · change fgEnd (HopfAlgebra.antipode k) * fgEnd (HopfAlgebra.antipode k ∘ₗ
      HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) = 1
    rw [fgEnd_mul, antipode_pow_four_sweedler, fgEnd_id]
  · change fgEnd (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k ∘ₗ
      HopfAlgebra.antipode k) * fgEnd (HopfAlgebra.antipode k) = 1
    rw [fgEnd_mul, LinearMap.comp_assoc, LinearMap.comp_assoc, antipode_pow_four_sweedler,
      fgEnd_id]

/-- The tilt of the system of Sweedler's algebra is the identity: on Sweedler's algebra the
coadjoint action of the dual phase element is the square of the antipode. -/
theorem sweedlerIntegrals_tilt : (sweedlerIntegrals k).tilt = 1 := by
  have h1 : endZPow (Y := (Hopf.fgObject k (Sweedler k)).X) 𝒮 (-2) =
      fgEnd (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) ^ 2 :=
    endZPow_antipode_neg_sweedler k 1
  have h2 : coadjointEnd (sweedlerIntegrals k).dualPhase
      (𝒮 ≫ (sweedlerIntegrals k).dualPhase) =
      fgEnd (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) := by
    rw [sweedlerIntegrals_dualPhase]
    change coadjointEnd (fgForm (coeffOneLin - coeffGLin))
      (fgEnd (HopfAlgebra.antipode k) ≫ fgForm (coeffOneLin - coeffGLin)) = _
    rw [fgEnd_comp_fgForm]
    change fgEnd (coadjoint (coeffOneLin - coeffGLin)
      ((coeffOneLin - coeffGLin) ∘ₗ HopfAlgebra.antipode k)) = _
    congr 1
    ext <;> simp [coadjoint, antipode_apply, Algebra.TensorProduct.one_def]
  rw [Integrals.tilt, h1, h2, fgEnd_pow, fgEnd_mul, ← fgEnd_id]
  congr 1
  ext <;> simp [pow_succ]

/-- For the system of Sweedler's algebra a crossing whose first exponent is `0` carries the
identity, whatever its second exponent: the tilt is the identity. -/
theorem sweedlerIntegrals_crossing_zero (t : ℤ) : (sweedlerIntegrals k).crossing 0 t = 𝟙 _ := by
  have h1 : endZPow (Y := (Hopf.fgObject k (Sweedler k)).X) 𝒮 0 = 1 := pow_zero _
  change endZPow (Y := (Hopf.fgObject k (Sweedler k)).X) 𝒮 0 *
    endZPow (sweedlerIntegrals k).tilt t = 1
  rw [h1, sweedlerIntegrals_tilt, endZPow_one_eq, one_mul]

/-- For the system of Sweedler's algebra, the left cointegral, a crossing with the exponents
`0` and `-1` and the right integral give `μ_R(T⁻¹(e_L)) = μ_R(e_L) = 1`. -/
theorem sweedlerIntegrals_left_tiltInv_right :
    (sweedlerIntegrals k).twistedCointegral 1 ≫ (sweedlerIntegrals k).crossing 0 (-1) ≫
      (sweedlerIntegrals k).twistedIntegral 0 = 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [sweedlerIntegrals_crossing_zero, ← Integrals.crossing_zero_zero_eq (sweedlerIntegrals k)]
  exact sweedlerIntegrals_left_right k

/-- For the system of Sweedler's algebra, the right cointegral, a crossing with the inverse of
the antipode and the right integral give `μ_R(S⁻¹(e_R)) = 1`. -/
theorem sweedlerIntegrals_right_antipodeInv_right :
    (sweedlerIntegrals k).twistedCointegral 0 ≫ (sweedlerIntegrals k).crossing (-1) 0 ≫
      (sweedlerIntegrals k).twistedIntegral 0 = 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have h1 : (sweedlerIntegrals k).crossing (-1) 0 =
      fgEnd (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) := by
    have h2 : endZPow (sweedlerIntegrals k).tilt 0 = 1 := pow_zero _
    change endZPow (Y := (Hopf.fgObject k (Sweedler k)).X) 𝒮 (-1) *
      endZPow (sweedlerIntegrals k).tilt 0 = _
    rw [h2, mul_one]
    exact (endZPow_antipode_neg_sweedler k 0).trans (pow_one _)
  rw [h1, Integrals.twistedCointegral_zero_eq, Integrals.twistedIntegral_zero_eq]
  change fgVector (x - gx : Sweedler k) ≫ fgEnd _ ≫ fgForm (-coeffGXLin) = _
  rw [← Category.assoc, fgVector_comp_fgEnd]
  exact (fgVector_comp_fgForm_eq_id_iff _ _).2 (by simp [map_sub])

/-- For the system of Sweedler's algebra, the code with two crossings in which the first factor
of the coproduct of the right cointegral goes to the crossing `1` and the product of the right
integral takes the crossing `0` first has the scalar `μ_R(e₂ e₁) = 0`. -/
theorem sweedlerIntegrals_contraction_crossings_reverse :
    Integrals.IsDiagramValue.contraction (sweedlerIntegrals k) [(0, [(1 : Fin 2), 0])] [(0, [0, 1])]
        (fun _ => 0)
      (fun _ => 0) = 0 := by
  rw [Integrals.contraction_crossings_reverse, Integrals.crossing_zero_zero_eq,
    Integrals.twistedCointegral_zero_eq, Integrals.twistedIntegral_zero_eq, tensorHom_id,
    id_whiskerRight, Category.id_comp]
  change fgVector (x - gx : Sweedler k) ≫ Δ ≫ (β_ _ _).hom ≫ μ ≫ fgForm (-coeffGXLin) = _
  rw [fgVector_comul_braiding_mul_fgForm]
  have h : (-coeffGXLin : Sweedler k →ₗ[k] k) (LinearMap.mul' k (Sweedler k)
      (TensorProduct.comm k (Sweedler k) (Sweedler k)
        (Coalgebra.comul (x - gx : Sweedler k)))) = 0 := by
    simp [map_sub]
  rw [h, zero_smul]

/-- For the system of Sweedler's algebra, the code with two crossings in which the first factor
of the coproduct of the right cointegral goes to the crossing `0` and the product of the right
integral takes the crossing `0` first has the scalar `μ_R(e₁ e₂) = 2`. -/
theorem sweedlerIntegrals_contraction_crossings :
    Integrals.IsDiagramValue.contraction (sweedlerIntegrals k) [(0, [(0 : Fin 2), 1])] [(0, [0, 1])]
        (fun _ => 0)
      (fun _ => 0) = (2 : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  rw [Integrals.contraction_crossings, Integrals.crossing_zero_zero_eq,
    Integrals.twistedCointegral_zero_eq, Integrals.twistedIntegral_zero_eq, tensorHom_id,
    id_whiskerRight, Category.id_comp]
  change fgVector (x - gx : Sweedler k) ≫ Δ ≫ μ ≫ fgForm (-coeffGXLin) = _
  rw [fgVector_comul_mul_fgForm]
  have h : (-coeffGXLin : Sweedler k →ₗ[k] k) (LinearMap.mul' k (Sweedler k)
      (Coalgebra.comul (x - gx : Sweedler k))) = 2 := by
    simp [map_sub]
    norm_num
  rw [h]

end Sweedler

end Kuperberg
