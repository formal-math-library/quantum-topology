/-
The contraction of Kuperberg's rule for two circles and integrals of any type.
-/
import Canon.Kuperberg.FramedObject.TypedIntegrals

/-!
# The contraction of Kuperberg's rule for two circles and integrals of any type

For a system of integrals with values in an invertible object `L` the phase elements are unique. The
contraction of a code with one lower and one upper circle, which meet once, is the endomorphism of
`L` which one expects: the twisted cointegral, the map of the crossing and the twisted integral.

## Main results

* `Kuperberg.TypedIntegrals.IsPhase.eq`, `Kuperberg.TypedIntegrals.IsDualPhase.eq`: the phase
  elements are unique.
* `Kuperberg.TypedIntegrals.twistedIntegral_one_eq`,
  `Kuperberg.TypedIntegrals.twistedCointegral_counit_eq`: with trivial phase elements nothing is
  twisted.
* `Kuperberg.TypedIntegrals.contraction_crossing`: the contraction of a code with two circles which
  meet once.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg.TypedIntegrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] {L : C} (P : TypedIntegrals H L) (a : 𝟙_ C ⟶ H) (α : H ⟶ 𝟙_ C)

/-- There is at most one phase element. -/
theorem IsPhase.eq {a b : 𝟙_ C ⟶ H} (ha : P.IsPhase a) (hb : P.IsPhase b) : a = b := by
  have h : a ▷ L = b ▷ L := by
    rw [← cancel_epi (λ_ L).inv]
    exact ha.symm.trans hb
  obtain ⟨L', ⟨e⟩⟩ := P.exists_inverse
  have h1 : a ▷ (L ⊗ L') = b ▷ (L ⊗ L') := by
    rw [whiskerRight_tensor, whiskerRight_tensor, h]
  have h2 : a ▷ 𝟙_ C = b ▷ 𝟙_ C := by
    rw [← cancel_epi (𝟙_ C ◁ e.hom), whisker_exchange, whisker_exchange, h1]
  simpa using h2

/-- There is at most one dual phase element. -/
theorem IsDualPhase.eq {α β : H ⟶ 𝟙_ C} (hα : P.IsDualPhase α) (hβ : P.IsDualPhase β) :
    α = β := by
  have h : α ▷ L = β ▷ L := by
    rw [← cancel_mono (λ_ L).hom]
    exact hα.symm.trans hβ
  obtain ⟨L', ⟨e⟩⟩ := P.exists_inverse
  have h1 : α ▷ (L ⊗ L') = β ▷ (L ⊗ L') := by
    rw [whiskerRight_tensor, whiskerRight_tensor, h]
  have h2 : α ▷ 𝟙_ C = β ▷ 𝟙_ C := by
    rw [← cancel_epi (H ◁ e.hom), whisker_exchange, whisker_exchange, h1]
  simpa using h2

/-- The powers of the unit are the unit. -/
theorem elementZPow_one_eq (m : ℤ) : elementZPow (η : 𝟙_ C ⟶ H) m = η := by
  have h : ∀ j : ℕ, elementPow (η : 𝟙_ C ⟶ H) j = η := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ elementPow η j) ≫ μ = η
      rw [ih, tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
  cases m with
  | ofNat j => exact h j
  | negSucc j =>
    change elementPow (η ≫ 𝒮) (j + 1) = η
    rw [HopfObj.one_antipode]
    exact h _

/-- The convolution powers of the counit are the counit. -/
theorem formZPow_counit_eq (m : ℤ) : formZPow (ε : H ⟶ 𝟙_ C) m = ε := by
  have h : ∀ j : ℕ, formPow (ε : H ⟶ 𝟙_ C) j = ε := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change Δ ≫ (ε ⊗ₘ formPow ε j) ≫ (λ_ (𝟙_ C)).hom = ε
      rw [ih, tensorHom_def, Category.assoc, ComonObj.counit_comul_assoc, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
  cases m with
  | ofNat j => exact h j
  | negSucc j =>
    change formPow (𝒮 ≫ ε) (j + 1) = ε
    rw [HopfObj.antipode_counit]
    exact h _

/-- If the phase element is the unit, all twisted integrals are the right integral. -/
theorem twistedIntegral_one_eq (m : ℤ) : P.twistedIntegral η m = P.rightIntegral := by
  rw [twistedIntegral, elementZPow_one_eq, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- If the dual phase element is the counit, all twisted cointegrals are the right cointegral. -/
theorem twistedCointegral_counit_eq (m : ℤ) : P.twistedCointegral ε m = P.rightCointegral := by
  rw [twistedCointegral, formZPow_counit_eq, ComonObj.comul_counit_assoc, Iso.inv_hom_id,
    Category.comp_id]

variable {X : Type w} [DecidableEq X] (f : X → (H ⟶ H))

/-- Without circles the contraction is the identity of the unit object. -/
theorem contraction_nil (h : (List.flatMap Prod.snd ([] : List (ℤ × List X))).Perm []) :
    P.contraction a α f [] [] h = 𝟙 (𝟙_ C) := by
  change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = _
  simp

/-- One lower circle and one upper circle with one crossing: the twisted cointegral of the
lower circle, the map of the crossing, and the twisted integral of the upper circle. -/
theorem contraction_crossing (m m' : ℤ) (x : X)
    (h : (List.flatMap Prod.snd [(m, [x])]).Perm (List.flatMap Prod.snd [(m', [x])])) :
    P.contraction a α f [(m, [x])] [(m', [x])] h =
      (P.twistedCointegral α m ≫ f x ≫ P.twistedIntegral a m') ▷ 𝟙_ C := by
  have hw : sortWord ([(m, [x])].flatMap Prod.snd) ([(m', [x])].flatMap Prod.snd) 0 = [] := by
    simp [sortWord]
  rw [contraction, hw]
  change (((P.twistedCointegral α m ≫ (Δ ≫ H ◁ ε) ≫ (f x ⊗ₘ 𝟙 (𝟙_ C))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ ≫ 𝟙 _ ≫
      ((H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ η ≫ μ) ≫ P.twistedIntegral a m') ⊗ₘ 𝟙 (𝟙_ C))) = _
  rw [ComonObj.comul_counit, MonObj.mul_one]
  monoidal

end Kuperberg.TypedIntegrals
