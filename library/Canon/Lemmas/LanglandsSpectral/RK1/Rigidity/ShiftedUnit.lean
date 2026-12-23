import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.PrimitiveClasses
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.SquareBraiding
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Additive classes of degree two

In a symmetric monoidal category with shifts that tensoring commutes with, the double suspension
of the unit is invertible and even and its powers are the suspensions of even degree.  So a class
`e` from the unit to an object isomorphic to the double suspension, carried by three monoidal
functors to two summands and their sum, is zero once the classes of high degree vanish, the
natural numbers are invertible in the target and two of the functors detect products.

## Main results

* `LanglandsSpectral.eq_zero_of_additive_class_shift`: the vanishing.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal

universe v v' u u'

noncomputable section

namespace LanglandsSpectral

section Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ]

/-- Shifts of the unit multiply by adding the degrees. -/
def shiftUnitMul (a b : ℤ) : (𝟙_ C)⟦a⟧ ⊗ (𝟙_ C)⟦b⟧ ≅ (𝟙_ C)⟦b + a⟧ :=
  ((tensorRight ((𝟙_ C)⟦b⟧)).commShiftIso a).app (𝟙_ C) ≪≫
    (shiftFunctor C a).mapIso (λ_ _) ≪≫ ((shiftFunctorAdd C b a).app (𝟙_ C)).symm

/-- Tensoring with a shift of the unit is an equivalence. -/
theorem isEquivalence_tensorRight_shift_unit (a : ℤ) :
    (tensorRight ((𝟙_ C)⟦a⟧)).IsEquivalence := by
  have e : ∀ b c : ℤ, c + b = 0 → Nonempty ((𝟙_ C)⟦b⟧ ⊗ (𝟙_ C)⟦c⟧ ≅ 𝟙_ C) := fun b c h =>
    ⟨shiftUnitMul b c ≪≫ eqToIso (by rw [h]) ≪≫ (shiftFunctorZero C ℤ).app _⟩
  exact tensorRight_isEquivalence_of_inverse (e (-a) a (add_neg_cancel a)).some
    (e a (-a) (neg_add_cancel a)).some

/-- The double suspension of the unit is even. -/
theorem braiding_shift_two_self [SymmetricCategory C] :
    (β_ ((𝟙_ C)⟦(2 : ℤ)⟧) ((𝟙_ C)⟦(2 : ℤ)⟧)).hom = 𝟙 _ := by
  let j : (𝟙_ C)⟦(1 : ℤ)⟧ ⊗ (𝟙_ C)⟦(1 : ℤ)⟧ ≅ (𝟙_ C)⟦(2 : ℤ)⟧ :=
    shiftUnitMul 1 1 ≪≫ eqToIso (by norm_num)
  have := isEquivalence_tensorRight_shift_unit (C := C) 1
  have : (tensorRight ((𝟙_ C)⟦(1 : ℤ)⟧ ⊗ (𝟙_ C)⟦(1 : ℤ)⟧)).IsEquivalence :=
    have := isEquivalence_tensorRight_shift_unit (C := C) 2
    Functor.isEquivalence_of_iso ((curriedTensor C).flip.mapIso j.symm)
  exact MulFamily.braiding_self_eq_id_of_iso j.symm (braiding_tensorSquare_self _)

/-- The powers of an object isomorphic to the double suspension of the unit. -/
def rightPowerShift {T : C} (i : T ≅ (𝟙_ C)⟦(2 : ℤ)⟧) :
    ∀ n : ℕ, rightPower T n ≅ (𝟙_ C)⟦(2 * n : ℤ)⟧
  | 0 => ((shiftFunctorZero' C ((2 * (0 : ℕ) : ℤ)) (by norm_num)).app _).symm
  | n + 1 => (rightPowerShift i n ⊗ᵢ i) ≪≫ shiftUnitMul _ _ ≪≫
      eqToIso (by rw [Nat.cast_succ]; congr 2; ring)

omit [HasShift C ℤ] [∀ X : C, (tensorRight X).CommShift ℤ] in
/-- A natural number invertible on the unit cancels on the maps out of it. -/
theorem eq_zero_of_nsmul_eq_zero [Preadditive C] {N : ℕ} [IsIso (N • 𝟙 (𝟙_ C))] {X : C}
    (x : 𝟙_ C ⟶ X) (h : N • x = 0) : x = 0 :=
  (cancel_epi (N • 𝟙 (𝟙_ C))).1 (by rw [Preadditive.nsmul_comp, Category.id_comp, h, comp_zero])

omit [HasShift C ℤ] [∀ X : C, (tensorRight X).CommShift ℤ] in
/-- An endomorphism of the unit passes a morphism out of it as one of the target. -/
theorem comp_eq_comp_unitAction {X : C} (c : 𝟙_ C ≅ 𝟙_ C) (x : 𝟙_ C ⟶ X) :
    c.hom ≫ x = x ≫ ((λ_ X).symm ≪≫ whiskerRightIso c X ≪≫ λ_ X).hom := by
  have h : c.hom = (λ_ (𝟙_ C)).inv ≫ c.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    simp [unitors_equal, unitors_inv_equal]
  conv_lhs => rw [h]
  simp only [Category.assoc, ← leftUnitor_naturality, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

end Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [HasShift C ℤ]
  [∀ X : C, (tensorRight X).CommShift ℤ]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
  [SymmetricCategory D] [HasShift D ℤ] [∀ X : D, (tensorRight X).CommShift ℤ]
  (F F₁ F₂ : C ⥤ D) [F.Monoidal] [F₁.Monoidal] [F₂.Monoidal]
  [F.Additive] [F₁.Additive] [F₂.Additive]

/-- **An additive class of degree two is zero.** -/
theorem eq_zero_of_additive_class_shift {L : C} (i : L ≅ (𝟙_ C)⟦(2 : ℤ)⟧) {L' : D}
    (i' : L' ≅ (𝟙_ D)⟦(2 : ℤ)⟧) (e : 𝟙_ C ⟶ L)
    (ι : 𝟙_ D ≅ F.obj (𝟙_ C)) (ι₁ : 𝟙_ D ≅ F₁.obj (𝟙_ C)) (ι₂ : 𝟙_ D ≅ F₂.obj (𝟙_ C))
    (σ : F.obj L ≅ L') (σ₁ : F₁.obj L ≅ L') (σ₂ : F₂.obj L ≅ L')
    (hadd : ι.hom ≫ F.map e ≫ σ.hom =
      ι₁.hom ≫ F₁.map e ≫ σ₁.hom + ι₂.hom ≫ F₂.map e ≫ σ₂.hom)
    (hN : ∀ N : ℕ, N ≠ 0 → IsIso (N • 𝟙 (𝟙_ D)))
    (hnil : ∃ n : ℕ, Subsingleton (𝟙_ C ⟶ (𝟙_ C)⟦(2 * n : ℤ)⟧))
    (hdet : ∀ (n : ℕ) (x : 𝟙_ C ⟶ (𝟙_ C)⟦(2 * n : ℤ)⟧), x ≠ 0 →
      ∀ (τ : F₁.obj ((𝟙_ C)⟦(2 * n : ℤ)⟧) ≅ F₂.obj ((𝟙_ C)⟦(2 * n : ℤ)⟧)) (Y : C)
        (g : (𝟙_ C)⟦(2 * n : ℤ)⟧ ⟶ Y), F₁.map x ≫ τ.hom ≫ F₂.map g = 0 → g = 0) :
    e = 0 := by
  let act : ∀ {G : C ⥤ D} [G.Monoidal] (_ : 𝟙_ D ≅ G.obj (𝟙_ C)) (_ : G.obj L ≅ L'),
      G.obj L ≅ L' := fun {G} _ j s =>
    let c := j ≪≫ (Functor.Monoidal.εIso G).symm
    s ≪≫ (λ_ L').symm ≪≫ whiskerRightIso c L' ≪≫ λ_ L'
  have hact : ∀ {G : C ⥤ D} [G.Monoidal] (j : 𝟙_ D ≅ G.obj (𝟙_ C)) (s : G.obj L ≅ L'),
      j.hom ≫ G.map e ≫ s.hom = ε G ≫ G.map e ≫ (act j s).hom := fun {G} _ j s => by
    have h := comp_eq_comp_unitAction (j ≪≫ (Functor.Monoidal.εIso G).symm)
      (ε G ≫ G.map e ≫ s.hom)
    simpa [act] using h
  rw [hact ι σ, hact ι₁ σ₁, hact ι₂ σ₂] at hadd
  have : (tensorLeft L).Faithful := by
    have := isEquivalence_tensorRight_shift_unit (C := C) 2
    exact Functor.Faithful.of_iso
      (((curriedTensor C).flip.mapIso i.symm) ≪≫ (BraidedCategory.tensorLeftIsoTensorRight L).symm)
  refine eq_zero_of_primitive_of_nilpotent F F₁ F₂ e (act ι σ) (act ι₁ σ₁) (act ι₂ σ₂) hadd
    (MulFamily.braiding_self_eq_id_of_iso i' braiding_shift_two_self) (fun _ N x h0 h => ?_) ?_
    fun m τ Y g hne h => ?_
  · have := hN N h0
    exact eq_zero_of_nsmul_eq_zero x h
  · obtain ⟨n, hn⟩ := hnil
    exact ⟨n, (cancel_mono (rightPowerShift i n).hom).1 (Subsingleton.elim _ _)⟩
  · let r := rightPowerShift i m
    have hg : r.inv ≫ g = 0 := hdet m (classPower e m ≫ r.hom)
      (fun hx => hne ((cancel_mono r.hom).1 (hx.trans zero_comp.symm)))
      (F₁.mapIso r.symm ≪≫ τ ≪≫ F₂.mapIso r) Y (r.inv ≫ g) (by
        simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
          ← F₁.map_comp_assoc, ← F₂.map_comp, Iso.hom_inv_id, Category.comp_id,
          Iso.hom_inv_id_assoc] using h)
    exact (cancel_epi r.inv).1 (hg.trans comp_zero.symm)

end LanglandsSpectral
