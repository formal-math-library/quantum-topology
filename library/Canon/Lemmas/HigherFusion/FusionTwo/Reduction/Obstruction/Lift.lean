/-
Lifting homomorphisms into categorical groups along finite covers.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.CocycleKilling

/-!
# The third obstruction dies on a finite cover

In a categorical group whose unit has finitely many automorphisms, a family of objects that
multiplies like a finite group becomes the family of values of a monoidal functor after pulling it
back along a surjection from a finite group.

* `HigherFusion.Reduction.exists_surjective_monoidalFunctor`: the lift.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.IsCategoricalGroup

noncomputable section

namespace HigherFusion.Reduction

attribute [local instance] commGroupAutUnit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [IsCategoricalGroup C]
  {G : Type} [Group G] {x : G → C} (φ : ∀ g h, x g ⊗ x h ≅ x (g * h))

/-- A family pulled back along a homomorphism. -/
def pullFamily {K : Type} [Group K] (π : K →* G) (a b : K) :
    x (π a) ⊗ x (π b) ≅ x (π (a * b)) :=
  φ (π a) (π b) ≪≫ eqToIso (congrArg x (map_mul π a b).symm)

omit [IsCategoricalGroup C] in
/-- The comparisons of a pulled back family are those of the family. -/
theorem compTo_pullFamily {K : Type} [Group K] (π : K →* G) {a b m : K} (p : a * b = m) :
    compTo (pullFamily φ π) p = compTo φ ((map_mul π a b).symm.trans (congrArg π p)) := by
  subst p
  simp [compTo, pullFamily]

/-- The discrepancy of a pulled back family is the discrepancy pulled back. -/
theorem discrepancy_pullFamily {K : Type} [Group K] (π : K →* G) (a b c : K) :
    discrepancy (pullFamily φ π) a b c = discrepancy φ (π a) (π b) (π c) := by
  refine discrepancy_eq (pullFamily φ π) (rfl : a * b = a * b) (rfl : b * c = b * c)
    (rfl : a * b * c = a * b * c) (mul_assoc a b c).symm ?_
  simp only [compTo_pullFamily]
  exact discrepancy_spec φ _ _ _ _

variable [Finite (Aut (𝟙_ C))] [Finite G]

include φ in
/-- **A homomorphism into a categorical group with finite fundamental group lifts on a finite
cover.** -/
theorem exists_surjective_monoidalFunctor :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (π : K →* G), Function.Surjective π ∧
      ∃ F : MonoidalFunctor (Discrete K) C, ∀ a, Nonempty (F.obj ⟨a⟩ ≅ x (π a)) := by
  let e : Shrink.{0} (Additive (Aut (𝟙_ C))) ≃+ Additive (Aut (𝟙_ C)) := Shrink.addEquiv
  let Y : Rep ℤ G := Rep.of (X := Shrink.{0} (Additive (Aut (𝟙_ C))))
    { toFun g := (e.symm.toAddMonoidHom.comp ((MonoidHom.toAdditive
        (conj (x g)).toMonoidHom).comp e.toAddMonoidHom)).toIntLinearMap
      map_one' := by
        refine LinearMap.ext fun a ↦ ?_
        simp [conj_one φ]
      map_mul' g h := by
        refine LinearMap.ext fun a ↦ ?_
        simp [conj_mul φ g h] }
  have : Finite Y := Finite.of_equiv (Additive (Aut (𝟙_ C))) e.symm.toEquiv
  have hρ : ∀ g a, e (Y.ρ g a) = Additive.ofMul (conj (x g) (e a).toMul) := fun g a ↦
    e.apply_symm_apply _
  let c : (Fin 3 → G) → Y := fun g ↦ e.symm (Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2)))
  have hc : inhomogeneousCochains.d Y 3 c = 0 := by
    funext g
    apply e.injective
    have h := congrArg Additive.ofMul (discrepancy_cocycle φ (g 0) (g 1) (g 2) (g 3))
    simp only [ofMul_mul] at h
    have c₀ : Fin.contractNth 0 (· * ·) g = ![g 0 * g 1, g 2, g 3] := by
      funext i; fin_cases i <;> rfl
    have c₁ : Fin.contractNth 1 (· * ·) g = ![g 0, g 1 * g 2, g 3] := by
      funext i; fin_cases i <;> rfl
    have c₂ : Fin.contractNth 2 (· * ·) g = ![g 0, g 1, g 2 * g 3] := by
      funext i; fin_cases i <;> rfl
    have c₃ : Fin.contractNth 3 (· * ·) g = ![g 0, g 1, g 2] := by
      funext i; fin_cases i <;> rfl
    have cs : (fun i : Fin 3 ↦ g i.succ) = ![g 1, g 2, g 3] := by
      funext i; fin_cases i <;> rfl
    rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four, cs, c₀, c₁, c₂, c₃]
    simp only [map_add, map_zsmul, hρ, c, AddEquiv.apply_symm_apply, toMul_ofMul,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl]
    refine Eq.trans ?_ (map_zero e).symm
    rw [← sub_eq_zero] at h
    rw [← neg_eq_zero, ← h]
    abel_nf
  obtain ⟨K, _, _, π, hπ, b, hb⟩ := exists_surjective_comp_eq_d Y c hc
  refine ⟨K, inferInstance, inferInstance, π, hπ,
    (exists_monoidalFunctor_iff (pullFamily φ π)).2
      ⟨fun p ↦ (e (b ![p.1, p.2])).toMul, fun a a' a'' ↦ ?_⟩⟩
  rw [discrepancy_pullFamily]
  have h := congrArg e (congrFun hb ![a, a', a''])
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three] at h
  have c₀ : Fin.contractNth 0 (· * ·) ![a, a', a''] = ![a * a', a''] := by
    funext i; fin_cases i <;> rfl
  have c₁ : Fin.contractNth 1 (· * ·) ![a, a', a''] = ![a, a' * a''] := by
    funext i; fin_cases i <;> rfl
  have c₂ : Fin.contractNth 2 (· * ·) ![a, a', a''] = ![a, a'] := by
    funext i; fin_cases i <;> rfl
  have e₀ : (fun i : Fin 2 ↦ ![a, a', a''] i.succ) = ![a', a''] := by
    funext i; fin_cases i <;> rfl
  rw [e₀, c₀, c₁, c₂] at h
  simp only [map_add, map_zsmul, c, AddEquiv.apply_symm_apply, Function.comp_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val] at h
  rw [show e ((Rep.res π Y).ρ _ _) = _ from hρ _ _] at h
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_toMul]
  exact (h.symm.trans (by abel_nf))

end HigherFusion.Reduction

end
