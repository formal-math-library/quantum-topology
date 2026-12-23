import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.TensorCat.FreeMod.Monoidal
import Canon.Lemmas.TensorCat.FusionSubcategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Characters of commutative algebras in a super-like category

Let `D` be a semisimple braided category over an algebraically closed field whose simple objects
are the unit object and objects with self-braiding `-1`, as in super vector spaces.  A commutative
algebra of `D` that is not zero has a morphism of algebras to the unit object.

* `exists_hom_of_linear`: a linear functional on `Hom(S, X)`, for a simple object `S`, is given by
  a morphism `X ⟶ S`.
* `exists_unit_character`: the algebra `Hom(𝟙, R)` of a commutative algebra `R` has a character.
* `mul_comp_of_even`: a morphism `R ⟶ 𝟙` that gives a character of `Hom(𝟙, R)` is a character.
* `exists_character`: there is one.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonObj

namespace FurtherProofs.MultifusionClassification

section Functional

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D] [IsSemisimple D]

/-- In a semisimple category a linear functional on the morphisms from a simple object `S` to `X`
is the composition with a morphism `X ⟶ S`. -/
theorem exists_hom_of_linear (S X : D) [Simple S] (c : (S ⟶ X) →ₗ[k] k) :
    ∃ χ : X ⟶ S, ∀ a : S ⟶ X, a ≫ χ = c a • 𝟙 S := by
  classical
  have : HasKernels D := IsLocallyFinite.hasKernels k D
  obtain ⟨m, s, ι, p, hsum⟩ := exists_simpleClass_decomposition k X
  have h : ∀ i, ∃ χ : (s i).out ⟶ S, ∀ a : S ⟶ (s i).out, a ≫ χ = c (a ≫ ι i) • 𝟙 S := by
    intro i
    by_cases hi : Nonempty ((s i).out ≅ S)
    · obtain ⟨φ⟩ := hi
      refine ⟨c (φ.inv ≫ ι i) • φ.hom, fun a => ?_⟩
      obtain ⟨r, hr⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k S ‹_› (a ≫ φ.hom)
      have ha : a = r • φ.inv := by
        rw [← cancel_mono φ.hom, hr, Linear.smul_comp, φ.inv_hom_id]
      rw [ha, Linear.smul_comp, Linear.comp_smul, φ.inv_hom_id, Linear.smul_comp, map_smul,
        smul_eq_mul, smul_smul]
    · refine ⟨0, fun a => ?_⟩
      have : a = 0 := by
        by_contra ha
        have : Simple (s i).out := inferInstance
        have : IsIso a := isIso_of_hom_simple ha
        exact hi ⟨(asIso a).symm⟩
      rw [this, comp_zero, zero_comp, map_zero, zero_smul]
  choose χ hχ using h
  refine ⟨∑ i, p i ≫ χ i, fun a => ?_⟩
  have ha : ∑ i, (a ≫ p i) ≫ ι i = a := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, hsum, Category.comp_id]
  conv_rhs => rw [← ha, map_sum, Finset.sum_smul]
  rw [Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, hχ i]

end Functional

section Unit

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
  [MonoidalLinear k D] [∀ X Y : D, Module.Finite k (X ⟶ Y)]

/-- The commutative algebra of morphisms from the unit object to a commutative algebra that is not
zero has a character. -/
theorem exists_unit_character (R : D) [MonObj R] [IsCommMonObj R] (hR : η[R] ≠ 0) :
    ∃ c : (𝟙_ D ⟶ R) →ₗ[k] k, c η[R] = 1 ∧
      ∀ a b : 𝟙_ D ⟶ R, c ((λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b) ≫ μ[R]) = c a * c b := by
  let _ : CommRing (End (𝟙_ (FreeMod R))) :=
    { (inferInstance : Ring (End (𝟙_ (FreeMod R)))) with mul_comm := fun f g => unit_end_comm g f }
  let j : (𝟙_ D ⟶ R) ≃ₗ[k] End (𝟙_ (FreeMod R)) :=
    { toFun := fun a => ⟨a ≫ (λ_ R).inv⟩
      map_add' := fun a b => FreeMod.hom_ext (Preadditive.add_comp _ _ _ a b _)
      map_smul' := fun r a => FreeMod.hom_ext (Linear.smul_comp _ _ _ r a _)
      invFun := fun f => f.hom ≫ (λ_ R).hom
      left_inv := fun a => by simp
      right_inv := fun f => FreeMod.hom_ext (by simp) }
  have hone : j η[R] = 1 := FreeMod.hom_ext (by
    change η[R] ≫ (λ_ R).inv = (ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ η[R]
    monoidal)
  have hmul : ∀ a b : 𝟙_ D ⟶ R, j ((λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b) ≫ μ[R]) = j a * j b :=
    fun a b => FreeMod.hom_ext (by
      change ((λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b) ≫ μ[R]) ≫ (λ_ R).inv =
        (b ≫ (λ_ R).inv) ≫ (a ≫ (λ_ R).inv) ▷ R ≫ (α_ (𝟙_ D) R R).hom ≫ 𝟙_ D ◁ μ[R]
      rw [MonoidalCategory.tensorHom_def']
      monoidal)
  have : Nontrivial (End (𝟙_ (FreeMod R))) := ⟨⟨1, 0, fun h => hR (j.injective
    (hone.trans (h.trans (map_zero j).symm)))⟩⟩
  have : Module.Finite k (End (𝟙_ (FreeMod R))) := Module.Finite.equiv j
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (End (𝟙_ (FreeMod R)))
  let _ : Field (End (𝟙_ (FreeMod R)) ⧸ m) := Ideal.Quotient.field m
  have hb : Function.Bijective (algebraMap k (End (𝟙_ (FreeMod R)) ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let c : End (𝟙_ (FreeMod R)) →ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) hb).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  refine ⟨c.toLinearMap.comp j.toLinearMap, ?_, fun a b => ?_⟩
  · exact (congrArg c hone).trans (map_one c)
  · exact (congrArg c (hmul a b)).trans (map_mul c _ _)

end Unit

section Character

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
  [MonoidalLinear k D] [IsLocallyFinite k D] [IsSemisimple D] [Simple (𝟙_ D)]

omit [IsAlgClosed k] [MonoidalPreadditive D] [MonoidalLinear k D] [IsLocallyFinite k D]
  [IsSemisimple D] [Simple (𝟙_ D)] in
/-- The square of a morphism `S ⟶ R` to a commutative algebra vanishes when the self-braiding of
`S` is `-1`. -/
theorem tensorHom_self_comp_mul (h2 : (2 : k) ≠ 0) {S R : D} [MonObj R] [IsCommMonObj R]
    (hS : (β_ S S).hom = -𝟙 (S ⊗ S)) (x : S ⟶ R) : (x ⊗ₘ x) ≫ μ[R] = 0 := by
  have h : (x ⊗ₘ x) ≫ μ[R] = -((x ⊗ₘ x) ≫ μ[R]) := by
    conv_lhs => rw [← IsCommMonObj.mul_comm R, BraidedCategory.braiding_naturality_assoc, hS]
    simp
  have h' : (2 : k) • ((x ⊗ₘ x) ≫ μ[R]) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  exact (smul_eq_zero.1 h').resolve_left h2

omit [IsAlgClosed k] [Linear k D] [MonoidalLinear k D] [IsLocallyFinite k D] [IsSemisimple D]
  [Simple (𝟙_ D)] in
/-- The square of a product of two morphisms to a commutative algebra vanishes when one of their
squares does. -/
theorem tensorHom_mul_self_comp_mul {S T R : D} [MonObj R] [IsCommMonObj R] (x : S ⟶ R)
    (y : T ⟶ R) (h : (x ⊗ₘ x) ≫ μ[R] = 0 ∨ (y ⊗ₘ y) ≫ μ[R] = 0) :
    (((x ⊗ₘ y) ≫ μ[R]) ⊗ₘ ((x ⊗ₘ y) ≫ μ[R])) ≫ μ[R] = 0 := by
  have h' : ((x ⊗ₘ x) ≫ μ[R]) ⊗ₘ ((y ⊗ₘ y) ≫ μ[R]) = 0 := by
    rcases h with h | h
    · rw [h, MonoidalPreadditive.zero_tensor]
    · rw [h, MonoidalPreadditive.tensor_zero]
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← MonObj.mul_mul_mul_comm R,
    tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, h', zero_comp, comp_zero]

omit [IsAlgClosed k] in
/-- **Characters of the even part extend.** Let the simple objects of a semisimple braided category
be the unit object and objects with self-braiding `-1`.  A morphism from a commutative algebra to
the unit object is multiplicative if it is so on the morphisms from the unit object. -/
theorem mul_comp_of_even (h2 : (2 : k) ≠ 0)
    (hD : ∀ (S : D) [Simple S], Nonempty (S ≅ 𝟙_ D) ∨ (β_ S S).hom = -𝟙 (S ⊗ S))
    {R : D} [MonObj R] [IsCommMonObj R] {c : (𝟙_ D ⟶ R) →ₗ[k] k}
    (hcm : ∀ a b : 𝟙_ D ⟶ R, c ((λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b) ≫ μ[R]) = c a * c b) {χ : R ⟶ 𝟙_ D}
    (hχ : ∀ a : 𝟙_ D ⟶ R, a ≫ χ = c a • 𝟙 (𝟙_ D)) :
    μ[R] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom := by
  have : HasKernels D := IsLocallyFinite.hasKernels k D
  -- a morphism from a tensor product with vanishing square is killed by `χ`
  have hz : ∀ {W : D} (z : W ⟶ R), (z ⊗ₘ z) ≫ μ[R] = 0 → z ≫ χ = 0 := by
    intro W z hzz
    by_contra hne
    obtain ⟨m, s, ι, p, hsum⟩ := exists_simpleClass_decomposition k W
    obtain ⟨i, hi⟩ : ∃ i, ι i ≫ z ≫ χ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [← Category.id_comp (z ≫ χ), ← hsum, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hall i, comp_zero]
    have : IsIso (ι i ≫ z ≫ χ) := isIso_of_hom_simple hi
    let a : 𝟙_ D ⟶ R := inv (ι i ≫ z ≫ χ) ≫ ι i ≫ z
    have ha : c a • 𝟙 (𝟙_ D) = 𝟙 (𝟙_ D) := by
      rw [← hχ a]
      simp [a]
    have haa : (a ⊗ₘ a) ≫ μ[R] = 0 := by
      have : a = (inv (ι i ≫ z ≫ χ) ≫ ι i) ≫ z := (Category.assoc _ _ _).symm
      rw [this, ← tensorHom_comp_tensorHom, Category.assoc, hzz, comp_zero]
    have h0 := hcm a a
    rw [haa, comp_zero, map_zero] at h0
    have h1 : c a = 0 := by simpa using h0.symm
    rw [h1, zero_smul] at ha
    exact id_nonzero _ ha.symm
  -- the products of morphisms from simple objects
  have key : ∀ (S T : D) [Simple S] [Simple T] (x : S ⟶ R) (y : T ⟶ R),
      (x ⊗ₘ y) ≫ μ[R] ≫ χ = (x ⊗ₘ y) ≫ (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom := by
    intro S T _ _ x y
    by_cases h : Nonempty (S ≅ 𝟙_ D) ∧ Nonempty (T ≅ 𝟙_ D)
    · obtain ⟨⟨φ⟩, ⟨ψ⟩⟩ := h
      have h1 := hχ ((λ_ (𝟙_ D)).inv ≫ ((φ.inv ≫ x) ⊗ₘ (ψ.inv ≫ y)) ≫ μ[R])
      rw [hcm] at h1
      rw [← cancel_epi (φ.inv ⊗ₘ ψ.inv), ← cancel_epi (λ_ (𝟙_ D)).inv,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, hχ, hχ]
      simp only [Category.assoc] at h1
      rw [h1, MonoidalCategory.tensorHom_def]
      simp [mul_smul, smul_comm (c (φ.inv ≫ x))]
    · have hS : ∀ (S : D) [Simple S], ¬ Nonempty (S ≅ 𝟙_ D) → ∀ x : S ⟶ R,
          (x ⊗ₘ x) ≫ μ[R] = 0 := fun S _ hS x =>
        tensorHom_self_comp_mul k h2 ((hD S).resolve_left hS) x
      have hxy : (x ⊗ₘ x) ≫ μ[R] = 0 ∨ (y ⊗ₘ y) ≫ μ[R] = 0 := by
        rcases not_and_or.1 h with h | h
        · exact Or.inl (hS S h x)
        · exact Or.inr (hS T h y)
      have h0 : (x ≫ χ) ⊗ₘ (y ≫ χ) = 0 := by
        rcases hxy with h | h
        · rw [hz x h, MonoidalPreadditive.zero_tensor]
        · rw [hz y h, MonoidalPreadditive.tensor_zero]
      rw [← Category.assoc, hz _ (tensorHom_mul_self_comp_mul x y hxy),
        tensorHom_comp_tensorHom_assoc, h0, zero_comp]
  obtain ⟨m, s, ι, p, hsum⟩ := exists_simpleClass_decomposition k R
  have hext : ∀ g : R ⊗ R ⟶ 𝟙_ D, g = ∑ i, ∑ j, (p i ⊗ₘ p j) ≫ (ι i ⊗ₘ ι j) ≫ g := fun g => by
    simp only [tensorHom_comp_tensorHom_assoc]
    conv_lhs => rw [← Category.id_comp g, ← id_tensorHom_id, ← hsum]
    simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
    exact Finset.sum_comm
  rw [hext (μ[R] ≫ χ), hext ((χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [key]

/-- **Characters in a super-like category.** Let the simple objects of a semisimple braided category
be the unit object and objects with self-braiding `-1`. A commutative algebra that is not zero has a
morphism of algebras to the unit object. -/
theorem exists_character (h2 : (2 : k) ≠ 0)
    (hD : ∀ (S : D) [Simple S], Nonempty (S ≅ 𝟙_ D) ∨ (β_ S S).hom = -𝟙 (S ⊗ S))
    (R : D) [MonObj R] [IsCommMonObj R] (hR : η[R] ≠ 0) :
    ∃ χ : R ⟶ 𝟙_ D, η[R] ≫ χ = 𝟙 (𝟙_ D) ∧ μ[R] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom := by
  have : ∀ X Y : D, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨c, hc₁, hcm⟩ := exists_unit_character k R hR
  obtain ⟨χ, hχ⟩ := exists_hom_of_linear k (𝟙_ D) R c
  exact ⟨χ, by rw [hχ, hc₁, one_smul], mul_comp_of_even k h2 hD hcm hχ⟩

end Character

end FurtherProofs.MultifusionClassification
