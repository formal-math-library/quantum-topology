import Canon.LambdaLattice.Associated
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# The λ-lattice of an object of a module category: first properties

The equations that unfold the alternating products of `Canon/LambdaLattice/Associated.lean`,
and first consequences of `LambdaLattice.IsAssociated L X conj rbar r`: the endomorphisms of
the unit object of `C` are scalars, the object `X` is not zero, and a module endomorphism of
the identity functor of `M` is a scalar at `X`. The last three are forced by the laws of a
λ-lattice (`A i i = ℂ`, `tr 1 = 1`); for a unitary fusion category `C` and an indecomposable
module category `M` they are the simplicity of the unit object and the indecomposability of
`M`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Tower

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] (X : M) (conj : M ⥤ C)

/-- The alternating products of `j + 2` and of `j` factors lie on the same side. -/
theorem altSide_add_two (j : ℕ) : altSide (j + 2) = altSide j :=
  rfl

/-- The first factor of the alternating product is the functor `c ↦ c ⊙ₗ X`. -/
theorem altFactor_zero : altFactor C X conj 0 = actionRight C X :=
  rfl

/-- The second factor of the alternating product is the functor `conj`. -/
theorem altFactor_one : altFactor C X conj 1 = conj :=
  rfl

/-- The factors of the alternating product repeat with period `2`. -/
theorem altFactor_add_two (n : ℕ) : altFactor C X conj (n + 2) = altFactor C X conj n :=
  rfl

variable [conj.LeftLinear C]

/-- The module structure of the first factor of the alternating product is the associator of the
action. -/
theorem altFactorDelta_zero (c y : C) : altFactorDelta C X conj 0 c y = (αₗ c y X).hom :=
  rfl

/-- The module structure of the second factor of the alternating product is that of the module
functor `conj`. -/
theorem altFactorDelta_one (c : C) (y : M) : altFactorDelta C X conj 1 c y = δₗ conj c y :=
  rfl

/-- The module structures of the factors of the alternating product repeat with period `2`. -/
theorem altFactorDelta_add_two (n : ℕ) (c : C) (y : Side C M (altSide n)) :
    altFactorDelta C X conj (n + 2) c y = altFactorDelta C X conj n c y :=
  rfl

omit [conj.LeftLinear C] in
/-- The alternating product with no factor is the unit object of `C`. -/
theorem altObj_zero : altObj C X conj 0 = 𝟙_ C :=
  rfl

omit [conj.LeftLinear C] in
/-- The alternating product of `j + 1` factors is the value of the factor in position `j + 1` at the
alternating product of `j` factors. -/
theorem altObj_succ (j : ℕ) :
    altObj C X conj (j + 1) = (altFactor C X conj j).obj (altObj C X conj j) :=
  rfl

omit [conj.LeftLinear C] in
/-- The alternating product with one factor is `𝟙_ C ⊙ₗ X`. -/
theorem altObj_one : altObj C X conj 1 = 𝟙_ C ⊙ₗ X :=
  rfl

omit [conj.LeftLinear C] in
/-- The alternating product of no factors, as a functor, is the identity functor. -/
theorem altTail_zero (i : ℕ) : altTail C X conj i 0 = 𝟭 _ :=
  rfl

omit [conj.LeftLinear C] in
/-- The alternating product of the factors in positions `i + 1, …, i + n + 1`, as a functor, is that
of the factors in positions `i + 1, …, i + n` followed by the factor in position `i + n + 1`. -/
theorem altTail_succ (i n : ℕ) :
    altTail C X conj i (n + 1) = altTail C X conj i n ⋙ altFactor C X conj (i + n) :=
  rfl

/-- The module structure of the alternating product of no factors is the identity. -/
theorem altTailDelta_zero (i : ℕ) (c : C) (y : Side C M (altSide i)) :
    altTailDelta C X conj i 0 c y = 𝟙 _ :=
  rfl

/-- The module structure of the alternating product of `n + 1` factors is the image under the last
factor of the module structure of the product of the first `n`, followed by the module structure of
the last factor. -/
theorem altTailDelta_succ (i n : ℕ) (c : C) (y : Side C M (altSide i)) :
    altTailDelta C X conj i (n + 1) c y =
      (altFactor C X conj (i + n)).map (altTailDelta C X conj i n c y) ≫
        altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj y) :=
  rfl

omit [conj.LeftLinear C] in
/-- For no further factors, the isomorphism `altTailIso` is the identity isomorphism. -/
theorem altTailIso_zero (i : ℕ) : altTailIso C X conj i 0 = Iso.refl _ :=
  rfl

omit [conj.LeftLinear C] in
/-- The isomorphism `altTailIso` for `n + 1` further factors is the image of the isomorphism for `n`
further factors under the factor in position `i + n + 1`. -/
theorem altTailIso_succ (i n : ℕ) :
    altTailIso C X conj i (n + 1) =
      (altFactor C X conj (i + n)).mapIso (altTailIso C X conj i n) :=
  rfl

variable {C X conj}

/-- An endomorphism of the alternating product of `i + n` factors lies in `altTailEnd C X conj i n`
exactly when it is, through `altTailIso`, the value at the product of the first `i` factors of a
natural endomorphism of the product of the last `n` factors commuting with its module structure. -/
theorem mem_altTailEnd_iff {i n : ℕ} {g : End (altObj C X conj (i + n))} :
    g ∈ altTailEnd C X conj i n ↔ ∃ η : altTail C X conj i n ⟶ altTail C X conj i n,
      (∀ (c : C) (y : Side C M (altSide i)), altTailDelta C X conj i n c y ≫ c ⊴ₗ η.app y =
        η.app (c ⊙ₗ y) ≫ altTailDelta C X conj i n c y) ∧
      g = (altTailIso C X conj i n).inv ≫ η.app (altObj C X conj i) ≫
        (altTailIso C X conj i n).hom :=
  Iff.rfl

variable (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj) (r : 𝟭 M ⟶ conj ⋙ actionRight C X)

omit [conj.LeftLinear C] in
/-- The solution of the conjugate equations for the factors in positions `1` and `2` is `rbar`. -/
theorem altCup_zero : altCup rbar r 0 = rbar :=
  rfl

omit [conj.LeftLinear C] in
/-- The solution of the conjugate equations for the factors in positions `2` and `3` is `r`. -/
theorem altCup_one : altCup rbar r 1 = r :=
  rfl

omit [conj.LeftLinear C] in
/-- The solutions of the conjugate equations for the pairs of neighbouring factors repeat with
period `2`. -/
theorem altCup_add_two (n : ℕ) : altCup rbar r (n + 2) = altCup rbar r n :=
  rfl

end Tower

section Trace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]
  (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj) (r : 𝟭 M ⟶ conj ⋙ actionRight C X)

omit [conj.LeftLinear C] in
/-- The categorical trace of an endomorphism of the alternating product with no factor is the
endomorphism itself. -/
theorem altTrace_zero (f : End (altObj C X conj 0)) : altTrace rbar r 0 f = f :=
  rfl

omit [conj.LeftLinear C] in
/-- The categorical trace of an endomorphism of the alternating product of `j + 1` factors is the
categorical trace of its partial trace over the last factor. -/
theorem altTrace_succ (j : ℕ) (f : End (altObj C X conj (j + 1))) :
    altTrace rbar r (j + 1) f = altTrace rbar r j (altPartialTrace rbar r j f) :=
  rfl

end Trace

end TensorCat

namespace LambdaLattice

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

/-- The dual and the solution of an associated λ-lattice form a standard solution whose
dimension is the modulus of the lattice. -/
theorem IsAssociated.isStandardSolution (h : L.IsAssociated X conj rbar r) :
    IsStandardSolution C X conj rbar r L.modulus :=
  h.1

/-- The union of a λ-lattice is not the zero ring. -/
theorem one_ne_zero_of_lambdaLattice (L : LambdaLattice 𝔄) : (1 : 𝔄) ≠ 0 := by
  intro h
  have h1 := L.tr_one
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The endomorphisms of the unit object of `C` are scalars when some λ-lattice is associated
with `(C, M, X)`: the trace of an endomorphism of `X^(0)` is that endomorphism. -/
theorem IsAssociated.exists_eq_smul_id (h : L.IsAssociated X conj rbar r) (f : End (𝟙_ C)) :
    ∃ t : ℂ, f = t • 𝟙 (𝟙_ C) := by
  obtain ⟨-, φ, -, -, -, -, htr, -⟩ := h
  exact ⟨_, htr 0 f⟩

/-- The identity of the unit object of `C` is not zero when some λ-lattice is associated with
`(C, M, X)`. -/
theorem IsAssociated.id_tensorUnit_ne_zero (h : L.IsAssociated X conj rbar r) : 𝟙 (𝟙_ C) ≠ 0 := by
  obtain ⟨-, φ, -, -, -, -, -, -⟩ := h
  intro h0
  have h1 : φ 0 1 = φ 0 0 := congrArg (φ 0) h0
  rw [map_one, map_zero] at h1
  exact one_ne_zero_of_lambdaLattice L h1

/-- The object `X` is not a zero object when some λ-lattice is associated with `(C, M, X)`. -/
theorem IsAssociated.not_isZero (h : L.IsAssociated X conj rbar r) : ¬ Limits.IsZero X := by
  obtain ⟨-, φ, -, -, -, -, -, -⟩ := h
  intro hX
  have hX' : Limits.IsZero (altObj C X conj 1) := hX.of_iso (λₗ X)
  have h0 : (1 : End (altObj C X conj 1)) = 0 := hX'.eq_of_src _ _
  have h1 : φ 1 1 = φ 1 0 := congrArg (φ 1) h0
  rw [map_one, map_zero] at h1
  exact one_ne_zero_of_lambdaLattice L h1

/-- A module endomorphism of the identity functor of `M` is a scalar at the object `𝟙 ⊙ X` when
some λ-lattice is associated with `(C, M, X)`: the algebra `A 1 1` of a λ-lattice consists of
the scalars. For an indecomposable module category every module endomorphism of the identity
functor is a scalar. -/
theorem IsAssociated.exists_app_eq_smul_id (h : L.IsAssociated X conj rbar r) (η : 𝟭 M ⟶ 𝟭 M)
    (hη : ∀ (c : C) (m : M), c ⊴ₗ η.app m = η.app (c ⊙ₗ m)) :
    ∃ t : ℂ, η.app (𝟙_ C ⊙ₗ X) = t • 𝟙 (𝟙_ C ⊙ₗ X) := by
  obtain ⟨-, φ, hinj, -, -, halg, -, -⟩ := h
  have hmem : η.app (𝟙_ C ⊙ₗ X) ∈ altTailEnd C X conj 1 0 := by
    refine ⟨η, fun c y => ?_, ?_⟩
    · change 𝟙 _ ≫ c ⊴ₗ η.app y = η.app (c ⊙ₗ y) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact hη c y
    · change η.app (𝟙_ C ⊙ₗ X) = 𝟙 _ ≫ η.app (𝟙_ C ⊙ₗ X) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  have h1 : φ 1 (η.app (𝟙_ C ⊙ₗ X)) ∈ (L.alg 1 (1 + 0) : Set 𝔄) := by
    rw [halg 1 0]
    exact ⟨_, hmem, rfl⟩
  have h2 : L.alg 1 (1 + 0) = ⊥ := L.alg_eq_bot 1 (1 + 0) le_rfl
  rw [h2] at h1
  obtain ⟨t, ht⟩ := StarSubalgebra.mem_bot.1 h1
  have e : φ 1 (t • (1 : End (altObj C X conj 1))) = algebraMap ℂ 𝔄 t := by
    rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  exact ⟨t, hinj 1 (ht.symm.trans e.symm)⟩

/-- The first scalar of an associated λ-lattice: `R̄† ∘ R̄` is the modulus. -/
theorem IsAssociated.cup_comp_dagger (h : L.IsAssociated X conj rbar r) (c : C) :
    rbar.app c ≫ dagger (rbar.app c) = (L.modulus : ℂ) • 𝟙 c :=
  h.1.2.2.2.2.2.2.1 c

/-- The second scalar of an associated λ-lattice: `R† ∘ R` is the modulus too, the solution
being balanced. -/
theorem IsAssociated.cap_comp_dagger (h : L.IsAssociated X conj rbar r) (m : M) :
    r.app m ≫ dagger (r.app m) = (L.modulus : ℂ) • 𝟙 m := by
  obtain ⟨t, ht, ht'⟩ := h.1.2.2.2.2.2.2.2 (𝟙 X)
  have h1 : rbar.app (𝟙_ C) ≫ dagger (rbar.app (𝟙_ C)) = t • 𝟙 (𝟙_ C) := by
    have h0 := ht (𝟙_ C)
    rw [actionHomRight_id] at h0
    erw [conj.map_id, Category.id_comp] at h0
    exact h0
  rw [h.cup_comp_dagger] at h1
  have h2 : ((L.modulus : ℂ) - t) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul, h1, sub_self]
  have h3 : (L.modulus : ℂ) = t :=
    sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h.id_tensorUnit_ne_zero)
  have h4 := ht' m
  rw [actionHomRight_id] at h4
  erw [Category.id_comp] at h4
  rw [← h3] at h4
  exact h4

/-- When the algebra `A 0 1` of an associated λ-lattice consists of the scalars, every
endomorphism of `X` is a scalar, at least after the action of the unit object: `A 0 1` is a copy
of the endomorphism algebra of `X^(1) = 𝟙 ⊙ X`. -/
theorem IsAssociated.exists_actionHomRight_eq_smul_id (h : L.IsAssociated X conj rbar r)
    (hL : L.alg 0 1 = ⊥) (f : X ⟶ X) : ∃ t : ℂ, 𝟙_ C ⊴ₗ f = t • 𝟙 (𝟙_ C ⊙ₗ X) := by
  obtain ⟨-, φ, hinj, -, -, halg, -, -⟩ := h
  have key (c y : C) : (αₗ c y X).hom ≫ c ⊴ₗ y ⊴ₗ f = (c ⊗ y) ⊴ₗ f ≫ (αₗ c y X).hom := by
    rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hmem : (𝟙_ C ⊴ₗ f : End (altObj C X conj (0 + 1))) ∈ altTailEnd C X conj 0 1 := by
    refine ⟨{ app := fun c => c ⊴ₗ f, naturality := fun c c' g => ?_ }, fun c y => ?_, ?_⟩
    · exact (action_exchange g f).symm
    · change ((actionRight C X).map (𝟙 _) ≫ (αₗ c y X).hom) ≫ c ⊴ₗ y ⊴ₗ f =
        (c ⊗ y) ⊴ₗ f ≫ (actionRight C X).map (𝟙 _) ≫ (αₗ c y X).hom
      rw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
      exact key c y
    · change 𝟙_ C ⊴ₗ f = (actionRight C X).map (𝟙 _) ≫ 𝟙_ C ⊴ₗ f ≫ (actionRight C X).map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp, Category.comp_id]
  have h1 : φ (0 + 1) (𝟙_ C ⊴ₗ f) ∈ (L.alg 0 (0 + 1) : Set 𝔄) := by
    rw [halg 0 1]
    exact ⟨_, hmem, rfl⟩
  rw [show L.alg 0 (0 + 1) = ⊥ from hL] at h1
  obtain ⟨t, ht⟩ := StarSubalgebra.mem_bot.1 h1
  have e : φ (0 + 1) (t • (1 : End (altObj C X conj (0 + 1)))) = algebraMap ℂ 𝔄 t := by
    rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  exact ⟨t, hinj (0 + 1) (ht.symm.trans e.symm)⟩

end LambdaLattice
