/-
The fusion theory of a unitary fusion category.
-/
import Canon.FusionTheory.Basic
import Canon.Lemmas.FusionTheory.UnitaryCoordinates.Splittings
import Canon.Lemmas.Semisimple.Fusion

/-!
# The fusion theory of a unitary fusion category

In orthonormal bases of splittings the associativity isomorphisms of a unitary fusion category have
unitary matrices, which satisfy the triangle and the pentagon equation: they form a fusion theory.

## Main definitions

* `FusionTheory.OrthonormalSplittings.fSymbol`: the matrices of the associativity isomorphisms.
* `FusionTheory.OrthonormalSplittings.theory`: the fusion theory.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace FusionTheory.OrthonormalSplittings

variable {M : Type w} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {S : M → C}

variable [Fintype M] (E : OrthonormalSplittings S) {a b c u : M}

/-- The matrix of the associativity isomorphism. -/
noncomputable def fSymbol (a b c u : M) (l : Σ p, Fin (E.dim a b p) × Fin (E.dim p c u))
    (r : Σ q, Fin (E.dim a q u) × Fin (E.dim b c q)) : ℂ :=
  daggerInner (E.leftTree l ≫ (α_ (S a) (S b) (S c)).hom) (E.rightTree r)

variable [IsFusion ℂ C] [IsUnitaryFusion C] [hsimple : ∀ a, Simple (S a)]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsUnitaryFusion C] in
/-- The scalar of a morphism that is the identity or zero. -/
theorem daggerInner_eq_ite {X Y : C} [Simple X] {f g : X ⟶ Y} {p : Prop} [Decidable p]
    (h : f ≫ dagger g = if p then 𝟙 X else 0) : daggerInner f g = if p then 1 else 0 := by
  rw [daggerInner, h]
  split_ifs
  · exact endScalar_id ℂ (id_nonzero X)
  · exact endScalar_zero ℂ X

variable (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b)
include hS

/-- The associativity isomorphism takes a left tree to a combination of right trees. -/
theorem leftTree_associator (l : Σ p, Fin (E.dim a b p) × Fin (E.dim p c u)) :
    E.leftTree l ≫ (α_ (S a) (S b) (S c)).hom = ∑ r, E.fSymbol a b c u l r • E.rightTree r :=
  (E.sum_daggerInner_smul_rightTree hS _).symm

/-- Its inverse takes a right tree to a combination of left trees. -/
theorem rightTree_associator_inv (r : Σ q, Fin (E.dim a q u) × Fin (E.dim b c q)) :
    E.rightTree r ≫ (α_ (S a) (S b) (S c)).inv =
      ∑ l, star (E.fSymbol a b c u l r) • E.leftTree l := by
  refine (E.sum_daggerInner_smul_leftTree hS _).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [daggerInner_comp_left, IsUnitaryFusion.dagger_associator_inv, ← conj_daggerInner]
  rfl

variable [DecidableEq M]

/-- The rows of the F-symbols are orthonormal. -/
theorem sum_fSymbol_mul_star (l l' : Σ p, Fin (E.dim a b p) × Fin (E.dim p c u)) :
    ∑ r, E.fSymbol a b c u l r * star (E.fSymbol a b c u l' r) = if l = l' then 1 else 0 := by
  rw [← daggerInner_eq_ite (E.leftTree_comp_dagger hS l l')]
  trans daggerInner (E.leftTree l ≫ (α_ (S a) (S b) (S c)).hom)
    (E.leftTree l' ≫ (α_ (S a) (S b) (S c)).hom)
  · rw [E.leftTree_associator hS l, daggerInner_sum_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [daggerInner_smul_left, ← conj_daggerInner]
    rfl
  · rw [daggerInner_comp_left, IsUnitaryFusion.dagger_associator, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- The columns of the F-symbols are orthonormal. -/
theorem sum_star_fSymbol_mul (r r' : Σ q, Fin (E.dim a q u) × Fin (E.dim b c q)) :
    ∑ l, star (E.fSymbol a b c u l r) * E.fSymbol a b c u l r' = if r = r' then 1 else 0 := by
  rw [← daggerInner_eq_ite (E.rightTree_comp_dagger hS r r')]
  trans daggerInner (E.rightTree r ≫ (α_ (S a) (S b) (S c)).inv)
    (E.rightTree r' ≫ (α_ (S a) (S b) (S c)).inv)
  · rw [E.rightTree_associator_inv hS r, daggerInner_sum_left]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [daggerInner_smul_left, fSymbol, fSymbol, daggerInner_comp_left _ _ (E.rightTree r'),
      IsUnitaryFusion.dagger_associator]
  · rw [daggerInner_comp_left, IsUnitaryFusion.dagger_associator_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- The triangle equation. -/
theorem fSymbol_triangle (x w u : M) (i : Fin (E.dim x w u)) :
    E.fSymbol x E.one w u ⟨x, ⟨0, E.dim_right x⟩, i⟩ ⟨w, i, ⟨0, E.dim_left w⟩⟩ = 1 := by
  have h : E.leftTree ⟨x, ⟨0, E.dim_right x⟩, i⟩ ≫ (α_ (S x) (S E.one) (S w)).hom =
      E.rightTree ⟨w, i, ⟨0, E.dim_left w⟩⟩ := by
    simp [leftTree, rightTree, E.e_right, E.e_left]
  rw [fSymbol, h, daggerInner_eq_ite (E.rightTree_comp_dagger hS _ _), if_pos rfl]

omit [DecidableEq M] in
/-- The pentagon equation. -/
theorem fSymbol_pentagon (x y z w u p q s t : M) (a : Fin (E.dim x y p)) (b : Fin (E.dim p z q))
    (c : Fin (E.dim q w u)) (a' : Fin (E.dim x s u)) (b' : Fin (E.dim y t s))
    (c' : Fin (E.dim z w t)) :
    ∑ g : Fin (E.dim p t u), E.fSymbol p z w u ⟨q, b, c⟩ ⟨t, g, c'⟩ *
        E.fSymbol x y t u ⟨p, a, g⟩ ⟨s, a', b'⟩ =
      ∑ r : M, ∑ h : Fin (E.dim x r q), ∑ i : Fin (E.dim y z r), ∑ j : Fin (E.dim r w s),
        E.fSymbol x y z q ⟨p, a, b⟩ ⟨r, h, i⟩ * E.fSymbol x r w u ⟨q, h, c⟩ ⟨s, a', j⟩ *
          E.fSymbol y z w s ⟨r, i, j⟩ ⟨t, b', c'⟩ := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  -- the left tree of four labels, moved to a right tree in two ways
  let T : S u ⟶ ((S x ⊗ S y) ⊗ S z) ⊗ S w := E.e c ≫ E.leftTree ⟨p, a, b⟩ ▷ S w
  let R : S u ⟶ S x ⊗ S y ⊗ S z ⊗ S w := E.e a' ≫ S x ◁ E.rightTree ⟨t, b', c'⟩
  trans daggerInner (T ≫ (α_ (S x ⊗ S y) (S z) (S w)).hom ≫ (α_ (S x) (S y) (S z ⊗ S w)).hom) R
  · have h1 : (E.leftTree ⟨q, b, c⟩ ≫ (α_ (S p) (S z) (S w)).hom) ≫ S p ◁ dagger (E.e c') =
        ∑ g, E.fSymbol p z w u ⟨q, b, c⟩ ⟨t, g, c'⟩ • E.e g := by
      rw [← E.sum_daggerInner_smul_e hS (_ ≫ S p ◁ dagger (E.e c'))]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [daggerInner_comp_left, IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger]
      rfl
    have h2 : (T ≫ (α_ (S x ⊗ S y) (S z) (S w)).hom ≫ (α_ (S x) (S y) (S z ⊗ S w)).hom) ≫
        S x ◁ S y ◁ dagger (E.e c') =
        ∑ g, E.fSymbol p z w u ⟨q, b, c⟩ ⟨t, g, c'⟩ •
          (E.leftTree ⟨p, a, g⟩ ≫ (α_ (S x) (S y) (S t)).hom) := by
      have h3 := congrArg (· ≫ E.e a ▷ S t ≫ (α_ (S x) (S y) (S t)).hom) h1
      simp only [Preadditive.sum_comp, Linear.smul_comp, leftTree, Category.assoc] at h3
      simp only [T, leftTree, comp_whiskerRight, Category.assoc]
      rw [← h3, ← associator_naturality_right, associator_naturality_left_assoc,
        whisker_exchange_assoc]
    have h4 : R = E.rightTree ⟨s, a', b'⟩ ≫ S x ◁ S y ◁ E.e c' := by
      simp only [R, rightTree, whiskerLeft_comp, Category.assoc]
    rw [h4, ← dagger_dagger (E.e c'), ← IsUnitaryFusion.dagger_whiskerLeft,
      ← IsUnitaryFusion.dagger_whiskerLeft, ← daggerInner_comp_left, h2, daggerInner_sum_left]
    exact Finset.sum_congr rfl fun g _ => (daggerInner_smul_left _ _ _).symm
  · have h1 (r : M) (i : Fin (E.dim y z r)) : E.rightTree ⟨t, b', c'⟩ ≫
        (α_ (S y) (S z) (S w)).inv ≫ dagger (E.e i) ▷ S w =
        ∑ j : Fin (E.dim r w s), star (E.fSymbol y z w s ⟨r, i, j⟩ ⟨t, b', c'⟩) • E.e j := by
      rw [← E.sum_daggerInner_smul_e hS (_ ≫ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [daggerInner_comp_left, ← conj_daggerInner, dagger_comp,
        IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerRight, dagger_dagger,
        ← Category.assoc]
      rfl
    have h2 (r : M) (h : Fin (E.dim x r q)) (i : Fin (E.dim y z r)) :
        daggerInner (E.e c ≫ E.rightTree ⟨r, h, i⟩ ▷ S w ≫ (α_ (S x) (S y ⊗ S z) (S w)).hom ≫
          S x ◁ (α_ (S y) (S z) (S w)).hom) R =
        ∑ j : Fin (E.dim r w s), E.fSymbol x r w u ⟨q, h, c⟩ ⟨s, a', j⟩ *
          E.fSymbol y z w s ⟨r, i, j⟩ ⟨t, b', c'⟩ := by
      have h3 : E.e c ≫ E.rightTree ⟨r, h, i⟩ ▷ S w ≫ (α_ (S x) (S y ⊗ S z) (S w)).hom ≫
          S x ◁ (α_ (S y) (S z) (S w)).hom =
          (E.leftTree ⟨q, h, c⟩ ≫ (α_ (S x) (S r) (S w)).hom) ≫
            S x ◁ (E.e i ▷ S w ≫ (α_ (S y) (S z) (S w)).hom) := by
        simp [leftTree, rightTree]
      rw [h3, daggerInner_comp_left, IsUnitaryFusion.dagger_whiskerLeft, dagger_comp,
        IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator, Category.assoc,
        ← whiskerLeft_comp, h1, whiskerLeft_sum, Preadditive.comp_sum, ← conj_daggerInner,
        daggerInner_sum_left, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, daggerInner_smul_left, map_mul,
        conj_daggerInner, mul_comm]
      exact congrArg (_ * ·) (star_star _)
    rw [← MonoidalCategory.pentagon]
    simp only [T, Category.assoc]
    rw [← comp_whiskerRight_assoc, E.leftTree_associator hS, sum_whiskerRight, Preadditive.sum_comp,
      Preadditive.comp_sum, daggerInner_sum_left, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, daggerInner_smul_left,
      h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

omit [DecidableEq M] [IsUnitaryFusion C] hS in
/-- A basis vector of the splittings of the unit into an object and its dual is a multiple of the
coevaluation. -/
theorem exists_smul_coevaluation [ExactPairing (S a) (S b)] (i : Fin (E.dim a b E.one)) :
    ∃ k : ℂ, k ≠ 0 ∧ E.e i = k • (E.unit.hom ≫ η_ (S a) (S b)) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have h1 := finrank_unit_hom_tensor_dual ℂ (S a) (S b)
  have h2 := Semisimple.coevaluation_ne_zero (S a) (S b) (id_nonzero (S a))
  obtain ⟨k, hk⟩ := exists_smul_eq_of_finrank_eq_one h1 h2 (E.unit.inv ≫ E.e i)
  have h3 : E.e i = k • (E.unit.hom ≫ η_ (S a) (S b)) := by
    rw [← Linear.comp_smul, hk, Iso.hom_inv_id_assoc]
  refine ⟨k, fun h0 => id_nonzero (S E.one) ?_, h3⟩
  rw [← (E.e_comp_dagger i i).trans (if_pos rfl), h3, h0, zero_smul, Limits.zero_comp]

omit [DecidableEq M] [IsUnitaryFusion C] hS in
/-- The adjoint of a basis vector of the splittings of the unit into the dual of an object and the
object is a multiple of the evaluation. -/
theorem exists_smul_evaluation [ExactPairing (S a) (S b)] (i : Fin (E.dim b a E.one)) :
    ∃ k : ℂ, k ≠ 0 ∧ dagger (E.e i) = k • (ε_ (S a) (S b) ≫ E.unit.inv) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  let f : S b ⊗ S a ⟶ 𝟙_ C := dagger (E.e i) ≫ E.unit.hom
  let g := tensorLeftHomEquiv (S a) (S a) (S b) (𝟙_ C) f
  obtain ⟨k, hk⟩ := exists_smul_id_eq (bijective_algebraMap_end_of_simple' (S a)) (g ≫ (ρ_ _).hom)
  have h1 : f = k • ε_ (S a) (S b) := by
    have h2 : g = k • (ρ_ (S a)).inv := by
      rw [← cancel_mono (ρ_ (S a)).hom, ← hk]
      simp
    rw [← (tensorLeftHomEquiv (S a) (S a) (S b) (𝟙_ C)).symm_apply_apply f]
    change (tensorLeftHomEquiv (S a) (S a) (S b) (𝟙_ C)).symm g = _
    rw [h2]
    simp [tensorLeftHomEquiv, unitors_equal]
  have h3 : dagger (E.e i) = k • (ε_ (S a) (S b) ≫ E.unit.inv) := by
    rw [← Linear.smul_comp, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨k, fun h0 => id_nonzero (S E.one) ?_, h3⟩
  rw [← (E.e_comp_dagger i i).trans (if_pos rfl), h3, h0, zero_smul, Limits.comp_zero]

omit [DecidableEq M] [IsUnitaryFusion C] in
/-- There are basis vectors where there are splittings. -/
theorem dim_pos {f : S c ⟶ S a ⊗ S b} (hf : f ≠ 0) : 0 < E.dim a b c := by
  by_contra h
  have : IsEmpty (Fin (E.dim a b c)) := ⟨fun i => h (Fin.pos i)⟩
  exact hf (by rw [← E.sum_daggerInner_smul_e hS f, Finset.univ_eq_empty, Finset.sum_empty])

omit [DecidableEq M] [IsUnitaryFusion C] in
/-- The unit splits into an object and its dual. -/
theorem dim_one_pos (h : Nonempty (ExactPairing (S a) (S b))) : 0 < E.dim a b E.one := by
  have := h.some
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  refine E.dim_pos hS (f := E.unit.hom ≫ η_ (S a) (S b)) fun h => ?_
  rw [← Limits.comp_zero, cancel_epi] at h
  exact Semisimple.coevaluation_ne_zero _ _ (id_nonzero (S a)) h

omit [DecidableEq M] [IsUnitaryFusion C] in
/-- The unit splits into the dual of an object and the object. -/
theorem dim_one_pos' (h : Nonempty (ExactPairing (S a) (S b))) : 0 < E.dim b a E.one := by
  have := h.some
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  refine E.dim_pos hS (f := dagger (ε_ (S a) (S b) ≫ E.unit.inv)) fun h => ?_
  rw [dagger_eq_zero_iff, ← Limits.zero_comp, cancel_mono] at h
  exact Semisimple.evaluation_ne_zero _ _ (id_nonzero (S a)) h

omit [IsFusion ℂ C] [IsUnitaryFusion C] [DecidableEq M] hS in
/-- Basis vectors are not zero. -/
theorem e_ne_zero (i : Fin (E.dim a b c)) : E.e i ≠ 0 := fun h => id_nonzero (S c) (by
  rw [← (E.e_comp_dagger i i).trans (if_pos rfl), h, Limits.zero_comp])

omit [IsFusion ℂ C] [IsUnitaryFusion C] [DecidableEq M] hS in
/-- Different basis vectors are different morphisms. -/
theorem e_injective : Function.Injective (E.e : Fin (E.dim a b c) → _) := fun i j h => by
  by_contra hij
  refine id_nonzero (S c) ?_
  rw [← (E.e_comp_dagger i i).trans (if_pos rfl), ← (E.e_comp_dagger i j).trans (if_neg hij), h]

/-- **The fusion theory of a unitary fusion category**, for a family of simple objects `S a`, one in
each class, with `S (d a)` dual to `S a`, in orthonormal bases of splittings. -/
noncomputable def theory (d : M → M) (hd : ∀ a, Nonempty (ExactPairing (S a) (S (d a)))) :
    FusionTheory M where
  V a b c := Fin (E.dim a b c)
  one := E.one
  dual := d
  F := E.fSymbol
  unitL a := ⟨0, E.dim_right a⟩
  unitR a := ⟨0, E.dim_left a⟩
  cup a := ⟨0, E.dim_one_pos hS (hd a)⟩
  cupRev a := ⟨0, E.dim_one_pos' hS (hd a)⟩
  unitL_unique a i := E.e_injective ((E.e_right a i).trans (E.e_right a _).symm)
  unitR_unique a i := E.e_injective ((E.e_left a i).trans (E.e_left a _).symm)
  vacuum_right a b i := by
    by_contra h
    have h1 := hom_eq_zero_of_ne hS (Ne.symm h) (E.e i ≫ S a ◁ E.unit.hom ≫ (ρ_ (S a)).hom)
    rw [← Limits.zero_comp, cancel_mono] at h1
    exact E.e_ne_zero i h1
  vacuum_left a b i := by
    by_contra h
    have h1 := hom_eq_zero_of_ne hS (Ne.symm h) (E.e i ≫ E.unit.hom ▷ S a ≫ (λ_ (S a)).hom)
    rw [← Limits.zero_comp, cancel_mono] at h1
    exact E.e_ne_zero i h1
  F_mul_star a b c u l l' := E.sum_fSymbol_mul_star hS l l'
  star_F_mul a b c u r r' := E.sum_star_fSymbol_mul hS r r'
  triangle x w u ψ := E.fSymbol_triangle hS x w u ψ
  pentagon := E.fSymbol_pentagon hS
  duality a := by
    have := (hd a).some
    have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
    have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
    obtain ⟨k, hk, h1⟩ := E.exists_smul_coevaluation ⟨0, E.dim_one_pos hS (hd a)⟩
    obtain ⟨k', hk', h2⟩ := E.exists_smul_evaluation ⟨0, E.dim_one_pos' hS (hd a)⟩
    refine fun h => mul_ne_zero hk hk' (smul_id_injective ℂ (id_nonzero (S a)) ?_)
    have h3 := comp_dagger_eq_daggerInner_smul
      (E.leftTree ⟨E.one, ⟨0, E.dim_one_pos hS (hd a)⟩, ⟨0, E.dim_left a⟩⟩ ≫ (α_ _ _ _).hom)
      (E.rightTree ⟨E.one, ⟨0, E.dim_right a⟩, ⟨0, E.dim_one_pos' hS (hd a)⟩⟩)
    rw [fSymbol] at h
    dsimp only
    rw [← h, ← h3, leftTree, rightTree, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, h2,
      E.e_left, h1, E.e_right, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      dagger_inv_of_dagger_hom _ E.dagger_unit, IsUnitaryFusion.dagger_rightUnitor_inv]
    have h4 := ExactPairing.evaluation_coevaluation_assoc (S a) (S (d a)) (ρ_ (S a)).hom
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      Linear.smul_comp, smul_smul, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
    rw [← comp_whiskerRight_assoc, Iso.inv_hom_id]
    simp [h4, ← whiskerLeft_comp_assoc, mul_comm k]

end FusionTheory.OrthonormalSplittings
