/-
Orthonormal bases of splittings in unitary fusion categories.
-/
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# Orthonormal bases of splittings

Let `S a` be simple objects of a unitary fusion category, one in each class.  The morphisms from
`S c` to `S a ⊗ S b`, the splittings of `c` into `a` and `b`, form a Hilbert space.  Here the bases
are chosen, with the inverses of the unit isomorphisms as the basis vectors of the products with the
unit object, and the two trees of splittings of a label into three are shown to be bases too.

## Main definitions

* `FusionTheory.OrthonormalSplittings`: orthonormal bases of the splittings.
* `leftTree`, `rightTree`: the splittings of a label into three.

## Main statements

* `FusionTheory.OrthonormalSplittings.nonempty_of_simple`: the bases exist.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace FusionTheory

variable {M : Type w} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C]

/-- Orthonormal bases of the splittings of the objects `S a` of a category with a dagger: for labels
`a b c` morphisms `S c ⟶ S a ⊗ S b` that are isometries with orthogonal images, which add up to the
identity of `S a ⊗ S b`.  One of the objects is identified with the unit object, and the basis
vectors of its products with the other objects are the inverses of the unit isomorphisms. -/
structure OrthonormalSplittings [Fintype M] (S : M → C) where
  /-- The label of the unit object. -/
  one : M
  /-- The identification of its object with the unit object. -/
  unit : S one ≅ 𝟙_ C
  dagger_unit : dagger unit.hom = unit.inv
  /-- The number of basis vectors. -/
  dim : M → M → M → ℕ
  /-- The basis vectors. -/
  e {a b c : M} : Fin (dim a b c) → (S c ⟶ S a ⊗ S b)
  e_comp_dagger {a b c : M} (i j : Fin (dim a b c)) :
    e i ≫ dagger (e j) = if i = j then 𝟙 (S c) else 0
  sum_dagger_comp (a b : M) : ∑ c, ∑ i : Fin (dim a b c), dagger (e i) ≫ e i = 𝟙 (S a ⊗ S b)
  dim_right (a : M) : 0 < dim a one a
  dim_left (a : M) : 0 < dim one a a
  e_right (a : M) (i : Fin (dim a one a)) : e i = (ρ_ (S a)).inv ≫ S a ◁ unit.inv
  e_left (a : M) (i : Fin (dim one a a)) : e i = (λ_ (S a)).inv ≫ unit.inv ▷ S a

namespace OrthonormalSplittings

variable {S : M → C}

section Existence

variable {o : M} (unit : S o ≅ 𝟙_ C)

/-- The basis vectors of the products with the unit object. -/
inductive IsUnitVector : ∀ a b c : M, (S c ⟶ S a ⊗ S b) → Prop
  | right (a : M) : IsUnitVector a o a ((ρ_ (S a)).inv ≫ S a ◁ unit.inv)
  | left (a : M) : IsUnitVector o a a ((λ_ (S a)).inv ≫ unit.inv ▷ S a)

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] in
/-- The two unit vectors of the unit object agree. -/
theorem unitVector_eq {X : C} (u : X ≅ 𝟙_ C) :
    (ρ_ X).inv ≫ X ◁ u.inv = (λ_ X).inv ≫ u.inv ▷ X := by
  rw [← cancel_epi u.inv, rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    ← whisker_exchange, unitors_inv_equal]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] in
/-- There is one unit vector for three labels, if any. -/
theorem IsUnitVector.eq {a b c : M} {f g : S c ⟶ S a ⊗ S b} (hf : IsUnitVector unit a b c f)
    (hg : IsUnitVector unit a b c g) : f = g := by
  cases hf with
  | right a =>
    cases hg
    · rfl
    · exact unitVector_eq unit
  | left a =>
    cases hg
    · exact (unitVector_eq unit).symm
    · rfl

variable [IsFusion ℂ C] [IsUnitaryFusion C]

/-- Unit vectors are unitary. -/
theorem IsUnitVector.unitary (hu : dagger unit.hom = unit.inv) {a b c : M} {f : S c ⟶ S a ⊗ S b}
    (hf : IsUnitVector unit a b c f) : f ≫ dagger f = 𝟙 (S c) ∧ dagger f ≫ f = 𝟙 (S a ⊗ S b) := by
  have hu' := dagger_inv_of_dagger_hom unit hu
  cases hf with
  | right a =>
    simp [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, hu',
      IsUnitaryFusion.dagger_rightUnitor_inv, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  | left a =>
    simp [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, hu',
      IsUnitaryFusion.dagger_leftUnitor_inv, ← comp_whiskerRight_assoc, ← comp_whiskerRight]

end Existence

omit [DaggerCategory C] in
/-- A morphism between two objects of a family of simple objects, one in each class, vanishes unless
they have the same label. -/
theorem hom_eq_zero_of_ne [IsFusion ℂ C] [hsimple : ∀ a, Simple (S a)]
    (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b) {a b : M} (h : a ≠ b) (f : S a ⟶ S b) : f = 0 := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  by_contra hf
  have := isIso_of_hom_simple hf
  exact h (hS a b ⟨asIso f⟩)

/-- **Splitting bases exist.**  In a unitary fusion category every family of simple objects with one
object in each class has orthonormal bases of splittings. -/
theorem nonempty_of_simple [Fintype M] [IsFusion ℂ C] [IsUnitaryFusion C]
    [hsimple : ∀ a, Simple (S a)] (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b)
    (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) : Nonempty (OrthonormalSplittings S) := by
  classical
  obtain ⟨o, ⟨f⟩⟩ := hsurj (𝟙_ C) (IsFusion.simple_unit ℂ C)
  obtain ⟨c, hc, h1⟩ := exists_smul_isometry_of_ne_zero (f := f.inv) fun h0 =>
    id_nonzero (S o) (by rw [← f.inv_hom_id, h0, Limits.zero_comp])
  obtain ⟨unit, hunit⟩ : ∃ u : S o ≅ 𝟙_ C, dagger u.hom = u.inv := by
    let g : S o ≅ 𝟙_ C := ⟨c • f.inv, c⁻¹ • f.hom, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩
    exact ⟨g, g.hom_comp_eq_id.1 h1⟩
  have key : ∀ a b c : M, ∃ (n : ℕ) (w : Fin n → (S c ⟶ S a ⊗ S b)),
      (∀ i j, w i ≫ dagger (w j) = if i = j then 𝟙 (S c) else 0) ∧
      (∀ u : S c ⟶ S a ⊗ S b, ∑ i, (u ≫ dagger (w i)) ≫ w i = u) ∧
      ∀ f, IsUnitVector unit a b c f → 0 < n ∧ ∀ i, w i = f := by
    intro a b c
    by_cases h : ∃ f, IsUnitVector unit a b c f
    · obtain ⟨f, hf⟩ := h
      obtain ⟨h1, h2⟩ := hf.unitary unit hunit
      exact ⟨1, fun _ => f, fun i j => by rw [if_pos (Subsingleton.elim i j), h1],
        fun u => by simp [h2], fun g hg => ⟨one_pos, fun _ => hf.eq unit hg⟩⟩
    · obtain ⟨w, h1, h2, -⟩ := exists_orthonormal_hom (S c) (S a ⊗ S b)
      exact ⟨_, w, h1, h2, fun f hf => (h ⟨f, hf⟩).elim⟩
  choose dim w h1 h2 h3 using key
  refine ⟨⟨o, unit, hunit, dim, fun i => w _ _ _ i, fun i j => h1 _ _ _ i j, fun a b => ?_,
    fun a => (h3 a o a _ (.right a)).1, fun a => (h3 o a a _ (.left a)).1,
    fun a i => (h3 a o a _ (.right a)).2 i, fun a i => (h3 o a a _ (.left a)).2 i⟩⟩
  -- the sum fixes every morphism from a simple object
  have hfix : ∀ (X : C) (_ : Simple X) (x : X ⟶ S a ⊗ S b),
      x ≫ ∑ c, ∑ i, dagger (w a b c i) ≫ w a b c i = x := by
    intro X hX x
    obtain ⟨c, ⟨g⟩⟩ := hsurj X hX
    rw [← cancel_epi g.inv, Preadditive.comp_sum, Preadditive.comp_sum,
      Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp)]
    · rw [Preadditive.comp_sum, Preadditive.comp_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (h2 a b c (g.inv ≫ x))
      simp only [Category.assoc]
    · rw [Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 := hom_eq_zero_of_ne hS hc'.symm (g.inv ≫ x ≫ dagger (w a b c' i))
      simpa using congrArg (· ≫ w a b c' i) h0
  have hss : IsSemisimple C := IsMultifusion.toIsSemisimple (k := ℂ)
  obtain ⟨n, W, B, hW, ⟨hB⟩, ⟨g⟩⟩ := hss.isSemisimpleObject (S a ⊗ S b)
  rw [← cancel_epi g.inv, Category.comp_id, ← Category.id_comp g.inv, ← Limits.IsBilimit.total hB,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (B.ι j), hfix _ (hW j)]

section Trees

variable [Fintype M] (E : OrthonormalSplittings S) {a b c u : M}

/-- The splitting of `u` into `p` and `c`, and then of `p` into `a` and `b`. -/
def leftTree (l : Σ p, Fin (E.dim a b p) × Fin (E.dim p c u)) : S u ⟶ (S a ⊗ S b) ⊗ S c :=
  E.e l.2.2 ≫ E.e l.2.1 ▷ S c

/-- The splitting of `u` into `a` and `q`, and then of `q` into `b` and `c`. -/
def rightTree (r : Σ q, Fin (E.dim a q u) × Fin (E.dim b c q)) : S u ⟶ S a ⊗ S b ⊗ S c :=
  E.e r.2.1 ≫ S a ◁ E.e r.2.2

variable [IsFusion ℂ C] [IsUnitaryFusion C] [hsimple : ∀ a, Simple (S a)]
  (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b)
include hS

omit [IsUnitaryFusion C] in
/-- Splittings of different labels are orthogonal. -/
theorem e_comp_dagger_of_ne {c' : M} (h : c ≠ c') (i : Fin (E.dim a b c)) (j : Fin (E.dim a b c')) :
    E.e i ≫ dagger (E.e j) = 0 :=
  hom_eq_zero_of_ne hS h _

omit [IsUnitaryFusion C] in
/-- Every splitting is a combination of basis vectors. -/
theorem sum_daggerInner_smul_e (f : S c ⟶ S a ⊗ S b) :
    ∑ i : Fin (E.dim a b c), daggerInner f (E.e i) • E.e i = f := by
  conv_rhs => rw [← Category.comp_id f, ← E.sum_dagger_comp, Preadditive.comp_sum]
  rw [Finset.sum_eq_single c (fun c' _ hc' => ?_) (by simp), Preadditive.comp_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
  · rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Category.assoc, hom_eq_zero_of_ne hS hc'.symm (f ≫ dagger (E.e i)), Limits.zero_comp]

/-- The left trees are orthonormal. -/
theorem leftTree_comp_dagger [DecidableEq M] (l l' : Σ p, Fin (E.dim a b p) × Fin (E.dim p c u)) :
    E.leftTree l ≫ dagger (E.leftTree l') = if l = l' then 𝟙 (S u) else 0 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  obtain ⟨p, i, j⟩ := l
  obtain ⟨p', i', j'⟩ := l'
  have h : E.leftTree ⟨p, i, j⟩ ≫ dagger (E.leftTree ⟨p', i', j'⟩) =
      E.e j ≫ (E.e i ≫ dagger (E.e i')) ▷ S c ≫ dagger (E.e j') := by
    simp [leftTree, dagger_comp, IsUnitaryFusion.dagger_whiskerRight]
  rw [h]
  by_cases hp : p = p'
  · subst hp
    rw [E.e_comp_dagger]
    by_cases hi : i = i'
    · subst hi
      rw [if_pos rfl, id_whiskerRight, Category.id_comp, E.e_comp_dagger]
      simp
    · rw [if_neg hi, if_neg (by simp [hi])]
      simp
  · rw [E.e_comp_dagger_of_ne hS hp, if_neg (by simp [hp])]
    simp

/-- The right trees are orthonormal. -/
theorem rightTree_comp_dagger [DecidableEq M] (r r' : Σ q, Fin (E.dim a q u) × Fin (E.dim b c q)) :
    E.rightTree r ≫ dagger (E.rightTree r') = if r = r' then 𝟙 (S u) else 0 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  obtain ⟨q, i, j⟩ := r
  obtain ⟨q', i', j'⟩ := r'
  have h : E.rightTree ⟨q, i, j⟩ ≫ dagger (E.rightTree ⟨q', i', j'⟩) =
      E.e i ≫ S a ◁ (E.e j ≫ dagger (E.e j')) ≫ dagger (E.e i') := by
    simp [rightTree, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft]
  rw [h]
  by_cases hq : q = q'
  · subst hq
    rw [E.e_comp_dagger]
    by_cases hj : j = j'
    · subst hj
      rw [if_pos rfl, whiskerLeft_id, Category.id_comp, E.e_comp_dagger]
      simp
    · rw [if_neg hj, if_neg (by simp [hj])]
      simp
  · rw [E.e_comp_dagger_of_ne hS hq, if_neg (by simp [hq])]
    simp

/-- Every morphism to a product of three objects is a combination of left trees. -/
theorem sum_daggerInner_smul_leftTree (f : S u ⟶ (S a ⊗ S b) ⊗ S c) :
    ∑ l, daggerInner f (E.leftTree l) • E.leftTree l = f := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  conv_rhs => rw [← Category.comp_id f, ← id_whiskerRight, ← E.sum_dagger_comp]
  simp only [sum_whiskerRight, comp_whiskerRight, Preadditive.comp_sum]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Category.assoc, ← E.sum_daggerInner_smul_e hS (f ≫ dagger (E.e i) ▷ S c),
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Linear.smul_comp, daggerInner_comp_left, IsUnitaryFusion.dagger_whiskerRight, dagger_dagger]
  rfl

/-- Every morphism to a product of three objects is a combination of right trees. -/
theorem sum_daggerInner_smul_rightTree (f : S u ⟶ S a ⊗ S b ⊗ S c) :
    ∑ r, daggerInner f (E.rightTree r) • E.rightTree r = f := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  conv_rhs => rw [← Category.comp_id f, ← whiskerLeft_id, ← E.sum_dagger_comp]
  simp only [whiskerLeft_sum, whiskerLeft_comp, Preadditive.comp_sum]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Category.assoc, ← E.sum_daggerInner_smul_e hS (f ≫ S a ◁ dagger (E.e j)),
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.smul_comp, daggerInner_comp_left, IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger]
  rfl

end Trees

end OrthonormalSplittings

end FusionTheory
