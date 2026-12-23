import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.EqToHom
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The algebra spanned by the morphisms of a category

The formal combinations of the morphisms of a category with finitely many objects are an algebra:
the product of two morphisms is their composite if they fit together, and zero otherwise, and the
unit is the sum of the identities.

## Main definitions

* `KLR.CategoryAlgebra k C`: the algebra, with the elements `KLR.CategoryAlgebra.of k f`.
* `KLR.CategoryAlgebra.lift`: the universal property.
* `KLR.CategoryAlgebra.map`: the homomorphism of a functor that is bijective on objects.
-/

open CategoryTheory

noncomputable section

universe w v u

namespace KLR

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]

variable (C) in
/-- The **category algebra**: the formal combinations of the morphisms of `C`.  In a product
`x * y` the morphisms of `y` come first. -/
def CategoryAlgebra : Type (max u v w) :=
  (Σ s t : C, s ⟶ t) →₀ k
deriving AddCommGroup, Module k

namespace CategoryAlgebra

/-- A morphism as an element of the category algebra. -/
def of {s t : C} (f : s ⟶ t) : CategoryAlgebra k C :=
  Finsupp.single ⟨s, t, f⟩ 1

variable {k}

/-- Linear maps from the category algebra are equal if they agree on the morphisms. -/
@[ext]
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M] {φ ψ : CategoryAlgebra k C →ₗ[k] M}
    (h : ∀ {s t : C} (f : s ⟶ t), φ (of k f) = ψ (of k f)) : φ = ψ :=
  Finsupp.lhom_ext' fun ⟨_, _, f⟩ => LinearMap.ext_ring (h f)

variable (k) in
/-- The linear map with given values on the morphisms. -/
def linearLift {M : Type*} [AddCommMonoid M] [Module k M] (v : ∀ {s t : C}, (s ⟶ t) → M) :
    CategoryAlgebra k C →ₗ[k] M :=
  Finsupp.linearCombination k fun f : Σ s t : C, s ⟶ t => v f.2.2

@[simp]
theorem linearLift_of {M : Type*} [AddCommMonoid M] [Module k M] (v : ∀ {s t : C}, (s ⟶ t) → M)
    {s t : C} (f : s ⟶ t) : linearLift k v (of k f) = v f :=
  (Finsupp.linearCombination_single k 1 _).trans (one_smul k _)

open Classical in
variable (k C) in
/-- The product as a bilinear map: the product of two morphisms is their composite if they fit
together, and zero otherwise. -/
def mulMap : CategoryAlgebra k C →ₗ[k] CategoryAlgebra k C →ₗ[k] CategoryAlgebra k C :=
  linearLift k fun {s' _} f => linearLift k fun {_ t} g =>
    if h : t = s' then of k (g ≫ eqToHom h ≫ f) else 0

instance : Mul (CategoryAlgebra k C) where
  mul x y := mulMap k C x y

theorem mul_def (x y : CategoryAlgebra k C) : x * y = mulMap k C x y := rfl

/-- Morphisms that fit together are composed. -/
@[simp]
theorem of_mul_of {r s t : C} (f : s ⟶ t) (g : r ⟶ s) : of k f * of k g = of k (g ≫ f) := by
  rw [mul_def, mulMap, linearLift_of, linearLift_of, dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- Morphisms that do not fit together have product zero. -/
theorem of_mul_of_of_ne {s t s' t' : C} (f : s' ⟶ t') (g : s ⟶ t) (h : t ≠ s') :
    of k f * of k g = 0 := by
  rw [mul_def, mulMap, linearLift_of, linearLift_of, dif_neg h]

theorem of_mul_assoc {a b c d e f : C} (x : a ⟶ b) (y : c ⟶ d) (z : e ⟶ f) :
    of k x * of k y * of k z = of k x * (of k y * of k z) := by
  by_cases h : d = a
  · subst h
    by_cases h' : f = c
    · subst h'
      simp
    · rw [of_mul_of, of_mul_of_of_ne _ _ h', of_mul_of_of_ne _ _ h', mul_def, map_zero]
  · rw [of_mul_of_of_ne _ _ h, mul_def, map_zero, LinearMap.zero_apply]
    by_cases h' : f = c
    · subst h'
      rw [of_mul_of, of_mul_of_of_ne _ _ h]
    · rw [of_mul_of_of_ne _ _ h', mul_def, map_zero]

variable (k C) in
/-- The product is associative. -/
theorem mulMap_assoc : (mulMap k C).compr₂ (mulMap k C) =
    LinearMap.lcomp k _ (mulMap k C) ∘ₗ LinearMap.llcomp k _ _ _ ∘ₗ mulMap k C := by
  ext _ _ f _ _ g _ _ h
  exact of_mul_assoc f g h

variable (k C) in
/-- The sum of the identities is a unit on both sides. -/
theorem mulMap_sum_id [Fintype C] : mulMap k C (∑ s, of k (𝟙 s)) = LinearMap.id ∧
    (mulMap k C).flip (∑ s, of k (𝟙 s)) = LinearMap.id := by
  constructor
  · ext s t f
    rw [map_sum, LinearMap.sum_apply]
    exact (Finset.sum_eq_single t (fun r _ h => of_mul_of_of_ne (𝟙 r) f h.symm) (by simp)).trans
      ((of_mul_of (𝟙 t) f).trans (congrArg _ (Category.comp_id f)))
  · ext s t f
    rw [map_sum, LinearMap.sum_apply]
    exact (Finset.sum_eq_single s (fun r _ h => of_mul_of_of_ne f (𝟙 r) h) (by simp)).trans
      ((of_mul_of f (𝟙 s)).trans (congrArg _ (Category.id_comp f)))

instance [Finite C] : Ring (CategoryAlgebra k C) where
  __ : AddCommGroup (CategoryAlgebra k C) := inferInstance
  one := ∑ᶠ s : C, of k (𝟙 s)
  left_distrib _ _ _ := map_add _ _ _
  right_distrib _ _ _ := LinearMap.map_add₂ _ _ _ _
  zero_mul _ := LinearMap.map_zero₂ _ _
  mul_zero _ := map_zero _
  mul_assoc x y z := LinearMap.congr_fun₂ (LinearMap.congr_fun (mulMap_assoc k C) x) y z
  one_mul x := by
    have := Fintype.ofFinite C
    exact (congrArg (mulMap k C · x) (finsum_eq_sum_of_fintype _)).trans
      (LinearMap.congr_fun (mulMap_sum_id k C).1 x)
  mul_one x := by
    have := Fintype.ofFinite C
    exact (congrArg (mulMap k C x) (finsum_eq_sum_of_fintype _)).trans
      (LinearMap.congr_fun (mulMap_sum_id k C).2 x)

theorem one_def [Finite C] : (1 : CategoryAlgebra k C) = ∑ᶠ s : C, of k (𝟙 s) := rfl

instance [Finite C] : Algebra k (CategoryAlgebra k C) :=
  Algebra.ofModule (fun c x y => LinearMap.map_smul₂ _ c x y) fun c _ y => map_smul _ c y

variable (C) in
/-- The identities add up to the unit. -/
theorem sum_of_id [Fintype C] : ∑ s : C, of k (𝟙 s) = 1 :=
  (finsum_eq_sum_of_fintype _).symm

section Lift

variable {A : Type*} [Ring A] [Algebra k A]

/-- The homomorphism to a `k`-algebra with given values on the morphisms: the value of a composite
is the product, morphisms that do not fit together have values with product zero, and the values of
the identities add up to one. -/
def lift [Finite C] (v : ∀ {s t : C}, (s ⟶ t) → A)
    (comp : ∀ {r s t : C} (f : r ⟶ s) (g : s ⟶ t), v (f ≫ g) = v g * v f)
    (ne : ∀ {s t s' t' : C} (f : s' ⟶ t') (g : s ⟶ t), t ≠ s' → v f * v g = 0)
    (id : ∑ᶠ s : C, v (𝟙 s) = 1) : CategoryAlgebra k C →ₐ[k] A :=
  AlgHom.ofLinearMap (linearLift k v)
    (by
      have := Fintype.ofFinite C
      rw [← sum_of_id, map_sum, ← id, finsum_eq_sum_of_fintype]
      simp only [linearLift_of])
    (LinearMap.congr_fun₂ (f := (mulMap k C).compr₂ (linearLift k v))
      (g := (LinearMap.mul k A).compl₁₂ (linearLift k v) (linearLift k v)) (by
        ext s' t' f s t g
        refine Eq.trans ?_ (congrArg₂ (· * ·) (linearLift_of v f) (linearLift_of v g)).symm
        by_cases h : t = s'
        · subst h
          exact (congrArg _ (of_mul_of f g)).trans ((linearLift_of v _).trans (comp g f))
        · exact (congrArg _ (of_mul_of_of_ne f g h)).trans ((map_zero (linearLift k v)).trans
            (ne f g h).symm)))

@[simp]
theorem lift_of [Finite C] (v : ∀ {s t : C}, (s ⟶ t) → A) (comp ne id) {s t : C} (f : s ⟶ t) :
    lift (k := k) v comp ne id (of k f) = v f :=
  linearLift_of v f

/-- Homomorphisms from the category algebra are equal if they agree on the morphisms. -/
@[ext]
theorem algHom_ext [Finite C] {φ ψ : CategoryAlgebra k C →ₐ[k] A}
    (h : ∀ {s t : C} (f : s ⟶ t), φ (of k f) = ψ (of k f)) : φ = ψ :=
  AlgHom.toLinearMap_injective (linearMap_ext h)

end Lift

section Map

variable {D : Type*} [Category* D] [Finite C] [Finite D] (F : C ⥤ D)
  (hF : Function.Bijective F.obj)

variable (k) in
/-- The homomorphism of category algebras of a functor that is bijective on objects. -/
def map : CategoryAlgebra k C →ₐ[k] CategoryAlgebra k D :=
  lift (fun f => of k (F.map f)) (fun f g => by simp)
    (fun f g h => of_mul_of_of_ne _ _ (hF.1.ne h)) (by
      simp only [F.map_id]
      exact finsum_comp_equiv (Equiv.ofBijective _ hF) (f := fun s => of k (𝟙 s)))

@[simp]
theorem map_of {s t : C} (f : s ⟶ t) : map k F hF (of k f) = of k (F.map f) :=
  lift_of _ _ _ _ f

/-- If the functor is bijective on morphisms, then so is the homomorphism. -/
theorem map_bijective [F.Full] [F.Faithful] : Function.Bijective (map k F hF) := by
  let e : (Σ s t : C, s ⟶ t) ≃ Σ s t : D, s ⟶ t :=
    Equiv.ofBijective (fun f => ⟨F.obj f.1, F.obj f.2.1, F.map f.2.2⟩) (by
      constructor
      · rintro ⟨s, t, f⟩ ⟨s', t', f'⟩ h
        obtain rfl : s = s' := hF.1 (congrArg Sigma.fst h)
        have h := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        obtain rfl : t = t' := hF.1 (congrArg Sigma.fst h)
        obtain rfl : f = f' := F.map_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        rfl
      · rintro ⟨s, t, f⟩
        obtain ⟨s, rfl⟩ := hF.2 s
        obtain ⟨t, rfl⟩ := hF.2 t
        obtain ⟨f, rfl⟩ := F.map_surjective f
        exact ⟨⟨s, t, f⟩, rfl⟩)
  have h : (map k F hF).toLinearMap = (Finsupp.domLCongr (R := k) (M := k) e).toLinearMap := by
    ext s t f
    exact (map_of F hF f).trans (Finsupp.domLCongr_single e (⟨s, t, f⟩ : Σ s t : C, s ⟶ t) 1).symm
  exact (congrArg (fun φ : CategoryAlgebra k C →ₗ[k] CategoryAlgebra k D => Function.Bijective φ)
    h).mpr (Finsupp.domLCongr e).bijective

end Map

end CategoryAlgebra

end KLR
