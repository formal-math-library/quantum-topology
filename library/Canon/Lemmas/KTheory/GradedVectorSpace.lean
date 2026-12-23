import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.Shift
import Canon.Lemmas.KTheory.SplitK0
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Fintype.Option
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Graded vector spaces and their degree-wise dimensions

Over a field `K` with the trivial grading, a graded module is a graded vector space, and the
dimension of its component of degree `n` is an additive invariant. More generally, over a
principal ideal domain `K` with the trivial grading (a field, the integers) the components of
a finitely generated projective graded module are free of finite rank, and the rank of the
component of degree `n` is an additive invariant. This file develops that invariant far
enough to compute the split Grothendieck group of finitely generated projective graded
modules: it is free of rank one over the Laurent polynomials on the class of `K`.

* `GradedModuleCatB.degSubmodule M n`, `GradedModuleCatB.degFinrank M n`: the component of
  degree `n` as a subspace, and its dimension; invariance under isomorphism, additivity on
  products, behaviour under shifts, values on a space placed in one degree.
* `KTheory.SplitK0.of_biproduct`: the class of a finite biproduct is the sum of the classes
  (a general fact, used for direct sums of shifts).
* `KTheory.SplitK0.degRank K n`: the induced homomorphism on the split Grothendieck group of
  the category of finitely generated projective graded modules, with
  `degRank K n [P⟦a⟧] = degRank K (n - a) [P]`.
* `KTheory.SplitK0.degRank_lift_apply`: if the powers of the variable act on that group by
  the shifts, a Laurent polynomial `p` acts on the class of a space of dimension `r` placed
  in degree `d` with degree-wise dimensions `n ↦ p.coeff (n - d) * r`.
-/

universe u

open CategoryTheory CategoryTheory.Limits GradedModule

namespace GradedModuleCatB

section DegreeRank

variable {K : Type u} [Ring K]

/-- The component of degree `n` of a graded module over a ring with the trivial grading, as a
submodule. -/
def degSubmodule (M : GradedModuleCatB (trivialGrading K)) (n : ℤ) : Submodule K M where
  carrier := M.deg n
  add_mem' := (M.deg n).add_mem
  zero_mem' := (M.deg n).zero_mem
  smul_mem' c x hx := by
    have h := M.smul_mem (mem_trivialGrading_zero c) hx
    rwa [zero_add] at h

/-- The rank of the component of degree `n` of a graded module over a ring with the trivial
grading; for a field, the dimension of the component. -/
noncomputable def degFinrank (M : GradedModuleCatB (trivialGrading K)) (n : ℤ) : ℕ :=
  Module.finrank K (degSubmodule M n)

/-- An isomorphism of graded modules restricts to a linear equivalence of the components of
each degree. -/
noncomputable def degEquivOfIso {M N : GradedModuleCatB (trivialGrading K)} (e : M ≅ N) (n : ℤ) :
    degSubmodule M n ≃ₗ[K] degSubmodule N n where
  toFun x := ⟨e.hom.1 x.1, hom_mem_deg e.hom x.2⟩
  invFun y := ⟨e.inv.1 y.1, hom_mem_deg e.inv y.2⟩
  map_add' x y := Subtype.ext (e.hom.1.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (e.hom.1.map_smul c x.1)
  left_inv x := Subtype.ext ((linearEquivOfIso e).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((linearEquivOfIso e).apply_symm_apply y.1)

/-- Isomorphic graded modules have components of the same rank. -/
theorem degFinrank_eq_of_iso {M N : GradedModuleCatB (trivialGrading K)} (e : M ≅ N) (n : ℤ) :
    degFinrank M n = degFinrank N n :=
  (degEquivOfIso e n).finrank_eq

/-- The component of degree `n` of a product is the product of the components. -/
noncomputable def degProdEquiv (M N : GradedModuleCatB (trivialGrading K)) (n : ℤ) :
    degSubmodule (M.prod N) n ≃ₗ[K] degSubmodule M n × degSubmodule N n where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (V : Type u) [AddCommGroup V] [Module K V]

/-- The component of degree `d` of a module placed in degree `d` has the rank of the
module. -/
theorem degFinrank_concentrated_self (d : ℤ) :
    degFinrank (concentrated (K := K) V d) d = Module.finrank K V := by
  have h : degSubmodule (concentrated (K := K) V d) d = ⊤ :=
    eq_top_iff.2 fun x _ => mem_concentrated_deg_self d x
  change Module.finrank K (degSubmodule (concentrated (K := K) V d) d) = _
  rw [h]
  exact (Submodule.topEquiv (R := K) (M := V)).finrank_eq

/-- The other components of a module placed in degree `d` have rank `0`. -/
theorem degFinrank_concentrated_of_ne [Nontrivial K] {d n : ℤ} (h : n ≠ d) :
    degFinrank (concentrated (K := K) V d) n = 0 := by
  have h' : degSubmodule (concentrated (K := K) V d) n = ⊥ :=
    eq_bot_iff.2 fun x hx => (mem_concentrated_deg_of_ne (K := K) (V := V) h).1 hx
  change Module.finrank K (degSubmodule (concentrated (K := K) V d) n) = _
  rw [h']
  exact finrank_bot K V

end DegreeRank

section Projective

variable {K : Type u} [Ring K]

/-- A finitely generated projective module placed in one degree is a finitely generated
projective graded module over the ring with the trivial grading; over a field, any
finite-dimensional vector space. -/
theorem isFGProjective_concentrated (V : Type u) [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Module.Projective K V] (d : ℤ) :
    isFGProjective (trivialGrading K) (concentrated (K := K) V d) :=
  ⟨(inferInstance : Module.Finite K V), (inferInstance : Module.Projective K V)⟩

/-- A graded module over a ring with the trivial grading is the internal direct sum of its
homogeneous components, as submodules. -/
theorem isInternal_degSubmodule (M : GradedModuleCatB (trivialGrading K)) :
    DirectSum.IsInternal (degSubmodule M) :=
  GradedModule.isInternal_of_coe_eq (fun _ => rfl) M.isInternal

/-- The linear map between graded modules with prescribed restrictions to the homogeneous
components. -/
noncomputable def componentsLinearMap {M N : GradedModuleCatB (trivialGrading K)}
    (f : ∀ n, degSubmodule M n →ₗ[K] degSubmodule N n) : M →ₗ[K] N :=
  (DirectSum.toModule K ℤ N fun n => (degSubmodule N n).subtype.comp (f n)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (degSubmodule M))
      (isInternal_degSubmodule M)).symm.toLinearMap

theorem componentsLinearMap_apply {M N : GradedModuleCatB (trivialGrading K)}
    (f : ∀ n, degSubmodule M n →ₗ[K] degSubmodule N n) {n : ℤ} {x : M} (hx : x ∈ M.deg n) :
    componentsLinearMap f x = f n ⟨x, hx⟩ := by
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (degSubmodule M))
      (isInternal_degSubmodule M)).symm x =
      DirectSum.lof K ℤ (fun n => degSubmodule M n) n ⟨x, hx⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_lof _ n ⟨x, hx⟩).symm
  change DirectSum.toModule K ℤ N _ ((LinearEquiv.ofBijective _ _).symm x) = _
  rw [h1, DirectSum.toModule_lof]
  rfl

/-- The morphism of graded modules with prescribed restrictions to the homogeneous
components. -/
noncomputable def ofComponents {M N : GradedModuleCatB (trivialGrading K)}
    (f : ∀ n, degSubmodule M n →ₗ[K] degSubmodule N n) : M ⟶ N :=
  ofLinearMap (componentsLinearMap f) fun n x hx => by
    rw [componentsLinearMap_apply f hx]
    exact (f n ⟨x, hx⟩).2

theorem ofComponents_apply {M N : GradedModuleCatB (trivialGrading K)}
    (f : ∀ n, degSubmodule M n →ₗ[K] degSubmodule N n) {n : ℤ} {x : M} (hx : x ∈ M.deg n) :
    (ofComponents f).1 x = f n ⟨x, hx⟩ :=
  componentsLinearMap_apply f hx

end Projective

/-- The integers modulo `2`, placed in degree `0` over the integers with the trivial grading,
are not a finitely generated projective graded module: they are not projective. -/
theorem not_isFGProjective_concentrated_zmod :
    ¬ isFGProjective (trivialGrading ℤ) (concentrated (K := ℤ) (ZMod 2) 0) := by
  rintro ⟨-, hp⟩
  obtain ⟨s, hs⟩ := (Module.projective_def (R := ℤ) (P := ZMod 2)).1 hp
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul]
    have : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [this, map_zero]
  have h3 : s 1 = 0 := by
    rcases smul_eq_zero.1 h2 with h | h
    · exact absurd h (by norm_num)
    · exact h
  have h4 := hs 1
  rw [h3, map_zero] at h4
  exact absurd h4 (by decide)

section PrincipalIdealDomain

variable {K : Type u} [CommRing K] [IsDomain K] [IsPrincipalIdealRing K]

/-- Over a principal ideal domain, the rank of the component of degree `n` of a product of
finitely generated projective graded modules is the sum of the ranks. -/
theorem degFinrank_prod (M N : GradedModuleCatB (trivialGrading K)) [Module.Finite K M]
    [Module.Projective K M] [Module.Finite K N] [Module.Projective K N] (n : ℤ) :
    degFinrank (M.prod N) n = degFinrank M n + degFinrank N n :=
  (degProdEquiv M N n).finrank_eq.trans (Module.finrank_prod ..)

/-- Over a principal ideal domain, finitely generated projective graded modules whose
homogeneous components have the same ranks are isomorphic. -/
theorem nonempty_iso_of_degFinrank_eq {M N : GradedModuleCatB (trivialGrading K)}
    [Module.Finite K M] [Module.Projective K M] [Module.Finite K N] [Module.Projective K N]
    (h : ∀ n, degFinrank M n = degFinrank N n) : Nonempty (M ≅ N) := by
  have e : ∀ n, degSubmodule M n ≃ₗ[K] degSubmodule N n := fun n =>
    LinearEquiv.ofFinrankEq _ _ (h n)
  refine ⟨⟨ofComponents fun n => (e n).toLinearMap,
    ofComponents fun n => (e n).symm.toLinearMap, ?_, ?_⟩⟩
  · refine hom_ext_of_deg fun n x hx => ?_
    have h1 : (ofComponents fun n => (e n).toLinearMap).1 x = (e n ⟨x, hx⟩ : N) :=
      ofComponents_apply _ hx
    have h2 : (ofComponents fun n => (e n).symm.toLinearMap).1 (e n ⟨x, hx⟩ : N) =
        ((e n).symm (e n ⟨x, hx⟩) : M) :=
      ofComponents_apply _ (e n ⟨x, hx⟩).2
    exact (congrArg _ h1).trans
      (h2.trans (congrArg Subtype.val ((e n).symm_apply_apply ⟨x, hx⟩)))
  · refine hom_ext_of_deg fun n x hx => ?_
    have h1 : (ofComponents fun n => (e n).symm.toLinearMap).1 x = ((e n).symm ⟨x, hx⟩ : M) :=
      ofComponents_apply _ hx
    have h2 : (ofComponents fun n => (e n).toLinearMap).1 ((e n).symm ⟨x, hx⟩ : M) =
        (e n ((e n).symm ⟨x, hx⟩) : N) :=
      ofComponents_apply _ ((e n).symm ⟨x, hx⟩).2
    exact (congrArg _ h1).trans
      (h2.trans (congrArg Subtype.val ((e n).apply_symm_apply ⟨x, hx⟩)))

/-- A finitely generated graded module over a principal ideal domain has only finitely many
non-zero homogeneous components. -/
theorem finite_setOf_degFinrank_ne_zero (M : GradedModuleCatB (trivialGrading K))
    [Module.Finite K M] : {n | degFinrank M n ≠ 0}.Finite :=
  (Submodule.finite_ne_bot_of_iSupIndep (isInternal_degSubmodule M).submodule_iSupIndep).subset
    fun n hn hbot => hn (by
      change Module.finrank K (degSubmodule M n) = 0
      rw [hbot]
      exact finrank_bot K M)

end PrincipalIdealDomain

end GradedModuleCatB

namespace KTheory

namespace SplitK0

section FiniteBiproduct

universe v' u'

variable {C : Type u'} [Category.{v'} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The biproduct of a family indexed by `Option α` is the biproduct of the member at `none`
and of the biproduct of the other members: its class is the sum of their classes. -/
theorem of_biproduct_option {α : Type} [Fintype α] (f : Option α → C) :
    of (⨁ f) = of (f none) + of (⨁ fun a => f (some a)) := by
  classical
  let b : BinaryBicone (f none) (⨁ fun a => f (some a)) :=
    { pt := ⨁ f
      fst := biproduct.π f none
      snd := biproduct.lift fun a => biproduct.π f (some a)
      inl := biproduct.ι f none
      inr := biproduct.desc fun a => biproduct.ι f (some a)
      inl_fst := biproduct.ι_π_self f none
      inl_snd := by
        ext a
        simp [biproduct.ι_π_ne f (Option.some_ne_none a).symm]
      inr_fst := by
        ext a
        simp [biproduct.ι_π_ne f (Option.some_ne_none a)]
      inr_snd := by
        ext a a'
        by_cases h : a' = a
        · subst h; simp
        · have : (some a' : Option α) ≠ some a := fun h' => h (Option.some.inj h')
          simp [biproduct.ι_π_ne _ h, biproduct.ι_π_ne f this] }
  have total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
    change biproduct.π f none ≫ biproduct.ι f none +
      (biproduct.lift fun a => biproduct.π f (some a)) ≫
        (biproduct.desc fun a => biproduct.ι f (some a)) = 𝟙 (⨁ f)
    rw [biproduct.lift_desc, ← biproduct.total (f := f), Fintype.sum_option]
  exact of_eq_add_of_isBilimit b (isBinaryBilimitOfTotal b total)

/-- The class of a finite biproduct is the sum of the classes of its members. -/
theorem of_biproduct {J : Type} [Fintype J] (f : J → C) : of (⨁ f) = ∑ j, of (f j) := by
  classical
  refine Finite.induction_empty_option
    (P := fun α => ∀ (_ : Fintype α) (f : α → C), of (⨁ f) = ∑ j, of (f j)) ?_ ?_ ?_ J _ f
  · intro α β e ih _ f
    have : Fintype α := Fintype.ofEquiv _ e.symm
    rw [← of_iso (biproduct.reindex e f), ih _ (f ∘ e)]
    exact Equiv.sum_comp e fun b => of (f b)
  · intro _ f
    rw [Fintype.sum_empty]
    exact of_isZero ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j => j.elim))
  · intro α _ ih inst f
    have hinst : inst = instFintypeOption := Subsingleton.elim _ _
    subst hinst
    rw [of_biproduct_option, ih _ fun a => f (some a), Fintype.sum_option]

end FiniteBiproduct

open GradedModuleCatB

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (K : Type u) [CommRing K] [IsDomain K] [IsPrincipalIdealRing K]

/-- The rank of the component of degree `n`, as a homomorphism on the split Grothendieck
group of the category of finitely generated projective graded modules over a principal ideal
domain with the trivial grading; over a field, the dimension of the component. -/
noncomputable def degRank (n : ℤ) :
    SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory →+ ℤ :=
  lift (fun P => (degFinrank P.obj n : ℤ)) (by
    rintro P Q R ⟨e⟩
    have i : P.obj ≅ Q.obj.prod R.obj := (isFGProjective (trivialGrading K)).ι.mapIso
      (e ≪≫ (biprod.uniqueUpToIso Q R (fgProdBiconeIsBilimit Q R)).symm)
    have := Q.property.1
    have := Q.property.2
    have := R.property.1
    have := R.property.2
    rw [degFinrank_eq_of_iso i n, degFinrank_prod, Nat.cast_add])

/-- The homomorphism `degRank K n` sends the class of a module to the dimension of its
component of degree `n`. -/
theorem degRank_of (n : ℤ) (P : (isFGProjective (trivialGrading K)).FullSubcategory) :
    degRank K n (of P) = degFinrank P.obj n :=
  lift_of _ _ P

/-- The degree-wise dimensions of a shifted module. -/
theorem degRank_of_shift (n a : ℤ) (P : (isFGProjective (trivialGrading K)).FullSubcategory) :
    degRank K n (of (P⟦a⟧)) = degRank K (n - a) (of P) := by
  rw [degRank_of, degRank_of]
  exact congrArg Nat.cast (degFinrank_eq_of_iso
    (((isFGProjective (trivialGrading K)).ι.commShiftIso a).app P) n)

/-- If the powers of the variable act on the split Grothendieck group of finite-dimensional
graded vector spaces by the shifts, then a Laurent polynomial `p` sends a class with
degree-wise dimensions `r` in degree `d` and `0` elsewhere to a class with degree-wise
dimensions `n ↦ p.coeff (n - d) * r`. -/
theorem degRank_lift_apply
    (φ : Multiplicative ℤ →*
      AddMonoid.End (SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory))
    (hφ : ∀ (a : ℤ) (P : (isFGProjective (trivialGrading K)).FullSubcategory),
      φ (Multiplicative.ofAdd a) (of P) = of (P⟦a⟧))
    (p : LaurentPolynomial ℤ) (n : ℤ)
    {x : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory} {d r : ℤ}
    (hx : ∀ m, degRank K m x = if m = d then r else 0) :
    degRank K n (AddMonoidAlgebra.lift ℤ
      (AddMonoid.End (SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory)) ℤ φ p x) =
      p.coeff (n - d) * r := by
  have hshift : ∀ (a m : ℤ) (y : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory),
      degRank K m (φ (Multiplicative.ofAdd a) y) = degRank K (m - a) y := fun a m y =>
    DFunLike.congr_fun (hom_ext
      (f := (degRank K m).comp (show SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory →+
        SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory from
          φ (Multiplicative.ofAdd a)))
      (g := degRank K (m - a)) fun P => by
        change degRank K m (φ (Multiplicative.ofAdd a) (of P)) = _
        rw [hφ, degRank_of_shift]) y
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change degRank K n (AddMonoidAlgebra.lift ℤ _ ℤ φ p x + AddMonoidAlgebra.lift ℤ _ ℤ φ q x) = _
    rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  | C_mul_T a k =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.lift_single]
    change degRank K n (k • φ (Multiplicative.ofAdd a) x) = _
    rw [map_zsmul, hshift, hx, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
    by_cases h : n - a = d
    · have h' : a = n - d := by omega
      rw [if_pos h, if_pos h']
    · have h' : ¬ a = n - d := fun h' => h (by omega)
      rw [if_neg h, if_neg h', mul_zero, zero_mul]

/-- A class in the split Grothendieck group of finite-dimensional graded vector spaces all of
whose degree-wise dimensions vanish is zero. -/
theorem eq_zero_of_degRank_eq_zero
    {x : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory}
    (h : ∀ n, degRank K n x = 0) : x = 0 := by
  obtain ⟨P, Q, rfl⟩ := exists_of_sub_of x
  have := P.property.1
  have := P.property.2
  have := Q.property.1
  have := Q.property.2
  have hPQ : ∀ n, degFinrank P.obj n = degFinrank Q.obj n := fun n => by
    have hn := h n
    rw [map_sub, degRank_of, degRank_of, sub_eq_zero] at hn
    exact Nat.cast_injective hn
  obtain ⟨e⟩ := nonempty_iso_of_degFinrank_eq hPQ
  rw [of_iso ((isFGProjective (trivialGrading K)).isoMk e), sub_self]

/-- Classes in the split Grothendieck group of finite-dimensional graded vector spaces are
determined by their degree-wise dimensions. -/
theorem eq_of_degRank_eq {x y : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory}
    (h : ∀ n, degRank K n x = degRank K n y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_degRank_eq_zero K fun n => by rw [map_sub, h n, sub_self])

/-- Only finitely many degree-wise dimensions of a class are non-zero. -/
theorem finite_setOf_degRank_ne_zero
    (x : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory) :
    {n | degRank K n x ≠ 0}.Finite := by
  obtain ⟨P, Q, rfl⟩ := exists_of_sub_of x
  have := P.property.1
  have := Q.property.1
  refine ((finite_setOf_degFinrank_ne_zero P.obj).union
    (finite_setOf_degFinrank_ne_zero Q.obj)).subset fun n hn => ?_
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  have h1 : degFinrank P.obj n = 0 := not_not.1 hcon.1
  have h2 : degFinrank Q.obj n = 0 := not_not.1 hcon.2
  refine hn ?_
  rw [map_sub, degRank_of, degRank_of, h1, h2, Nat.cast_zero, sub_zero]

/-- If the powers of the variable act on the split Grothendieck group of finite-dimensional
graded vector spaces by the shifts, then every class is obtained from a class with dimension
`1` in degree `0` and `0` elsewhere by exactly one Laurent polynomial: that class is a basis
of a free module of rank one. -/
theorem existsUnique_lift_apply_eq
    (φ : Multiplicative ℤ →*
      AddMonoid.End (SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory))
    (hφ : ∀ (a : ℤ) (P : (isFGProjective (trivialGrading K)).FullSubcategory),
      φ (Multiplicative.ofAdd a) (of P) = of (P⟦a⟧))
    {g : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory}
    (hg : ∀ m, degRank K m g = if m = 0 then 1 else 0)
    (x : SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory) :
    ∃! p : LaurentPolynomial ℤ, AddMonoidAlgebra.lift ℤ
      (AddMonoid.End (SplitK0 (isFGProjective (trivialGrading K)).FullSubcategory)) ℤ φ p g =
        x := by
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun n => degRank K n x)
    (finite_setOf_degRank_ne_zero K x)), ?_, fun q hq => ?_⟩
  · refine eq_of_degRank_eq K fun n => ?_
    rw [degRank_lift_apply K φ hφ _ n hg, sub_zero, mul_one]
    rfl
  · refine LaurentPolynomial.ext fun n => ?_
    have h1 := degRank_lift_apply K φ hφ q n hg
    rw [hq, sub_zero, mul_one] at h1
    exact h1.symm

end SplitK0

end KTheory
