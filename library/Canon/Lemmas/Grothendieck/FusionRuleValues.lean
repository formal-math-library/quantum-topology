/-
Largest eigenvalues of the classes of objects in fusion categories given by fusion rules: the
Fibonacci and the Tambara–Yamagami categories.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TambaraYamagami.Model
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleClassSum
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Frobenius–Perron dimensions from fusion rules

In a fusion category the largest non-negative real eigenvalue of left multiplication by the
class of an object on the Grothendieck ring, the Frobenius–Perron dimension of the object, is
multiplicative and additive. When the category has a realisation of multiplicity-free fusion
rules (`FSymbol.Realization`), these numbers therefore satisfy the fusion rules, and this
determines them in examples:

* `FSymbol.Realization.map_tensor_eq_sum`: a function on objects that is additive on short
  exact sequences takes on the tensor product of two objects of the realisation the sum of its
  values on the objects admitted in the product;
* `perronEigenvalue_mk_X_mul`: the product of the dimensions of two objects of the realisation
  is the sum of the dimensions of the objects admitted in their tensor product;
* Fibonacci categories (`FSymbol.Fibonacci.Fib d`): the object `τ` with `τ ⊗ τ ≅ 𝟙 ⊕ τ` has
  dimension the golden ratio `φ`, and the squares of the dimensions of the two simple objects
  add up to `φ + 2`; neither number is an integer;
* Tambara–Yamagami categories (`TambaraYamagami.TY d`) of a finite abelian group `A`: the
  invertible objects have dimension `1`, the object `m` has dimension `√|A|`, the squares of the
  dimensions of the simple objects add up to `2 |A|`, and all objects have integer dimension
  exactly when `|A|` is a square.

The file also shows that in a fusion category integrality of the dimensions of the simple
objects implies integrality for all objects and for the sum of the squares over the simple
classes.

The values are stated in terms of `ZPlusRingB.perronEigenvalue` of classes in
`TensorCat.GrothendieckRing`.
-/

namespace FSymbol.Realization

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u uS

/-- A sum over an enumeration of the elements that satisfy a decidable predicate is the sum
over all elements of the terms at which the predicate holds. -/
theorem sum_equivFin_subtype {S : Type uS} [Fintype S] (p : S → Prop) [DecidablePred p]
    {M : Type*} [AddCommMonoid M] (f : S → M) :
    ∑ j, f ((Fintype.equivFin {u : S // p u}).symm j).1 = ∑ u, if p u then f u else 0 := by
  rw [Equiv.sum_comp (Fintype.equivFin {u : S // p u}).symm (fun u : {u : S // p u} => f u.1),
    ← Finset.sum_subtype (Finset.univ.filter p) (by simp) f, Finset.sum_filter]

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasFiniteBiproducts C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N) {A : Type*} [AddCancelCommMonoid A] (φ : C → A)
  (hφ : ∀ T : ShortComplex C, T.ShortExact → φ T.X₂ = φ T.X₁ + φ T.X₃)

include hφ

/-- A function on the objects of a category that is additive on short exact sequences takes, on
the tensor product of two objects of a realisation of multiplicity-free fusion rules, the sum
of its values on the objects that the rules admit in the product. -/
theorem map_tensor_eq_sum [∀ s t u, Decidable (N s t u)] (s t : S) :
    φ (R.X s ⊗ R.X t) = ∑ u, if N s t u then φ (R.X u) else 0 := by
  let e := Fintype.equivFin {u : S // N s t u}
  let F : Fin (Fintype.card {u : S // N s t u}) → C := fun j => R.X (e.symm j).1
  let b : Bicone F :=
    { pt := R.X s ⊗ R.X t
      π := fun j => R.w s t (e.symm j).1
      ι := fun j => R.v s t (e.symm j).1
      ι_π := fun j j' => by
        by_cases h : j = j'
        · subst h
          simpa using R.v_w s t _ (e.symm j).2
        · rw [dif_neg h]
          exact R.v_w_of_ne (fun h' => h (e.symm.injective (Subtype.ext h'))) }
  have hb : b.IsBilimit := by
    refine isBilimitOfTotal b ?_
    change ∑ j, R.w s t (e.symm j).1 ≫ R.v s t (e.symm j).1 = 𝟙 (R.X s ⊗ R.X t)
    rw [sum_equivFin_subtype (N s t) (fun u => R.w s t u ≫ R.v s t u), ← R.sum_w_v s t]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rfl
    · rw [R.w_eq_zero s t u h, zero_comp]
  exact (AdditiveOnShortExact.map_bicone φ hφ b hb).trans
    (sum_equivFin_subtype (N s t) (fun u => φ (R.X u)))

end FSymbol.Realization

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory FSymbol ZPlusRingB Module

universe w v u uS

section Integers

/-- The square root of a natural number is an integer exactly when the number is a square. -/
theorem exists_int_eq_sqrt_natCast_iff (m : ℕ) : (∃ n : ℤ, √(m : ℝ) = n) ↔ IsSquare m := by
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (m : ℝ) = (n : ℝ) * n := by
      rw [← hn, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    have h2 : (m : ℤ) = n * n := by exact_mod_cast h1
    refine ⟨n.natAbs, ?_⟩
    have h3 : ((n.natAbs * n.natAbs : ℕ) : ℤ) = n * n := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']
    exact_mod_cast h2.trans h3.symm
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg r)]; rfl⟩

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k

/-- In a fusion category, if the largest eigenvalue of the class of every simple object is an
integer, then so is the largest eigenvalue of the class of every object. -/
theorem exists_int_perronEigenvalue_mk_of_simple
    (h : ∀ X : C, Simple X → ∃ n : ℤ, perronEigenvalue (mk X : GrothendieckRing C) = n)
    (Y : C) : ∃ n : ℤ, perronEigenvalue (mk Y : GrothendieckRing C) = n := by
  obtain ⟨b, hb1, hb2, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  rw [perronEigenvalue_mk_eq_FPdim k b hb2]
  have key : ∀ x : GrothendieckRing C, ∃ n : ℤ, FPdim b x = n := by
    intro x
    have hx : x ∈ Submodule.span ℤ (Set.range b) := by
      rw [b.span_eq]
      trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [FPdim_basis, hb1 a]
      exact h _ inferInstance
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm⟩ := hy
      obtain ⟨n, hn⟩ := hz
      exact ⟨m + n, by rw [map_add, hm, hn, Int.cast_add]⟩
    | smul c y _ hy =>
      obtain ⟨m, hm⟩ := hy
      exact ⟨c * m, by rw [map_zsmul, hm, Int.cast_mul, zsmul_eq_mul]⟩
  exact key _

/-- In a fusion category, if the largest eigenvalue of the class of every object is an integer,
then the sum of the squares of these eigenvalues over the isomorphism classes of simple objects
is an integer. -/
theorem exists_int_finsum_simpleClass_sq
    (h : ∀ X : C, ∃ n : ℤ, perronEigenvalue (mk X : GrothendieckRing C) = n) :
    ∃ n : ℤ, ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 = n := by
  have := (inferInstance : IsFusion k C).toIsMultifusion.toIsFiniteAbelian
  have hfin := SimpleClass.finite_of_isFiniteAbelian k C
  cases nonempty_fintype (SimpleClass C)
  choose n hn using fun a : SimpleClass C => h a.out
  refine ⟨∑ a, n a ^ 2, ?_⟩
  rw [finsum_eq_sum_of_fintype, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hn a, Int.cast_pow]

end Integers

section Realization

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : Type uS} [Fintype S]
  {N : S → S → S → Prop} (R : Realization k C N)

variable [IsFusion k C]

/-- In a fusion category with a realisation of multiplicity-free fusion rules, the largest
eigenvalues of the classes of the objects of the realisation satisfy the fusion rules: the
product of two of them is the sum of those that the rules admit in the tensor product. -/
theorem perronEigenvalue_mk_X_mul [∀ s t u, Decidable (N s t u)] (s t : S) :
    perronEigenvalue (mk (R.X s) : GrothendieckRing C) * perronEigenvalue (mk (R.X t)) =
      ∑ u, if N s t u then perronEigenvalue (mk (R.X u) : GrothendieckRing C) else 0 := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  rw [← perronEigenvalue_mk_tensor_of_isFusion k]
  exact R.map_tensor_eq_sum (fun X => perronEigenvalue (mk X : GrothendieckRing C))
    (fun _ hT => perronEigenvalue_mk_shortExact_of_isFusion k hT) s t

variable (hg : R.Generates)

include hg

/-- In a fusion category generated by a realisation of multiplicity-free fusion rules, the
largest eigenvalue of the class of each object of the realisation is at least `1`. -/
theorem one_le_perronEigenvalue_mk_X (s : S) :
    1 ≤ perronEigenvalue (mk (R.X s) : GrothendieckRing C) :=
  have := R.simple hg s
  one_le_perronEigenvalue_mk_of_isFusion k (R.X s) (Simple.not_isZero _)

omit [IsFusion k C] in
/-- In a category generated by a realisation of multiplicity-free fusion rules, a sum
over the isomorphism classes of simple objects of a function that takes equal values on
isomorphic simple objects is the sum of its values on the objects of the realisation. -/
theorem finsum_simpleClass_eq_sum_X {M : Type*} [AddCommMonoid M] (g : C → M)
    (hiso : ∀ X Y : C, Simple X → Simple Y → Nonempty (X ≅ Y) → g X = g Y) :
    ∑ᶠ a : SimpleClass C, g a.out = ∑ s, g (R.X s) := by
  have hs : ∀ s, Simple (R.X s) := R.simple hg
  refine SimpleClass.finsum_out_eq_sum_of_complete R.X (fun s t h => R.eq_of_nonempty_iso h)
    (fun Y hY => ?_) g hiso
  obtain ⟨s, ⟨e⟩⟩ := R.exists_iso_of_simple hg Y
  exact ⟨s, ⟨e.symm⟩⟩

omit [IsFusion k C] in
/-- In a category generated by a realisation of multiplicity-free fusion rules, the sum
over the isomorphism classes of simple objects of the squares of the largest eigenvalues of
their classes is the sum of these squares over the objects of the realisation. -/
theorem finsum_simpleClass_sq_eq_sum_X :
    ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 =
      ∑ s, perronEigenvalue (mk (R.X s) : GrothendieckRing C) ^ 2 :=
  finsum_simpleClass_eq_sum_X R hg (fun X => perronEigenvalue (mk X : GrothendieckRing C) ^ 2)
    fun X Y _ _ ⟨e⟩ => by rw [perronEigenvalue_mk_eq_of_iso e]

end Realization

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type v} [Field k] (d : Datum k)

/-- In a Fibonacci category the largest eigenvalue of the class of the unit object is `1`. -/
theorem perronEigenvalue_mk_fib_zero :
    perronEigenvalue (mk (Fib.obj d 0) : GrothendieckRing (Fib d)) = 1 :=
  have := Fib.isFusion d
  perronEigenvalue_mk_unit_of_isFusion k (C := Fib d)

/-- In a Fibonacci category the largest eigenvalue of the class of the simple object `τ` with
`τ ⊗ τ ≅ 𝟙 ⊕ τ` is the golden ratio. -/
theorem perronEigenvalue_mk_fib_one :
    perronEigenvalue (mk (Fib.obj d 1) : GrothendieckRing (Fib d)) = Real.goldenRatio := by
  have := Fib.isFusion d
  have h := perronEigenvalue_mk_X_mul (Fib.realization d) 1 1
  have h1 := one_le_perronEigenvalue_mk_X (Fib.realization d) (Fib.realization_generates d) 1
  have h0 := perronEigenvalue_mk_fib_zero d
  have hf0 : fusion 1 1 0 := Or.inl ⟨rfl, rfl⟩
  have hf1 : fusion 1 1 1 := Or.inl ⟨rfl, rfl⟩
  rw [Fin.sum_univ_two, if_pos hf0, if_pos hf1] at h
  simp only [Fib.realization_X] at h h1
  rw [h0] at h
  set x := perronEigenvalue (mk (Fib.obj d 1) : GrothendieckRing (Fib d)) with hx
  have hφ := Real.goldenRatio_sq
  have hφ1 := Real.one_lt_goldenRatio
  have hmul : (x - Real.goldenRatio) * (x + Real.goldenRatio - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 hmul with h2 | h2
  · linarith
  · linarith

/-- In a Fibonacci category the sum over the isomorphism classes of simple objects of the
squares of the largest eigenvalues of their classes is `φ + 2`, for the golden ratio `φ`. -/
theorem finsum_simpleClass_fib_sq :
    ∑ᶠ a : SimpleClass (Fib d), perronEigenvalue (mk a.out : GrothendieckRing (Fib d)) ^ 2 =
      Real.goldenRatio + 2 := by
  have := Fib.isFusion d
  rw [finsum_simpleClass_sq_eq_sum_X (Fib.realization d) (Fib.realization_generates d),
    Fin.sum_univ_two]
  simp only [Fib.realization_X]
  rw [perronEigenvalue_mk_fib_zero, perronEigenvalue_mk_fib_one, Real.goldenRatio_sq]
  ring

/-- In a Fibonacci category the largest eigenvalue of the class of the object `τ` is not an
integer. -/
theorem perronEigenvalue_mk_fib_one_ne_intCast (n : ℤ) :
    perronEigenvalue (mk (Fib.obj d 1) : GrothendieckRing (Fib d)) ≠ n := by
  rw [perronEigenvalue_mk_fib_one]
  exact Real.goldenRatio_irrational.ne_int n

/-- In a Fibonacci category the sum over the isomorphism classes of simple objects of the
squares of the largest eigenvalues of their classes is not an integer. -/
theorem finsum_simpleClass_fib_sq_ne_intCast (n : ℤ) :
    ∑ᶠ a : SimpleClass (Fib d), perronEigenvalue (mk a.out : GrothendieckRing (Fib d)) ^ 2 ≠
      n := by
  rw [finsum_simpleClass_fib_sq]
  intro h
  have h1 : Real.goldenRatio = ((n - 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Real.goldenRatio_irrational.ne_int _ h1

end Fibonacci

section TambaraYamagami

open TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A]
  [DecidableEq A] (d : Datum k A)

/-- In a Tambara–Yamagami category the largest eigenvalue of the class of the unit object
is `1`. -/
theorem perronEigenvalue_mk_ty_one :
    perronEigenvalue (mk ((realization d).X (some 1)) : GrothendieckRing (TY d).1) = 1 :=
  have := isFusion d
  perronEigenvalue_mk_unit_of_isFusion k (C := (TY d).1)

/-- In a Tambara–Yamagami category the largest eigenvalue of the class of each invertible
simple object `a` is `1`. -/
theorem perronEigenvalue_mk_ty_some (a : A) :
    perronEigenvalue (mk ((realization d).X (some a)) : GrothendieckRing (TY d).1) = 1 := by
  have := isFusion d
  have h := perronEigenvalue_mk_X_mul (realization d) (some a) (some a⁻¹)
  have h1 := one_le_perronEigenvalue_mk_X (realization d) (realization_generates d) (some a)
  have h2 := one_le_perronEigenvalue_mk_X (realization d) (realization_generates d) (some a⁻¹)
  rw [Finset.sum_eq_single (some 1)] at h
  · rw [if_pos (show fusion (some a) (some a⁻¹) (some 1) by simp [fusion]),
      perronEigenvalue_mk_ty_one] at h
    nlinarith
  · intro u _ hu
    refine if_neg fun hf => hu ?_
    have hf' : u = some (a * a⁻¹) := hf
    rw [hf', mul_inv_cancel]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- In a Tambara–Yamagami category of a group `A` the largest eigenvalue of the class of the
non-invertible simple object `m` is the square root of the order of `A`. -/
theorem perronEigenvalue_mk_ty_none :
    perronEigenvalue (mk ((realization d).X none) : GrothendieckRing (TY d).1) =
      √(Fintype.card A : ℝ) := by
  have := isFusion d
  have h := perronEigenvalue_mk_X_mul (realization d) none none
  have h1 := one_le_perronEigenvalue_mk_X (realization d) (realization_generates d) none
  rw [Fintype.sum_option, if_neg (show ¬ fusion (none : Option A) none none from fun hf => hf rfl),
    zero_add] at h
  have hsum : ∑ a : A, (if fusion (none : Option A) none (some a) then
      perronEigenvalue (mk ((realization d).X (some a)) : GrothendieckRing (TY d).1) else 0) =
      (Fintype.card A : ℝ) := by
    rw [Finset.sum_congr rfl fun a _ => by
      rw [if_pos (show fusion (none : Option A) none (some a) from Option.some_ne_none a),
        perronEigenvalue_mk_ty_some]]
    simp
  rw [hsum] at h
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg _) (by linarith)]
  exact h.symm

/-- In a Tambara–Yamagami category of a group `A` the sum over the isomorphism classes of
simple objects of the squares of the largest eigenvalues of their classes is twice the order
of `A`. -/
theorem finsum_simpleClass_ty_sq :
    ∑ᶠ a : SimpleClass (TY d).1, perronEigenvalue (mk a.out : GrothendieckRing (TY d).1) ^ 2 =
      2 * (Fintype.card A : ℝ) := by
  have := isFusion d
  rw [finsum_simpleClass_sq_eq_sum_X (realization d) (realization_generates d),
    Fintype.sum_option, perronEigenvalue_mk_ty_none, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [perronEigenvalue_mk_ty_some]
  simp
  ring

/-- In a Tambara–Yamagami category of a group `A` the largest eigenvalues of the classes of
all objects are integers exactly when the order of `A` is a square. -/
theorem forall_exists_int_perronEigenvalue_mk_ty_iff :
    (∀ Y : (TY d).1, ∃ n : ℤ, perronEigenvalue (mk Y : GrothendieckRing (TY d).1) = n) ↔
      IsSquare (Fintype.card A) := by
  have := isFusion d
  rw [← exists_int_eq_sqrt_natCast_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h ((realization d).X none)
    exact ⟨n, by rw [← hn, perronEigenvalue_mk_ty_none]⟩
  · rintro ⟨n, hn⟩
    refine exists_int_perronEigenvalue_mk_of_simple k fun Y hY => ?_
    obtain ⟨s, ⟨e⟩⟩ := (realization d).exists_iso_of_simple (realization_generates d) Y
    rw [← perronEigenvalue_mk_eq_of_iso e]
    rcases s with _ | a
    · exact ⟨n, by rw [perronEigenvalue_mk_ty_none, hn]⟩
    · exact ⟨1, by rw [perronEigenvalue_mk_ty_some, Int.cast_one]⟩

end TambaraYamagami

end GrothendieckRing

end TensorCat
