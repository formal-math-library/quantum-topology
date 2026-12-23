/-
Tensor powers of the universal enveloping algebra: values of the structure maps on elements of
the Lie algebra, and characters.
-/
import Canon.Lie.EnvelopingTensorPower
import Mathlib.Algebra.Lie.Abelian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Computing in tensor powers of `U(g)`

Values of the homomorphisms between tensor powers of the universal enveloping algebra (leg
notation, the coproduct and the counit in one factor) on an element of `g` placed in one tensor
factor, and the homomorphisms from a tensor power to a commutative algebra given by one linear
map on `g` for each factor.  The latter detect that elements of a tensor power are not zero.

## Main results

* `UniversalEnvelopingAlgebra.legs_apply_legι`,
  `UniversalEnvelopingAlgebra.tensorPowerMap_apply_legι`: the homomorphisms of tensor powers on
  `x` placed in one factor.
* `UniversalEnvelopingAlgebra.tensorPower_algHom_mem`,
  `UniversalEnvelopingAlgebra.tensorPower_algHom_ext`: an algebra homomorphism from a tensor
  power of `U(g)` is determined by, and takes its values in a subalgebra as soon as it does so
  on, the elements of `g` placed in one factor.
* `UniversalEnvelopingAlgebra.commute_of_isLieAbelian`: the tensor powers of the enveloping
  algebra of an abelian Lie algebra are commutative.
* `UniversalEnvelopingAlgebra.comulAt_zero_legι_zero` and its companions: the coproduct in one
  factor of the tensor square.
* `UniversalEnvelopingAlgebra.tensorChar`: the homomorphism from a tensor power to a commutative
  algebra given by linear maps on `g` that vanish on brackets.
* `UniversalEnvelopingAlgebra.tensorRep₃`: the representation of the third tensor power in
  `M ⊗ (M ⊗ M)` given by a homomorphism from `U(g)` to an algebra `M`.
* `PowerSeries.coeff_one_mul_of_constantCoeff_eq_one` and its companions: first-order terms of
  products and inverses of series with constant coefficient `1`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v w

section Maps

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- Moving the tensor factors along an injection `e` of indices sends an element in the factor
`i` to the same element in the factor `e i`. -/
theorem legs_singleAlgHom {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin m)
    (a : UniversalEnvelopingAlgebra k g) :
    legs k g e (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin m => UniversalEnvelopingAlgebra k g) i a) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) (e i) a :=
  PiTensorProduct.liftCommute_single (ι := Fin m) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun j => PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) (e j))
    (fun _ _ hjj' a b => single_commute k g n (e.injective.ne hjj') a b) i a

/-- Moving the tensor factors along `e` sends `x` in the factor `i` to `x` in the factor `e i`. -/
theorem legs_apply_legι {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin m) (x : g) :
    legs k g e (legι k g m i x) = legι k g n (e i) x := by
  rw [legι_apply, legι_apply, legs_singleAlgHom]

/-- The commutator of `x` placed in the factor `l` with `a` placed in the factor `i`: it is
`⁅x, a⁆` in the factor `i` when `l = i`, and zero otherwise. -/
theorem legι_commutator (n : ℕ) (l i : Fin n) (x a : g) :
    legι k g n l x * legι k g n i a - legι k g n i a * legι k g n l x =
      if l = i then legι k g n i ⁅x, a⁆ else 0 := by
  split_ifs with h
  · subst h
    rw [legι_lie]
  · rw [(legι_commute k g n h x a).eq, sub_self]

/-- The homomorphism of tensor powers attached to a partial map `f` of indices sends `x` in the
factor `j` to the sum of `x` in the factors `i` with `f i = some j`. -/
theorem tensorPowerMap_apply_legι {m n : ℕ} (f : Fin n → Option (Fin m)) (j : Fin m) (x : g) :
    tensorPowerMap k g f (legι k g m j x) =
      ∑ i ∈ Finset.univ.filter (fun i => f i = some j), legι k g n i x := by
  have h := PiTensorProduct.liftCommute_single (ι := Fin m)
    (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun j => lift k (legSum k g n (Finset.univ.filter fun i => f i = some j)))
    (fun _ _ hjj' a b => lift_commute _ _ (legSum_commute k g n (Finset.disjoint_filter.mpr
      fun _ _ h1 h2 => hjj' (Option.some.inj (h1.symm.trans h2)))) a b) j (ι k x)
  rw [lift_ι_apply, legSum_apply] at h
  exact h

/-- The coproduct in the first factor of the tensor square sends `x ⊗ 1` to
`x ⊗ 1 ⊗ 1 + 1 ⊗ x ⊗ 1`. -/
theorem comulAt_zero_legι_zero (x : g) :
    comulAt k g (0 : Fin 2) (legι k g 2 0 x) = legι k g 3 0 x + legι k g 3 1 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 3 => some ((0 : Fin 2).predAbove i) = some 0) =
      {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-- The coproduct in the first factor of the tensor square sends `1 ⊗ x` to `1 ⊗ 1 ⊗ x`. -/
theorem comulAt_zero_legι_one (x : g) :
    comulAt k g (0 : Fin 2) (legι k g 2 1 x) = legι k g 3 2 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 3 => some ((0 : Fin 2).predAbove i) = some 1) =
      {2} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the second factor of the tensor square sends `x ⊗ 1` to `x ⊗ 1 ⊗ 1`. -/
theorem comulAt_one_legι_zero (x : g) :
    comulAt k g (1 : Fin 2) (legι k g 2 0 x) = legι k g 3 0 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 3 => some ((1 : Fin 2).predAbove i) = some 0) =
      {0} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the second factor of the tensor square sends `1 ⊗ x` to
`1 ⊗ x ⊗ 1 + 1 ⊗ 1 ⊗ x`. -/
theorem comulAt_one_legι_one (x : g) :
    comulAt k g (1 : Fin 2) (legι k g 2 1 x) = legι k g 3 1 x + legι k g 3 2 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 3 => some ((1 : Fin 2).predAbove i) = some 1) =
      {1, 2} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-- The counit in the first factor of the tensor square kills `x ⊗ 1`. -/
theorem counitAt_zero_legι_zero (x : g) :
    counitAt k g (0 : Fin 2) (legι k g 2 0 x) = 0 := by
  rw [counitAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 1 => some ((0 : Fin 2).succAbove i) = some 0) =
      ∅ := by decide
  rw [h, Finset.sum_empty]

end Maps

section Generators

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {P : Type w} [Ring P] [Algebra k P]

attribute [local instance] LieRing.ofAssociativeRing

/-- An algebra homomorphism from `U(g)` takes its values in a subalgebra as soon as it does so
on `g`. -/
theorem algHom_mem_of_forall_ι (F : UniversalEnvelopingAlgebra k g →ₐ[k] P) (C : Subalgebra k P)
    (h : ∀ x, F (ι k x) ∈ C) (a : UniversalEnvelopingAlgebra k g) : F a ∈ C := by
  have hF : lift k ((lift k).symm F) = F := (lift k).apply_symm_apply F
  rw [← hF]
  exact lift_mem_of_forall_mem _ C (fun x => by rw [lift_symm_apply]; exact h x) a

/-- An algebra homomorphism from a tensor power of `U(g)` takes its values in a subalgebra as
soon as it does so on the elements of `g` placed in one factor. -/
theorem tensorPower_algHom_mem {n : ℕ}
    (F : (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] P) (C : Subalgebra k P)
    (h : ∀ i x, F (legι k g n i x) ∈ C) (u : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :
    F u ∈ C :=
  PiTensorProduct.algHom_mem_of_forall_single F C
    (fun i a => algHom_mem_of_forall_ι
      (F.comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i)) C (fun x => h i x) a) u

/-- Two algebra homomorphisms from a tensor power of `U(g)` are equal as soon as they agree on
the elements of `g` placed in one factor. -/
theorem tensorPower_algHom_ext {n : ℕ}
    {F F' : (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] P}
    (h : ∀ i x, F (legι k g n i x) = F' (legι k g n i x)) : F = F' := by
  refine PiTensorProduct.algHom_ext fun i => ?_
  refine hom_ext (R := k) (L := g) ?_
  ext x
  exact h i x

/-- Moving the tensor factors along `e` and then along `e'` is moving them along the composite
injection. -/
theorem legs_comp_legs {l m n : ℕ} (e : Fin l ↪ Fin m) (e' : Fin m ↪ Fin n) :
    (legs k g e').comp (legs k g e) = legs k g (e.trans e') :=
  tensorPower_algHom_ext fun i x => by
    rw [AlgHom.comp_apply, legs_apply_legι, legs_apply_legι, legs_apply_legι]
    rfl

/-- In the tensor powers of the enveloping algebra of an abelian Lie algebra, the elements of
the Lie algebra placed in the factors commute. -/
theorem legι_commute_of_isLieAbelian [IsLieAbelian g] (n : ℕ) (i j : Fin n) (x y : g) :
    Commute (legι k g n i x) (legι k g n j y) := by
  by_cases hij : i = j
  · subst hij
    rw [legι_apply, legι_apply]
    refine Commute.map ?_ _
    rw [commute_iff_lie_eq, ← LieHom.map_lie, trivial_lie_zero, map_zero]
  · exact legι_commute k g n hij x y

/-- The tensor powers of the enveloping algebra of an abelian Lie algebra are commutative. -/
theorem commute_of_isLieAbelian [IsLieAbelian g] {n : ℕ}
    (a b : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) : Commute a b := by
  have h₁ : ∀ (j : Fin n) (y : g) (a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g),
      Commute a (legι k g n j y) := fun j y a => by
    have h := tensorPower_algHom_mem (AlgHom.id k _) (Subalgebra.centralizer k {legι k g n j y})
      (fun i x => by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        exact (legι_commute_of_isLieAbelian n i j x y).symm.eq) a
    rw [AlgHom.id_apply, Subalgebra.mem_centralizer_iff] at h
    exact (h _ rfl).symm
  have h := tensorPower_algHom_mem (AlgHom.id k _) (Subalgebra.centralizer k {a})
    (fun i x => by
      rw [Subalgebra.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact (h₁ i x a).eq) b
  rw [AlgHom.id_apply, Subalgebra.mem_centralizer_iff] at h
  exact h _ rfl

end Generators

section Character

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {R : Type w} [CommRing R] [Algebra k R]

attribute [local instance] LieRing.ofAssociativeRing

/-- The algebra homomorphism from `U(g)` to a commutative algebra induced by a linear map on `g`
that vanishes on brackets. -/
noncomputable def charHom (χ : g →ₗ[k] R) (hχ : ∀ x y : g, χ ⁅x, y⁆ = 0) :
    UniversalEnvelopingAlgebra k g →ₐ[k] R :=
  lift k
    { χ with
      map_lie' := fun {x y} => by
        simp [hχ, LieRing.of_associative_ring_bracket, mul_comm] }

/-- On an element of `g` the induced homomorphism is the given linear map. -/
theorem charHom_ι (χ : g →ₗ[k] R) (hχ : ∀ x y : g, χ ⁅x, y⁆ = 0) (x : g) :
    charHom χ hχ (ι k x) = χ x := by
  simp only [charHom, lift_ι_apply]
  rfl

/-- Homomorphisms into a commutative algebra have pairwise commuting values. -/
theorem pairwise_commute_charHom (n : ℕ) (χ : Fin n → g →ₗ[k] R)
    (hχ : ∀ i, ∀ x y : g, χ i ⁅x, y⁆ = 0) :
    Pairwise fun i j => ∀ a b : UniversalEnvelopingAlgebra k g,
      Commute (charHom (χ i) (hχ i) a) (charHom (χ j) (hχ j) b) :=
  fun _ _ _ _ _ => Commute.all _ _

/-- The algebra homomorphism from the `n`-th tensor power of `U(g)` to a commutative algebra
that is induced, in the factor `i`, by the linear map `χ i` on `g`; each `χ i` vanishes on
brackets. -/
noncomputable def tensorChar (n : ℕ) (χ : Fin n → g →ₗ[k] R)
    (hχ : ∀ i, ∀ x y : g, χ i ⁅x, y⁆ = 0) :
    (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] R :=
  PiTensorProduct.liftCommute (fun i => charHom (χ i) (hχ i)) (pairwise_commute_charHom n χ hχ)

/-- On `x` placed in the factor `i` the homomorphism `tensorChar n χ` takes the value of
`χ i` at `x`. -/
theorem tensorChar_legι (n : ℕ) (χ : Fin n → g →ₗ[k] R) (hχ : ∀ i, ∀ x y : g, χ i ⁅x, y⁆ = 0)
    (i : Fin n) (x : g) : tensorChar n χ hχ (legι k g n i x) = χ i x := by
  rw [legι_apply, tensorChar, PiTensorProduct.liftCommute_single, charHom_ι]

end Character

section TensorRep

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {M : Type w} [Ring M] [Algebra k M]

/-- The three embeddings of an algebra `M` into `M ⊗ (M ⊗ M)`, as the first, second and third
factor, composed with a homomorphism `ρ` into `M`, have pairwise commuting values. -/
theorem pairwise_commute_tensorFactors (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] M) :
    Pairwise fun i j : Fin 3 => ∀ x y : UniversalEnvelopingAlgebra k g,
      Commute
        ((![(Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[k] (M ⊗[k] M)),
            Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft,
            Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight] i).comp
          ρ x)
        ((![(Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[k] (M ⊗[k] M)),
            Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft,
            Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight] j).comp
          ρ y) := by
  intro i j hij x y
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]

/-- The representation of the third tensor power of `U(g)` in `M ⊗ (M ⊗ M)` given by a
homomorphism `ρ` from `U(g)` to `M` in each factor. -/
noncomputable def tensorRep₃ (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] M) :
    (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k] M ⊗[k] (M ⊗[k] M) :=
  PiTensorProduct.liftCommute
    (fun i => (![(Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[k] (M ⊗[k] M)),
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft,
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight] i).comp ρ)
    (pairwise_commute_tensorFactors ρ)

/-- The representation `tensorRep₃ ρ` on `x` placed in the first factor. -/
theorem tensorRep₃_legι_zero (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] M) (x : g) :
    tensorRep₃ ρ (legι k g 3 0 x) = ρ (ι k x) ⊗ₜ[k] ((1 : M) ⊗ₜ[k] (1 : M)) := by
  rw [legι_apply, tensorRep₃, PiTensorProduct.liftCommute_single]
  rfl

/-- The representation `tensorRep₃ ρ` on `x` placed in the second factor. -/
theorem tensorRep₃_legι_one (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] M) (x : g) :
    tensorRep₃ ρ (legι k g 3 1 x) = (1 : M) ⊗ₜ[k] (ρ (ι k x) ⊗ₜ[k] (1 : M)) := by
  rw [legι_apply, tensorRep₃, PiTensorProduct.liftCommute_single]
  rfl

/-- The representation `tensorRep₃ ρ` on `x` placed in the third factor. -/
theorem tensorRep₃_legι_two (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] M) (x : g) :
    tensorRep₃ ρ (legι k g 3 2 x) = (1 : M) ⊗ₜ[k] ((1 : M) ⊗ₜ[k] ρ (ι k x)) := by
  rw [legι_apply, tensorRep₃, PiTensorProduct.liftCommute_single]
  rfl

end TensorRep

end UniversalEnvelopingAlgebra

namespace PowerSeries

variable {A : Type*} [Ring A]

/-- The coefficient of degree one of a product of two series with constant coefficient `1` is
the sum of their coefficients of degree one. -/
theorem coeff_one_mul_of_constantCoeff_eq_one {P Q : PowerSeries A}
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) :
    coeff 1 (P * Q) = coeff 1 P + coeff 1 Q := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons]
  simp [hP, hQ, add_comm]

/-- The inverse of an invertible series with constant coefficient `1` has constant
coefficient `1`. -/
theorem constantCoeff_inv_of_constantCoeff_eq_one (F : (PowerSeries A)ˣ)
    (hF : constantCoeff (F : PowerSeries A) = 1) :
    constantCoeff ((F⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = 1 := by
  have h := congrArg constantCoeff F.mul_inv
  rwa [map_mul, hF, one_mul, map_one] at h

/-- The coefficient of degree one of the inverse of an invertible series with constant
coefficient `1` is the opposite of its coefficient of degree one. -/
theorem coeff_one_inv_of_constantCoeff_eq_one (F : (PowerSeries A)ˣ)
    (hF : constantCoeff (F : PowerSeries A) = 1) :
    coeff 1 ((F⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = -coeff 1 (F : PowerSeries A) := by
  have h := congrArg (coeff 1) F.mul_inv
  rw [coeff_one_mul_of_constantCoeff_eq_one hF (constantCoeff_inv_of_constantCoeff_eq_one F hF),
    coeff_one, if_neg one_ne_zero] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

/-- A series with constant coefficient `1` and a prescribed coefficient of degree one, as an
invertible series. -/
theorem exists_unit_coeff_one_eq (f : A) :
    ∃ F : (PowerSeries A)ˣ, constantCoeff (F : PowerSeries A) = 1 ∧
      coeff 1 (F : PowerSeries A) = f := by
  have h : IsUnit (1 + C f * X : PowerSeries A) := by
    rw [isUnit_iff_constantCoeff]
    simp
  refine ⟨h.unit, ?_, ?_⟩
  · simp
  · simp [coeff_one]

end PowerSeries
