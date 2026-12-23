import Mathlib.Algebra.Lie.BaseChange
import Canon.Lie.InvariantTensor
import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.Lie.LegPair

/-!
# Extension of scalars for tensor powers of the universal enveloping algebra

Let `g` be a Lie algebra over a commutative ring `k` and let `K` be a commutative `k`-algebra.
The tensor powers over `K` of the enveloping algebra of the Lie algebra `K ⊗ g` over `K` receive
the tensor powers of `U(g)` by the base change homomorphism, which sends an element `x` of `g`
placed in a factor to `1 ⊗ x` placed in the same factor.  A `k`-linear form `r` on `K` gives an
additive map back, the retraction; it is a map of bimodules over the tensor power of `U(g)`, and
it is a left inverse of the base change when `r 1 = 1`.  Both maps commute with the cabling maps,
with leg notation, with the coproduct and the counit in a factor and with the maps induced by
homomorphisms of Lie algebras, and they preserve invariants.  No comparison isomorphism between
the two sides is needed for this.

## Main definitions

* `LieAlgebra.extendScalarsTensor`, `LieAlgebra.extendScalarsHom`: the extension of scalars of
  a two-tensor and of a homomorphism of Lie algebras.
* `UniversalEnvelopingAlgebra.baseChange`: the base change homomorphism of tensor powers.
* `UniversalEnvelopingAlgebra.toTensor`: the comparison homomorphism to `K ⊗ U(g)^{⊗ ι}`.
* `UniversalEnvelopingAlgebra.retract`: the retraction attached to a `k`-linear form on `K`.
* `UniversalEnvelopingAlgebra.BaseChangeCompatible`: the pairs of homomorphisms over `K` and over
  `k` that commute with the base change, hence with the retractions.
-/

open scoped TensorProduct

attribute [local instance 2000] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieAlgebra

universe u v w

variable (k : Type u) [CommRing k] (K : Type w) [CommRing K] [Algebra k K]
  (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The extension of scalars of a two-tensor of `g`: the tensor `x ⊗ y` goes to
`(1 ⊗ x) ⊗ (1 ⊗ y)` in the tensor square over `K` of `K ⊗ g`. -/
noncomputable def extendScalarsTensor : g ⊗[k] g →ₗ[k] (K ⊗[k] g) ⊗[K] (K ⊗[k] g) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun x y => ((1 : K) ⊗ₜ[k] x) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] y))
      (fun x x' y => by rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
      (fun c x y => by rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul'])
      (fun x y y' => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
      (fun c x y => by rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]))

/-- The extension of scalars of a pure tensor. -/
theorem extendScalarsTensor_tmul (x y : g) :
    extendScalarsTensor k K g (x ⊗ₜ[k] y) = ((1 : K) ⊗ₜ[k] x) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] y) := rfl

/-- The bracket of `c ⊗ x` with the extension of scalars of a tensor `t` is `c` times the
extension of scalars of the bracket of `x` with `t`. -/
theorem tmul_lie_extendScalarsTensor (c : K) (x : g) (t : g ⊗[k] g) :
    ⁅(c ⊗ₜ[k] x : K ⊗[k] g), extendScalarsTensor k K g t⁆ =
      c • extendScalarsTensor k K g ⁅x, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [extendScalarsTensor_tmul, TensorProduct.LieModule.lie_tmul_right,
      TensorProduct.LieModule.lie_tmul_right, map_add, extendScalarsTensor_tmul,
      extendScalarsTensor_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one, smul_add, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add t₁ t₂ h₁ h₂ => rw [map_add, lie_add, h₁, h₂, lie_add, map_add, smul_add]

variable {k g} in
/-- The extension of scalars of a symmetric invariant tensor is symmetric and invariant. -/
theorem IsSymmInvariantTensor.extendScalars {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    IsSymmInvariantTensor K (extendScalarsTensor k K g t) := by
  refine ⟨?_, fun y => ?_⟩
  · have h : ∀ s : g ⊗[k] g, TensorProduct.comm K (K ⊗[k] g) (K ⊗[k] g)
        (extendScalarsTensor k K g s) =
          extendScalarsTensor k K g (TensorProduct.comm k g g s) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [h, ht.1]
  · induction y using TensorProduct.induction_on with
    | zero => rw [zero_lie]
    | tmul c x => rw [tmul_lie_extendScalarsTensor, ht.2, map_zero, smul_zero]
    | add y₁ y₂ h₁ h₂ => rw [add_lie, h₁, h₂, add_zero]

section Hom

variable {g} {g' : Type v} [LieRing g'] [LieAlgebra k g']

/-- The extension of scalars of a homomorphism of Lie algebras over `k`, as a homomorphism of
Lie algebras over `K`: it sends `c ⊗ x` to `c ⊗ φ x`. -/
noncomputable def extendScalarsHom (φ : g →ₗ⁅k⁆ g') : K ⊗[k] g →ₗ⁅K⁆ K ⊗[k] g' :=
  { (φ : g →ₗ[k] g').baseChange K with
    map_lie' := by
      intro x y
      show (φ : g →ₗ[k] g').baseChange K ⁅x, y⁆ =
        ⁅(φ : g →ₗ[k] g').baseChange K x, (φ : g →ₗ[k] g').baseChange K y⁆
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul t b =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
            LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LieAlgebra.ExtendScalars.bracket_tmul]
          congr 1
          exact φ.map_lie a b
        | add y₁ y₂ h₁ h₂ => rw [lie_add, map_add, map_add, h₁, h₂, lie_add]
      | add x₁ x₂ h₁ h₂ => rw [add_lie, map_add, map_add, h₁, h₂, add_lie] }

/-- The extension of scalars of a homomorphism on a pure tensor. -/
theorem extendScalarsHom_tmul (φ : g →ₗ⁅k⁆ g') (c : K) (x : g) :
    extendScalarsHom k K φ (c ⊗ₜ[k] x) = c ⊗ₜ[k] φ x := rfl

/-- The extension of scalars of two-tensors commutes with homomorphisms of Lie algebras. -/
theorem map_extendScalarsTensor (φ : g →ₗ⁅k⁆ g') (t : g ⊗[k] g) :
    TensorProduct.map (extendScalarsHom k K φ : K ⊗[k] g →ₗ[K] K ⊗[k] g')
        (extendScalarsHom k K φ : K ⊗[k] g →ₗ[K] K ⊗[k] g') (extendScalarsTensor k K g t) =
      extendScalarsTensor k K g' (TensorProduct.map (φ : g →ₗ[k] g') (φ : g →ₗ[k] g') t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end Hom

end LieAlgebra

namespace UniversalEnvelopingAlgebra

universe u v v' w

section Generators

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two ring homomorphisms out of the tensor power of `U(g)` indexed by `ι` that agree on the
scalars and on every element of `g` placed in every factor are equal. -/
theorem ringHom_ext_legAt {S : Type*} [Semiring S]
    {F G : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →+* S}
    (hc : ∀ c : k, F (algebraMap k _ c) = G (algebraMap k _ c))
    (h : ∀ (i : ι) (x : g), F (legAt k g ι i x) = G (legAt k g ι i x)) : F = G := by
  let C : Subalgebra k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
    { (RingHom.eqLocus F G).toSubsemiring with
      algebraMap_mem' := fun c => hc c }
  ext a
  exact mem_of_forall_legAt k g C h a

end Generators

section BaseChange

variable (k : Type u) [CommRing k] (K : Type w) [CommRing K] [Algebra k K]
  (g : Type v) [LieRing g] [LieAlgebra k g] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The enveloping algebra of the extension of scalars of `g` to `K`, as an algebra over `k`. -/
@[reducible] noncomputable def algebraExtendScalars :
    Algebra k (UniversalEnvelopingAlgebra K (K ⊗[k] g)) :=
  Algebra.compHom _ (algebraMap k K)

attribute [local instance] algebraExtendScalars

/-- The scalars of `k` act on the enveloping algebra of the extension of scalars through `K`. -/
theorem isScalarTower_extendScalars :
    IsScalarTower k K (UniversalEnvelopingAlgebra K (K ⊗[k] g)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] isScalarTower_extendScalars

/-- The Lie algebra homomorphism over `k` that sends `x` to `1 ⊗ x` placed in the factor `i`. -/
noncomputable def legExtendScalars (i : ι) :
    g →ₗ⁅k⁆ ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g) where
  toFun x := legAt K (K ⊗[k] g) ι i ((1 : K) ⊗ₜ[k] x)
  map_add' x y := by rw [TensorProduct.tmul_add, map_add]
  map_smul' c x := by
    rw [TensorProduct.tmul_smul, ← algebraMap_smul K c ((1 : K) ⊗ₜ[k] x), map_smul,
      algebraMap_smul]
    rfl
  map_lie' := by
    intro x y
    have h : ((1 : K) ⊗ₜ[k] ⁅x, y⁆ : K ⊗[k] g) = ⁅(1 : K) ⊗ₜ[k] x, (1 : K) ⊗ₜ[k] y⁆ := by
      rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    show legAt K (K ⊗[k] g) ι i ((1 : K) ⊗ₜ[k] ⁅x, y⁆) = _
    rw [h, legAt_lie]
    rfl

omit [Fintype ι] in
/-- The value of `legExtendScalars`. -/
theorem legExtendScalars_apply (i : ι) (x : g) :
    legExtendScalars k K g ι i x = legAt K (K ⊗[k] g) ι i ((1 : K) ⊗ₜ[k] x) := rfl

omit [Fintype ι] in
/-- The homomorphisms induced by `legExtendScalars` for different factors have commuting values. -/
theorem legExtendScalars_commute :
    Pairwise fun i j : ι => ∀ a b : UniversalEnvelopingAlgebra k g,
      Commute (lift k (legExtendScalars k K g ι i) a) (lift k (legExtendScalars k K g ι j) b) :=
  fun _ _ hij a b => lift_commute _ _ (fun _ _ => legAt_commute K (K ⊗[k] g) ι hij _ _) a b

/-- The base change homomorphism of `baseChange`, as a homomorphism of algebras over `k`. -/
noncomputable def baseChangeAlgHom :
    (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g) :=
  PiTensorProduct.liftCommute (R := k) (A := fun _ : ι => UniversalEnvelopingAlgebra k g)
    (fun i => lift k (legExtendScalars k K g ι i)) (legExtendScalars_commute k K g ι)

/-- The base change homomorphism from the tensor power of `U(g)` indexed by `ι` to the tensor
power of the enveloping algebra of the extension of scalars of `g` to `K`: an element `x` of `g`
placed in a factor goes to `1 ⊗ x` placed in the same factor. -/
noncomputable def baseChange :
    (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →+*
      ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g) :=
  (baseChangeAlgHom k K g ι).toRingHom

/-- The base change of `x` placed in the factor `i` is `1 ⊗ x` placed in the factor `i`. -/
theorem baseChange_legAt (i : ι) (x : g) :
    baseChange k K g ι (legAt k g ι i x) = legAt K (K ⊗[k] g) ι i ((1 : K) ⊗ₜ[k] x) := by
  rw [legAt_apply]
  exact (PiTensorProduct.liftCommute_single (R := k)
    (A := fun _ : ι => UniversalEnvelopingAlgebra k g)
    (fun i => lift k (legExtendScalars k K g ι i)) (legExtendScalars_commute k K g ι) i _).trans
    (lift_ι_apply k _ x)

/-- The base change of a scalar. -/
theorem baseChange_algebraMap (c : k) :
    baseChange k K g ι (algebraMap k _ c) = algebraMap K _ (algebraMap k K c) := by
  refine ((baseChangeAlgHom k K g ι).commutes c).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, algebraMap_smul]

/-- The base change is semilinear for the scalars of `k`. -/
theorem baseChange_smul (c : k) (a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    baseChange k K g ι (c • a) = algebraMap k K c • baseChange k K g ι a := by
  rw [Algebra.smul_def, map_mul, baseChange_algebraMap, ← Algebra.smul_def]

/-- The base change commutes with multiplication by rational numbers. -/
theorem baseChange_algebraMap_rat_smul [Algebra ℚ k] [Algebra ℚ K] (q : ℚ)
    (a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    baseChange k K g ι (algebraMap ℚ k q • a) = algebraMap ℚ K q • baseChange k K g ι a := by
  rw [baseChange_smul, ← RingHom.comp_apply,
    RingHom.ext_rat ((algebraMap k K).comp (algebraMap ℚ k)) (algebraMap ℚ K)]

/-- The extension of scalars of a homomorphism of Lie algebras from `g` to an associative algebra
`A` over `k`: the homomorphism of Lie algebras over `K` from `K ⊗ g` to `K ⊗ A` that sends
`c ⊗ x` to `c ⊗ f x`. -/
noncomputable def extendScalarsToAlgebra {A : Type*} [Ring A] [Algebra k A] (f : g →ₗ⁅k⁆ A) :
    K ⊗[k] g →ₗ⁅K⁆ K ⊗[k] A :=
  { (f : g →ₗ[k] A).baseChange K with
    map_lie' := by
      intro x y
      show (f : g →ₗ[k] A).baseChange K ⁅x, y⁆ =
        (f : g →ₗ[k] A).baseChange K x * (f : g →ₗ[k] A).baseChange K y -
          (f : g →ₗ[k] A).baseChange K y * (f : g →ₗ[k] A).baseChange K x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s a =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul t b =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
            LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_comm t s, ← TensorProduct.tmul_sub]
          congr 1
          exact f.map_lie a b
        | add y₁ y₂ h₁ h₂ =>
          rw [lie_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
          abel
      | add x₁ x₂ h₁ h₂ =>
        rw [add_lie, map_add, map_add, h₁, h₂, mul_add, add_mul]
        abel }

/-- The value of `extendScalarsToAlgebra` on a pure tensor. -/
theorem extendScalarsToAlgebra_tmul {A : Type*} [Ring A] [Algebra k A] (f : g →ₗ⁅k⁆ A) (c : K)
    (x : g) : extendScalarsToAlgebra k K g f (c ⊗ₜ[k] x) = c ⊗ₜ[k] f x := rfl

omit [Fintype ι] in
/-- The homomorphisms induced by the extensions of scalars of the placements in different
factors have commuting values. -/
theorem extendScalarsToAlgebra_legSumOn_commute :
    Pairwise fun i j : ι => ∀ a b : UniversalEnvelopingAlgebra K (K ⊗[k] g),
      Commute (lift K (extendScalarsToAlgebra k K g (legSumOn k g ι {i})) a)
        (lift K (extendScalarsToAlgebra k K g (legSumOn k g ι {j})) b) := by
  intro i j hij a b
  refine lift_commute _ _ (fun x y => ?_) a b
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | tmul s u =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | tmul t v =>
      rw [extendScalarsToAlgebra_tmul, extendScalarsToAlgebra_tmul, Commute, SemiconjBy,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm t s,
        (legSumOn_commute k g ι (Finset.disjoint_singleton.mpr hij) u v).eq]
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
  | add x₁ x₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂

/-- The comparison homomorphism from the tensor power of the enveloping algebra of the extension
of scalars of `g` to `K` to the extension of scalars of the tensor power of `U(g)`: an element
`c ⊗ x` of `K ⊗ g` placed in a factor goes to `c ⊗ x'`, with `x'` the element `x` placed in the
same factor. -/
noncomputable def toTensor :
    (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →ₐ[K]
      K ⊗[k] (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
  PiTensorProduct.liftCommute (R := K)
    (A := fun _ : ι => UniversalEnvelopingAlgebra K (K ⊗[k] g))
    (fun i => lift K (extendScalarsToAlgebra k K g (legSumOn k g ι {i})))
    (extendScalarsToAlgebra_legSumOn_commute k K g ι)

/-- The comparison homomorphism on an element of `K ⊗ g` placed in a factor. -/
theorem toTensor_legAt (i : ι) (y : K ⊗[k] g) :
    toTensor k K g ι (legAt K (K ⊗[k] g) ι i y) =
      extendScalarsToAlgebra k K g (legSumOn k g ι {i}) y := by
  rw [legAt_apply]
  exact (PiTensorProduct.liftCommute_single (R := K)
    (A := fun _ : ι => UniversalEnvelopingAlgebra K (K ⊗[k] g))
    (fun i => lift K (extendScalarsToAlgebra k K g (legSumOn k g ι {i})))
    (extendScalarsToAlgebra_legSumOn_commute k K g ι) i _).trans (lift_ι_apply K _ y)

/-- The comparison homomorphism on `c ⊗ x` placed in a factor. -/
theorem toTensor_legAt_tmul (i : ι) (c : K) (x : g) :
    toTensor k K g ι (legAt K (K ⊗[k] g) ι i (c ⊗ₜ[k] x)) = c ⊗ₜ[k] legAt k g ι i x := by
  rw [toTensor_legAt, extendScalarsToAlgebra_tmul, legSumOn_apply, Finset.sum_singleton]

/-- The comparison homomorphism sends the base change of `a` to `1 ⊗ a`. -/
theorem toTensor_baseChange (a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    toTensor k K g ι (baseChange k K g ι a) = (1 : K) ⊗ₜ[k] a := by
  have h : ((toTensor k K g ι : _ →+* K ⊗[k] (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).comp
      (baseChange k K g ι)) =
      (Algebra.TensorProduct.includeRight (R := k) (A := K)
        (B := ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).toRingHom := by
    refine ringHom_ext_legAt k g (fun c => ?_) (fun i x => ?_)
    · rw [RingHom.comp_apply, baseChange_algebraMap]
      refine ((toTensor k K g ι).commutes _).trans ?_
      rw [← IsScalarTower.algebraMap_apply k K]
      exact ((Algebra.TensorProduct.includeRight (R := k) (A := K)
        (B := ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).commutes c).symm
    · rw [RingHom.comp_apply, baseChange_legAt]
      exact toTensor_legAt_tmul k K g ι i 1 x
  exact RingHom.congr_fun h a

/-- The retraction of the base change attached to a `k`-linear form `r` on `K`: the additive map
from the tensor power of the enveloping algebra of the extension of scalars of `g` to `K` to the
tensor power of `U(g)` that is the comparison homomorphism followed by `c ⊗ a ↦ r c • a`. -/
noncomputable def retract (r : K →ₗ[k] k) :
    (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →+
      ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g :=
  (((TensorProduct.lid k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).toLinearMap ∘ₗ
    r.rTensor (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).toAddMonoidHom).comp
    (toTensor k K g ι).toRingHom.toAddMonoidHom

/-- The retraction is the comparison homomorphism followed by `c ⊗ a ↦ r c • a`. -/
theorem retract_apply (r : K →ₗ[k] k)
    (z : ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) :
    retract k K g ι r z = TensorProduct.lid k _ (r.rTensor _ (toTensor k K g ι z)) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The map `c ⊗ b ↦ r c • b` is a map of bimodules over the tensor power of `U(g)`. -/
theorem lid_rTensor_mul (r : K →ₗ[k] k) (a b : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    (z : K ⊗[k] (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    TensorProduct.lid k _ (r.rTensor _ (((1 : K) ⊗ₜ[k] a) * z * ((1 : K) ⊗ₜ[k] b))) =
      a * TensorProduct.lid k _ (r.rTensor _ z) * b := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, mul_smul_comm, smul_mul_assoc]
  | add z₁ z₂ h₁ h₂ =>
    rw [mul_add, add_mul, map_add, map_add, h₁, h₂, map_add, map_add, mul_add, add_mul]

/-- The retraction is a map of bimodules over the tensor power of `U(g)`. -/
theorem retract_baseChange_mul_mul (r : K →ₗ[k] k)
    (a b : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    (z : ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) :
    retract k K g ι r (baseChange k K g ι a * z * baseChange k K g ι b) =
      a * retract k K g ι r z * b := by
  rw [retract_apply, retract_apply, map_mul (toTensor k K g ι), map_mul (toTensor k K g ι),
    toTensor_baseChange, toTensor_baseChange, lid_rTensor_mul]

/-- The retraction is a map of left modules over the tensor power of `U(g)`. -/
theorem retract_baseChange_mul (r : K →ₗ[k] k)
    (a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    (z : ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) :
    retract k K g ι r (baseChange k K g ι a * z) = a * retract k K g ι r z := by
  have h := retract_baseChange_mul_mul k K g ι r a 1 z
  rwa [map_one, mul_one, mul_one] at h

/-- The retraction is a map of right modules over the tensor power of `U(g)`. -/
theorem retract_mul_baseChange (r : K →ₗ[k] k)
    (z : ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))
    (b : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    retract k K g ι r (z * baseChange k K g ι b) = retract k K g ι r z * b := by
  have h := retract_baseChange_mul_mul k K g ι r 1 b z
  rwa [map_one, one_mul, one_mul] at h

/-- The retraction attached to a form `r` with `r 1 = 1` is a left inverse of the base change. -/
theorem retract_baseChange {r : K →ₗ[k] k} (hr : r 1 = 1)
    (a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    retract k K g ι r (baseChange k K g ι a) = a := by
  rw [retract_apply, toTensor_baseChange, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hr,
    one_smul]

/-- The retraction attached to a form `r` with `r 1 = 1` sends `1` to `1`. -/
theorem retract_one {r : K →ₗ[k] k} (hr : r 1 = 1) : retract k K g ι r 1 = 1 := by
  rw [← map_one (baseChange k K g ι), retract_baseChange k K g ι hr]

/-- The base change is injective when `K` has a `k`-linear form with the value `1` at `1`. -/
theorem baseChange_injective {r : K →ₗ[k] k} (hr : r 1 = 1) :
    Function.Injective (baseChange k K g ι) :=
  Function.LeftInverse.injective (g := retract k K g ι r) (retract_baseChange k K g ι hr)

end BaseChange

section Compatible

variable {k : Type u} [CommRing k] {K : Type w} [CommRing K] [Algebra k K]
  {g : Type v} [LieRing g] [LieAlgebra k g] {g' : Type v'} [LieRing g'] [LieAlgebra k g']
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A homomorphism `F` over `k` between tensor powers of enveloping algebras and a homomorphism
`FK` over `K` between the tensor powers for the extensions of scalars are compatible when `FK`
sends `1 ⊗ x` placed in a factor to the base change of the image under `F` of `x` placed in that
factor. -/
def BaseChangeCompatible
    (FK : (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →ₐ[K]
      ⨂[K] (_ : κ), UniversalEnvelopingAlgebra K (K ⊗[k] g'))
    (F : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g') : Prop :=
  ∀ (j : ι) (x : g), FK (legAt K (K ⊗[k] g) ι j ((1 : K) ⊗ₜ[k] x)) =
    baseChange k K g' κ (F (legAt k g ι j x))

variable
    {FK : (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →ₐ[K]
      ⨂[K] (_ : κ), UniversalEnvelopingAlgebra K (K ⊗[k] g')}
    {F : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g'}

/-- Compatible homomorphisms commute with the base change. -/
theorem BaseChangeCompatible.map_baseChange (h : BaseChangeCompatible FK F)
    (a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    FK (baseChange k K g ι a) = baseChange k K g' κ (F a) := by
  have e : FK.toRingHom.comp (baseChange k K g ι) = (baseChange k K g' κ).comp F.toRingHom := by
    refine ringHom_ext_legAt k g (fun c => ?_) (fun i x => ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, baseChange_algebraMap]
      refine (FK.commutes _).trans ?_
      rw [← baseChange_algebraMap]
      exact congrArg _ (F.commutes c).symm
    · rw [RingHom.comp_apply, RingHom.comp_apply, baseChange_legAt]
      exact h i x
  exact RingHom.congr_fun e a

/-- Compatible homomorphisms commute with the comparison homomorphisms. -/
theorem BaseChangeCompatible.toTensor_map (h : BaseChangeCompatible FK F)
    (z : ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) :
    toTensor k K g' κ (FK z) =
      Algebra.TensorProduct.map (AlgHom.id K K) F (toTensor k K g ι z) := by
  have e : ((toTensor k K g' κ).comp FK).toRingHom =
      ((Algebra.TensorProduct.map (AlgHom.id K K) F).comp (toTensor k K g ι)).toRingHom := by
    refine ringHom_ext_legAt K (K ⊗[k] g) (fun c => ?_) (fun i y => ?_)
    · exact (((toTensor k K g' κ).comp FK).commutes c).trans
        (((Algebra.TensorProduct.map (AlgHom.id K K) F).comp (toTensor k K g ι)).commutes c).symm
    · show toTensor k K g' κ (FK (legAt K (K ⊗[k] g) ι i y)) =
        Algebra.TensorProduct.map (AlgHom.id K K) F (toTensor k K g ι (legAt K (K ⊗[k] g) ι i y))
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul c x =>
        have hc : (c ⊗ₜ[k] x : K ⊗[k] g) = c • ((1 : K) ⊗ₜ[k] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hc, map_smul, map_smul, map_smul, map_smul, map_smul, h i x, toTensor_baseChange,
          toTensor_legAt_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  exact RingHom.congr_fun e z

/-- Compatible homomorphisms commute with the retractions. -/
theorem BaseChangeCompatible.retract_map (h : BaseChangeCompatible FK F) (r : K →ₗ[k] k)
    (z : ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) :
    retract k K g' κ r (FK z) = F (retract k K g ι r z) := by
  rw [retract_apply, retract_apply, h.toTensor_map]
  generalize toTensor k K g ι z = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c b =>
    rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul, AlgHom.id_apply]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end Compatible



section Instances

variable (k : Type u) [CommRing k] (K : Type w) [CommRing K] [Algebra k K]
  (g : Type v) [LieRing g] [LieAlgebra k g]

section Pull

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The cabling maps over `k` and over `K` are compatible with the base change. -/
theorem baseChangeCompatible_pull (f : κ → Option ι) :
    BaseChangeCompatible (pull K (K ⊗[k] g) f) (pull k g f) := by
  intro j x
  rw [pull_legAt, pull_legAt, map_sum]
  exact Finset.sum_congr rfl fun i _ => (baseChange_legAt k K g κ i x).symm

end Pull

/-- Leg notation over `k` and over `K` is compatible with the base change. -/
theorem baseChangeCompatible_legs {m n : ℕ} (e : Fin m ↪ Fin n) :
    BaseChangeCompatible (legs K (K ⊗[k] g) e) (legs k g e) := by
  intro j x
  rw [legAt_fin, legAt_fin, legs_apply_legι, legs_apply_legι, ← legAt_fin, ← legAt_fin,
    baseChange_legAt]

/-- The coproducts in a factor over `k` and over `K` are compatible with the base change. -/
theorem baseChangeCompatible_comulAt {n : ℕ} (i : Fin n) :
    BaseChangeCompatible (comulAt K (K ⊗[k] g) i) (comulAt k g i) :=
  baseChangeCompatible_pull k K g _

/-- The counits in a factor over `k` and over `K` are compatible with the base change. -/
theorem baseChangeCompatible_counitAt {n : ℕ} (i : Fin (n + 1)) :
    BaseChangeCompatible (counitAt K (K ⊗[k] g) i) (counitAt k g i) :=
  baseChangeCompatible_pull k K g _

/-- The homomorphisms of tensor powers attached to a partial map of the indices, over `k` and
over `K`, are compatible with the base change. -/
theorem baseChangeCompatible_tensorPowerMap {m n : ℕ} (f : Fin n → Option (Fin m)) :
    BaseChangeCompatible (tensorPowerMap K (K ⊗[k] g) f) (tensorPowerMap k g f) :=
  baseChangeCompatible_pull k K g f

end Instances

section MapOn

variable (k : Type u) [CommRing k] (K : Type w) [CommRing K] [Algebra k K]
  {g g' : Type v} [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']

/-- The maps induced by a homomorphism of Lie algebras and by its extension of scalars are
compatible with the base change. -/
theorem baseChangeCompatible_mapOn (ι : Type*) [Fintype ι] [DecidableEq ι] (φ : g →ₗ⁅k⁆ g') :
    BaseChangeCompatible (mapOn K ι (LieAlgebra.extendScalarsHom k K φ)) (mapOn k ι φ) := by
  intro j x
  rw [mapOn_legAt, mapOn_legAt, LieAlgebra.extendScalarsHom_tmul, baseChange_legAt]

end MapOn

section Invariants

variable (k : Type u) [CommRing k] (K : Type w) [CommRing K] [Algebra k K]
  (g : Type v) [LieRing g] [LieAlgebra k g] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The base change of the sum of the copies of `x` in the factors of `s`. -/
theorem baseChange_legSumOn (s : Finset ι) (x : g) :
    baseChange k K g ι (legSumOn k g ι s x) =
      legSumOn K (K ⊗[k] g) ι s ((1 : K) ⊗ₜ[k] x) := by
  rw [legSumOn_apply, legSumOn_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => baseChange_legAt k K g ι i x

/-- The base change of an invariant element is invariant. -/
theorem baseChange_mem_invariantsOn {a : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g}
    (ha : a ∈ invariantsOn k g ι) :
    baseChange k K g ι a ∈ invariantsOn K (K ⊗[k] g) ι := by
  rw [invariantsOn, Subalgebra.mem_centralizer_iff] at ha ⊢
  rintro _ ⟨y, rfl⟩
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | tmul c x =>
    have hc : (c ⊗ₜ[k] x : K ⊗[k] g) = c • ((1 : K) ⊗ₜ[k] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, ← baseChange_legSumOn, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul,
      ha _ ⟨x, rfl⟩]
  | add y₁ y₂ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]

/-- The retraction of an invariant element is invariant. -/
theorem retract_mem_invariantsOn (r : K →ₗ[k] k)
    {z : ⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)}
    (hz : z ∈ invariantsOn K (K ⊗[k] g) ι) : retract k K g ι r z ∈ invariantsOn k g ι := by
  rw [invariantsOn, Subalgebra.mem_centralizer_iff] at hz ⊢
  rintro _ ⟨x, rfl⟩
  rw [← retract_baseChange_mul, ← retract_mul_baseChange, baseChange_legSumOn,
    hz _ ⟨(1 : K) ⊗ₜ[k] x, rfl⟩]

end Invariants

section Tensor

variable (k : Type u) [CommRing k] (K : Type w) [CommRing K] [Algebra k K]
  (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The base change sends `t_{ij}` to `t_{ij}` for the extension of scalars of `t`. -/
theorem baseChange_legPair (n : ℕ) (i j : Fin n) (t : g ⊗[k] g) :
    baseChange k K g (Fin n) (legPair k g n i j t) =
      legPair K (K ⊗[k] g) n i j (LieAlgebra.extendScalarsTensor k K g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [LieAlgebra.extendScalarsTensor_tmul, legPair_tmul, legPair_tmul, map_mul, ← legAt_fin,
      ← legAt_fin, baseChange_legAt, baseChange_legAt, legAt_fin, legAt_fin]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The base change sends `exp(ℏ t / 2)` to `exp(ℏ t / 2)` for the extension of scalars of
`t`. -/
theorem map_baseChange_expHalf [Algebra ℚ k] [Algebra ℚ K] (t : g ⊗[k] g) :
    PowerSeries.map (baseChange k K g (Fin 2)) (expHalf k g t) =
      expHalf K (K ⊗[k] g) (LieAlgebra.extendScalarsTensor k K g t) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_expHalf, coeff_expHalf, baseChange_algebraMap_rat_smul,
    map_pow, baseChange_legPair]

end Tensor

end UniversalEnvelopingAlgebra
