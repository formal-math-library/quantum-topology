import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Canon.Lie.EnvelopingTensorPower
import Canon.Lie.LegPair
import Canon.Lie.UniversalFormula
import Canon.Lemmas.Lie.TensorPower

/-!
# Cabling maps between tensor powers of the universal enveloping algebra

For a Lie algebra `g` over a commutative ring `k`, the tensor powers of `U(g)` indexed by finite
types carry the cabling maps `pull f` attached to partial maps `f` of the index types (an element
of `g` in the factor `j` goes to the sum of its copies in the factors of the fibre of `j`): these
contain the leg notation, the coproduct and the counit applied in a factor, and the permutations
of the factors.  The linear map `merge` multiplies the factors `(i, 0)` and `(i, 1)` of a tensor
power indexed by `ι × Fin 2`.

The file also states, as identities in the tensor powers of `U(g)`, the axioms of an associator
of a Lie algebra with a two-tensor, and their linearisation.

## Main definitions

* `UniversalEnvelopingAlgebra.pull`: the cabling maps; on the tensor powers indexed by `Fin n`
  they are `UniversalEnvelopingAlgebra.tensorPowerMap`.
* `UniversalEnvelopingAlgebra.merge`: merging pairs of factors.
* `UniversalEnvelopingAlgebra.mapOn`, `UniversalEnvelopingAlgebra.invariantsOn`: the maps induced
  by homomorphisms of Lie algebras and the invariants, for tensor powers indexed by finite types.
* `UniversalEnvelopingAlgebra.coboundary`, `UniversalEnvelopingAlgebra.IsCocycle`,
  `UniversalEnvelopingAlgebra.IsPrimitiveOperator`: the coboundary of an element of the tensor
  square, the linearised axioms of an associator, and the operators solving the coboundary
  equation.
* `LieAlgebra.IsAlgAssociator`, `LieAlgebra.IsAlgAssociatorBelow`: the axioms of an associator as
  identities in the tensor powers of `U(g)`, in all degrees and below a degree.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

section Legs

variable (ι : Type*) [DecidableEq ι]

/-- Elements in different tensor factors commute. -/
theorem singleAlgHom_commute {i j : ι} (hij : i ≠ j) (a b : UniversalEnvelopingAlgebra k g) :
    Commute
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι => UniversalEnvelopingAlgebra k g) i a)
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι => UniversalEnvelopingAlgebra k g) j b) := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply]
  exact Commute.tprod
    (Pi.mulSingle_commute (f := fun _ : ι => UniversalEnvelopingAlgebra k g) hij a b)

/-- The element `x` of `g` placed in the tensor factor `i` of the tensor power of `U(g)` indexed
by `ι`. -/
noncomputable def legAt (i : ι) : g →ₗ[k] ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g :=
  (PiTensorProduct.singleAlgHom (R := k)
    (A := fun _ : ι => UniversalEnvelopingAlgebra k g) i).toLinearMap ∘ₗ
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap

theorem legAt_apply (i : ι) (x : g) :
    legAt k g ι i x = PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g) i (UniversalEnvelopingAlgebra.ι k x) := rfl

theorem legAt_fin (n : ℕ) (i : Fin n) : legAt k g (Fin n) i = legι k g n i := rfl

theorem legAt_commute {i j : ι} (hij : i ≠ j) (x y : g) :
    Commute (legAt k g ι i x) (legAt k g ι j y) :=
  singleAlgHom_commute k g ι hij _ _

theorem legAt_lie (i : ι) (x y : g) :
    legAt k g ι i ⁅x, y⁆ =
      legAt k g ι i x * legAt k g ι i y - legAt k g ι i y * legAt k g ι i x := by
  simp only [legAt_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul]

theorem legSumOn_map_lie (s : Finset ι) (x y : g) :
    (∑ i ∈ s, legAt k g ι i) ⁅x, y⁆ =
      ⁅(∑ i ∈ s, legAt k g ι i) x, (∑ i ∈ s, legAt k g ι i) y⁆ := by
  calc (∑ i ∈ s, legAt k g ι i) ⁅x, y⁆
      = ∑ i ∈ s, (legAt k g ι i x * legAt k g ι i y - legAt k g ι i y * legAt k g ι i x) := by
        simp only [LinearMap.sum_apply, legAt_lie]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          (legAt k g ι i x * legAt k g ι j y - legAt k g ι j y * legAt k g ι i x) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_eq_single_of_mem i hi]
        intro j _ hji
        rw [(legAt_commute k g ι (Ne.symm hji) x y).eq, sub_self]
    _ = ⁅(∑ i ∈ s, legAt k g ι i) x, (∑ i ∈ s, legAt k g ι i) y⁆ := by
        simp only [LinearMap.sum_apply, LieRing.of_associative_ring_bracket, Finset.sum_mul,
          Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_comm

/-- The Lie algebra homomorphism `x ↦ ∑ i ∈ s, x⁽ⁱ⁾` from `g` to the tensor power of `U(g)`
indexed by `ι`, where `x⁽ⁱ⁾` is `x` placed in the factor `i`. -/
noncomputable def legSumOn (s : Finset ι) :
    g →ₗ⁅k⁆ ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g :=
  { (∑ i ∈ s, legAt k g ι i : g →ₗ[k] ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) with
    map_lie' := fun {x y} => legSumOn_map_lie k g ι s x y }

theorem legSumOn_apply (s : Finset ι) (x : g) :
    legSumOn k g ι s x = ∑ i ∈ s, legAt k g ι i x :=
  LinearMap.sum_apply _ _ _

theorem legSumOn_fin (n : ℕ) (s : Finset (Fin n)) : legSumOn k g (Fin n) s = legSum k g n s := rfl

theorem legSumOn_commute {s s' : Finset ι} (h : Disjoint s s') (x y : g) :
    Commute (legSumOn k g ι s x) (legSumOn k g ι s' y) := by
  rw [legSumOn_apply, legSumOn_apply]
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
  exact legAt_commute k g ι (fun hij : i = j => Finset.disjoint_left.mp h hi (hij ▸ hj)) x y

end Legs

section Pull

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
theorem pullHom_commute (f : κ → Option ι) :
    Pairwise fun j j' : ι => ∀ a b : UniversalEnvelopingAlgebra k g,
      Commute (lift k (legSumOn k g κ (Finset.univ.filter (f · = some j))) a)
        (lift k (legSumOn k g κ (Finset.univ.filter (f · = some j'))) b) :=
  fun _ _ hjj' a b => lift_commute _ _ (legSumOn_commute k g κ (Finset.disjoint_filter.mpr
    fun _ _ h1 h2 => hjj' (Option.some.inj (h1.symm.trans h2)))) a b

/-- The cabling map between tensor powers of `U(g)` attached to a partial map `f` of the index
types: an element `x` of `g` placed in the factor `j` of the source goes to the sum of `x` placed
in the factors `i` of the target with `f i = some j` (to `0` if there is none). -/
noncomputable def pull (f : κ → Option ι) :
    (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute
    (fun j => lift k (legSumOn k g κ (Finset.univ.filter (f · = some j))))
    (pullHom_commute k g f)

theorem pull_fin {m n : ℕ} (f : Fin n → Option (Fin m)) :
    pull k g f = tensorPowerMap k g f := rfl

/-- The cabling map on an element of `U(g)` placed in one factor. -/
theorem pull_single (f : κ → Option ι) (j : ι) (a : UniversalEnvelopingAlgebra k g) :
    pull k g f (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι => UniversalEnvelopingAlgebra k g) j a) =
      lift k (legSumOn k g κ (Finset.univ.filter (f · = some j))) a :=
  PiTensorProduct.liftCommute_single (ι := ι) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun j => lift k (legSumOn k g κ (Finset.univ.filter (f · = some j))))
    (pullHom_commute k g f) j a

/-- The cabling map sends `x` in the factor `j` to the sum of `x` in the factors `i` with
`f i = some j`. -/
theorem pull_legAt (f : κ → Option ι) (j : ι) (x : g) :
    pull k g f (legAt k g ι j x) =
      ∑ i ∈ Finset.univ.filter (f · = some j), legAt k g κ i x := by
  rw [legAt_apply, pull_single, lift_ι_apply, legSumOn_apply]

end Pull

section Merge

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The homomorphism from `U(g)` to the tensor square of the tensor power indexed by `ι` that
places an element in the factor `p.1` of the first tensor factor when `p.2 = 0` and of the second
tensor factor otherwise. -/
noncomputable def layerHom (p : ι × Fin 2) :
    UniversalEnvelopingAlgebra k g →ₐ[k]
      (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) ⊗[k]
        (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
  if p.2 = 0 then
    (Algebra.TensorProduct.includeLeft (R := k) (S := k)
      (A := ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
      (B := ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).comp
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι => UniversalEnvelopingAlgebra k g) p.1)
  else
    (Algebra.TensorProduct.includeRight (R := k)
      (A := ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
      (B := ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)).comp
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι => UniversalEnvelopingAlgebra k g) p.1)

omit [Fintype ι] in
theorem layerHom_zero (i : ι) (a : UniversalEnvelopingAlgebra k g) :
    layerHom k g ι (i, 0) a = (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g) i a) ⊗ₜ[k] 1 := by
  simp [layerHom]

omit [Fintype ι] in
theorem layerHom_one (i : ι) (a : UniversalEnvelopingAlgebra k g) :
    layerHom k g ι (i, 1) a = 1 ⊗ₜ[k] (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g) i a) := by
  simp [layerHom]

omit [Fintype ι] in
theorem layerHom_commute :
    Pairwise fun p p' : ι × Fin 2 => ∀ a b : UniversalEnvelopingAlgebra k g,
      Commute (layerHom k g ι p a) (layerHom k g ι p' b) := by
  intro p p' hpp' a b
  have hfin : ∀ e : Fin 2, e ≠ 0 → e = 1 := by decide
  unfold layerHom
  by_cases h : p.2 = 0 <;> by_cases h' : p'.2 = 0
  · have h1 : p.1 ≠ p'.1 := fun h1 => hpp' (Prod.ext h1 (h.trans h'.symm))
    simp only [h, h', if_true, AlgHom.comp_apply]
    exact (singleAlgHom_commute k g ι h1 a b).map _
  · simp only [h, h', if_true, if_false, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
  · simp only [h, h', if_true, if_false, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
  · have h1 : p.1 ≠ p'.1 := fun h1 =>
      hpp' (Prod.ext h1 ((hfin _ h).trans (hfin _ h').symm))
    simp only [h, h', if_false, AlgHom.comp_apply]
    exact (singleAlgHom_commute k g ι h1 a b).map _

/-- The homomorphism from the tensor power of `U(g)` indexed by `ι × Fin 2` to the tensor square
of the tensor power indexed by `ι` that sends the factor `(i, 0)` to the factor `i` of the first
tensor factor and the factor `(i, 1)` to the factor `i` of the second. -/
noncomputable def splitLayers :
    (⨂[k] (_ : ι × Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) ⊗[k]
        (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
  PiTensorProduct.liftCommute (layerHom k g ι) (layerHom_commute k g ι)

theorem splitLayers_single (p : ι × Fin 2) (a : UniversalEnvelopingAlgebra k g) :
    splitLayers k g ι (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι × Fin 2 => UniversalEnvelopingAlgebra k g) p a) = layerHom k g ι p a :=
  PiTensorProduct.liftCommute_single (ι := ι × Fin 2)
    (A := fun _ => UniversalEnvelopingAlgebra k g) (layerHom k g ι) (layerHom_commute k g ι) p a

/-- Merging pairs of tensor factors: the linear map from the tensor power of `U(g)` indexed by
`ι × Fin 2` to the tensor power indexed by `ι` that multiplies the factor `(i, 0)` with the factor
`(i, 1)`, in this order, for every `i`. -/
noncomputable def merge :
    (⨂[k] (_ : ι × Fin 2), UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g :=
  LinearMap.mul' k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) ∘ₗ
    (splitLayers k g ι).toLinearMap

theorem merge_apply (x : ⨂[k] (_ : ι × Fin 2), UniversalEnvelopingAlgebra k g) :
    merge k g ι x =
      LinearMap.mul' k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) (splitLayers k g ι x) :=
  rfl

end Merge

section MapOn

variable {g} {g' : Type v} [LieRing g'] [LieAlgebra k g'] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The homomorphism between the tensor powers of `U(g)` and `U(g')` indexed by `ι` that is
induced by a homomorphism `f : g → g'` of Lie algebras: an element `x` of `g` placed in a factor
goes to `f x` placed in the same factor. -/
noncomputable def mapOn (f : g →ₗ⁅k⁆ g') :
    (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g' :=
  PiTensorProduct.liftCommute (ι := ι) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun i => (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g') i).comp
        (lift k ((UniversalEnvelopingAlgebra.ι k).comp f)))
    (fun _ _ hij _ _ => singleAlgHom_commute k g' ι hij _ _)

theorem mapOn_single (f : g →ₗ⁅k⁆ g') (i : ι) (a : UniversalEnvelopingAlgebra k g) :
    mapOn k ι f (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι => UniversalEnvelopingAlgebra k g) i a) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : ι => UniversalEnvelopingAlgebra k g') i
        (lift k ((UniversalEnvelopingAlgebra.ι k).comp f) a) :=
  PiTensorProduct.liftCommute_single (ι := ι) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun i => (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : ι => UniversalEnvelopingAlgebra k g') i).comp
        (lift k ((UniversalEnvelopingAlgebra.ι k).comp f)))
    (fun _ _ hij _ _ => singleAlgHom_commute k g' ι hij _ _) i a

theorem mapOn_legAt (f : g →ₗ⁅k⁆ g') (i : ι) (x : g) :
    mapOn k ι f (legAt k g ι i x) = legAt k g' ι i (f x) := by
  rw [legAt_apply, mapOn_single, lift_ι_apply, legAt_apply]
  rfl

end MapOn

theorem mapOn_fin {g₁ g₂ : Type u} [LieRing g₁] [LieAlgebra k g₁] [LieRing g₂] [LieAlgebra k g₂]
    (f : g₁ →ₗ⁅k⁆ g₂) (n : ℕ) : mapOn k (Fin n) f = mapTensorPower k f n := rfl

section Invariants

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The invariants of the diagonal adjoint action of `g` on the tensor power of `U(g)` indexed by
`ι`: the elements commuting with `∑ i, x⁽ⁱ⁾` for every `x` in `g`. -/
noncomputable def invariantsOn :
    Subalgebra k (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
  Subalgebra.centralizer k (Set.range (legSumOn k g ι Finset.univ))

theorem invariantsOn_fin (n : ℕ) : invariantsOn k g (Fin n) = invariants k g n := rfl

end Invariants

section Cocycle

/-- The coboundary `1 ⊗ f - (Δ ⊗ id) f + (id ⊗ Δ) f - f ⊗ 1` of an element `f` of the tensor
square of `U(g)`. -/
noncomputable def coboundary :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g :=
  (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toLinearMap
    - (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toLinearMap
    + (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toLinearMap
    - (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toLinearMap

/-- The linearised axioms of an associator for an element `ψ` of the third tensor power of
`U(g)`: the linearised pentagon and hexagon relations, and vanishing when the counit is applied
in a factor. -/
structure IsCocycle (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) : Prop where
  /-- The linearised pentagon relation. -/
  pentagon : pull k g (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull k g (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull k g (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull k g (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull k g (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) ψ = 0
  /-- The linearised hexagon relation. -/
  hexagon : pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) ψ + ψ =
      pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ
  /-- Applying the counit in a factor gives zero. -/
  empty : ∀ i : Fin 3, pull k g (fun a : Fin 3 => if a = i then none else some a) ψ = 0

/-- An operator that solves the coboundary equation for the linearised axioms of an associator:
it sends every cocycle `ψ` to a symmetric element of the tensor square whose coboundary is `ψ`
and on which the counit applied in either factor vanishes, and it preserves invariants. -/
structure IsPrimitiveOperator
    (P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) : Prop where
  /-- The coboundary of `P ψ` is `ψ`, for a cocycle `ψ`. -/
  coboundary : ∀ ψ, IsCocycle k g ψ → coboundary k g (P ψ) = ψ
  /-- `P ψ` is symmetric. -/
  symm : ∀ ψ, IsCocycle k g ψ →
    pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (P ψ) = P ψ
  /-- The counit applied in either factor of `P ψ` gives zero. -/
  counit : ∀ ψ, IsCocycle k g ψ → ∀ i : Fin 2, counitAt k g i (P ψ) = 0
  /-- `P` preserves invariants. -/
  invariant : ∀ ψ ∈ invariants k g 3, P ψ ∈ invariants k g 2
  /-- `P` sends `0` to `0`. -/
  map_zero : P 0 = 0

end Cocycle

end UniversalEnvelopingAlgebra

namespace PowerSeries

/-- Two power series agree below degree `n`: their coefficients of degree less than `n` are
equal. -/
def EqBelow {A : Type*} [Semiring A] (n : ℕ) (a b : PowerSeries A) : Prop :=
  ∀ d < n, coeff d a = coeff d b

end PowerSeries

namespace LieAlgebra

universe u v

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type v) [LieRing g] [LieAlgebra k g]

open UniversalEnvelopingAlgebra

/-- The axioms of an associator of `(g, t)` as identities in the tensor powers of `U(g)`, below
degree `n`: the series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` has invariant coefficients and constant term `1`,
the counit applied in any factor sends it to `1`, `Φ^{321}` is its inverse, and it satisfies the
pentagon relation and the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` with `R = exp(ℏ t / 2)`; every condition is
required for the coefficients of degree less than `n` only. -/
structure IsAlgAssociatorBelow (n : ℕ) (t : g ⊗[k] g)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) : Prop where
  /-- The coefficients of `Φ` of degree less than `n` are invariant. -/
  invariant : ∀ d < n, PowerSeries.coeff d Φ ∈ invariants k g 3
  /-- The constant term of `Φ` is `1`. -/
  coeff_zero : PowerSeries.coeff 0 Φ = 1
  /-- The counit applied in any factor sends `Φ` to `1`. -/
  counit : ∀ i : Fin 3, PowerSeries.EqBelow n (PowerSeries.map (counitAt k g i).toRingHom Φ) 1
  /-- `Φ · Φ^{321} = 1`. -/
  mul_swap : PowerSeries.EqBelow n
    (Φ * PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ) 1
  /-- `Φ^{321} · Φ = 1`. -/
  swap_mul : PowerSeries.EqBelow n
    (PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ) 1
  /-- The pentagon relation. -/
  pentagon : PowerSeries.EqBelow n
    (PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ)
    (PowerSeries.map (comulAt k g 2).toRingHom Φ * PowerSeries.map (comulAt k g 0).toRingHom Φ)
  /-- The hexagon relation. -/
  hexagon : PowerSeries.EqBelow n
    (PowerSeries.map
        (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
      PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ)
    (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
      PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t))

/-- The axioms of an associator of `(g, t)` as identities in the tensor powers of `U(g)`: the
series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` has invariant coefficients and constant term `1`, the counit
applied in any factor sends it to `1`, `Φ^{321}` is its inverse, and it satisfies the pentagon
relation and the hexagon relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` with
`R = exp(ℏ t / 2)`. -/
structure IsAlgAssociator (t : g ⊗[k] g)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) : Prop where
  /-- The coefficients of `Φ` are invariant. -/
  invariant : ∀ d, PowerSeries.coeff d Φ ∈ invariants k g 3
  /-- The constant term of `Φ` is `1`. -/
  coeff_zero : PowerSeries.coeff 0 Φ = 1
  /-- The counit applied in any factor sends `Φ` to `1`. -/
  counit : ∀ i : Fin 3, PowerSeries.map (counitAt k g i).toRingHom Φ = 1
  /-- `Φ · Φ^{321} = 1`. -/
  mul_swap : Φ * PowerSeries.map
    (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ = 1
  /-- `Φ^{321} · Φ = 1`. -/
  swap_mul : PowerSeries.map
    (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ = 1
  /-- The pentagon relation. -/
  pentagon :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ * PowerSeries.map (comulAt k g 0).toRingHom Φ
  /-- The hexagon relation. -/
  hexagon :
    PowerSeries.map
        (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
      PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
    PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
      PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t)

end LieAlgebra
