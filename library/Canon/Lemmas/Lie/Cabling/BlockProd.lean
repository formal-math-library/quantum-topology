import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.NoncommPiCoprod
import Canon.Lemmas.Lie.BlockFamily
import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.Lie.LegPair

/-!
# Products over the blocks of a Lie algebra in the tensor powers of its enveloping algebra

Let `π a` be a block family of endomorphisms of a Lie algebra `g` (`LieAlgebra.IsBlockFamily`),
indexed by a finite type: the projections of a decomposition of `g` as a product of ideals.  In
every tensor power of `U(g)` the images of the homomorphisms induced by two different members
commute, so the series with coefficients in a tensor power of `U(g)` carry the *block product*

`(x a) ↦ ∏ a, (π a)(x a)`,

a homomorphism of monoids from the families of series: products of such products are computed
block by block.  The block product commutes with the cabling maps (leg notation, coproduct and
counit in a factor, permutations of the factors), preserves the series with invariant
coefficients, and the block product of the series `exp(ℏ t_a / 2)` is `exp(ℏ t / 2)` for the sum
`t` of the images of the `t_a` in the blocks.  Hence the block product of associators of
`(g, t_a)` is an associator of `(g, t)`.

## Main definitions

* `UniversalEnvelopingAlgebra.blockProd`: the block product, a homomorphism of monoids.
* `UniversalEnvelopingAlgebra.blockProdUnits`: the block product of invertible series.

## Main results

* `UniversalEnvelopingAlgebra.mapOn_commute_mapOn`: homomorphisms of Lie algebras with commuting
  images induce homomorphisms of tensor powers with commuting images.
* `UniversalEnvelopingAlgebra.map_pull_blockProd`: the block product commutes with cabling.
* `UniversalEnvelopingAlgebra.coeff_blockProd_mem_invariants`: invariance.
* `UniversalEnvelopingAlgebra.expHalf_sum_map`: the series `exp(ℏ t / 2)` as a block product.
* `LieAlgebra.IsAlgAssociator.blockProd`: the block product of associators.
-/

open scoped TensorProduct

namespace PowerSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {R : Type*} [Ring R] [Algebra k R]

/-- The exponential law for a finite family of pairwise commuting elements: the series
`exp(ℏ (∑ a, y a) / 2)` is the product of the series `exp(ℏ y_a / 2)`. -/
theorem halfExp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → R)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute fun a => halfExp k (y a)))
    (hy : (s : Set ι).Pairwise (Function.onFun Commute y)) :
    halfExp k (∑ a ∈ s, y a) = s.noncommProd (fun a => halfExp k (y a)) comm := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, halfExp_zero, Finset.noncommProd_empty]
  | insert a s ha ih =>
    have hc : Commute (y a) (∑ b ∈ s, y b) :=
      Commute.sum_right _ _ _ fun b hb =>
        hy (Finset.mem_coe.2 (Finset.mem_insert_self a s))
          (Finset.mem_coe.2 (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    rw [Finset.sum_insert ha, Finset.noncommProd_insert_of_notMem _ _ _ _ ha, halfExp_add k hc,
      ih _ (hy.mono fun _ => Finset.mem_insert_of_mem)]

end PowerSeries

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

section Commute

variable {g' : Type v} [LieRing g'] [LieAlgebra k g'] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Two homomorphisms of Lie algebras whose images commute induce homomorphisms of the tensor
powers of the enveloping algebras whose images commute. -/
theorem mapOn_commute_mapOn {φ φ' : g →ₗ⁅k⁆ g'} (h : ∀ x y, ⁅φ x, φ' y⁆ = 0)
    (x y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    Commute (mapOn k ι φ x) (mapOn k ι φ' y) := by
  have hgen : ∀ (i j : ι) (z z' : g),
      Commute (legAt k g' ι i (φ z)) (legAt k g' ι j (φ' z')) := by
    intro i j z z'
    by_cases hij : i = j
    · subst hij
      have h1 := legAt_lie k g' ι i (φ z) (φ' z')
      rw [h, map_zero] at h1
      exact sub_eq_zero.mp h1.symm
    · exact legAt_commute k g' ι hij _ _
  have h1 : ∀ (i : ι) (z : g), Commute (legAt k g' ι i (φ z)) (mapOn k ι φ' y) := by
    intro i z
    have h2 := mem_of_forall_legAt k g
      ((Subalgebra.centralizer k {legAt k g' ι i (φ z)}).comap (mapOn k ι φ'))
      (fun j z' => by
        rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        rw [mapOn_legAt]
        exact (hgen i j z z').eq) y
    rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at h2
    exact h2 _ rfl
  have h3 := mem_of_forall_legAt k g
    ((Subalgebra.centralizer k {mapOn k ι φ' y}).comap (mapOn k ι φ))
    (fun i z => by
      rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [mapOn_legAt]
      exact (h1 i z).eq.symm) x
  rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at h3
  exact (h3 _ rfl).symm

/-- Two homomorphisms of Lie algebras whose images commute induce homomorphisms of the series
over the tensor powers of the enveloping algebras whose images commute. -/
theorem map_mapOn_commute_map_mapOn {φ φ' : g →ₗ⁅k⁆ g'} (h : ∀ x y, ⁅φ x, φ' y⁆ = 0)
    (x y : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    Commute (PowerSeries.map (mapOn k ι φ).toRingHom x)
      (PowerSeries.map (mapOn k ι φ').toRingHom y) := by
  refine PowerSeries.commute_of_forall_commute_coeff fun i j => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact mapOn_commute_mapOn k ι h _ _

/-- The homomorphism induced by a homomorphism of Lie algebras on the tensor powers sends the
diagonal copy of `x` to the diagonal copy of the image of `x`. -/
theorem mapOn_legSumOn_univ (φ : g →ₗ⁅k⁆ g') (z : g) :
    mapOn k ι φ (legSumOn k g ι Finset.univ z) = legSumOn k g' ι Finset.univ (φ z) := by
  rw [legSumOn_apply, legSumOn_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ => mapOn_legAt k ι φ a z

end Commute

section LegPair

variable {g' : Type v} [LieRing g'] [LieAlgebra k g']

/-- The homomorphism of tensor powers induced by a homomorphism `φ` of Lie algebras sends
`t_{ij}` to `((φ ⊗ φ) t)_{ij}`. -/
theorem mapOn_legPair (φ : g →ₗ⁅k⁆ g') (n : ℕ) (i j : Fin n) (t : g ⊗[k] g) :
    mapOn k (Fin n) φ (legPair k g n i j t) =
      legPair k g' n i j (TensorProduct.map (φ : g →ₗ[k] g') (φ : g →ₗ[k] g') t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, legPair_tmul, legPair_tmul, map_mul, ← legAt_fin, ← legAt_fin,
      mapOn_legAt, mapOn_legAt]
    rfl
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- The homomorphism of series induced by a homomorphism `φ` of Lie algebras sends
`exp(ℏ t / 2)` to `exp(ℏ (φ ⊗ φ) t / 2)`. -/
theorem map_mapOn_expHalf [Algebra ℚ k] (φ : g →ₗ⁅k⁆ g') (t : g ⊗[k] g) :
    PowerSeries.map (mapOn k (Fin 2) φ).toRingHom (expHalf k g t) =
      expHalf k g' (TensorProduct.map (φ : g →ₗ[k] g') (φ : g →ₗ[k] g') t) := by
  rw [expHalf_eq_halfExp, expHalf_eq_halfExp, PowerSeries.map_halfExp, mapOn_legPair]

end LegPair

section BlockProd

variable {k}
variable {A : Type*} [Fintype A] [DecidableEq A] {π : A → g →ₗ⁅k⁆ g}

/-- The homomorphisms of series induced by two different members of a block family have
commuting images. -/
theorem pairwise_commute_map_mapOn (hπ : LieAlgebra.IsBlockFamily π) (n : ℕ) :
    Pairwise fun a b : A =>
      ∀ x y : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g),
        Commute
          (((PowerSeries.map (mapOn k (Fin n) (π a)).toRingHom :
            PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →+*
              PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
            PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →*
              PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) x)
          (((PowerSeries.map (mapOn k (Fin n) (π b)).toRingHom :
            PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →+*
              PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
            PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →*
              PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) y) :=
  fun a b hab x y => map_mapOn_commute_map_mapOn k (Fin n) (hπ.lie_eq_zero a b hab) x y

/-- The block product of a block family `π` in the series over the `n`-th tensor power of
`U(g)`: the family `(x a)` of series goes to the product of the series `(π a)(x a)`, the image of
`x a` under the homomorphism induced by `π a` on the coefficients.  The factors commute, so the
product does not depend on the order, and the map is a homomorphism of monoids. -/
noncomputable def blockProd (hπ : LieAlgebra.IsBlockFamily π) (n : ℕ) :
    (A → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) →*
      PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :=
  MonoidHom.noncommPiCoprod
    (fun a => ((PowerSeries.map (mapOn k (Fin n) (π a)).toRingHom :
      PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →+*
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
      PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →*
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)))
    (pairwise_commute_map_mapOn hπ n)

/-- The block product as a product of commuting factors. -/
theorem blockProd_apply (hπ : LieAlgebra.IsBlockFamily π) (n : ℕ)
    (x : A → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
    blockProd hπ n x = Finset.univ.noncommProd
      (fun a => ((PowerSeries.map (mapOn k (Fin n) (π a)).toRingHom :
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →+*
          PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →*
          PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) (x a))
      (Pairwise.set_pairwise
        (fun ⦃a b⦄ hab => pairwise_commute_map_mapOn hπ n hab (x a) (x b)) _) :=
  MonoidHom.noncommPiCoprod_apply _ _

/-- The block product of a family with one member different from `1` is the image of this
member in its block. -/
@[simp]
theorem blockProd_mulSingle (hπ : LieAlgebra.IsBlockFamily π) (n : ℕ) (a : A)
    (y : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
    blockProd hπ n (Pi.mulSingle a y) = PowerSeries.map (mapOn k (Fin n) (π a)).toRingHom y := by
  unfold blockProd
  rw [MonoidHom.noncommPiCoprod_mulSingle]
  rfl

/-- A homomorphism of monoids that commutes with the homomorphisms induced by the members of a
block family commutes with the block product. -/
theorem map_blockProd_of_natural (hπ : LieAlgebra.IsBlockFamily π) {m n : ℕ}
    (c : PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) →*
      PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))
    (hc : ∀ a y, c (PowerSeries.map (mapOn k (Fin m) (π a)).toRingHom y) =
      PowerSeries.map (mapOn k (Fin n) (π a)).toRingHom (c y))
    (x : A → PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)) :
    c (blockProd hπ m x) = blockProd hπ n (fun a => c (x a)) := by
  have h : c.comp (blockProd hπ m) = (blockProd hπ n).comp
      (MonoidHom.pi fun a => c.comp (Pi.evalMonoidHom
        (fun _ : A => PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)) a)) := by
    refine MonoidHom.pi_ext fun a y => ?_
    rw [MonoidHom.comp_apply, blockProd_mulSingle, hc, MonoidHom.comp_apply]
    have h1 : (MonoidHom.pi fun a => c.comp (Pi.evalMonoidHom
        (fun _ : A => PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)) a))
        (Pi.mulSingle a y) = Pi.mulSingle a (c y) :=
      funext fun b => Pi.apply_mulSingle (fun _ => c) (fun _ => map_one c) a y b
    rw [h1, blockProd_mulSingle]
  exact DFunLike.congr_fun h x

/-- The block product commutes with the cabling maps. -/
theorem map_pull_blockProd (hπ : LieAlgebra.IsBlockFamily π) {m n : ℕ}
    (f : Fin n → Option (Fin m))
    (x : A → PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (pull k g f).toRingHom (blockProd hπ m x) =
      blockProd hπ n (fun a => PowerSeries.map (pull k g f).toRingHom (x a)) := by
  refine map_blockProd_of_natural hπ
    ((PowerSeries.map (pull k g f).toRingHom :
      PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) →+*
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
      PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) →*
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) (fun a y => ?_) x
  refine PowerSeries.ext fun d => ?_
  simp only [MonoidHom.coe_coe, PowerSeries.coeff_map]
  exact (mapOn_pull k (π a) f (PowerSeries.coeff d y)).symm

/-- The block product commutes with the homomorphisms of tensor powers attached to partial maps
of the indices. -/
theorem map_tensorPowerMap_blockProd (hπ : LieAlgebra.IsBlockFamily π) {m n : ℕ}
    (f : Fin n → Option (Fin m))
    (x : A → PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (tensorPowerMap k g f).toRingHom (blockProd hπ m x) =
      blockProd hπ n (fun a => PowerSeries.map (tensorPowerMap k g f).toRingHom (x a)) :=
  map_pull_blockProd hπ f x

/-- The block product commutes with the coproduct applied in a factor. -/
theorem map_comulAt_blockProd (hπ : LieAlgebra.IsBlockFamily π) {n : ℕ} (i : Fin n)
    (x : A → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (comulAt k g i).toRingHom (blockProd hπ n x) =
      blockProd hπ (n + 1) (fun a => PowerSeries.map (comulAt k g i).toRingHom (x a)) :=
  map_pull_blockProd hπ _ x

/-- The block product commutes with the counit applied in a factor. -/
theorem map_counitAt_blockProd (hπ : LieAlgebra.IsBlockFamily π) {n : ℕ} (i : Fin (n + 1))
    (x : A → PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (counitAt k g i).toRingHom (blockProd hπ (n + 1) x) =
      blockProd hπ n (fun a => PowerSeries.map (counitAt k g i).toRingHom (x a)) :=
  map_pull_blockProd hπ _ x

/-- The block product commutes with leg notation. -/
theorem map_legs_blockProd (hπ : LieAlgebra.IsBlockFamily π) {m n : ℕ} (e : Fin m ↪ Fin n)
    (x : A → PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (legs k g e).toRingHom (blockProd hπ m x) =
      blockProd hπ n (fun a => PowerSeries.map (legs k g e).toRingHom (x a)) := by
  classical
  have h := legs_eq_pull k g e
    (fun i => if h : ∃ j, e j = i then some h.choose else none) (fun i j => by
      constructor
      · intro hij
        by_cases h : ∃ j, e j = i
        · rw [dif_pos h] at hij
          rw [← Option.some.inj hij]
          exact h.choose_spec
        · rw [dif_neg h] at hij
          exact absurd hij (by simp)
      · intro hij
        have h : ∃ j, e j = i := ⟨j, hij⟩
        rw [dif_pos h]
        exact congrArg some (e.injective (h.choose_spec.trans hij.symm)))
  rw [h]
  exact map_pull_blockProd hπ _ x

/-- The block product of series with constant term `1` has constant term `1`. -/
theorem coeff_zero_blockProd (hπ : LieAlgebra.IsBlockFamily π) {n : ℕ}
    {x : A → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)}
    (hx : ∀ a, PowerSeries.coeff 0 (x a) = 1) : PowerSeries.coeff 0 (blockProd hπ n x) = 1 := by
  rw [blockProd_apply]
  refine Finset.noncommProd_induction _ _ _ (fun y => PowerSeries.coeff 0 y = 1)
    (fun y z hy hz => ?_) ?_ (fun a _ => ?_)
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hy, hz, one_mul]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
  · rw [MonoidHom.coe_coe, PowerSeries.coeff_map, hx a, map_one]

/-- The homomorphism of tensor powers induced by a member of a block family preserves
invariants. -/
theorem mapOn_mem_invariants_of_isBlockFamily (hπ : LieAlgebra.IsBlockFamily π) (a : A) {n : ℕ}
    {y : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g} (hy : y ∈ invariants k g n) :
    mapOn k (Fin n) (π a) y ∈ invariants k g n := by
  rw [invariants, Subalgebra.mem_centralizer_iff] at hy ⊢
  rintro _ ⟨z, rfl⟩
  have hz : diag k g n z = ∑ b, diag k g n (π b z) := by
    rw [← map_sum, hπ.sum_apply]
  have hd : ∀ b, diag k g n (π b z) = mapOn k (Fin n) (π b) (diag k g n z) := fun b =>
    (mapOn_legSumOn_univ k (Fin n) (π b) z).symm
  rw [hz, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hd b]
  by_cases hba : b = a
  · subst hba
    rw [← map_mul, ← map_mul, hy _ ⟨z, rfl⟩]
  · exact (mapOn_commute_mapOn k (Fin n) (hπ.lie_eq_zero b a hba) _ _).eq

/-- The block product of series with invariant coefficients has invariant coefficients. -/
theorem coeff_blockProd_mem_invariants (hπ : LieAlgebra.IsBlockFamily π) {n : ℕ}
    {x : A → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)}
    (hx : ∀ a d, PowerSeries.coeff d (x a) ∈ invariants k g n) (d : ℕ) :
    PowerSeries.coeff d (blockProd hπ n x) ∈ invariants k g n := by
  rw [blockProd_apply]
  refine Finset.noncommProd_induction _ _ _
    (fun y => ∀ d, PowerSeries.coeff d y ∈ invariants k g n)
    (fun y z hy hz => ?_) (fun d => ?_) (fun a _ d => ?_) d
  · exact fun d => coeff_mul_mem_invariantsOn k g hy hz d
  · rw [PowerSeries.coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · rw [MonoidHom.coe_coe, PowerSeries.coeff_map]
    exact mapOn_mem_invariants_of_isBlockFamily hπ a (hx a d)

/-- The block product of invertible series. -/
noncomputable def blockProdUnits (hπ : LieAlgebra.IsBlockFamily π) (n : ℕ) :
    (A → (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ) →*
      (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ :=
  (Units.map (blockProd hπ n)).comp
    (MulEquiv.piUnits
      (M := fun _ : A => PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))).symm

/-- The underlying series of the block product of invertible series. -/
theorem val_blockProdUnits (hπ : LieAlgebra.IsBlockFamily π) (n : ℕ)
    (F : A → (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ) :
    ((blockProdUnits hπ n F : (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) =
      blockProd hπ n (fun a => (F a : PowerSeries _)) :=
  rfl

/-- The inverse of the block product of invertible series is the block product of the
inverses. -/
theorem val_inv_blockProdUnits (hπ : LieAlgebra.IsBlockFamily π) (n : ℕ)
    (F : A → (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ) :
    (((blockProdUnits hπ n F)⁻¹ :
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) =
      blockProd hπ n (fun a => (((F a)⁻¹ :
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries _)) := by
  rw [← map_inv]
  rfl

end BlockProd

section ExpHalf

variable {k}
variable [Algebra ℚ k] {A : Type*} [Fintype A] [DecidableEq A] {π : A → g →ₗ⁅k⁆ g}

/-- For a block family `π` and tensors `t a`, the series `exp(ℏ t / 2)` of the sum `t` of the
images `(π a ⊗ π a)(t a)` is the block product of the series `exp(ℏ t_a / 2)`. -/
theorem expHalf_sum_map (hπ : LieAlgebra.IsBlockFamily π) (t : A → g ⊗[k] g) :
    expHalf k g (∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a)) =
      blockProd hπ 2 (fun a => expHalf k g (t a)) := by
  have hleg : ∀ a, legPair k g 2 0 1
      (TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a)) =
      mapOn k (Fin 2) (π a) (legPair k g 2 0 1 (t a)) := fun a =>
    (mapOn_legPair k (π a) 2 0 1 (t a)).symm
  have hy : ((Finset.univ : Finset A) : Set A).Pairwise (Function.onFun Commute fun a =>
      legPair k g 2 0 1 (TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a))) := by
    intro a _ b _ hab
    show Commute
      (legPair k g 2 0 1 (TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a)))
      (legPair k g 2 0 1 (TensorProduct.map (π b : g →ₗ[k] g) (π b : g →ₗ[k] g) (t b)))
    rw [hleg a, hleg b]
    exact mapOn_commute_mapOn k (Fin 2) (hπ.lie_eq_zero a b hab) _ _
  rw [blockProd_apply, expHalf_eq_halfExp, map_sum]
  symm
  refine (Finset.noncommProd_congr rfl (fun a _ => ?_) _).trans
    (PowerSeries.halfExp_sum k Finset.univ _ _ hy).symm
  rw [MonoidHom.coe_coe, map_mapOn_expHalf, expHalf_eq_halfExp]

end ExpHalf

end UniversalEnvelopingAlgebra

namespace LieAlgebra

open UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {A : Type*} [Fintype A] [DecidableEq A] {π : A → g →ₗ⁅k⁆ g}

/-- **The block product of associators.**  For a block family `π` of a Lie algebra `g` and
associators `Φ a` of `(g, t a)`, the block product of the `Φ a` is an associator of `(g, t)`,
where `t` is the sum of the images `(π a ⊗ π a)(t a)` of the tensors in the blocks. -/
theorem IsAlgAssociator.blockProd (hπ : IsBlockFamily π) {t : A → g ⊗[k] g}
    {Φ : A → PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : ∀ a, IsAlgAssociator k g (t a) (Φ a)) :
    IsAlgAssociator k g
      (∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a))
      (UniversalEnvelopingAlgebra.blockProd hπ 3 Φ) where
  invariant := coeff_blockProd_mem_invariants hπ fun a => (h a).invariant
  coeff_zero := coeff_zero_blockProd hπ fun a => (h a).coeff_zero
  counit i := by
    rw [map_counitAt_blockProd]
    have h1 : (fun a => PowerSeries.map (counitAt k g i).toRingHom (Φ a)) = 1 :=
      funext fun a => (h a).counit i
    rw [h1, map_one]
  mul_swap := by
    rw [map_tensorPowerMap_blockProd, ← map_mul]
    have h1 : Φ * (fun a => PowerSeries.map (tensorPowerMap k g
        (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom (Φ a)) = 1 :=
      funext fun a => (h a).mul_swap
    rw [h1, map_one]
  swap_mul := by
    rw [map_tensorPowerMap_blockProd, ← map_mul]
    have h1 : (fun a => PowerSeries.map (tensorPowerMap k g
        (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom (Φ a)) * Φ = 1 :=
      funext fun a => (h a).swap_mul
    rw [h1, map_one]
  pentagon := by
    simp only [map_legs_blockProd, map_comulAt_blockProd, ← map_mul]
    exact congrArg (UniversalEnvelopingAlgebra.blockProd hπ 4) (funext fun a => (h a).pentagon)
  hexagon := by
    rw [expHalf_sum_map hπ t]
    simp only [map_legs_blockProd, map_comulAt_blockProd, map_tensorPowerMap_blockProd,
      ← map_mul]
    exact congrArg (UniversalEnvelopingAlgebra.blockProd hπ 3) (funext fun a => (h a).hexagon)

end LieAlgebra
