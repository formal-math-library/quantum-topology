/-
Reflections, components and projections of a root datum of a Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum

/-!
# Components of the even roots of a root datum

The notions with which the classification of the root data of Lie superalgebras is carried out:
Cartan numbers and reflections, the components of the even roots, the orbit of a vector under
the reflections of a component, and the projection to the span of a component.

## Main definitions

* `LieSuperalgebraB.SuperRootDatum.cartan D v e`: the Cartan number `2 (v, e) / (e, e)`.
* `LieSuperalgebraB.SuperRootDatum.reflect D e v`: the reflection `v - 2 (v, e) / (e, e) e`.
* `LieSuperalgebraB.SuperRootDatum.Linked D a b`: a chain of even roots from `a` to `b` in which
  consecutive members are not orthogonal.
* `LieSuperalgebraB.SuperRootDatum.component D e`: the even roots linked to `e`.
* `LieSuperalgebraB.SuperRootDatum.orbit D Φ x`: the vectors obtained from `x` by reflections in
  members of `Φ`.
* `LieSuperalgebraB.SuperRootDatum.evenSum D Φ`: the map `v ↦ ∑ (v, α) α` over the even roots
  `α` in `Φ`.
* `LieSuperalgebraB.SuperRootDatum.proj D e`: the projection to the span of the component
  of `e`.
* `LieSuperalgebraB.SuperRootDatum.componentFinset D e`, `projOrbit D e a`: the component of `e`
  and the orbit of the projection of an odd root `a`, as finite sets.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V)

/-- The Cartan number `2 (v, e) / (e, e)` of a vector `v` with respect to a vector `e`. -/
def cartan (v e : V) : K :=
  2 * D.form v e / D.form e e

/-- The reflection of the vector `v` in the vector `e`: `v - 2 (v, e) / (e, e) e`. -/
def reflect (e v : V) : V :=
  v - D.cartan v e • e

/-- The reflection in `e` subtracts from a vector the Cartan number times `e`. -/
theorem reflect_apply (e v : V) : D.reflect e v = v - D.cartan v e • e :=
  rfl

/-- The Cartan number is additive in the first vector. -/
theorem cartan_add (u v e : V) : D.cartan (u + v) e = D.cartan u e + D.cartan v e := by
  rw [cartan, cartan, cartan, map_add, LinearMap.add_apply, mul_add, add_div]

/-- The Cartan number is homogeneous in the first vector. -/
theorem cartan_smul (c : K) (v e : V) : D.cartan (c • v) e = c * D.cartan v e := by
  rw [cartan, cartan, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, mul_div_assoc]

/-- The Cartan number of the opposite vector is the opposite Cartan number. -/
theorem cartan_neg (v e : V) : D.cartan (-v) e = -D.cartan v e := by
  rw [cartan, cartan, map_neg, LinearMap.neg_apply, mul_neg, neg_div]

/-- The Cartan number of a difference is the difference of the Cartan numbers. -/
theorem cartan_sub (u v e : V) : D.cartan (u - v) e = D.cartan u e - D.cartan v e := by
  rw [sub_eq_add_neg, cartan_add, cartan_neg, sub_eq_add_neg]

/-- The Cartan number of a vector of non-zero length with respect to itself is `2`. -/
theorem cartan_self {e : V} (he : D.form e e ≠ 0) : D.cartan e e = 2 := by
  rw [cartan, mul_div_assoc, div_self he, mul_one]

/-- The reflection in `e` commutes with the multiplication by a scalar. -/
theorem reflect_smul (e : V) (c : K) (v : V) : D.reflect e (c • v) = c • D.reflect e v := by
  rw [reflect, reflect, cartan_smul, smul_sub, smul_smul]

/-- The reflection in `e` maps the opposite of a vector to the opposite of its image. -/
theorem reflect_neg (e v : V) : D.reflect e (-v) = -D.reflect e v := by
  rw [reflect, reflect, cartan_neg, neg_smul]
  abel

/-- The reflection in a vector of non-zero length maps this vector to its opposite. -/
theorem reflect_self {e : V} (he : D.form e e ≠ 0) : D.reflect e e = -e := by
  rw [reflect, D.cartan_self he, two_smul]
  abel

/-- A chain of even roots from `a` to `b` in which consecutive members are not orthogonal. -/
def Linked (a b : V) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ D.even ∧ v ∈ D.even ∧ D.form u v ≠ 0) a b

/-- The component of the even root `e`: the even roots linked to `e`. -/
def component (e : V) : Set V :=
  {b | b ∈ D.even ∧ D.Linked e b}

/-- An even root belongs to its component. -/
theorem self_mem_component {e : V} (he : e ∈ D.even) : e ∈ D.component e :=
  ⟨he, Relation.ReflTransGen.refl⟩

/-- A component consists of even roots. -/
theorem component_subset (e : V) : D.component e ⊆ D.even := fun _ hb => hb.1

/-- The component of the even root `e`, as a finite set. -/
noncomputable def componentFinset (e : V) : Finset V :=
  (D.finite_even.subset (D.component_subset e)).toFinset

/-- The members of the finite set `D.componentFinset e` are the members of the component of `e`. -/
@[simp]
theorem mem_componentFinset {e b : V} : b ∈ D.componentFinset e ↔ b ∈ D.component e :=
  Set.Finite.mem_toFinset _

/-- The finite set `D.componentFinset e` is the component of `e`. -/
@[simp]
theorem coe_componentFinset (e : V) : (D.componentFinset e : Set V) = D.component e :=
  Set.Finite.coe_toFinset _

/-- The orbit of the vector `x` under the reflections in the members of `Φ`. -/
def orbit (Φ : Set V) (x : V) : Set V :=
  {y | Relation.ReflTransGen (fun u v => ∃ e ∈ Φ, v = D.reflect e u) x y}

/-- A vector belongs to its orbit. -/
theorem self_mem_orbit (Φ : Set V) (x : V) : x ∈ D.orbit Φ x :=
  Relation.ReflTransGen.refl

/-- The orbit of `x` under the reflections in the members of `Φ` is stable under these reflections.
-/
theorem reflect_mem_orbit {Φ : Set V} {x y e : V} (hy : y ∈ D.orbit Φ x) (he : e ∈ Φ) :
    D.reflect e y ∈ D.orbit Φ x :=
  Relation.ReflTransGen.tail hy ⟨e, he, rfl⟩

open Classical in
/-- The map `v ↦ ∑ (v, α) α`, the sum over the even roots `α` that lie in `Φ`. -/
noncomputable def evenSum (Φ : Set V) : V →ₗ[K] V :=
  ∑ α ∈ D.finite_even.toFinset.filter (· ∈ Φ), (D.form.flip α).smulRight α

open Classical in
/-- The value of `D.evenSum Φ` at `v` is the sum of the vectors `(v, α) α` over the even roots `α`
in `Φ`. -/
theorem evenSum_apply (Φ : Set V) (v : V) :
    D.evenSum Φ v = ∑ α ∈ D.finite_even.toFinset.filter (· ∈ Φ), D.form v α • α := by
  rw [evenSum, LinearMap.sum_apply]
  rfl

/-- The scalar by which `v ↦ ∑ (v, α) α`, the sum over the component of the even root `e`, acts
on the span of this component. -/
noncomputable def casimir (e : V) : K :=
  D.form (D.evenSum (D.component e) e) e / D.form e e

/-- The projection to the span of the component of the even root `e`. -/
noncomputable def proj (e : V) : V →ₗ[K] V :=
  (D.casimir e)⁻¹ • D.evenSum (D.component e)

/-- The projection to the span of the component of `e` is `D.evenSum (D.component e)` divided by the
scalar `D.casimir e`. -/
theorem proj_apply (e v : V) :
    D.proj e v = (D.casimir e)⁻¹ • D.evenSum (D.component e) v :=
  rfl

open Classical in
/-- The orbit of the projection of the vector `a` to the span of the component of the even root
`e`, under the reflections of this component, cut down to the projections of the odd roots: a
finite set, which is the whole orbit when `a` is an odd root. -/
noncomputable def projOrbit (e a : V) : Finset V :=
  (D.finite_odd.image (D.proj e)).toFinset.filter
    (· ∈ D.orbit (D.component e) (D.proj e a))

/-- The members of `D.projOrbit e a` are the projections of odd roots that lie in the orbit of the
projection of `a` under the reflections of the component of `e`. -/
theorem mem_projOrbit {e a y : V} :
    y ∈ D.projOrbit e a ↔
      (∃ b ∈ D.odd, D.proj e b = y) ∧ y ∈ D.orbit (D.component e) (D.proj e a) := by
  classical
  rw [projOrbit, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_image]

end SuperRootDatum

end LieSuperalgebraB
