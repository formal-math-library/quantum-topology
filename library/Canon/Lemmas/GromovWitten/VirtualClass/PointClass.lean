/-
The equivariant classes of the fixed points of the space of divisors.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Vanishing
import Canon.Lemmas.GromovWitten.VirtualClass.HyperplaneClass
import Canon.Lemmas.GromovWitten.VirtualClass.Interpolation

/-!
# The classes of the fixed divisors

The divisor `j [0] + (r - j) [∞]` is the intersection of the coordinate hyperplanes `a_i = 0` with
`i ≠ j`.  So the product of their equivariant classes is the class of this point.  It vanishes off
the point.  For a space with an equivariant map to the divisors, the product of a class with the
pull-back of the class of the point therefore depends only on the class near the fibre.

## Main definitions

* `GromovWitten.FormSpace.coeffSet`: the complement of a coordinate hyperplane.
* `GromovWitten.pointClass`: the class of a fixed divisor.

## Main results

* `GromovWitten.mul_pullback_pointClass_eq_zero`: classes that vanish near the fibre.
* `GromovWitten.existsUnique_pointClass`: a linear form with given values on the multiples of the
  classes of the fixed divisors.
-/

open Set AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction nonzeroFormAction

section Cover

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A class that vanishes on a set pulls back to zero along every map into this set. -/
theorem pullback_eq_zero_of_mem {U : Set Y} {f : C(X, Y)} (h : ∀ x, f x ∈ U)
    {a : ComplexCohomology Y}
    (ha : ComplexCohomology.pullback ((ContinuousMap.id Y).restrict U) a = 0) :
    ComplexCohomology.pullback f a = 0 := by
  have h' : ComplexCohomology.pullback (⟨fun x => ⟨f x, h x⟩, by fun_prop⟩ : C(X, U))
      (ComplexCohomology.pullback ((ContinuousMap.id Y).restrict U) a) =
      ComplexCohomology.pullback f a := singularCohomologyRingMap_map _ _ _ _
  rw [← h', ha, map_zero]

/-- **The product over a finite cover**: if even classes vanish on open sets, their product vanishes
on the union. -/
theorem pullback_prod_eq_zero (s : Finset ι) {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    {c : ι → evenRing X}
    (hc : ∀ i ∈ s, ComplexCohomology.pullback ((ContinuousMap.id X).restrict (U i)) (c i) = 0) :
    ComplexCohomology.pullback ((ContinuousMap.id X).restrict (⋃ i ∈ s, U i))
      (∏ i ∈ s, c i : evenRing X) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact StableMappingClass.ComplexCohomology.pullback_restrict_eq_zero_of_eq_empty (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, coe_mul_evenRing, map_mul]
    refine StableMappingClass.ComplexCohomology.mul_eq_zero_of_cover
      (U := Subtype.val ⁻¹' U i) (V := Subtype.val ⁻¹' ⋃ i ∈ s, U i)
      ((hU i).preimage continuous_subtype_val)
      ((isOpen_biUnion fun i (_ : i ∈ s) => hU i).preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => ?_) ?_ ?_
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 x.2
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Or.inl hx
      · exact Or.inr (mem_iUnion₂.2 ⟨k, hk, hx⟩)
    · exact (singularCohomologyRingMap_map _ _ _ _).trans
        (pullback_eq_zero_of_mem (fun x => x.2) (hc i (Finset.mem_insert_self i s)))
    · exact (singularCohomologyRingMap_map _ _ _ _).trans (pullback_eq_zero_of_mem (fun x => x.2)
        (ih fun k hk => hc k (Finset.mem_insert_of_mem hk)))

end Cover

variable {r : ℕ}

namespace FormSpace

/-- The divisors of the polynomials whose coefficient `i` is not zero. -/
def coeffSet (i : Fin (r + 1)) : SubMulAction (Unit → ℂˣ) (FormSpace r) where
  carrier := {x | ∃ a : NonzeroForm r, a.1 i ≠ 0 ∧ mk a = x}
  smul_mem' t x := by
    rintro ⟨a, ha, rfl⟩
    exact ⟨_, (smul_eq_zero_iff_eq _).not.2 ha, (smul_mk (t, 1) a).symm⟩

/-- They form an open set. -/
theorem isOpen_coeffSet (i : Fin (r + 1)) : IsOpen (coeffSet i : Set (FormSpace r)) :=
  isOpenQuotientMap_mk.isOpenMap {a : NonzeroForm r | a.1 i ≠ 0}
    (isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const)

/-- Every divisor other than the point `j` has another coefficient that is not zero. -/
theorem exists_mem_coeffSet {j : Fin (r + 1)} {x : FormSpace r} (hx : x ≠ point j) :
    ∃ i ≠ j, x ∈ coeffSet i := by
  obtain ⟨a, rfl⟩ := isOpenQuotientMap_mk.surjective x
  by_contra! h
  have h0 : ∀ i ≠ j, a.1 i = 0 := fun i hi => by_contra fun h' => h i hi ⟨a, h', rfl⟩
  have hj : a.1 j ≠ 0 := fun h' => a.2 (funext fun i => by
    rcases eq_or_ne i j with rfl | hi
    exacts [h', h0 i hi])
  refine hx (mk_eq_mk_iff.2 ⟨Units.mk0 (a.1 j) hj, Subtype.ext (funext fun i => ?_)⟩)
  rcases eq_or_ne i j with rfl | hi
  · simp [NonzeroForm.smul_val, Units.smul_def]
  · simp [NonzeroForm.smul_val, hi, h0 i hi]

end FormSpace

/-- The class of a coordinate hyperplane is even. -/
theorem isEvenClass_coeffClass (k : ℕ) : IsEvenClass (coeffClass r k) :=
  isEvenClass_of_isPureDegree even_two ⟨_, rfl⟩

/-- The class of the divisor `j [0] + (r - j) [∞]`: the product of the classes of the coordinate
hyperplanes through it. -/
def pointClass (j : Fin (r + 1)) : evenRing (HomotopyQuotient Unit (FormSpace r)) :=
  ∏ i ∈ Finset.univ.erase j, ⟨coeffClass r i, isEvenClass_coeffClass i⟩

variable {X : Type} [TopologicalSpace X] [MulAction (Unit → ℂˣ) X] [ContinuousSMul (Unit → ℂˣ) X]
  {b : C(X, FormSpace r)} (hb : ∀ (t : Unit → ℂˣ) x, b (t • x) = t • b x)

/-- **The class of a fixed divisor vanishes off it**: if a class vanishes near the fibre of an
equivariant map, so does its product with the pull-back of the class of the point. -/
theorem mul_pullback_pointClass_eq_zero {j : Fin (r + 1)} {U : SubMulAction (Unit → ℂˣ) X}
    (hU : IsOpen (U : Set X)) (hj : ∀ x, b x = FormSpace.point j → x ∈ U)
    {a : ComplexCohomology (HomotopyQuotient Unit X)}
    (ha : ComplexCohomology.pullback (homotopyQuotientMap id (subInclusion U)
      (subInclusion_smul U)) a = 0) :
    a * ComplexCohomology.pullback (homotopyQuotientMap id b hb) (pointClass j) = 0 := by
  let V : Fin (r + 1) → Set (HomotopyQuotient Unit (FormSpace r)) := fun i =>
    range (homotopyQuotientMap id (subInclusion (FormSpace.coeffSet i)) (subInclusion_smul _))
  have hV : ∀ i, IsOpen (V i) := fun i =>
    (isOpenEmbedding_subInclusion _ (FormSpace.isOpen_coeffSet i)).isOpen_range
  have h := pullback_prod_eq_zero (Finset.univ.erase j) hV
    (c := fun i => ⟨coeffClass r i, isEvenClass_coeffClass i⟩) fun i _ =>
      (pullback_restrict_range_eq_zero_iff
        (isOpenEmbedding_subInclusion _ (FormSpace.isOpen_coeffSet i)).isEmbedding).2
          (pullback_coeffClass _ fun x => x.2)
  refine StableMappingClass.ComplexCohomology.mul_eq_zero_of_cover
    (isOpenEmbedding_subInclusion U hU).isOpen_range
    (V := homotopyQuotientMap id b hb ⁻¹' ⋃ i ∈ Finset.univ.erase j, V i)
    ((isOpen_biUnion fun i _ => hV i).preimage (ContinuousMap.continuous _))
    (eq_univ_of_forall fun z => ?_)
    ((pullback_restrict_range_eq_zero_iff (isOpenEmbedding_subInclusion U hU).isEmbedding).2 ha)
    ((singularCohomologyRingMap_map _ _ _ _).trans (pullback_eq_zero_of_mem (fun x => x.2) h))
  obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
  by_cases hx : b x = FormSpace.point j
  · exact Or.inl ⟨toHomotopyQuotient (⟨x, hj x hx⟩, e), rfl⟩
  · obtain ⟨i, hi, hm⟩ := FormSpace.exists_mem_coeffSet hx
    exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩,
      toHomotopyQuotient (⟨b x, hm⟩, e), rfl⟩)

/-- The parameter as an element of the ring of the even classes. -/
def evenParameter (X : Type) [TopologicalSpace X] [MulAction (Unit → ℂˣ) X]
    [ContinuousSMul (Unit → ℂˣ) X] : evenRing (HomotopyQuotient Unit X) :=
  ⟨borelParameter X, isEvenClass_of_isPureDegree even_two ⟨_, rfl⟩⟩

/-- The pull-back of the class of a hyperplane. -/
def evenHyperplaneClass : evenRing (HomotopyQuotient Unit X) :=
  evenPullback (homotopyQuotientMap id b hb) ⟨hyperplaneClass r, isEvenClass_coeffClass 0⟩

/-- The pull-back of the class of a fixed divisor as a product of classes of hyperplanes. -/
theorem evenPullback_pointClass (j : Fin (r + 1)) :
    evenPullback (homotopyQuotientMap id b hb) (pointClass j) =
      ∏ k ∈ Finset.univ.erase j, (evenHyperplaneClass hb - ((k : ℕ) : ℂ) • evenParameter X) := by
  rw [pointClass, map_prod]
  refine Finset.prod_congr rfl fun k _ => Subtype.ext ?_
  change ComplexCohomology.pullback (homotopyQuotientMap id b hb) (coeffClass r k) = _
  rw [coeffClass_eq, map_sub, map_smul, pullback_borelParameter]
  rfl

/-- **The interpolation at the fixed divisors**: let spaces over the fixed divisors map to the
space, with a linear form on the cohomology of each of them that takes the parameter to `t`.  There
is exactly one linear form which takes the parameter to `t` and is given by them on the multiples
of the classes of the fixed divisors. -/
theorem existsUnique_pointClass {F : Fin (r + 1) → Type} [∀ j, TopologicalSpace (F j)]
    [∀ j, MulAction (Unit → ℂˣ) (F j)] [∀ j, ContinuousSMul (Unit → ℂˣ) (F j)]
    {i : ∀ j, C(F j, X)} (hi : ∀ j (t : Unit → ℂˣ) x, i j (t • x) = t • i j x)
    (hF : ∀ j x, b (i j x) = FormSpace.point j) {B : Type*} [CommRing B] [Algebra ℂ B] (t : Bˣ)
    {L : ∀ j, ComplexCohomology (HomotopyQuotient Unit (F j)) →ₗ[ℂ] B}
    (hL : ∀ j a, L j (a * borelParameter (F j)) = t * L j a) :
    ∃! c : ComplexCohomology (HomotopyQuotient Unit X) →ₗ[ℂ] B,
      (∀ a, c (a * borelParameter X) = t * c a) ∧ ∀ j a,
        c (a * ComplexCohomology.pullback (homotopyQuotientMap id b hb) (pointClass j)) =
          L j (ComplexCohomology.pullback (homotopyQuotientMap id (i j) (hi j)) a) := by
  have hbi : ∀ j, ComplexCohomology.pullback (homotopyQuotientMap id (i j) (hi j))
      (evenHyperplaneClass hb : ComplexCohomology (HomotopyQuotient Unit X)) =
        (j : ℂ) • borelParameter (F j) := fun j =>
    (singularCohomologyRingMap_map _ _ _ _).trans (Eq.trans (congrArg
      (fun f => ComplexCohomology.pullback f (hyperplaneClass r)) (ContinuousMap.ext fun z => by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
        rfl)) (pullback_hyperplaneClass (g := b.comp (i j))
          (fun t x => (congrArg b (hi j t x)).trans (hb t _)) (hF j)))
  have key := existsUnique_interpolation_evenRing (m := fun j : Fin (r + 1) => ((j : ℕ) : ℂ))
    (fun j k hjk => Fin.ext (Nat.cast_injective hjk)) t
    (u := evenParameter X) (h := evenHyperplaneClass hb)
    (L := fun j => (L j).comp
      (ComplexCohomology.pullback (homotopyQuotientMap id (i j) (hi j))).toLinearMap)
    (fun j a => ?_) fun j a => ?_
  · simp only [← evenPullback_pointClass] at key
    exact key
  · change L j (ComplexCohomology.pullback _ (a * borelParameter X)) = _
    rw [map_mul, pullback_borelParameter, hL]
    rfl
  · change L j (ComplexCohomology.pullback _ (a * (evenHyperplaneClass hb).1)) = _
    rw [map_mul, hbi, mul_smul_comm, map_smul, hL]
    rfl

end GromovWitten
