import Canon.Lemmas.DerivedGeometry.DGExamples.EvenClosedGenerator
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator

/-!
# An animated algebra with a homotopy group that is not finitely generated

The free commutative dg algebra over `ℚ` on infinitely many closed generators of one degree
`d > 0` has components `ℚ`, no homotopy between the degrees `0` and `d`, and in degree `d` a vector
space of infinite dimension. So the finiteness of the homotopy group in degree `d` does not follow
from the finiteness in all smaller degrees.

## Main definitions and results

* `FurtherNotions.DerivedAlgebras.manyVertex d`: the animated algebra.
* `FurtherNotions.DerivedAlgebras.finiteType_piZero_many`: its components are of finite type.
* `FurtherNotions.DerivedAlgebras.not_finite_homotopyGroup_many`: its homotopy group in degree `d` is
  not finitely generated.
* `FurtherNotions.DerivedAlgebras.exists_not_finite_homotopyGroup`: both together.
-/

noncomputable section

namespace FurtherNotions.DerivedAlgebras

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.DGExamples CommDGAlgCat
open animatedAlgebras

/-- A module that corresponds additively and semilinearly to a finitely generated one is finitely
generated. -/
theorem finite_of_semilinear {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module S N] (e : R ≃+* S) (f : M ≃+ N)
    (h : ∀ r x, f (r • x) = e r • f x) (hN : Module.Finite S N) : Module.Finite R M := by
  let g : N →ₛₗ[(e.symm : S →+* R)] M :=
    { toFun := f.symm
      map_add' := f.symm.map_add
      map_smul' := fun r x => f.injective (by
        rw [h]
        simp) }
  have : RingHomSurjective (e.symm : S →+* R) := ⟨e.symm.surjective⟩
  exact Module.Finite.of_surjective g f.symm.surjective

set_option synthInstance.maxHeartbeats 100000 in
/-- If a homotopy group is finitely generated over the components, so is the homology over that of
degree zero. -/
theorem finite_homologyModule {k : Type} [CommRing k] [Algebra ℚ k]
    {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) (n : ℕ)
    (h : Module.Finite ((piZeroChain ((toAnimated k).app m σ)).obj i)
      (homotopyGroup n ((toAnimated k).app m σ) i)) :
    Module.Finite (simplexAlgebra σ i).1.homologyZero
      ((simplexAlgebra σ i).1.homologyModule (n : ℤ)) :=
  finite_of_semilinear (piZeroEquiv σ i) (homotopyGroupEquiv σ i n)
    (homotopyGroupEquiv_smul σ i n) h

variable (d : ℕ)

/-- Infinitely many cells of degree `d` attached along zero. -/
abbrev manyCells : CellExtension (groundAlgebra ℚ) :=
  CellExtension.ofCycles (groundAlgebra ℚ) (fun _ : ℕ => d) (fun _ => 0)
    (fun _ => zero_mem _) (fun _ => map_zero _)

/-- The free algebra on infinitely many closed generators of degree `d`. -/
abbrev manyTotal : CommDGAlgCat.{0} ℚ :=
  (manyCells d).total

/-- Its vertex among semifree algebras. -/
def manyAlgebra : (DGAlgebra ℚ) _⦋0⦌ :=
  CoherentNerve.ofOrderFunctor ((Functor.const (ULift.{0} (Fin 1))).obj
    (show (semifreeAlgebras ℚ).Obj from
      ⟨manyTotal d, CellExtension.isSemifree_total _ (isSemifree_groundAlgebra ℚ)⟩))

/-- Its animated algebra. -/
def manyVertex : (animatedAlgebras ℚ) _⦋0⦌ :=
  (toAnimated ℚ).app (op ⦋0⦌) (manyAlgebra d)

/-- Every element is a cycle. -/
theorem many_d (p : (manyTotal d).obj.carrier) : (manyTotal d).obj.d p = 0 :=
  @deriv_eq_zero ℚ _ _ (groundAlgebra ℚ) (manyCells d).Index (manyCells d).order
    (manyCells d).degree (manyCells d).val (manyCells d).val_mem (fun _ => map_zero _)
    (fun _ => rfl) p

/-- The coefficient of a monomial in an element. -/
def manyCoeff (e : FreeExtension.Exponent fun _ : ℕ => d) :
    (manyTotal d).obj.carrier →ₗ[ℚ] ℚ :=
  FreeExtension.coeff (B := groundAlgebra ℚ) e

variable {d}

/-- An element of degree `m` has no monomials of another degree. -/
theorem manyCoeff_eq_zero {m : ℤ} {p : (manyTotal d).obj.carrier}
    (hp : p ∈ (manyTotal d).obj.deg m) (e : FreeExtension.Exponent fun _ : ℕ => d)
    (he : m ≠ FreeExtension.weight (fun _ : ℕ => d) e.1) : manyCoeff d e p = 0 :=
  eq_zero_of_mem_groundDeg ℚ (sub_ne_zero.2 he) (FreeExtension.mem_deg.1 hp e)

/-- The weight of an exponent is a multiple of `d`. -/
theorem weight_many (e : ℕ →₀ ℕ) :
    FreeExtension.weight (fun _ : ℕ => d) e = (e.sum fun _ r => r) * d :=
  (Finset.sum_mul _ _ _).symm

/-- Only the exponent zero has weight zero. -/
theorem eq_zero_of_weight_many (hd : 0 < d) {e : ℕ →₀ ℕ}
    (he : FreeExtension.weight (fun _ : ℕ => d) e = 0) : e = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h
  exact absurd (FreeExtension.degree_le_weight (n := fun _ : ℕ => d) hi) (by omega)

/-- An element is determined by its coefficients. -/
theorem ext_many {p q : (manyTotal d).obj.carrier}
    (h : ∀ e : FreeExtension.Exponent fun _ : ℕ => d, manyCoeff d e p = manyCoeff d e q) : p = q :=
  FreeExtension.ext (B := groundAlgebra ℚ) (n := fun _ : ℕ => d) h

/-- The coefficients of one. -/
theorem manyCoeff_one (e : FreeExtension.Exponent fun _ : ℕ => d) :
    manyCoeff d e 1 = if e.1 = 0 then 1 else 0 := by
  split_ifs with he
  · obtain ⟨e, he'⟩ := e
    obtain rfl : e = 0 := he
    exact FreeExtension.coeff_monomial_self (B := groundAlgebra ℚ) _ _
  · exact FreeExtension.coeff_monomial_of_ne (B := groundAlgebra ℚ) (Ne.symm he) _

/-- The coefficients of a scalar. -/
theorem manyCoeff_algebraMap (q : ℚ) (e : FreeExtension.Exponent fun _ : ℕ => d) :
    manyCoeff d e (algebraMap ℚ (manyTotal d).obj.carrier q) = if e.1 = 0 then q else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, manyCoeff_one]
  split_ifs <;> simp

/-- In degree zero there are only the scalars. -/
theorem exists_scalar_many (hd : 0 < d) {p : (manyTotal d).obj.carrier}
    (hp : p ∈ (manyTotal d).obj.deg 0) :
    ∃ q : ℚ, algebraMap ℚ (manyTotal d).obj.carrier q = p := by
  refine ⟨manyCoeff d ⟨0, FreeExtension.isAllowed_zero⟩ p, ext_many fun e => ?_⟩
  rw [manyCoeff_algebraMap]
  split_ifs with he
  · exact congrArg (fun e => manyCoeff d e p) (Subtype.ext he).symm
  · refine (manyCoeff_eq_zero hp e fun h => he (eq_zero_of_weight_many hd ?_)).symm
    exact_mod_cast h.symm

/-- The algebra of components is of finite type over the rationals. -/
theorem finiteType_piZero_many (hd : 0 < d) :
    Algebra.FiniteType ℚ ((piZeroChain (manyVertex d)).obj (0 : Fin 1)) :=
  Algebra.FiniteType.of_surjective (Algebra.ofId ℚ _) fun c => by
    obtain ⟨a, rfl⟩ := surjective_piZeroClass (manyAlgebra d) (0 : Fin 1) c
    obtain ⟨q, hq⟩ := exists_scalar_many hd a.2.1
    refine ⟨q, ?_⟩
    have ha : a = algebraMap ℚ (zeroCycles (manyTotal d)) q := Subtype.ext hq.symm
    exact ((congrArg (piZeroClass (manyAlgebra d) (0 : Fin 1)) ha).trans
      ((piZeroClass (manyAlgebra d) (0 : Fin 1)).commutes q)).symm

/-- In a degree below `d` the homotopy group is finitely generated. -/
theorem finite_homotopyGroup_many {j : ℕ} (hj : j < d) :
    Module.Finite ((piZeroChain (manyVertex d)).obj (0 : Fin 1))
      (homotopyGroup j (manyVertex d) (0 : Fin 1)) := by
  have key : ∃ g : homogeneousCycles (manyTotal d) (j : ℤ),
      ∀ c : homogeneousCycles (manyTotal d) (j : ℤ),
        ∃ a : zeroCycles (manyTotal d), c.1 = g.1 * a.1 := by
    obtain rfl | hj0 := Nat.eq_zero_or_pos j
    · exact ⟨homogeneousOfZero 1, fun c => ⟨⟨c.1, c.2⟩, (one_mul _).symm⟩⟩
    · refine ⟨0, fun c => ⟨0, ?_⟩⟩
      have hc : c.1 = 0 := ext_many fun e => by
        rw [map_zero]
        refine manyCoeff_eq_zero c.2.1 e fun h => ?_
        rw [weight_many] at h
        have h' : j = (e.1.sum fun _ r => r) * d := by exact_mod_cast h
        rcases Nat.eq_zero_or_pos (e.1.sum fun _ r => r) with h0 | h0
        · rw [h0, zero_mul] at h'
          omega
        · exact absurd (Nat.le_mul_of_pos_left d h0) (by omega)
      rw [hc]
      exact (zero_mul _).symm
  obtain ⟨g, hg⟩ := key
  unfold manyVertex
  exact finite_homotopyGroup_of_generator (m := op ⦋0⦌) (manyAlgebra d) (0 : Fin 1) j g hg

/-- The exponent of a single generator. -/
def singleExponent (d i : ℕ) : FreeExtension.Exponent fun _ : ℕ => d :=
  ⟨Finsupp.single i 1, fun j _ => by
    rw [Finsupp.single_apply]
    split_ifs <;> omega⟩

/-- A generator, as a cycle. -/
def manyGen (d i : ℕ) : homogeneousCycles (manyTotal d) (d : ℤ) :=
  ⟨(manyCells d).gen i, (manyCells d).gen_mem i, LinearMap.mem_ker.2 (many_d d _)⟩

/-- The coefficient of a generator at itself. -/
theorem manyCoeff_gen (i : ℕ) : manyCoeff d (singleExponent d i) (manyGen d i).1 = 1 :=
  FreeExtension.coeff_monomial_self (B := groundAlgebra ℚ) (singleExponent d i) _

/-- An element involves only finitely many generators linearly. -/
theorem finite_manyCoeff (p : (manyTotal d).obj.carrier) :
    {i | manyCoeff d (singleExponent d i) p ≠ 0}.Finite := by
  have h : (Function.support fun e : FreeExtension.Exponent fun _ : ℕ => d =>
      manyCoeff d e p).Finite := Finsupp.hasFiniteSupport
        (show FreeExtension.Exponent (fun _ : ℕ => d) →₀ ℚ from p)
  exact h.preimage (f := singleExponent d) fun i _ j _ hij =>
    Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val hij)

/-- The classes of the cycles in which a given generator does not occur linearly. -/
def avoiding (hd : 0 < d) (i : ℕ) :
    Submodule (manyTotal d).homologyZero ((manyTotal d).homologyModule (d : ℤ)) where
  carrier := {x | ∃ c : homogeneousCycles (manyTotal d) (d : ℤ),
    manyCoeff d (singleExponent d i) c.1 = 0 ∧ toHomologyModule (manyTotal d) (d : ℤ) c = x}
  zero_mem' := ⟨0, map_zero _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', (map_add (manyCoeff d (singleExponent d i)) c.1 c'.1).trans (by
      rw [hc, hc', add_zero]), map_add _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := zeroCycleClass_surjective r
    obtain ⟨q, hq⟩ := exists_scalar_many hd a.2.1
    have h : manyCoeff d (singleExponent d i) (c.1 * a.1) = 0 := by
      rw [← hq, ← Algebra.commutes, ← Algebra.smul_def, map_smul, hc, smul_zero]
    exact ⟨⟨c.1 * a.1, mul_zeroCycle_mem_cycles c.2 a⟩, h, toHomologyModule_mul _ c a⟩

theorem mem_avoiding {hd : 0 < d} {i : ℕ} {x : (manyTotal d).homologyModule (d : ℤ)} :
    x ∈ avoiding hd i ↔ ∃ c : homogeneousCycles (manyTotal d) (d : ℤ),
      manyCoeff d (singleExponent d i) c.1 = 0 ∧ toHomologyModule (manyTotal d) (d : ℤ) c = x :=
  Iff.rfl

/-- In degree `d` the homotopy group is not finitely generated over the components. -/
theorem not_finite_homotopyGroup_many (hd : 0 < d) :
    ¬Module.Finite ((piZeroChain (manyVertex d)).obj (0 : Fin 1))
      (homotopyGroup d (manyVertex d) (0 : Fin 1)) := fun h => by
  unfold manyVertex at h
  have h' : Module.Finite (manyTotal d).homologyZero ((manyTotal d).homologyModule (d : ℤ)) :=
    finite_homologyModule (m := op ⦋0⦌) (manyAlgebra d) (0 : Fin 1) d h
  obtain ⟨S, hS⟩ := h'.fg_top
  choose c hc using toHomologyModule_surjective (A := manyTotal d) (d : ℤ)
  obtain ⟨i, hi⟩ :=
    (S.finite_toSet.biUnion fun x _ => finite_manyCoeff (c x).1).infinite_compl.nonempty
  have hle : (⊤ : Submodule (manyTotal d).homologyZero _) ≤ avoiding hd i := by
    rw [← hS, Submodule.span_le]
    exact fun x hx => mem_avoiding.2
      ⟨c x, by_contra fun h => hi (Set.mem_biUnion hx h), hc x⟩
  obtain ⟨z, hz, hz'⟩ := mem_avoiding.1 (hle (Submodule.mem_top
    (x := toHomologyModule (manyTotal d) (d : ℤ) (manyGen d i))))
  rw [← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  have h0 : z.1 - (manyGen d i).1 = 0 := hw.symm.trans (many_d d w)
  exact one_ne_zero (α := ℚ) ((manyCoeff_gen i).symm.trans
    ((congrArg (manyCoeff d (singleExponent d i)) (sub_eq_zero.1 h0).symm).trans hz))

/-- For each `n > 0` there is an animated algebra whose components are of finite type and whose
homotopy groups below degree `n` are finitely generated, while the one in degree `n` is not. -/
theorem exists_not_finite_homotopyGroup {n : ℕ} (hn : 0 < n) :
    ∃ A : (animatedAlgebras ℚ) _⦋0⦌,
      Algebra.FiniteType ℚ ((piZeroChain A).obj (0 : Fin 1)) ∧
        (∀ j < n, Module.Finite ((piZeroChain A).obj (0 : Fin 1))
          (homotopyGroup j A (0 : Fin 1))) ∧
        ¬Module.Finite ((piZeroChain A).obj (0 : Fin 1)) (homotopyGroup n A (0 : Fin 1)) :=
  ⟨manyVertex n, finiteType_piZero_many hn, fun _ hj => finite_homotopyGroup_many hj,
    not_finite_homotopyGroup_many hn⟩

end FurtherNotions.DerivedAlgebras

end
