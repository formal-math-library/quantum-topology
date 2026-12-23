import Canon.Lemmas.FurtherNotions.MathlibLinks.KacMoodyEnveloping
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Nonzero
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The free algebra modulo the Serre elements

For a Cartan datum and a commutative ring `k`, `Canon.SerreAlgebra.FreeVerma.Quot` is the quotient,
as a module, of the free algebra over `k` by the two-sided ideal of the Serre elements
`(ad f_i) ^ (1 - a i j) f_j`. The algebra `KacMoody.EnvelopingPos` over `ℚ`, the positive part of
the enveloping algebra of a Kac–Moody algebra, has generators `e_i` and Serre's relations in divided
powers. The two agree wherever both are defined: over `ℚ` the module is the algebra, and over a
commutative `ℚ`-algebra `k` it is the algebra with scalars extended to `k`.

## Main results

* `Published.Links.SerreQuotient.quotEquiv`: the isomorphism over `ℚ`. By `quotEquiv_mk` it takes
  the class of an element of the free algebra to the class of the same element.
* `Published.Links.SerreQuotient.quotBaseChangeEquiv`: the isomorphism over a `ℚ`-algebra. It keeps
  the generators, products and the unit.
-/

noncomputable section

namespace Published.Links.SerreQuotient

open Canon.SerreAlgebra KacMoody TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} (D : Canon.CartanDatum I) (k : Type*) [CommRing k]

/-- The ideal of the Serre elements is closed under multiplication from the right. -/
theorem mul_mem_serreIdeal_right {x : FreeAlgebra k I} (hx : x ∈ FreeVerma.serreIdeal D k)
    (v : FreeAlgebra k I) : x * v ∈ FreeVerma.serreIdeal D k := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, hab, u, w, rfl⟩ := hz
    exact Submodule.subset_span ⟨a, b, hab, u, w * v, by rw [mul_assoc]⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy

/-- The ideal of the Serre elements as a left ideal of the free algebra. -/
def ideal : Ideal (FreeAlgebra k I) where
  __ := (FreeVerma.serreIdeal D k).toAddSubmonoid
  smul_mem' u _ hx := FreeVerma.mul_mem_serreIdeal D k u hx

instance : (ideal D k).IsTwoSided where
  mul_mem_of_left v hx := mul_mem_serreIdeal_right D k hx v

/-- A homomorphism to an algebra over `ℚ` kills a Serre element exactly when the images of the
letters satisfy the Serre relation in divided powers. -/
theorem map_serreElement_eq_zero_iff {A : Type*} [Ring A] [Algebra k A] [Algebra ℚ A]
    (φ : FreeAlgebra k I →ₐ[k] A) (i j : I) :
    φ (FreeVerma.serreElement D k i j) = 0 ↔
      serreSum (φ (FreeAlgebra.ι k i)) (φ (FreeAlgebra.ι k j)) ((-D.a i j).toNat + 1) = 0 := by
  have h := FurtherNotions.SerreHalf.ad_pow_eq_serreSum (φ (FreeAlgebra.ι k i))
    (φ (FreeAlgebra.ι k j)) ((-D.a i j).toNat + 1)
  rw [Module.End.pow_apply] at h
  have h' : φ (FreeVerma.serreElement D k i j) = _ := (map_iterate_lie φ.toLieHom _ _ _).trans h
  rw [h', smul_eq_zero_iff_right (by positivity)]

/-- The classes of the letters modulo the ideal satisfy Serre's relations in divided powers. -/
theorem serreSum_mk_eq_zero [Algebra ℚ k] (i j : I) (hij : i ≠ j) :
    serreSum (Ideal.Quotient.mkₐ k (ideal D k) (FreeAlgebra.ι k i))
      (Ideal.Quotient.mkₐ k (ideal D k) (FreeAlgebra.ι k j))
        ((-Matrix.of D.a i j).toNat + 1) = 0 :=
  (map_serreElement_eq_zero_iff D k (Ideal.Quotient.mkₐ k (ideal D k)) i j).1 <|
    Ideal.Quotient.eq_zero_iff_mem.2 <|
      Submodule.subset_span ⟨i, j, hij, 1, 1, by rw [one_mul, mul_one]⟩

variable [Algebra ℚ k]

/-- The homomorphism from the free algebra over `k` to the positive part with scalars in `k`. -/
def toBaseChange : FreeAlgebra k I →ₐ[k] k ⊗[ℚ] EnvelopingPos (Matrix.of D.a) :=
  FreeAlgebra.lift k fun i => 1 ⊗ₜ EnvelopingPos.e _ i

/-- The value on a generator. -/
@[simp]
theorem toBaseChange_ι (i : I) :
    toBaseChange D k (FreeAlgebra.ι k i) = 1 ⊗ₜ EnvelopingPos.e (Matrix.of D.a) i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The homomorphism from the positive part with scalars in `k` to the quotient algebra. -/
def ofBaseChange : k ⊗[ℚ] EnvelopingPos (Matrix.of D.a) →ₐ[k] FreeAlgebra k I ⧸ ideal D k :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    (EnvelopingPos.lift (fun i => Ideal.Quotient.mkₐ k (ideal D k) (FreeAlgebra.ι k i))
      (serreSum_mk_eq_zero D k))
    fun r _ => by
      rw [Algebra.ofId_apply]
      exact Algebra.commute_algebraMap_left r _

/-- The composite is the quotient map. -/
theorem ofBaseChange_toBaseChange (x : FreeAlgebra k I) :
    ofBaseChange D k (toBaseChange D k x) = Ideal.Quotient.mk (ideal D k) x := by
  have h : (ofBaseChange D k).comp (toBaseChange D k) = Ideal.Quotient.mkₐ k (ideal D k) :=
    FreeAlgebra.hom_ext <| funext fun i => by
      change ofBaseChange D k (toBaseChange D k (FreeAlgebra.ι k i)) = _
      rw [toBaseChange_ι, ofBaseChange, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
        EnvelopingPos.lift_e]
      rfl
  exact AlgHom.congr_fun h x

/-- The kernel of the homomorphism to the positive part is the ideal of the Serre elements. -/
theorem ker_toBaseChange :
    LinearMap.ker (toBaseChange D k).toLinearMap = FreeVerma.serreIdeal D k := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have h := ofBaseChange_toBaseChange D k x
    rw [show toBaseChange D k x = 0 from hx, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm
  · rintro z ⟨a, b, hab, u, v, rfl⟩
    have h : toBaseChange D k (FreeVerma.serreElement D k a b) = 0 := by
      rw [map_serreElement_eq_zero_iff, toBaseChange_ι, toBaseChange_ι]
      have h1 := map_serreSum (Algebra.TensorProduct.includeRight :
        EnvelopingPos (Matrix.of D.a) →ₐ[ℚ] k ⊗[ℚ] EnvelopingPos (Matrix.of D.a))
        (EnvelopingPos.e _ a) (EnvelopingPos.e _ b) ((-D.a a b).toNat + 1)
      exact h1.symm.trans ((congrArg _ (EnvelopingPos.serre _ hab)).trans (map_zero _))
    change toBaseChange D k (u * FreeVerma.serreElement D k a b * v) = 0
    rw [map_mul, map_mul, h, mul_zero, zero_mul]

/-- The homomorphism to the positive part with scalars in `k` is onto. -/
theorem toBaseChange_surjective : Function.Surjective (toBaseChange D k) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  rintro x -
  have h : ∀ y, (1 : k) ⊗ₜ[ℚ] y ∈ (toBaseChange D k).range := fun y => by
    obtain ⟨p, rfl⟩ := EnvelopingPos.mk_surjective (Matrix.of D.a) y
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, ← Algebra.TensorProduct.algebraMap_apply']
      exact Subalgebra.algebraMap_mem ((toBaseChange D k).range.restrictScalars ℚ) r
    | grade1 i => exact ⟨FreeAlgebra.ι k i, toBaseChange_ι D k i⟩
    | mul p q hp hq =>
      rw [map_mul, ← one_mul (1 : k), ← Algebra.TensorProduct.tmul_mul_tmul]
      exact mul_mem hp hq
    | add p q hp hq =>
      rw [map_add, tmul_add]
      exact add_mem hp hq
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul r y =>
    rw [← mul_one r, ← smul_eq_mul, ← smul_tmul']
    exact Subalgebra.smul_mem _ (h y) r
  | add x y hx hy => exact add_mem hx hy

/-- Over a commutative `ℚ`-algebra `k` the quotient `Canon.SerreAlgebra.FreeVerma.Quot` of the free
algebra by the Serre elements is the positive part `KacMoody.EnvelopingPos` of the enveloping
algebra with scalars extended to `k`. -/
def quotBaseChangeEquiv : FreeVerma.Quot D k ≃ₗ[k] k ⊗[ℚ] EnvelopingPos (Matrix.of D.a) :=
  (Submodule.quotEquivOfEq _ _ (ker_toBaseChange D k).symm).trans <|
    (toBaseChange D k).toLinearMap.quotKerEquivOfSurjective (toBaseChange_surjective D k)

/-- The isomorphism takes the class of an element of the free algebra to its value at the
generators. As `toBaseChange` is an algebra homomorphism, products and the unit are kept. -/
@[simp]
theorem quotBaseChangeEquiv_mk (x : FreeAlgebra k I) :
    quotBaseChangeEquiv D k (Submodule.Quotient.mk x) = toBaseChange D k x := rfl

/-- Over `ℚ` the quotient `Canon.SerreAlgebra.FreeVerma.Quot` of the free algebra by the Serre
elements is the positive part `KacMoody.EnvelopingPos` of the enveloping algebra. -/
def quotEquiv : FreeVerma.Quot D ℚ ≃ₗ[ℚ] EnvelopingPos (Matrix.of D.a) :=
  (quotBaseChangeEquiv D ℚ).trans (TensorProduct.lid ℚ _)

/-- **The quotient of the free algebra by the Serre elements is the positive part of the enveloping
algebra**: over `ℚ` the isomorphism from `Canon.SerreAlgebra.FreeVerma.Quot` to
`KacMoody.EnvelopingPos` takes the class of every element of the free algebra to the class of the
same element. So it keeps the generators, products and the unit. -/
theorem quotEquiv_mk (x : FreeAlgebra ℚ I) :
    quotEquiv D (Submodule.Quotient.mk x) = EnvelopingPos.mk (Matrix.of D.a) x := by
  have h : (Algebra.TensorProduct.lid ℚ _).toAlgHom.comp (toBaseChange D ℚ) =
      EnvelopingPos.mk (Matrix.of D.a) :=
    FreeAlgebra.hom_ext <| funext fun i => by
      change Algebra.TensorProduct.lid ℚ _ (toBaseChange D ℚ (FreeAlgebra.ι ℚ i)) = _
      rw [toBaseChange_ι, Algebra.TensorProduct.lid_tmul, one_smul]
      rfl
  exact AlgHom.congr_fun h x

end Published.Links.SerreQuotient
