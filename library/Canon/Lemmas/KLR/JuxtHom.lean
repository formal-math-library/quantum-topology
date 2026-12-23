import Canon.KLR.Grading
import Canon.KLR.Juxtaposition
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KTheory.GradedProduct
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Placing diagrams side by side as a biadditive map, and the graded trace for `R(0)`

The map `(x, y) ↦ ι_{ν,ν'}(x ⊗ y)` of Khovanov–Lauda–Rouquier algebras as a biadditive map that
is multiplicative and adds degrees, the form in which it induces products of Grothendieck
groups. For `ν = 0` the algebra `R(0)` is `k` in degree `0`, so the identification
`R(0) → k` gives a graded trace on the Grothendieck group of `R(0)`; it is multiplicative for
the product induced by placing diagrams side by side.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

omit [Fact (IsHomogeneous c Q)] in
/-- A cast along an equality of multisets is the identification of `R(ν)` with `R(μ)`. -/
theorem cast_eq_congr {ν μ : Multiset I} (h : ν = μ) (x : KLRAlgebra Q ν) :
    cast (congrArg (KLRAlgebra Q) h) x = congr Q h x := by
  subst h
  rfl

/-- The map `(x, y) ↦ ι_{ν,ν'}(x ⊗ y)` that places a diagram of `R(ν)` to the left of a diagram
of `R(ν')`, as a biadditive map. -/
noncomputable def juxtHom (ν ν' : Multiset I) :
    KLRAlgebra Q ν →+ KLRAlgebra Q ν' →+ KLRAlgebra Q (ν + ν') :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => juxt Q ν ν' (x ⊗ₜ[k] y))
      (fun y y' => by rw [TensorProduct.tmul_add, map_add]))
    (fun x x' => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, TensorProduct.add_tmul,
        map_add])

omit [Fact (IsHomogeneous c Q)] in
theorem juxtHom_apply (ν ν' : Multiset I) (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν') :
    juxtHom Q ν ν' x y = juxt Q ν ν' (x ⊗ₜ[k] y) :=
  rfl

omit [Fact (IsHomogeneous c Q)] in
/-- Placing diagrams side by side is multiplicative. -/
theorem juxtHom_mul (ν ν' : Multiset I) (x x' : KLRAlgebra Q ν) (y y' : KLRAlgebra Q ν') :
    juxtHom Q ν ν' (x * x') (y * y') = juxtHom Q ν ν' x y * juxtHom Q ν ν' x' y' := by
  rw [juxtHom_apply, juxtHom_apply, juxtHom_apply, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

omit [Fact (IsHomogeneous c Q)] in
/-- Placing diagrams side by side adds degrees. -/
theorem juxtHom_mem_grading (ν ν' : Multiset I) (m n : ℤ) (x : KLRAlgebra Q ν)
    (y : KLRAlgebra Q ν') (hx : x ∈ grading c Q ν m) (hy : y ∈ grading c Q ν' n) :
    juxtHom Q ν ν' x y ∈ grading c Q (ν + ν') (m + n) := by
  rw [juxtHom_apply]
  exact juxt_mem_grading Q c hx hy

/-- In `R(0) = k` a homogeneous element of nonzero degree is `0`. -/
theorem eq_zero_of_mem_grading_zero {m : ℤ} (hm : m ≠ 0) {x : KLRAlgebra Q (0 : Multiset I)}
    (hx : x ∈ grading c Q 0 m) : x = 0 := by
  obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q).2 x
  have h0 : algebraMap k (KLRAlgebra Q (0 : Multiset I)) r ∈ grading c Q 0 0 :=
    SetLike.algebraMap_mem_graded (grading c Q 0) r
  rw [← DirectSum.decompose_of_mem_same (grading c Q 0) h0]
  exact DirectSum.decompose_of_mem_ne (grading c Q 0) hx hm

/-- In `R(0) = k` there is no nonzero homogeneous element of nonzero degree. -/
theorem grading_zero_of_ne {m : ℤ} (hm : m ≠ 0) : grading c Q (0 : Multiset I) m = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx => eq_zero_of_mem_grading_zero c Q hm hx

omit [Fact (IsHomogeneous c Q)] in
/-- Every element of `R(0) = k` is homogeneous of degree `0`. -/
theorem grading_zero_zero : grading c Q (0 : Multiset I) 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q).2 x
  exact SetLike.algebraMap_mem_graded (grading c Q 0) r

omit [Fact (IsHomogeneous c Q)] in
/-- The identification of `k` with `R(0)` as a linear equivalence. -/
noncomputable def baseEquiv : k ≃ₗ[k] KLRAlgebra Q (0 : Multiset I) :=
  LinearEquiv.ofBijective (Algebra.linearMap k (KLRAlgebra Q (0 : Multiset I)))
    (algebraMap_zero_bijective Q)

omit [Fact (IsHomogeneous c Q)] in
/-- `R(0) = k` is a finitely generated module over `k`. -/
theorem finite_zero : Module.Finite k (KLRAlgebra Q (0 : Multiset I)) :=
  Module.Finite.equiv (baseEquiv Q)

omit [Fact (IsHomogeneous c Q)] in
/-- `R(0) = k` has rank one over `k`. -/
theorem finrank_zero [Nontrivial k] : Module.finrank k (KLRAlgebra Q (0 : Multiset I)) = 1 :=
  (LinearEquiv.finrank_eq (baseEquiv Q)).symm.trans (Module.finrank_self k)

omit [Fact (IsHomogeneous c Q)] in
/-- The identification `R(0) = k` turns placing diagrams of `R(0)` side by side into the
product of `k`. -/
theorem toBase_juxt (a b : KLRAlgebra Q (0 : Multiset I)) :
    toBase Q (congr Q (zero_add 0) (juxt Q 0 0 (a ⊗ₜ[k] b))) = toBase Q a * toBase Q b := by
  obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q).2 a
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, map_smul,
    juxt_one_tmul, map_smul, map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one]

open KTheory.GradedK0 IdemModule

/-- The identification `R(0) = k` vanishes on the elements of nonzero degree. -/
theorem toBase_eq_zero_of_mem_grading (m : ℤ) (a : KLRAlgebra Q (0 : Multiset I)) (hm : m ≠ 0)
    (ha : a ∈ grading c Q 0 m) : (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k) a = 0 := by
  rw [eq_zero_of_mem_grading_zero c Q hm ha, map_zero]

/-- The graded trace on the Grothendieck group of `R(0) = k` is multiplicative for the product
induced by placing diagrams side by side. -/
theorem gradedTrace_extProd_zero (x y : KTheory.GradedK0 (grading c Q (0 : Multiset I))) :
    gradedTrace (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k)
        (toBase_eq_zero_of_mem_grading c Q)
        (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0)
          (extProd (juxtHom Q 0 0) (juxtHom_mul Q 0 0) (juxtHom_mem_grading c Q 0 0) x y)) =
      gradedTrace (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k)
          (toBase_eq_zero_of_mem_grading c Q) x *
        gradedTrace (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k)
          (toBase_eq_zero_of_mem_grading c Q) y := by
  have key : (AddMonoidHom.compHom ((gradedTrace (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k)
      (toBase_eq_zero_of_mem_grading c Q)).comp
      (castHom (fun ν : Multiset I => grading c Q ν) (zero_add 0)))).comp
        (extProd (juxtHom Q 0 0) (juxtHom_mul Q 0 0) (juxtHom_mem_grading c Q 0 0)) =
      (AddMonoidHom.compHom' (gradedTrace (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k)
        (toBase_eq_zero_of_mem_grading c Q))).comp
        ((AddMonoidHom.mul (R := LaurentPolynomial k)).comp
          (gradedTrace (toBase Q : KLRAlgebra Q (0 : Multiset I) →+* k)
            (toBase_eq_zero_of_mem_grading c Q))) := by
    refine hom_ext_ofIdem fun n P => ?_
    refine hom_ext_ofIdem fun n' P' => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply,
      AddMonoidHom.compHom'_apply_apply, AddMonoidHom.mul_apply, extProd_ofIdem,
      castHom_ofIdem]
    rw [ofIdem_eq_ofMatrix, ofIdem_eq_ofMatrix, ofIdem_eq_ofMatrix, gradedTrace_ofMatrix,
      gradedTrace_ofMatrix, gradedTrace_ofMatrix, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [castDatum_matrix, castDatum_shift, cast_eq_congr]
    change LaurentPolynomial.C (toBase Q (congr Q (zero_add 0)
      (juxt Q 0 0 (P.matrix i i ⊗ₜ[k] P'.matrix j j)))) *
      LaurentPolynomial.T (P.shift i + P'.shift j) = _
    rw [toBase_juxt, map_mul, LaurentPolynomial.T_add]
    simp only [RingHom.coe_coe]
    ring
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

end KLRAlgebra
