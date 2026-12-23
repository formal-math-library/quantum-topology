/-
Quotients of an algebra by prescribed values of finitely many central elements.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Prescribed values of central elements

Let `K` be an algebra over a field with an ideal `R`, and let `c i` be finitely many central
elements which are, modulo `R`, roots of one polynomial with simple roots `v k`, `k ∈ T`.  For
every choice of a root for each `c i` the ideal `R` and the multiples of the differences
`c i - v (d i)` span a larger ideal.  An element lies in it exactly when its product with the
interpolation element of `d` lies in `R`, and the quotient by `R` is the product of the quotients
by these larger ideals.

## Main definitions and results

* `FurtherNotions.jointRelations R c a`: the span of `R` and of the multiples of `c i - a i`.
* `FurtherNotions.mem_jointRelations_iff`: the criterion with the interpolation element.
* `FurtherNotions.exists_linearEquiv_pi`: the decomposition of the quotient by `R`.
-/

open Polynomial

noncomputable section

namespace FurtherNotions

variable {k K ι κ : Type*} [Field k] [Ring K] [Algebra k K] [Fintype ι]
  {R : Submodule k K} {c : ι → Subalgebra.center k K}

variable (R c) in
/-- The sum of the submodule `R` and of the multiples of the differences `c i - a i` of the central
elements `c i` and of the scalars `a i`. -/
def jointRelations (a : ι → k) : Submodule k K :=
  R ⊔ ⨆ i, LinearMap.range (LinearMap.mulLeft k ((c i : K) - algebraMap k K (a i)))

omit [Fintype ι] in
/-- A multiple of a difference `c i - a i` is a joint relation. -/
theorem sub_mul_mem_jointRelations (a : ι → k) (i : ι) (x : K) :
    ((c i : K) - algebraMap k K (a i)) * x ∈ jointRelations R c a :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)

omit [Fintype ι] in
/-- The joint relations are stable under left multiplication if `R` is. -/
theorem mul_mem_jointRelations (hR : ∀ y, ∀ x ∈ R, y * x ∈ R) (a : ι → k) (y : K) {x : K}
    (hx : x ∈ jointRelations R c a) : y * x ∈ jointRelations R c a := by
  have key : jointRelations R c a ≤ (jointRelations R c a).comap (LinearMap.mulLeft k y) := by
    refine sup_le (fun z hz => Submodule.mem_sup_left (hR y z hz)) (iSup_le fun i => ?_)
    rintro _ ⟨z, rfl⟩
    have hc := Subalgebra.mem_center_iff.1 (Subalgebra.sub_mem _ (c i).2
      (Subalgebra.algebraMap_mem _ (a i))) y
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, hc,
      mul_assoc]
    exact sub_mul_mem_jointRelations a i _
  exact key hx

omit [Fintype ι] in
/-- Modulo the joint relations a polynomial in `c i` is its value at `a i`. -/
theorem aeval_mul_sub_mem_jointRelations (a : ι → k) (i : ι) (f : k[X]) (x : K) :
    (aeval (c i) f : K) * x - f.eval (a i) • x ∈ jointRelations R c a := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := a i) (p := f)
  have h := congrArg (fun g => ((aeval (c i) g : Subalgebra.center k K) : K)) hq
  simp only [map_sub, map_mul, aeval_X, aeval_C] at h
  have h' : (aeval (c i) f : K) - algebraMap k K (f.eval (a i)) =
      ((c i : K) - algebraMap k K (a i)) * (aeval (c i) q : K) := h
  rw [Algebra.smul_def, ← sub_mul, h', mul_assoc]
  exact sub_mul_mem_jointRelations a i _

/-- Modulo the joint relations a product of polynomials in the `c i` is the product of their values
at the `a i`. -/
theorem prod_aeval_mul_sub_mem_jointRelations (hR : ∀ y, ∀ x ∈ R, y * x ∈ R) (a : ι → k)
    (f : ι → k[X]) (x : K) :
    ((∏ i, aeval (c i) (f i) : Subalgebra.center k K) : K) * x - (∏ i, (f i).eval (a i)) • x ∈
      jointRelations R c a := by
  classical
  suffices h : ∀ s : Finset ι, ∀ x : K,
      ((∏ i ∈ s, aeval (c i) (f i) : Subalgebra.center k K) : K) * x -
        (∏ i ∈ s, (f i).eval (a i)) • x ∈ jointRelations R c a from h Finset.univ x
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro x
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have h1 := mul_mem_jointRelations hR a (aeval (c i) (f i) : K) (ih x)
    have h2 := Submodule.smul_mem _ (∏ i ∈ s, (f i).eval (a i))
      (aeval_mul_sub_mem_jointRelations (R := R) (c := c) a i (f i) x)
    convert Submodule.add_mem _ h1 h2 using 1
    rw [mul_sub, smul_sub, mul_smul_comm, smul_smul, mul_comm (∏ i ∈ s, (f i).eval (a i)),
      sub_add_sub_cancel, ← mul_assoc]
    rfl

/-! ### Interpolation -/

variable [DecidableEq κ]

variable (c) in
/-- The interpolation element of a choice `d i` of one root for each `c i`: the product of the
Lagrange polynomials of these roots in the `c i`. -/
def interpolationElement (T : Finset κ) (v : κ → k) (d : ι → κ) : Subalgebra.center k K :=
  ∏ i, aeval (c i) (Lagrange.basis T v (d i))

variable {T : Finset κ} {v : κ → k}

/-- The product of the interpolation element and of a difference `c i - v (d i)` lies in `R` when
`c i` is a root, modulo `R`, of the polynomial with the roots `v k`. -/
theorem interpolationElement_mul_mem (hR : ∀ y, ∀ x ∈ R, y * x ∈ R)
    (hc : ∀ i, (aeval (c i) (Lagrange.nodal T v) : K) ∈ R) {d : ι → κ} (hd : ∀ i, d i ∈ T) (i : ι)
    (x : K) :
    (interpolationElement c T v d : K) * (((c i : K) - algebraMap k K (v (d i))) * x) ∈ R := by
  classical
  have hb : (X - C (v (d i))) * Lagrange.basis T v (d i) =
      C (Lagrange.nodalWeight T v (d i)) * Lagrange.nodal T v := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (hd i), mul_left_comm,
      EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero _) (Lagrange.X_sub_C_dvd_nodal v (hd i))]
  have he : interpolationElement c T v d * (c i - algebraMap k _ (v (d i))) =
      (∏ j ∈ Finset.univ.erase i, aeval (c j) (Lagrange.basis T v (d j))) *
        (algebraMap k _ (Lagrange.nodalWeight T v (d i)) * aeval (c i) (Lagrange.nodal T v)) := by
    have h := congrArg (aeval (c i)) hb
    simp only [map_mul, map_sub, aeval_X, aeval_C] at h
    rw [interpolationElement, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← h]
    ring
  have hK := congrArg (fun z : Subalgebra.center k K => (z : K) * x) he
  have hx := Subalgebra.mem_center_iff.1 (aeval (c i) (Lagrange.nodal T v)).2 x
  simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, SubalgebraClass.coe_algebraMap] at hK
  rw [← mul_assoc, hK, mul_assoc, mul_assoc, ← hx]
  exact hR _ _ (hR _ _ (hR _ _ (hc i)))

/-- **The criterion for joint relations.**  When the `c i` are, modulo `R`, roots of the polynomial
with the simple roots `v k`, an element is a joint relation for a choice of roots exactly when its
product with the interpolation element lies in `R`. -/
theorem mem_jointRelations_iff (hR : ∀ y, ∀ x ∈ R, y * x ∈ R) (hv : Set.InjOn v T)
    (hc : ∀ i, (aeval (c i) (Lagrange.nodal T v) : K) ∈ R) {d : ι → κ} (hd : ∀ i, d i ∈ T)
    {x : K} :
    x ∈ jointRelations R c (fun i => v (d i)) ↔ (interpolationElement c T v d : K) * x ∈ R := by
  constructor
  · intro hx
    have key : jointRelations R c (fun i => v (d i)) ≤
        R.comap (LinearMap.mulLeft k (interpolationElement c T v d : K)) := by
      refine sup_le (fun z hz => hR _ z hz) (iSup_le fun i => ?_)
      rintro _ ⟨z, rfl⟩
      exact interpolationElement_mul_mem hR hc hd i z
    exact key hx
  · intro hx
    have h := prod_aeval_mul_sub_mem_jointRelations (c := c) hR (fun i => v (d i))
      (fun i => Lagrange.basis T v (d i)) x
    rw [Finset.prod_eq_one fun i _ => Lagrange.eval_basis_self hv (hd i), one_smul] at h
    exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left hx)).1 h

/-- **The decomposition.**  When the `c i` are, modulo `R`, roots of the polynomial with the simple
roots `v k`, the quotient by `R` is the product, over all the choices of one root for each `c i`, of
the quotients by the joint relations. -/
theorem exists_linearEquiv_pi (hR : ∀ y, ∀ x ∈ R, y * x ∈ R) (hv : Set.InjOn v T)
    (hT : T.Nonempty) (hc : ∀ i, (aeval (c i) (Lagrange.nodal T v) : K) ∈ R) :
    ∃ Φ : (K ⧸ R) ≃ₗ[k] (∀ d : ι → T, K ⧸ jointRelations R c fun i => v (d i)),
      ∀ x d, Φ (Submodule.Quotient.mk x) d = Submodule.Quotient.mk x := by
  classical
  have hle : R ≤ LinearMap.ker (LinearMap.pi fun d : ι → T =>
      (jointRelations R c fun i => v (d i)).mkQ) := fun x hx => by
    refine LinearMap.mem_ker.2 (funext fun d => ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left hx)
  refine ⟨LinearEquiv.ofBijective (R.liftQ _ hle) ⟨?_, fun y => ?_⟩, fun x d => rfl⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 : ∑ d : ι → T, interpolationElement c T v (fun i => (d i : κ)) = 1 := by
      have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset T))
        fun i j => aeval (c i) (Lagrange.basis T v j)
      simp only [Fintype.piFinset_univ] at h
      rw [show (∑ d : ι → T, interpolationElement c T v fun i => (d i : κ)) = _ from h.symm]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← map_sum, Finset.sum_coe_sort T fun j => Lagrange.basis T v j,
        Lagrange.sum_basis hv hT, map_one]
    have h2 := congrArg (fun z : Subalgebra.center k K => (z : K) * x) h1
    simp only [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, one_mul, Finset.sum_mul] at h2
    rw [← h2]
    refine Submodule.sum_mem _ fun d _ => (mem_jointRelations_iff hR hv hc fun i => (d i).2).1 ?_
    exact (Submodule.Quotient.mk_eq_zero _).1 (congrFun hx d)
  · choose z hz using fun d => Submodule.Quotient.mk_surjective _ (y d)
    refine ⟨Submodule.Quotient.mk (∑ d, (interpolationElement c T v fun i => (d i : κ) : K) * z d),
      funext fun d => ?_⟩
    rw [← hz d]
    refine (Submodule.Quotient.eq _).2 ?_
    have h1 : ∑ d' : ι → T, (∏ i, (Lagrange.basis T v (d' i)).eval (v (d i))) • z d' = z d := by
      rw [Finset.sum_eq_single d (fun d' _ hd' => ?_) fun h => absurd (Finset.mem_univ d) h,
        Finset.prod_eq_one fun i _ => Lagrange.eval_basis_self hv (d i).2, one_smul]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hd'
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (Lagrange.eval_basis_of_ne (fun h => hi (Subtype.ext h)) (d i).2), zero_smul]
    rw [← h1, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun d' _ => prod_aeval_mul_sub_mem_jointRelations hR _ _ _

end FurtherNotions
