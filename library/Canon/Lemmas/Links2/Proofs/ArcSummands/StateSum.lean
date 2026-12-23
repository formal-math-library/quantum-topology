/-
The state sum of a surface in which every component has an outgoing circle.
-/
import Canon.Lemmas.Frobenius.StateSumMaps

/-!
# State sums as products

Let every component of a surface have an outgoing circle, and choose one. The map that the theory of
a commutative Frobenius algebra gives to the surface multiplies, for each component, the incoming
factors and the power of the handle element on the chosen circle, and then the coproduct of one on
the chosen circle and each other outgoing circle of the component.

## Main statements

* `Published2.Links.ArcSummands.stateSum_tprod_eq_mul`: the state sum on pure tensors.
-/

open scoped TensorProduct

open PiTensorProduct (tprod singleAlgHom)

namespace Published2.Links.ArcSummands

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A]

omit [Coalgebra R A] [FrobeniusAlgebra R A] in
/-- A product of elements placed in tensor factors. -/
theorem prod_singleAlgHom {M O : Type*} [Fintype M] [DecidableEq O] (f : M → O) (b : M → A) :
    ∏ m, singleAlgHom (R := R) (A := fun _ : O => A) (f m) (b m) =
      tprod R fun o => ∏ m with f m = o, b m := by
  have h : ∀ m, singleAlgHom (R := R) (A := fun _ : O => A) (f m) (b m) =
      tprod R (Pi.mulSingle (f m) (b m)) := fun _ => rfl
  simp only [h]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext o
  rw [Finset.prod_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Pi.mulSingle_apply]
  simp only [eq_comm]

variable {I O K : Type*} [Fintype I] [Fintype O] [Fintype K] [DecidableEq O] [DecidableEq K]

omit [DecidableEq K] in
/-- A product over the outgoing circles is one over the chosen circles, one for each component,
times one over the others. -/
theorem prod_base (t : O → K) (β : K → O) (hβ : ∀ k, t (β k) = k) {M : Type*} [CommMonoid M]
    (f : O → M) : ∏ o, f o = (∏ k, f (β k)) * ∏ o : {o // β (t o) ≠ o}, f o := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun o => β (t o) = o) f]
  let e : {o // β (t o) = o} ≃ K :=
    ⟨fun o => t o, fun k => ⟨β k, by rw [hβ]⟩, fun o => Subtype.ext o.2, hβ⟩
  exact congrArg (· * _) (Fintype.prod_equiv e _ _ fun o => congrArg f o.2.symm)

/-- The state sum of a surface with a chosen outgoing circle `β k` on each component `k`: the
incoming factors and the handles of a component are multiplied on its chosen circle, and the
coproduct of one is multiplied on the chosen circle and each other outgoing circle. -/
theorem stateSum_tprod_eq_mul (s : I → K) (t : O → K) (g : K → ℕ) (β : K → O)
    (hβ : ∀ k, t (β k) = k) (a : I → A) :
    FrobeniusAlgebra.stateSum R A s t g (tprod R a) =
      (∏ i, singleAlgHom (R := R) (A := fun _ : O => A) (β (s i)) (a i)) *
        ∏ o, if β (t o) = o then
          singleAlgHom (R := R) (A := fun _ : O => A) o
            (FrobeniusAlgebra.handleElement R A ^ g (t o))
        else Algebra.TensorProduct.productMap
          (singleAlgHom (R := R) (A := fun _ : O => A) (β (t o)))
          (singleAlgHom (R := R) (A := fun _ : O => A) o) (Coalgebra.comul 1) := by
  obtain ⟨J, _, x, y, hx⟩ : ∃ (J : Type _) (_ : Fintype J) (x y : J → A),
      ∑ j, x j ⊗ₜ[R] y j = Coalgebra.comul (1 : A) :=
    ⟨_, inferInstance, _, _, FrobeniusAlgebra.sum_choose_tmul_eq_comul_one R A⟩
  have hxy := FrobeniusAlgebra.sum_counit_mul_smul Finset.univ x y hx
  refine (FrobeniusAlgebra.eq_of_counitPow_mul_eq (Coalgebra.counit : A →ₗ[R] R) x y hxy
    fun c => ?_).symm
  rw [FrobeniusAlgebra.counitPow_mul_stateSum, prod_base t β hβ]
  simp only [hβ, if_true]
  have h1 : ∀ o : {o // β (t o) ≠ o}, (if β (t o) = o then
          singleAlgHom (R := R) (A := fun _ : O => A) o
            (FrobeniusAlgebra.handleElement R A ^ g (t o))
        else Algebra.TensorProduct.productMap
          (singleAlgHom (R := R) (A := fun _ : O => A) (β (t o)))
          (singleAlgHom (R := R) (A := fun _ : O => A) o) (Coalgebra.comul 1)) =
      ∑ j, singleAlgHom (R := R) (A := fun _ : O => A) (β (t o)) (x j) *
          singleAlgHom (R := R) (A := fun _ : O => A) o (y j) := fun o => by
    rw [if_neg o.2, ← hx, map_sum]
    simp
  rw [Fintype.prod_congr _ _ h1, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib, prod_singleAlgHom, Finset.mul_sum, map_sum,
    PiTensorProduct.tprod_mul_tprod, FrobeniusAlgebra.counitPow_tprod]
  have hβi : ∀ k k', β k = β k' ↔ k = k' := fun k k' =>
    ⟨fun h => by rw [← hβ k, h, hβ], congrArg β⟩
  have hn : ∀ k (o : {o // β (t o) ≠ o}), β k ≠ o := fun k o h => o.2 (by rw [← h, hβ])
  have key := FrobeniusAlgebra.sum_prod_counit_mul_cospanWeight (Coalgebra.counit : A →ₗ[R] R) x y
    hxy s (fun o : {o // β (t o) ≠ o} => t o)
    (fun k => c (β k) * FrobeniusAlgebra.handleElement R A ^ g k) a fun o => c o
  refine (Finset.sum_congr rfl fun l _ => ?_).trans (key.trans ?_)
  · rw [prod_base t β hβ, mul_comm]
    simp only [Pi.mul_apply, hβi]
    congr 1
    · refine Finset.prod_congr rfl fun o _ => ?_
      congr 1
      have e1 : ∀ k, (β k = (o : O)) = False := fun k => eq_false (hn k o)
      simp only [e1, Finset.filter_false, Finset.prod_empty, one_mul, Subtype.coe_inj]
      rw [Finset.prod_filter]
      simp
    · refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      have e1 : ∀ o : {o // β (t o) ≠ o}, ((o : O) = β k) = False :=
        fun o => eq_false fun h => hn k o h.symm
      simp only [e1, Finset.filter_false, Finset.prod_empty, mul_one]
      rw [Finset.prod_filter (fun m => m = k)]
      simp
      ring
  · refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    have e1 : ∏ o with t o = k, c o = c (β k) * ∏ m : {o // β (t o) ≠ o} with t m.1 = k, c m.1 := by
      rw [Finset.prod_filter, prod_base t β hβ, Finset.prod_filter]
      simp [hβ]
    rw [e1]
    ring

end Published2.Links.ArcSummands
