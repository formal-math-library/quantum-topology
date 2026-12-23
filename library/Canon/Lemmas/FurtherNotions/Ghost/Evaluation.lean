/-
The values of a ghost vacuum at the products of functions with the zero modes.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Words
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The values of ghost vacua

A linear form on the Fock space of the ghosts which the functions of a pointed curve kill has at the
product of as many functions as there are holomorphic one-forms, with one zero mode for each
component, the determinant of the residues as value, up to one factor.  So a vacuum with factor one
exists.

## Main results

* `FurtherNotions.Ghost.IsCurveData.apply_zeroModes`: the values.
* `FurtherNotions.Ghost.IsCurveData.exists_frame`: the vacuum with factor one.
-/

noncomputable section

open FarTopology.ConformalBlocks.Connection (monomialAt residueSum)
open CFT.InsertionData (powerTuples)

namespace FurtherNotions.Ghost

variable {ι : Type*} [Fintype ι] {E : Submodule ℂ (ι → LaurentSeries ℂ)} {g h : ℕ}
  {p ω : Fin g → ι → LaurentSeries ℂ} {χ : Fin h → ι → LaurentSeries ℂ} {q : Fin h → ι}

namespace IsCurveData

/-- A form which functions kill vanishes at products with a function or a power series. -/
theorem apply_prod_eq_zero (H : IsCurveData E p ω χ q) {e : Module.Dual ℂ (Fock ι)}
    (he : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0) {ys : List (ι → LaurentSeries ℂ)}
    {y : ι → LaurentSeries ℂ} (hy : y ∈ ys) (hyE : y ∈ E ⊔ powerTuples ι) :
    e ((ys.map functionMode).prod ((List.ofFn fun k => cMode (q k) 0).prod (vacuum ι))) = 0 := by
  classical
  obtain ⟨ε, hε⟩ := map_prod_perm (A := functionMode) functionMode_functionMode
    (List.perm_cons_erase hy)
  set w := ((ys.erase y).map functionMode).prod
    ((List.ofFn fun k => cMode (q k) 0).prod (vacuum ι)) with hw
  rw [hε, map_smul, List.map_cons, List.prod_cons, Module.End.mul_apply, ← hw]
  refine smul_eq_zero_of_right ε ?_
  obtain ⟨f, hf, r, hr, rfl⟩ := Submodule.mem_sup.1 hyE
  set r' := r - ∑ k, (r (q k)).coeff 0 • χ k with hr'
  have hr0 : r' ∈ powerTuples ι := sub_mem hr (sum_mem fun k _ =>
    Submodule.smul_mem _ _ (H.constant_mem k).2)
  have hrw : functionModes r' w = 0 := by
    have hC : (List.ofFn fun k => cMode (q k) 0) =
        (List.ofFn fun k => (monomialAt (q k) (-1) : ι → LaurentSeries ℂ)).map formMode := by
      rw [List.map_ofFn]
      congr 1
      funext k
      rw [Function.comp_apply, formMode_monomialAt, neg_add_cancel]
    rw [functionModes_apply, hw, hC, apply_map_prod fun y _ v => functionMode_functionMode _ _ v,
      apply_map_prod fun c hc v => ?_, functionMode_vacuum hr0, map_zero, smul_zero, map_zero,
      smul_zero]
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hc
    have h0 : (r' (q k)).coeff 0 = 0 := by
      rw [hr', Pi.sub_apply, HahnSeries.coeff_sub, Finset.sum_apply, HahnSeries.coeff_sum,
        Finset.sum_eq_single k (fun j _ hj => by
          rw [Pi.smul_apply, HahnSeries.coeff_smul, H.coeff_constant, if_neg hj, smul_zero])
          (by simp), Pi.smul_apply, HahnSeries.coeff_smul, H.coeff_constant, if_pos rfl,
        smul_eq_mul, mul_one, sub_self]
    rw [functionMode_formMode, residueSum_comm,
      FarTopology.ConformalBlocks.Connection.residueSum_monomialAt, sub_self, h0, zero_smul,
      zero_sub]
  have h1 : functionModes (f + r) w = functionMode f w + ∑ k, (r (q k)).coeff 0 •
      functionMode (χ k) w := by
    rw [show f + r = f + (r' + ∑ k, (r (q k)).coeff 0 • χ k) by rw [hr', sub_add_cancel], map_add,
      map_add, LinearMap.add_apply, LinearMap.add_apply, hrw, zero_add, map_sum,
      LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, functionModes_apply]
  rw [← functionModes_apply, h1, map_add, he f hf, zero_add, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul, he _ (H.constant_mem k).1, smul_zero]

/-- **The values of a form which functions kill.** -/
theorem apply_zeroModes (H : IsCurveData E p ω χ q) {e : Module.Dual ℂ (Fock ι)}
    (he : ∀ f ∈ E, ∀ v, e (functionMode f v) = 0) (f : Fin g → ι → LaurentSeries ℂ) :
    e (zeroModes f q) = Matrix.det (fun i j => residueSum (f i) (ω j)) * e (zeroModes p q) := by
  set C := (List.ofFn fun k => cMode (q k) 0).prod (vacuum ι) with hC
  let lift := ExteriorAlgebra.lift ℂ (A := Module.End ℂ (Fock ι)) ⟨functionModes, fun f =>
    LinearMap.ext fun v => apply_apply_eq_zero (A := functionMode) functionMode_functionMode f v⟩
  let A : (ι → LaurentSeries ℂ) [⋀^Fin g]→ₗ[ℂ] ℂ :=
    (e ∘ₗ LinearMap.applyₗ C ∘ₗ lift.toLinearMap).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ g)
  have hA : ∀ f, A f = e (zeroModes f q) := fun f => by
    change e (lift (ExteriorAlgebra.ιMulti ℂ g f) C) = _
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, zeroModes]
    congr 4
    funext i
    exact ExteriorAlgebra.lift_ι_apply ℂ _ _ _
  have hvan : ∀ (f : Fin g → ι → LaurentSeries ℂ) i, f i ∈ E ⊔ powerTuples ι → A f = 0 :=
    fun f i hi => by
      have h := H.apply_prod_eq_zero he ((List.mem_ofFn' f _).2 ⟨i, rfl⟩) hi
      rw [List.map_ofFn] at h
      rw [hA]
      exact h
  set f' : Fin g → ι → LaurentSeries ℂ := fun i => ∑ j, residueSum (f i) (ω j) • p j with hf'
  have hpiece : ∀ s : Finset (Fin g), A (s.piecewise f' f) = A f := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, ← ih, ← sub_eq_zero]
      nth_rewrite 2 [← Function.update_eq_self i (s.piecewise f' f)]
      rw [← AlternatingMap.map_update_sub]
      refine hvan _ i ?_
      rw [Function.update_self, Finset.piecewise_eq_of_notMem _ _ _ hi, ← neg_sub]
      exact neg_mem (H.reduction (f i))
  have h1 := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin g))
    (A.compLinearMap (Fintype.linearCombination ℂ p))
  have h2 := congrArg (fun B => B fun i j => residueSum (f i) (ω j)) h1
  have h3 := hpiece Finset.univ
  rw [Finset.piecewise_univ] at h3
  change A f' = A (fun i => Fintype.linearCombination ℂ p (Pi.basisFun ℂ (Fin g) i)) *
    (Pi.basisFun ℂ (Fin g)).det (fun i j => residueSum (f i) (ω j)) at h2
  rw [← hA, ← hA, ← h3, h2, Pi.basisFun_det_apply, mul_comm]
  congr 2
  funext i
  simp

/-- **The vacuum with factor one**, which vanishes at the vectors of another charge. -/
theorem exists_frame (H : IsCurveData E p ω χ q) : ∃ e : Module.Dual ℂ (Fock ι),
    (∀ f ∈ E, ∀ v, e (functionMode f v) = 0) ∧
      (∀ w, (∀ f ∈ E, residueSum f w = 0) → ∀ v, e (formMode w v) = 0) ∧
        (∀ f : Fin g → ι → LaurentSeries ℂ,
          e (zeroModes f q) = Matrix.det fun i j => residueSum (f i) (ω j)) ∧
          ∀ v, chargePart ((h : ℤ) - g) v = 0 → e v = 0 := by
  classical
  obtain ⟨e, hE, hE', he⟩ := H.exists_form
  have h1 : ∀ f ∈ E, ∀ v, (e ∘ₗ chargePart ((h : ℤ) - g)) (functionMode f v) = 0 := fun f hf v => by
    rw [LinearMap.comp_apply, chargePart_functionMode, hE f hf]
  refine ⟨e ∘ₗ chargePart ((h : ℤ) - g), h1, fun w hw v => ?_, fun f => ?_, fun v hv => ?_⟩
  · rw [LinearMap.comp_apply, chargePart_formMode, hE' w hw]
  · have h2 : chargePart ((h : ℤ) - g) (zeroModes p q) = zeroModes p q := by
      rw [zeroModes_eq, chargePart_functionMode_prod, chargePart_formMode_prod, chargePart_vacuum,
        List.length_ofFn, List.length_ofFn, if_pos (by ring)]
    rw [H.apply_zeroModes h1, LinearMap.comp_apply, h2, he, mul_one]
  · rw [LinearMap.comp_apply, hv, map_zero]

end IsCurveData

end FurtherNotions.Ghost
