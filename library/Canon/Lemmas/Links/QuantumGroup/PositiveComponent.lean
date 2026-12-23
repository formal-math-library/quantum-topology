import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.SerrePresentation
import Canon.Published.QuantumGroup.PositiveComponent
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# The grading of the positive part of a quantum group

The components `U⁺_μ` multiply, and a product of the generators `E_i` lies in the component of its
content. When `q` is no root of unity and the simple roots are linearly independent on the torus
part, the components are independent.

## Main results

* `Published.QuantumGroup.iSupIndep_positiveComponent`: the components are independent.
* `Published.QuantumGroup.positiveComponent_eq_span`: the component `U⁺_μ` is spanned by the
  products of the generators in which each `E_i` occurs `μ_i` times.
* `Published.QuantumGroup.positiveComponent_ne_span`: this fails at every root of unity.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ}

/-- The unit has weight `0`. -/
theorem one_mem_positiveComponent : (1 : Uq k q R) ∈ positiveComponent k q R 0 :=
  ⟨one_mem _, fun h => by simp [Uq.K_mul_K]⟩

/-- The generator `E_i` has the weight `α_i`. -/
theorem E_mem_positiveComponent (i : I) :
    Uq.E k q R i ∈ positiveComponent k q R (Finsupp.single i 1) :=
  ⟨Algebra.subset_adjoin ⟨i, rfl⟩, fun h => by
    rw [Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, mul_one]
    simp⟩

/-- Products of elements of weights `μ` and `ν` have the weight `μ + ν`. -/
theorem mul_mem_positiveComponent {μ ν : I →₀ ℕ} {x y : Uq k q R}
    (hx : x ∈ positiveComponent k q R μ) (hy : y ∈ positiveComponent k q R ν) :
    x * y ∈ positiveComponent k q R (μ + ν) := by
  refine ⟨mul_mem hx.1 hy.1, fun h => ?_⟩
  have h1 : Uq.K k q R (-h) * Uq.K k q R h = 1 := by rw [Uq.K_mul_K, neg_add_cancel, Uq.K_zero]
  have h2 : Uq.K k q R h * (x * y) * Uq.K k q R (-h) =
      (Uq.K k q R h * x * Uq.K k q R (-h)) * (Uq.K k q R h * y * Uq.K k q R (-h)) := by
    simp only [mul_assoc]
    rw [← mul_assoc (Uq.K k q R (-h)) (Uq.K k q R h), h1, one_mul]
  rw [h2, hx.2, hy.2, smul_mul_smul_comm, Finsupp.sum_add_index' (by simp) fun i m n => by
    push_cast; ring, zpow_add, Units.val_mul]

/-- A product of the generators has the weight of its content. -/
theorem prod_mem_positiveComponent [DecidableEq I] (l : List I) :
    (l.map (Uq.E k q R)).prod ∈ positiveComponent k q R (Multiset.toFinsupp (l : Multiset I)) := by
  induction l with
  | nil => simpa using one_mem_positiveComponent
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    exact mul_mem_positiveComponent (E_mem_positiveComponent i) ih

/-- The positive part is spanned by the products of the generators. -/
theorem posPart_eq_span : Subalgebra.toSubmodule (Uq.posPart k q R) =
    Submodule.span k (Set.range fun l : List I => (l.map (Uq.E k q R)).prod) := by
  rw [Uq.posPart, Algebra.adjoin_eq_span]
  congr 1
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map (Uq.E k q R)) := by
      rw [Set.range_list_map]
      exact hl
    exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Submonoid.subset_closure ⟨i, rfl⟩

/-- The simple roots are linearly independent on the weight lattice. -/
theorem linearIndependent_weightLattice_pairing (C : CartanDatum I) :
    LinearIndependent ℤ (LatticeDatum.weightLattice C).pairing := by
  classical
  refine linearIndependent_iff.2 fun c hc => Finsupp.ext fun i => ?_
  have h := DFunLike.congr_fun hc (Pi.single i 1)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, AddMonoidHom.finsetSum_apply,
    Finset.sum_eq_single i] at h
  · simpa [(C.d_pos i).ne'] using h
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]

/-! ### Roots of unity -/

/-- For `q ^ n = 1` the power `E_i ^ n` has the weight `0`. -/
theorem E_pow_mem_positiveComponent {n : ℕ} (hq : q ^ n = 1) (i : I) :
    Uq.E k q R i ^ n ∈ positiveComponent k q R 0 := by
  have h1 (m : ℕ) : Uq.E k q R i ^ m ∈ positiveComponent k q R (Finsupp.single i m) := by
    induction m with
    | zero => simpa using one_mem_positiveComponent
    | succ m ih =>
      rw [pow_succ, Finsupp.single_add]
      exact mul_mem_positiveComponent ih (E_mem_positiveComponent i)
  refine ⟨(h1 n).1, fun h => ?_⟩
  rw [(h1 n).2 h]
  simp [Finsupp.sum_single_index, zpow_mul, hq]

open Polynomial in
/-- No positive power of `E_i` is a scalar. -/
theorem E_pow_ne_algebraMap {n : ℕ} (hn : n ≠ 0) (i : I) (c : k) :
    Uq.E k q R i ^ n ≠ algebraMap k _ c := fun h => by
  classical
  have hrel : ∀ ⦃x y⦄, Uq.SerreRel k q C x y →
      FreeAlgebra.lift k (Pi.single i (X : k[X])) x = FreeAlgebra.lift k (Pi.single i X) y := by
    rintro x y ⟨j, l, hjl, rfl, rfl⟩
    have h0 : C.serreExp j l ≠ 0 := by
      have := C.cartan_nonpos j l hjl
      rw [CartanDatum.serreExp]
      omega
    rw [map_zero, map_qSerre, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain rfl | hl := eq_or_ne l i
    · rw [Pi.single_eq_of_ne hjl]
      obtain rfl | hm0 := eq_or_ne m 0
      · simp [h0]
      · simp [hm0]
    · simp [Pi.single_eq_of_ne hl]
  let σ := RingQuot.liftAlgHom k ⟨_, hrel⟩
  have hσ : σ (Uq.serreGen k q C i) = X :=
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)
  rw [← Uq.serreToE_serreGen, ← map_pow, ← (Uq.serreToE k q R).commutes] at h
  have h1 := congrArg σ (Uq.serreToE_injective k q R h)
  rw [map_pow, hσ, σ.commutes] at h1
  have h2 := congrArg natDegree h1
  rw [natDegree_X_pow, algebraMap_eq, natDegree_C] at h2
  exact hn h2

/-- **At a root of unity** the component `U⁺_0` is larger than the span of the products of degree
`0` of the generators, which are the scalars: it has a power of every `E_i`. -/
theorem positiveComponent_ne_span [DecidableEq I] [Nonempty I] (hq : IsOfFinOrder q) :
    positiveComponent k q R 0 ≠ Submodule.span k {x | ∃ l : List I, (∀ i, l.count i = 0) ∧
      x = (l.map (Uq.E k q R)).prod} := fun h => by
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := h ▸ E_pow_mem_positiveComponent (R := R) (pow_orderOf_eq_one q) i
  have h2 : {x | ∃ l : List I, (∀ i, l.count i = 0) ∧ x = (l.map (Uq.E k q R)).prod} = {1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨[], by simp⟩, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    rw [List.eq_nil_iff_forall_not_mem.2 fun i => List.count_eq_zero.1 (hl i)]
    rfl
  rw [h2, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  exact E_pow_ne_algebraMap hq.orderOf_pos.ne' i c (by rw [← hc, Algebra.algebraMap_eq_smul_one])

/-! ### Other parameters -/

variable (hq : ¬ IsOfFinOrder q) (hR : LinearIndependent ℤ R.pairing)

include hq hR

/-- Different sums of simple roots give different characters of the torus. -/
theorem weight_injective : Function.Injective fun (μ : I →₀ ℕ) (h : Λ) =>
    ((q ^ (μ.sum fun i n => (n : ℤ) * R.pairing i h) : kˣ) : k) := by
  intro μ ν h
  have h1 : ∀ μ : I →₀ ℕ, ∀ h : Λ, Finsupp.linearCombination ℤ R.pairing
      (μ.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) h =
        μ.sum fun i n => (n : ℤ) * R.pairing i h := fun μ h => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum, AddMonoidHom.finsetSum_apply]
  refine Finsupp.mapRange_injective _ Nat.cast_zero (Nat.cast_injective (R := ℤ))
    (hR (AddMonoidHom.ext fun x => ?_))
  rw [h1 μ x, h1 ν x]
  exact injective_zpow_iff_not_isOfFinOrder.2 hq (Units.ext (congrFun h x))

/-- The components of different weights are independent. -/
theorem iSupIndep_positiveComponent : iSupIndep (positiveComponent k q R) := by
  let f : Λ → Module.End k (Uq k q R) := fun h =>
    LinearMap.mulLeftRight k (Uq.K k q R h, Uq.K k q R (-h))
  have hf : ∀ h h', Commute (f h) (f h') := fun h h' => LinearMap.ext fun x => by
    simp only [f, Module.End.mul_apply, LinearMap.mulLeftRight_apply, mul_assoc, Uq.K_mul_K]
    simp only [← mul_assoc, Uq.K_mul_K]
    rw [add_comm h h', add_comm (-h) (-h')]
  refine ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun i j φ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hf j i) φ).comp
      (weight_injective hq hR)).mono fun μ x hx => ?_
  refine (Submodule.mem_iInf _).2 fun h => Module.End.mem_maxGenEigenspace _ _ _ |>.2 ⟨1, ?_⟩
  simpa [f, sub_eq_zero] using hx.2 h

/-- The component `U⁺_μ` is spanned by the products of the generators in which each `E_i` occurs
`μ_i` times. -/
theorem positiveComponent_eq_span [DecidableEq I] (μ : I →₀ ℕ) :
    positiveComponent k q R μ =
      Submodule.span k {x | ∃ l : List I, (∀ i, l.count i = μ i) ∧
        x = (l.map (Uq.E k q R)).prod} := by
  have hμ : ∀ l : List I, (∀ i, l.count i = μ i) ↔ Multiset.toFinsupp (l : Multiset I) = μ :=
    fun l => by simp [Finsupp.ext_iff]
  simp only [hμ]
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have hle : Subalgebra.toSubmodule (Uq.posPart k q R) ≤
        Submodule.span k {x | ∃ l : List I, Multiset.toFinsupp (l : Multiset I) = μ ∧
          x = (l.map (Uq.E k q R)).prod} ⊔
            ⨆ (ν : I →₀ ℕ) (_ : ν ≠ μ), positiveComponent k q R ν := by
      rw [posPart_eq_span, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      by_cases hl : Multiset.toFinsupp (l : Multiset I) = μ
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨l, hl, rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
          (Submodule.mem_iSup_of_mem hl (prod_mem_positiveComponent l)))
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hx.1)
    have ha' : a ∈ positiveComponent k q R μ := by
      refine Submodule.span_le.2 ?_ ha
      rintro _ ⟨l, rfl, rfl⟩
      exact prod_mem_positiveComponent l
    have hb' : b = 0 := Submodule.disjoint_def.1 (iSupIndep_positiveComponent hq hR μ) b
      (by simpa using Submodule.sub_mem _ hx ha') hb
    rwa [hb', add_zero]
  · rintro _ ⟨l, rfl, rfl⟩
    exact prod_mem_positiveComponent l

end Published.QuantumGroup
