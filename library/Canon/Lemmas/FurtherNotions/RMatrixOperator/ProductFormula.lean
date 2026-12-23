import Canon.Lemmas.FurtherNotions.RMatrixOperator.Operator
import Canon.Lemmas.QuantumGroup.RMatrix.ProductFormula
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Lemmas.QuantumGroup.VermaPBW
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# The root part of the universal R-matrix as a product over the positive roots

Let `C` be a Cartan datum of finite type and `w` a reduced word of the longest element of its Weyl
group, with letters `i_1, …, i_N` and root vectors `E_1, …, E_N`, `F_1, …, F_N`. The root part `Θ`
of the universal R-matrix is the product of the series
`∑ v ^ (n (n - 1) / 2) (v - v⁻¹) ^ n / [n]_v! E_r ^ n ⊗ F_r ^ n` over the positions `r`, where
`v = q ^ (d i_r)`.

## Main definitions

* `FurtherNotions.RMatrixOperator.rootTerm k q C w m`: the term of the product with the exponents `m`.

## Main results

* `FurtherNotions.RMatrixOperator.rootPart_eq_sum`: the component `Θ_ν` is the sum of the terms of
  degree `ν`.
* `FurtherNotions.RMatrixOperator.rootOperator_eq_prod`: the operator `Θ` on the tensor product of two
  modules is the product of the series.
* `FurtherNotions.RMatrixOperator.action_posRootVector_pow_finrank`: on a module of finite dimension the
  series are finite.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherNotions.RMatrixOperator

open Crystal (thetaCoeff)
open QuantumGroup RMatrixBraiding

/-- An ordered product of sums is the sum over the choices of one term in each. -/
theorem prod_ofFn_sum {A : Type*} [Semiring A] : ∀ {l : ℕ} (s : Fin l → Finset ℕ)
    (f : Fin l → ℕ → A), (List.ofFn fun i => ∑ n ∈ s i, f i n).prod =
      ∑ m ∈ Fintype.piFinset s, (List.ofFn fun i => f i (m i)).prod
  | 0, s, f => by simp
  | l + 1, s, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum (fun i => s i.succ) fun i => f i.succ,
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun p _ => Fin.cons p.1 p.2) (fun m _ => (m 0, Fin.tail m))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, m⟩ h
      simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
      exact Fin.cases h.1 h.2
    · intro m h
      simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
      exact ⟨h 0, fun i => h i.succ⟩
    · rintro ⟨n, m⟩ -
      simp
    · intro m _
      simp
    · rintro ⟨n, m⟩ -
      simp [List.ofFn_succ]

section

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)

/-- The term with the exponents `m` of the root part: the product, from the first position `r` of
the word to the last, of the terms of degree `m r` of the series. -/
def rootTerm (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I) (w : List I)
    (m : Fin w.length → ℕ) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
  (List.ofFn fun r => thetaCoeff (q ^ C.d (w.get r)) (m r) •
    ((Uq.posRootVector k q C w r ^ m r) ⊗ₜ[k] (Uq.negRootVector k q C w r ^ m r))).prod

omit [Fintype I] [DecidableEq I] in
/-- An ordered product of multiples of tensors. -/
theorem prod_ofFn_smul_tmul {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    ∀ {l : ℕ} (c : Fin l → k) (a : Fin l → A) (b : Fin l → B),
      (List.ofFn fun r => c r • (a r ⊗ₜ[k] b r)).prod =
        (∏ r, c r) • ((List.ofFn a).prod ⊗ₜ[k] (List.ofFn b).prod)
  | 0, c, a, b => by simp [Algebra.TensorProduct.one_def]
  | l + 1, c, a, b => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul_tmul, Fin.prod_univ_succ, smul_mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
      List.prod_cons]

omit [Fintype I] in
/-- The map `U_(q⁻¹) → U_q` that inverts the `K_μ` carries the root vectors formed with the `K_i⁻¹`
to the root vectors `E_r`. -/
theorem invParameterHom_rootVectorE (r : Fin w.length) :
    Uq.invParameterHom k q (RootDatum.rootLattice C)
      (rootVectorE (q⁻¹)⁻¹ C (Uq.E k q⁻¹ (RootDatum.rootLattice C)) (Uq.F k q⁻¹ _)
        (fun i => Uq.K k q⁻¹ _ (Finsupp.single i (-1)))
        (fun i => Uq.K k q⁻¹ _ (Finsupp.single i 1)) w r) = Uq.posRootVector k q C w r := by
  rw [map_rootVectorE, inv_inv, Uq.posRootVector]
  simp only [Uq.invParameterHom_E, Uq.invParameterHom_F, Uq.invParameterHom_K,
    ← Finsupp.single_neg, neg_neg]

omit [Fintype I] in
/-- The map `U_(q⁻¹) → U_q` that inverts the `K_μ` carries the root vectors formed with the `K_i⁻¹`
to the root vectors `F_r`. -/
theorem invParameterHom_rootVectorF (r : Fin w.length) :
    Uq.invParameterHom k q (RootDatum.rootLattice C)
      (rootVectorF (q⁻¹)⁻¹ C (Uq.E k q⁻¹ (RootDatum.rootLattice C)) (Uq.F k q⁻¹ _)
        (fun i => Uq.K k q⁻¹ _ (Finsupp.single i (-1)))
        (fun i => Uq.K k q⁻¹ _ (Finsupp.single i 1)) w r) = Uq.negRootVector k q C w r := by
  rw [map_rootVectorF, inv_inv, Uq.negRootVector]
  simp only [Uq.invParameterHom_E, Uq.invParameterHom_F, Uq.invParameterHom_K,
    ← Finsupp.single_neg, neg_neg]

omit [Fintype I] in
/-- The terms of the quasi-R-matrix at the inverse parameter are carried to those of the root
part. -/
theorem flipInv_comm_quasiTermField (m : Fin w.length → ℕ) :
    flipInv q C (Algebra.TensorProduct.comm k _ _ (Uq.quasiTermField k q⁻¹ C w m)) =
      rootTerm k q C w m := by
  rw [Uq.quasiTermField, rootTerm, prod_ofFn_smul_tmul, map_smul, map_smul,
    Algebra.TensorProduct.comm_tmul, flipInv_tmul, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [inv_inv, thetaCoeff, qFactorial_eq_pow_choose_mul_prod, mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (Units.ne_zero _), one_mul]
  · congr 3
    · funext r
      rw [Function.comp_apply, map_pow, invParameterHom_rootVectorE]
    · funext r
      rw [Function.comp_apply, map_pow, invParameterHom_rootVectorF]

include hq hw in
/-- The component of degree `ν` of the root part is the sum of the terms whose exponents have the
degree `∑ r, m r • γ_r = ν`. -/
theorem rootPart_eq_sum (ν : I →₀ ℤ) :
    rootPart q C ν = ∑ m ∈ Uq.pbwFiber C w ν, rootTerm k q C w m := by
  by_cases h : ∃ μ : Multiset I, Uq.multisetRoot C μ = ν
  · obtain ⟨μ, rfl⟩ := h
    rw [rootPart, Uq.quasiFamily_multisetRoot,
      Uq.quasiR_eq_sum_quasiTermField (inv_pow_ne_one hq) hw μ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ => flipInv_comm_quasiTermField m
  · rw [rootPart, Uq.quasiFamily_of_forall_ne (fun μ hμ => h ⟨μ, hμ⟩), map_zero]
    refine (Finset.sum_eq_zero fun m hm => (h ?_).elim).symm
    have h0 : ∀ i, 0 ≤ ν i := by
      rw [← (Uq.mem_pbwFiber hw.1).1 hm]
      exact fun i => (Finset.sum_nonneg fun r _ => nsmul_nonneg (hw.1.wordRoot_nonneg C r) _ :
        0 ≤ ∑ r, m r • C.wordRoot w r) i
    refine ⟨Finsupp.toMultiset (ν.mapRange Int.toNat rfl), Finsupp.ext fun i => ?_⟩
    rw [Uq.multisetRoot_apply, Finsupp.count_toMultiset, Finsupp.mapRange_apply,
      Int.toNat_of_nonneg (h0 i)]

end

section

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [AddCommGroup W] [Module k W] [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
  (hV : Submodule.span (Uq k (s ^ C.index) (RootDatum.rootLattice C)) {v : V |
    (∃ x, v ∈ vectors C s V x) ∧
      ∀ i, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • v = 0} = ⊤)
  {w : List I} (hw : C.IsLongestWord w)

/-- The action of a term on the tensor product of two modules. -/
theorem legs_rootTerm (m : Fin w.length → ℕ) :
    legs C s V W (rootTerm k (s ^ C.index) C w m) =
      (List.ofFn fun r => thetaCoeff ((s ^ C.index) ^ C.d (w.get r)) (m r) •
        TensorProduct.map (action C s V (Uq.posRootVector k (s ^ C.index) C w r ^ m r))
          (action C s W (Uq.negRootVector k (s ^ C.index) C w r ^ m r))).prod := by
  rw [rootTerm, map_list_prod, List.map_ofFn]
  congr 2
  funext r
  rw [Function.comp_apply, map_smul]
  exact congrArg _ (TensorProduct.ext' fun v w => rfl)

include hw in
/-- **The operator `Θ` is the product, over the positive roots, of the series in the powers of
`E_r ⊗ F_r`**, when the powers of the `E_r` from some one on are zero. -/
theorem rootOperator_eq_prod {M : ℕ}
    (hM : ∀ r, action C s V (Uq.posRootVector k (s ^ C.index) C w r ^ M) = 0) :
    rootOperator (W := W) hC hq hV = (List.ofFn fun r => ∑ n ∈ Finset.range M,
      thetaCoeff ((s ^ C.index) ^ C.d (w.get r)) n •
        TensorProduct.map (action C s V (Uq.posRootVector k (s ^ C.index) C w r ^ n))
          (action C s W (Uq.negRootVector k (s ^ C.index) C w r ^ n))).prod := by
  rw [prod_ofFn_sum]
  simp only [← legs_rootTerm]
  -- a term with a large exponent is zero
  have h0 : ∀ m : Fin w.length → ℕ, m ∉ Fintype.piFinset (fun _ => Finset.range M) →
      legs C s V W (rootTerm k (s ^ C.index) C w m) = 0 := by
    intro m hm
    simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hm
    obtain ⟨r, hr⟩ := hm
    rw [legs_rootTerm]
    refine List.prod_eq_zero ((List.mem_ofFn' _ _).2 ⟨r, ?_⟩)
    have h : action C s V (Uq.posRootVector k (s ^ C.index) C w r ^ m r) = 0 := by
      rw [map_pow, pow_eq_zero_of_le hr (by rw [← map_pow, hM r])]
    simp only [h, TensorProduct.map_zero_left, smul_zero]
  refine LinearMap.ext fun t => ?_
  have hfib : ∀ ν, legs C s V W (rootPart (s ^ C.index) C ν) t =
      ∑ m ∈ Fintype.piFinset (fun _ => Finset.range M) with ∑ r, m r • C.wordRoot w r = ν,
        legs C s V W (rootTerm k (s ^ C.index) C w m) t := by
    intro ν
    rw [rootPart_eq_sum hq hw, map_sum, LinearMap.sum_apply]
    refine (Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_).symm
    · exact (Uq.mem_pbwFiber hw.1).2 (Finset.mem_filter.1 hm).2
    · rw [h0 m fun h => hm' (Finset.mem_filter.2 ⟨h, (Uq.mem_pbwFiber hw.1).1 hm⟩),
        LinearMap.zero_apply]
  rw [LinearMap.sum_apply]
  refine (finsum_eq_sum_of_support_subset (s := (Fintype.piFinset fun _ => Finset.range M).image
    fun m => ∑ r, m r • C.wordRoot w r) _ fun ν hν => ?_).trans ?_
  · by_contra h
    refine hν ((hfib ν).trans (Finset.sum_eq_zero fun m hm => (h ?_).elim))
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_filter.1 hm⟩)
  · simp only [hfib]
    exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _

omit [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] in
include hw in
/-- On a module of dimension `n` and type 1 the power `E_r ^ n` of a root vector is zero. -/
theorem action_posRootVector_pow_finrank [FiniteDimensional k V]
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (hV : ⨆ x, vectors C s V x = ⊤) (r : Fin w.length) :
    action C s V (Uq.posRootVector k (s ^ C.index) C w r ^ Module.finrank k V) = 0 := by
  have hC := hw.isFiniteType
  have hint := isInternal_vectors (C.index_ne_zero hC) hs hV
  have hu := ((Uq.pbw_basis_of_isLongestWord hC
    (index_pow_ne_one (k := k) (C.index_ne_zero hC) hs) hw).1 r).1
  have hnil : IsNilpotent (action C s V (Uq.posRootVector k (s ^ C.index) C w r)) := by
    rw [Module.End.isNilpotent_iff_of_finite]
    intro v
    have hv : v ∈ ⨆ x, vectors C s V x := hV ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      by_contra! h
      have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep hint.submodule_iSupIndep
      refine Set.infinite_of_injective_forall_mem (s := {x | vectors C s V x ≠ ⊥})
        (f := fun n : ℕ => x + (n : ℤ) • C.toWeight ⇑(C.wordRoot w r)) ?_ (fun n hn => ?_) hfin
      · intro m n hmn
        obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h => C.wordRoot_ne_zero w r
          (DFunLike.coe_injective (hC.toWeight_injective (h.trans C.toWeight_zero.symm)))
        have h := congrFun (add_left_cancel hmn) i
        simpa using mul_right_cancel₀ hi h
      · refine h n ?_
        rw [← map_pow, action_apply]
        have := VermaModuleB.pow_smul_mem_weightSpace hu hv n
        rw [← Submodule.mem_bot k, ← hn]
        exact this
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      refine ⟨m + n, ?_⟩
      rw [map_add, pow_add, Module.End.mul_apply _ _ b, hn, map_zero, add_zero, ← pow_add, add_comm,
        pow_add, Module.End.mul_apply, hm, map_zero]
  have h := LinearMap.aeval_self_charpoly (action C s V (Uq.posRootVector k (s ^ C.index) C w r))
  rwa [IsNilpotent.charpoly_eq_X_pow_finrank hnil, map_pow, Polynomial.aeval_X, ← map_pow] at h

end

end FurtherNotions.RMatrixOperator

end
