import Canon.Lemmas.FurtherNotions.RMatrixBraiding.CartanPart
import Canon.Lemmas.FurtherNotions.RMatrixBraiding.Series
import Canon.Lemmas.QuantumGroup.RMatrixSeries
import Canon.Lemmas.QuantumGroup.Sl2Braiding
import Canon.Lemmas.QuantumGroup.TensorAction
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The braiding of quantum `sl₂` is the flip after the R-matrix

`QuantumGroup.IsRMatrixBraiding` describes the braiding given by the universal R-matrix through its
properties. For quantum `sl₂` at `q = s ^ 2` the R-matrix is given by a formula: on the tensor
product of two modules of type 1, the first of finite dimension, it is the operator

`R = R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`,

where `R₀` multiplies the tensor of vectors of weights `x` and `y` by `q ^ (x y / 2) = s ^ (x y)`,
and the sum is finite because `E` is nilpotent. This file proves that `v ⊗ w ↦ flip (R (v ⊗ w))` has
the properties, and that it is the only linear map that has them.

## Main definitions

* `FurtherNotions.RMatrixBraiding.slTwoRMatrix hV hW`: the operator `R` on `V ⊗ W`.

## Main results

* `FurtherNotions.RMatrixBraiding.isRMatrixBraiding_slTwo_iff`: a linear map is the braiding given by
  the universal R-matrix exactly when it is the flip after `R`.
* `FurtherNotions.RMatrixBraiding.existsUnique_isRMatrixBraiding_slTwo`: so there is exactly one.
-/

open scoped TensorProduct

open QuantumGroup

namespace FurtherNotions.RMatrixBraiding

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {k : Type*} [Field k]
  {s : kˣ} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

omit [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] in
/-- If `E_i ^ N` kills `V`, the power `(E_i ⊗ 1) ^ N` on `V ⊗ W` is zero. -/
theorem legL_pow_eq_zero {i : ι} {N : ℕ}
    (hN : ∀ v : V, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ N • v = 0) :
    Uq.legL (action C s V) W (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) ^ N = 0 := by
  rw [← map_pow]
  refine TensorProduct.ext' fun v w => ?_
  rw [Uq.legL_apply_tmul, action_apply, hN, TensorProduct.zero_tmul, LinearMap.zero_apply]

omit [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] in
/-- On a module of dimension `n`, at a parameter that is not a root of unity, `E_i ^ n` is zero. -/
theorem E_pow_finrank_smul [FiniteDimensional k V]
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (i : ι) (v : V) :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ Module.finrank k V • v = 0 := by
  have h := (Uq.isQuantumSl2Triple (s ^ C.index) (RootDatum.rootLattice C) V i).isNilpotent_E
    (Uq.pow_ne_one_of_not_root hq i)
  have h1 := LinearMap.aeval_self_charpoly (Uq.toEnd (s ^ C.index) (RootDatum.rootLattice C) V
    (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i))
  rw [IsNilpotent.charpoly_eq_X_pow_finrank h, map_pow, Polynomial.aeval_X] at h1
  rw [← Uq.toEnd_pow_apply, h1, LinearMap.zero_apply]

/-- The value of the R-matrix of an index on the tensor of two weight vectors. The sum can be
stopped at any power of `E_i` that kills the first one. -/
theorem cartanPart_mul_legSeries_tmul (hV : DirectSum.IsInternal (vectors C s V))
    (hW : DirectSum.IsInternal (vectors C s W)) (i : ι) {M N : ℕ} {x y : ι → ℤ} {v : V}
    (hv : v ∈ vectors C s V x) {w : W} (hw : w ∈ vectors C s W y)
    (hM : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ M • v = 0)
    (hN : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ N • v = 0) :
    (cartanPart hV hW * legSeries (Uq.legL (action C s V) W) (Uq.legR V (action C s W)) i M)
        (v ⊗ₜ[k] w) =
      ∑ n ∈ Finset.range N, ((((s ^ C.index) ^ C.d i : kˣ) : k) ^ (n * (n - 1) / 2) *
            ((((s ^ C.index) ^ C.d i : kˣ) : k) - (((s ^ C.index) ^ C.d i)⁻¹ : kˣ)) ^ n /
            qFactorial ((s ^ C.index) ^ C.d i) n *
          ((s ^ C.scaledWeightForm (x + (n : ℤ) • C.simpleRoot i)
            (y - (n : ℤ) • C.simpleRoot i) : kˣ) : k)) •
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • v) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • w) := by
  simp only [← thetaCoeff_eq]
  have h : ∀ {L n : ℕ}, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ L • v = 0 → L ≤ n →
      (Crystal.thetaCoeff ((s ^ C.index) ^ C.d i) n *
          ((s ^ C.scaledWeightForm (x + (n : ℤ) • C.simpleRoot i)
            (y - (n : ℤ) • C.simpleRoot i) : kˣ) : k)) •
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • v) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • w) = 0 := fun {L n} hL hn => by
    rw [E_pow_smul_eq_zero_of_le i hL hn, TensorProduct.zero_tmul, smul_zero]
  rw [Module.End.mul_apply, legSeries, LinearMap.sum_apply, map_sum,
    Finset.sum_congr rfl fun n _ => ?_]
  · rcases le_total M N with hMN | hNM
    · exact (Finset.eventually_constant_sum (fun n hn => h hM hn) hMN).symm
    · exact Finset.eventually_constant_sum (fun n hn => h hN hn) hNM
  · rw [← map_pow, ← map_pow, LinearMap.smul_apply, Module.End.mul_apply, Uq.legR_apply_tmul,
      Uq.legL_apply_tmul, action_apply, action_apply, map_smul,
      cartanPart_tmul hV hW (E_pow_smul_mem_vectors hv i n) (F_pow_smul_mem_vectors hw i n),
      smul_smul]

section slTwo

open Sl2Braiding (datum)

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) V]
  [IsScalarTower k (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) V]
  [Module (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) W]
  [IsScalarTower k (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) W]

/-- The R-matrix `R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n` of quantum `sl₂` at
`q = s ^ 2` on the tensor product of two modules. Since `E ^ n` is zero on a module of dimension at
most `n`, the sum is over `n < dim V`. -/
noncomputable def slTwoRMatrix (hV : DirectSum.IsInternal (vectors datum s V))
    (hW : DirectSum.IsInternal (vectors datum s W)) : Module.End k (V ⊗[k] W) :=
  cartanPart hV hW * ∑ n ∈ Finset.range (Module.finrank k V),
    (((s ^ datum.index : kˣ) : k) ^ (n * (n - 1) / 2) *
        (((s ^ datum.index : kˣ) : k) - ((s ^ datum.index)⁻¹ : kˣ)) ^ n /
        qFactorial (s ^ datum.index) n) •
      TensorProduct.map
        (action datum s V (Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ n))
        (action datum s W (Uq.F k (s ^ datum.index) (RootDatum.rootLattice datum) () ^ n))

/-- The R-matrix is the Cartan part times the series of the only index. -/
theorem slTwoRMatrix_eq (hV : DirectSum.IsInternal (vectors datum s V))
    (hW : DirectSum.IsInternal (vectors datum s W)) :
    slTwoRMatrix hV hW = cartanPart hV hW * legSeries (Uq.legL (action datum s V) W)
      (Uq.legR V (action datum s W)) () (Module.finrank k V) := by
  rw [slTwoRMatrix, legSeries]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← map_pow, ← map_pow, show datum.d () = 1 from rfl, pow_one, thetaCoeff_eq]
  congr 1
  exact TensorProduct.ext' fun v w => rfl

omit [Module (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) W]
  [IsScalarTower k (Uq k (s ^ datum.index) (RootDatum.rootLattice datum)) W] in
/-- A module of type 1 and of finite dimension over quantum `sl₂`, at a parameter that is not a root
of unity, is generated by weight vectors killed by `E`. -/
theorem span_singular_eq_top [FiniteDimensional k V]
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ datum.index) ^ n ≠ 1) (hV : ⨆ x, vectors datum s V x = ⊤) :
    Submodule.span (Uq k (s ^ datum.index) (RootDatum.rootLattice datum))
      {v : V | (∃ x : Unit → ℤ, v ∈ vectors datum s V x) ∧
        ∀ i, Uq.E k (s ^ datum.index) (RootDatum.rootLattice datum) i • v = 0} = ⊤ := by
  have hsup : ⨆ wt, weightSpace (s ^ datum.index) (RootDatum.rootLattice datum) V wt = ⊤ :=
    top_le_iff.1 (hV ▸ iSup_le fun x => le_iSup (weightSpace _ _ V) (datum.weight x))
  obtain ⟨n, hn⟩ := (Uq.isQuantumSl2Triple (s ^ datum.index) (RootDatum.rootLattice datum) V
    ()).isNilpotent_F (Uq.pow_ne_one_of_not_root hq ())
  refine eq_top_iff.2 fun v _ => Uq.string_induction_of_iSup_weightSpace
    (P := fun v => v ∈ Submodule.span _ _) hq hsup () (fun v => ⟨_, E_pow_finrank_smul hq () v⟩)
    (fun v => ⟨n, by rw [← Uq.toEnd_pow_apply, hn, LinearMap.zero_apply]⟩) (zero_mem _)
    (fun _ _ => add_mem) (fun N j η _ hE hK => Submodule.smul_mem _ _ (Submodule.subset_span ?_)) v
  refine ⟨⟨fun _ => N, mem_weightSpace_rootLattice_iff.2 fun _ => ?_⟩, fun _ => hE⟩
  rw [CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast, ← LatticeDatum.rootLattice_root]
  exact hK

/-- **The braiding of quantum `sl₂` is the flip after the R-matrix.** Let `V` and `W` be modules of
type 1 of quantum `sl₂` at `q = s ^ 2`, where `s` is not a root of unity, and let `V` have finite
dimension. The linear map `v ⊗ w ↦ flip (R (v ⊗ w))`, with
`R = R₀ ∑ q ^ (n (n - 1) / 2) (q - q⁻¹) ^ n / [n]_q! E ^ n ⊗ F ^ n`, is the only one with the
properties of `IsRMatrixBraiding`. -/
theorem isRMatrixBraiding_slTwo_iff [FiniteDimensional k V] (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (hV : DirectSum.IsInternal (vectors datum s V)) (hW : DirectSum.IsInternal (vectors datum s W))
    {c : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    IsRMatrixBraiding datum s c ↔
      c = (TensorProduct.comm k V W).toLinearMap ∘ₗ slTwoRMatrix hV hW := by
  have hq := Sl2Braiding.sq_pow_ne_one s hs
  have hN := E_pow_finrank_smul (V := V) hq ()
  constructor
  · intro hc
    refine hV.tensor_ext hW fun x y v hv w hw => ?_
    rw [slTwoRMatrix_eq, LinearMap.comp_apply,
      cartanPart_mul_legSeries_tmul hV hW () hv hw (hN v) (hN v)]
    exact hc.2.2.2.2.2.2 () x y v w _ hv (fun j hj => absurd rfl hj) (hN v) hw
  · rintro rfl
    rw [slTwoRMatrix_eq]
    refine ⟨?_, hs, ?_, hW.submodule_iSup_eq_top, ?_, ?_, ?_⟩
    · rw [Sl2Braiding.index_datum]
      exact two_ne_zero
    · exact span_singular_eq_top hq hV.submodule_iSup_eq_top
    · refine (isRepHom_tensorRep_iff datum s _).2 ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
      · rw [← tensorRep_E, ← tensorRep_E]
        exact comm_comp_tensorRep (mul_legSeries_mul_E _ hq (isLegDiagonal_cartanPart hV hW)
          (legL_pow_eq_zero hN))
      · rw [← tensorRep_F, ← tensorRep_F]
        exact comm_comp_tensorRep (mul_legSeries_mul_F _ hq (isLegDiagonal_cartanPart hV hW)
          (legL_pow_eq_zero hN))
      · rw [← tensorRep_K, ← tensorRep_K]
        exact comm_comp_tensorRep (mul_legSeries_mul_K _ (isLegDiagonal_cartanPart hV hW) μ)
    · intro x y v w hv hEv hw
      rw [LinearMap.comp_apply, cartanPart_mul_legSeries_tmul hV hW () hv hw (hN v)
        (N := 1) (by rw [pow_one, hEv]), Finset.sum_range_one]
      simp [qFactorial]
    · intro i x y v w N hv _ hNv hw
      rw [LinearMap.comp_apply, cartanPart_mul_legSeries_tmul hV hW () hv hw (hN v) hNv]
      rfl

/-- Two modules of type 1 of quantum `sl₂` at `q = s ^ 2`, the first of finite dimension, have
exactly one braiding given by the universal R-matrix, if `s` is not a root of unity. -/
theorem existsUnique_isRMatrixBraiding_slTwo [FiniteDimensional k V]
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (hV : IsTypeOne (s ^ datum.index) (RootDatum.rootLattice datum) V)
    (hW : IsTypeOne (s ^ datum.index) (RootDatum.rootLattice datum) W) :
    ∃! c : V ⊗[k] W →ₗ[k] W ⊗[k] V, IsRMatrixBraiding datum s c := by
  have hD : datum.index ≠ 0 := by rw [Sl2Braiding.index_datum]; exact two_ne_zero
  have h := fun c => isRMatrixBraiding_slTwo_iff (c := c) hs
    (isInternal_vectors hD hs (iSup_vectors_eq_top_iff.2 hV))
    (isInternal_vectors hD hs (iSup_vectors_eq_top_iff.2 hW))
  exact ⟨_, (h _).2 rfl, fun c hc => (h c).1 hc⟩

end slTwo

end FurtherNotions.RMatrixBraiding
