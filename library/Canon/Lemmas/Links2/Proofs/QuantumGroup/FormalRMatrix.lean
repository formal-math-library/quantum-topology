/-
The universal R-matrix of the quantum group over formal power series of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRootVectors
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.RootSystem.WordRootOrder
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorExponential
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.UniversalInvariant

/-!
# The universal R-matrix of the quantum group over formal power series

The isomorphism `Published2.Links.FormalUh.square` of completed tensor squares carries the Cartan
part, the quasi-R-matrix and the universal R-matrix `D Θ⁻¹` of `QuantumGroup.UhB` at `v = e^{h/2}`
to the classes of the series that the proofs take for them.

## Main statements

* `Published2.Links.FormalUh.isFiniteType_toOther_iff`,
  `Published2.Links.FormalUh.isLongestWord_toOther_iff`: finite type and longest words agree.
* `Published2.Links.FormalUh.square_diagonalPart`: the Cartan part.
* `Published2.Links.FormalUh.square_quasiRMatrix`: the quasi-R-matrix.
* `Published2.Links.FormalUh.square_universalRMatrix`: the universal R-matrix.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)

section Words

variable {I : Type*} (C : CartanDatum I)

/-- Finite type agrees. -/
theorem isFiniteType_toOther_iff [Fintype I] : C.toOther.IsFiniteType ↔ C.IsFiniteType := by
  refine ⟨fun h β hβ => ?_, C.isFiniteType_toOther⟩
  have e := h.2 (Finsupp.equivFunOnFinite.symm β) fun h0 => hβ (funext fun i => by
    simpa using DFunLike.congr_fun h0 i)
  rwa [C.form_toOther_self] at e

/-- The words of the longest element agree. -/
theorem isLongestWord_toOther_iff [Fintype I] (hC : C.IsFiniteType) (w : List I) :
    C.toOther.IsLongestWord w ↔ C.IsLongestWord w := by
  refine ⟨fun hw => ?_, C.isLongestWord_toOther⟩
  obtain ⟨w₀, h₀⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hC
  have hred : C.IsReducedWord w := fun v hv => hw.1 v ((C.wordProd_toOther_eq_iff v w).2 hv)
  have hid : C.wordProd (w₀.reverse ++ w) = AddMonoidHom.id _ := by
    refine C.wordProd_eq_id_of_forall_nonneg _ fun j => ?_
    have hj : C.wordProd w (Finsupp.single j 1) ≤ 0 := by
      rw [← C.wordProd_toOther_apply]
      exact hw.2 j
    have h2 := CartanDatum.IsLongestWord.wordProd_nonpos C
      (CartanDatum.IsLongestWord.reverse C h₀) (neg_nonneg.mpr hj)
    rw [map_neg] at h2
    rw [CartanDatum.wordProd_append, AddMonoidHom.comp_apply]
    exact neg_nonpos.mp h2
  have hprod : C.wordProd w₀ = C.wordProd w := by
    refine AddMonoidHom.ext fun μ => ?_
    have h3 := DFunLike.congr_fun hid μ
    rw [CartanDatum.wordProd_append, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h3
    rw [← C.wordProd_apply_reverse w₀ (C.wordProd w μ), h3]
  exact ⟨hred, fun v hv => (h₀.2 v hv).trans (h₀.1 w hprod.symm)⟩

end Words

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i)

include hd in
/-- The inverse of the Gram matrix of the coroots has the entries `d_i c_ij d_j`. -/
theorem gramMatrix_inv (hC : C.IsFiniteType) :
    (gramMatrix C.toOther.a d)⁻¹ = Matrix.of fun i j => algebraMap ℚ k
      (C.d i * UhB.rMatrix.invPairing C i j * C.d j) := by
  refine Matrix.inv_eq_left_inv (Matrix.ext fun j l => ?_)
  have hd' : ∀ i, (C.d i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hs : ∀ i, ((d i)⁻¹ : kˣ).val = algebraMap ℚ k (C.d i : ℚ)⁻¹ := fun i => by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hd, ← map_natCast (algebraMap ℚ k), ← map_mul, mul_inv_cancel₀ (hd' i), map_one]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, gramMatrix, hs, CartanDatum.toOther_a]
  have e := UhB.rMatrix.sum_invPairing_mul_cartan hC.isUnit_det_pairing j l
  calc ∑ i, algebraMap ℚ k (C.d j * UhB.rMatrix.invPairing C j i * C.d i) *
        ((C.cartan l i : k) * algebraMap ℚ k (C.d i : ℚ)⁻¹)
      = algebraMap ℚ k ((C.d j : ℚ) * ((∑ i, (C.d i : ℚ) *
          UhB.rMatrix.invPairing C i j * (C.cartan i l : ℚ)) / C.d l)) := by
        rw [Finset.sum_div, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : (C.d i : ℚ) * C.cartan i l = C.d l * C.cartan l i := by
          exact_mod_cast C.symm i l
        rw [← map_intCast (algebraMap ℚ k), ← map_mul, ← map_mul,
          UhB.rMatrix.invPairing_symm C i j]
        congr 1
        field_simp [hd']
        linear_combination -UhB.rMatrix.invPairing C j i * hsym
    _ = _ := by
        rw [e]
        split_ifs with hjl
        · subst hjl
          rw [one_div, mul_inv_cancel₀ (hd' _), map_one]
        · rw [zero_div, mul_zero, map_zero]

/-- The Cartan part `D`. -/
theorem square_diagonalPart (hC : C.IsFiniteType) :
    square hd (UhB.diagonalPart k C (halfParameter k) hC :
        (Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))ˣ) =
      tensorMk C.toOther.a d (cartanFactor (gramMatrix C.toOther.a d)⁻¹) := by
  have := isAdicComplete_tensorPower (a := C.toOther.a) (d := d) (n := 2)
  set Y := UhB.rMatrix.cartanExponent k C (halfParameter k)
  set y : ⨂[k] _ : Fin 2, Free I k := algebraMap ℚ k (1 / 2) •
    ∑ i, ∑ j, (gramMatrix C.toOther.a d)⁻¹ i j • cartanPair i j
  have hs : ∀ (c : k) (z : TensorPower C.toOther.a d 2),
      (PowerSeries.C c : k⟦X⟧) • z = c • z := fun c z => by
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (relationIdeal d C.toOther.a 2).ringCon) z
    change PowerSeries.C c • tensorMk C.toOther.a d u = c • tensorMk C.toOther.a d u
    rw [smul_tensorMk, ← map_smul, Algebra.smul_def]
    simp [scalarSeries, PowerSeries.algebraMap_apply]
  have hy : (halfParameter k : k⟦X⟧) • square hd Y = relConst d C.toOther.a y := by
    simp only [Y, y, UhB.rMatrix.cartanExponent, map_sum, map_smul, square_tmul,
      ← equiv_H hd, legHom_equiv, H, gramMatrix_inv hd hC, Matrix.of_apply]
    rw [halfParameter, hs]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [hs, ← relConst_single, ← relConst_single, cartanPair, ← map_mul (relConst d C.toOther.a)]
  change square hd (Hadic.exp k ((X * halfParameter k : k⟦X⟧) • Y)) = _
  refine (Hadic.map_exp k (square hd).toAlgHom
    ⟨halfParameter k • Y, mul_smul _ _ _⟩).trans ?_
  change Hadic.exp k (square hd _) = _
  rw [map_smul, mul_smul, hy]
  refine Hadic.tsum_eq_of_hasSum k ?_
  change Canon.HasAdicSum (X : k⟦X⟧) _ _
  convert hasAdicSum_tensorMk_expSeries (a := C.toOther.a) (d := d) y using 1
  · funext m
    rw [smul_pow, hs, smul_comm]
  · rfl

/-- A term of the quasi-R-matrix. -/
theorem square_quasiRTerm (hC : C.IsFiniteType) (w : List I) (n : Fin w.length → ℕ) :
    square hd (UhB.quasiRMatrixOp.term k C (halfParameter k) w n) =
      tensorMk C.toOther.a d (quasiRTerm C.toOther.a d w n) := by
  have hF : ∀ r : Fin w.length,
      ((-1) ^ n r * (((UhB.q k (halfParameter k) ^ C.d (w.get r)) ^
          (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧)) •
        QuantumGroup.dividedPowerB (UhB.q k (halfParameter k) ^ C.d (w.get r))
          (UhB.negRootVector k C (halfParameter k) w r) (n r) =
      equiv hd (((-1) ^ n r * ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) :
          k⟦X⟧ˣ) : k⟦X⟧) * invFactorial d (w.get r) (n r)) •
        rootVectorF C.toOther.a d w r ^ n r) := fun r => by
    rw [← (equiv_rootVector hd hC w r).2, dividedPowerB_equiv hd, q_pow_eq hd, map_smul, map_smul,
      smul_smul]
  have hE : ∀ r : Fin w.length,
      ((((UhB.q k (halfParameter k) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((UhB.q k (halfParameter k) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^
            n r) • UhB.posRootVector k C (halfParameter k) w r ^ n r =
      equiv hd ((((q d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r •
        rootVectorE C.toOther.a d w r ^ n r) := fun r => by
    rw [← (equiv_rootVector hd hC w r).1, q_pow_eq hd, map_smul, map_pow]
  have hs : ∀ (f : Fin w.length → k⟦X⟧) (v : Fin w.length → Canon.FormalQuantumGroup C.toOther.a d),
      (List.ofFn fun r => equiv hd (f r • v r)).reverse.prod =
        (∏ r, f r) • equiv hd (List.ofFn v).reverse.prod := fun f v => by
    rw [← map_smul, ← QuantumGroup.prod_reverse_ofFn_smul, map_list_prod, List.map_reverse,
      List.map_ofFn]
    rfl
  have hv : ∀ v : Fin w.length → PowerSeries (Free I k),
      (List.ofFn fun r => Canon.FormalQuantumGroup.mk C.toOther.a d (v r) ^ n r).reverse.prod =
        Canon.FormalQuantumGroup.mk C.toOther.a d
          (List.ofFn fun r => v r ^ n r).reverse.prod := fun v => by
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    simp only [Function.comp_def, map_pow]
  rw [quasiRTerm, ← smul_tensorMk, map_mul, ← tensorLeg_mk, ← tensorLeg_mk, ← hv, ← hv,
    UhB.quasiRMatrixOp.term]
  simp only [hF, hE, hs]
  simp only [square_tmul, map_smul, legHom_equiv, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  ring

/-- The quasi-R-matrix `Θ`. -/
theorem square_quasiRMatrixOp (hC : C.IsFiniteType) (w : List I) :
    square hd (UhB.quasiRMatrixOp k C (halfParameter k) w) =
      tensorMk C.toOther.a d (quasiRMatrix C.toOther.a d w) := by
  classical
  have hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ), m < ∑ r, n r →
      coeff m (quasiRTerm C.toOther.a d w n) = 0 := fun n m hm => by
    obtain ⟨c, hc⟩ := exists_quasiRTerm_eq (D := C.toOther) (d := d) n
    rw [hc, coeff_scalarSeries_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_X_pow_mul', if_neg (by omega), zero_smul]
  have hsum : Hadic.HasSum k
      (fun n => square hd (UhB.quasiRMatrixOp.term k C (halfParameter k) w n))
      (tensorMk C.toOther.a d (quasiRMatrix C.toOther.a d w)) := by
    simp only [square_quasiRTerm hd hC]
    intro K
    refine ⟨Fintype.piFinset fun _ => Finset.range K, fun s' h' => ?_⟩
    have hdvd : (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) ^ K ∣
        quasiRMatrix C.toOther.a d w - ∑ n ∈ s', quasiRTerm C.toOther.a d w n := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, map_sum, sub_eq_zero, quasiRMatrix, coeff_mk]
      refine (Finset.sum_bij_ne_zero
        (fun (n : Fin w.length → Fin (m + 1)) _ _ => fun r => (n r : ℕ))
        (fun n _ _ => h' ?_) (fun n _ _ n' _ _ e => ?_) (fun n _ hn => ?_) fun n _ _ => rfl)
      · simp only [Fintype.mem_piFinset, Finset.mem_range]
        intro r
        have := (n r).isLt
        omega
      · exact funext fun r => Fin.ext (congrFun e r)
      · refine ⟨fun r => ⟨n r, ?_⟩, Finset.mem_univ _, hn, rfl⟩
        by_contra hlt
        exact hn (hzero n m ((not_lt.1 hlt).trans
          (Finset.single_le_sum (fun r _ => Nat.zero_le (n r)) (Finset.mem_univ r))))
    obtain ⟨v, hv⟩ := hdvd
    exact ⟨tensorMk C.toOther.a d v, by
      rw [X_pow_smul_tensorMk, ← hv, map_sub, map_sum]⟩
  rw [← (square hd).apply_symm_apply (tensorMk _ _ _)]
  refine congrArg (square hd) (Hadic.tsum_eq_of_hasSum k ?_)
  simpa using hsum.map k (square hd).symm.toLinearMap

/-- The R-matrix `R = D Θ⁻¹`. -/
theorem square_rMatrixOp (hC : C.IsFiniteType) (w : List I) :
    square hd (UhB.rMatrixOp k C (halfParameter k) hC w) =
      tensorMk C.toOther.a d (cartanFactor (gramMatrix C.toOther.a d)⁻¹ *
        PowerSeries.invOfUnit (quasiRMatrix C.toOther.a d w) 1) := by
  have hu := constantCoeff_quasiRMatrix C.toOther.a d w
  have hinv : Ring.inverse (UhB.quasiRMatrixOp k C (halfParameter k) w) =
      (square hd).symm (tensorMk C.toOther.a d
        (PowerSeries.invOfUnit (quasiRMatrix C.toOther.a d w) 1)) := by
    refine Hopf.ringInverse_eq_of_mul_eq_one ?_ ?_ <;> refine (square hd).injective ?_ <;>
      rw [map_mul, map_one, AlgEquiv.apply_symm_apply, square_quasiRMatrixOp hd hC, ← map_mul]
    · rw [PowerSeries.mul_invOfUnit _ _ (by simpa using hu), map_one]
    · rw [PowerSeries.invOfUnit_mul _ _ (by simpa using hu), map_one]
  rw [UhB.rMatrixOp, hinv, map_mul, square_diagonalPart hd hC, AlgEquiv.apply_symm_apply, map_mul]

/-- The quasi-R-matrix `Θ` of a longest word. -/
theorem square_quasiRMatrix (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    square hd (UhB.quasiRMatrix k C w) =
      tensorMk C.toOther.a d (quasiRMatrix C.toOther.a d w) :=
  square_quasiRMatrixOp hd hC w

/-- The universal R-matrix `R = D Θ⁻¹`. -/
theorem square_universalRMatrix {w : List I} (h : IsStandardData C.toOther d w)
    (hC : C.IsFiniteType) (hw : C.IsLongestWord w) :
    square hd (UhB.universalRMatrix k C hC ⟨w, hw⟩) =
      tensorMk C.toOther.a d (rMatrixSeries C.toOther d w h) :=
  square_rMatrixOp hd hC w

end Published2.Links.FormalUh
