/-
Values of series over an algebra in a complete algebra, and the exponential series among them.
-/
import Canon.Lemmas.Hadic.Exp
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.QuasiRMatrix

/-!
# Values of exponential series

Let `B` be an `h`-adically complete algebra over `k⟦X⟧`, `h = X`.  A ring map `S` from a
`k`-algebra `A` to `B` that respects the scalars gives a value in `B` to every power series over
`A`, with `X` read as `h`.  The proofs write exponentials and `q`-exponentials as series over
`A`; their values are the official ones.

## Main results

* `Published2.Links.SymbolSeries.eval_expSeries`: the exponential
  `Canon.FormalQuantumGroup.expSeries` is `Hadic.exp`.
* `Published2.Links.SymbolSeries.eval_qExp`: the `q`-exponential `Canon.FormalQuantumGroup.qExp` is
  `Hadic.qExp`.
* `Published2.Links.SymbolSeries.exp_smul_zsmul`: the exponential of an integral multiple.
* `Published2.Links.SymbolSeries.eval_comp`: values commute with maps of complete algebras.
-/

open PowerSeries Canon.FormalQuantumGroup

namespace Published2.Links.SymbolSeries

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- A power of a series without constant term has no terms of lower degree. -/
theorem coeff_mul_pow_eq_zero {x : PowerSeries A} (hx : constantCoeff x = 0) (r : PowerSeries A)
    {m i : ℕ} (h : m < i) : coeff m (r * x ^ i) = 0 := by
  obtain ⟨y, rfl⟩ := X_dvd_iff.2 hx
  refine X_pow_dvd_iff.1 ⟨r * y ^ i, ?_⟩ m h
  rw [(commute_X y).symm.mul_pow, ← mul_assoc, ← mul_assoc, X_pow_mul]

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

section Exponents

variable [Algebra ℚ k]

/-- The exponential of a multiple by a natural number is a power. -/
theorem exp_smul_nsmul (y : B) (n : ℕ) :
    Hadic.exp k ((X : k⟦X⟧) • (n • y)) = Hadic.exp k ((X : k⟦X⟧) • y) ^ n := by
  induction n with
  | zero => rw [zero_smul, smul_zero, pow_zero, Hadic.exp_zero]
  | succ n ih =>
    rw [succ_nsmul, Hadic.exp_smul_add k ((Commute.refl y).smul_left n), ih, pow_succ]

/-- The exponential of a multiple by an integer, with the powers of the exponentials of `y` and of
`-y`. -/
theorem exp_smul_zsmul (y : B) (n : ℤ) :
    Hadic.exp k ((X : k⟦X⟧) • (n • y)) =
      Hadic.exp k ((X : k⟦X⟧) • y) ^ n.toNat * Hadic.exp k ((X : k⟦X⟧) • -y) ^ (-n).toNat := by
  rcases le_total 0 n with h | h
  · lift n to ℕ using h
    rw [natCast_zsmul, exp_smul_nsmul, Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, mul_one]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    rw [neg_smul, natCast_zsmul, ← smul_neg, exp_smul_nsmul, neg_neg, Int.toNat_natCast,
      Int.toNat_neg_natCast, pow_zero, one_mul]

end Exponents

omit [Algebra k A] in
/-- A map of complete algebras commutes with taking values of series. -/
theorem eval_comp {B' : Type*} [Ring B'] [Algebra k⟦X⟧ B']
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B'] (g : B →ₐ[k⟦X⟧] B') (S : A →+* B)
    (u : PowerSeries A) :
    Hadic.seriesEval (X : k⟦X⟧) ((g : B →+* B').comp S) u =
      g (Hadic.seriesEval (X : k⟦X⟧) S u) := by
  have h : (g : B →+* B').comp (Hadic.seriesEval (X : k⟦X⟧) S) =
      Hadic.seriesEval (X : k⟦X⟧) ((g : B →+* B').comp S) :=
    Hadic.ringHom_ext_of_C (X : k⟦X⟧) _ _ (by simp) (by simp) fun a => by simp
  exact (DFunLike.congr_fun h u).symm

variable {S : A →+* B} (hS : ∀ c : k, S (algebraMap k A c) = algebraMap k⟦X⟧ B (C c))
include hS

/-- The value of a multiple by a series of scalars. -/
theorem eval_scalarSeries_mul (r : k⟦X⟧) (u : PowerSeries A) :
    Hadic.seriesEval (X : k⟦X⟧) S (scalarSeries r * u) = r • Hadic.seriesEval (X : k⟦X⟧) S u := by
  rw [map_mul, scalarSeries, Hadic.seriesEval_map_algebraMap _ hS, ← Algebra.smul_def]

/-- The value of a series in the powers of a series without constant term. -/
theorem eval_mk_powers (c : ℕ → k⟦X⟧) {x : PowerSeries A} (hx : constantCoeff x = 0) :
    Hadic.seriesEval (X : k⟦X⟧) S (PowerSeries.mk fun N =>
        coeff N (∑ m ∈ Finset.range (N + 1), scalarSeries (c m) * x ^ m)) =
      Hadic.tsum k fun m => c m • Hadic.seriesEval (X : k⟦X⟧) S x ^ m := by
  refine (Hadic.tsum_eq_of_hasSum k fun n => ⟨Finset.range n, fun G hG => ?_⟩).symm
  have h : ∑ i ∈ G, c i • Hadic.seriesEval (X : k⟦X⟧) S x ^ i =
      Hadic.seriesEval (X : k⟦X⟧) S (∑ i ∈ G, scalarSeries (c i) * x ^ i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_scalarSeries_mul hS, map_pow]
  rw [h]
  refine Hadic.exists_seriesEval_sub_eq_smul _ _ _ _ n fun m hm => ?_
  rw [coeff_mk, map_sum, map_sum]
  refine Finset.sum_subset (fun i hi => hG (Finset.mem_range.2 ?_)) fun i _ hi => ?_
  · have := Finset.mem_range.1 hi
    omega
  · exact coeff_mul_pow_eq_zero hx _ (by simpa using hi)

/-- The value of the exponential series `∑ Xⁿ uⁿ / n!` of the proofs is the official exponential of
`h S(u)`. -/
theorem eval_expSeries [Algebra ℚ k] (u : A) :
    Hadic.seriesEval (X : k⟦X⟧) S (expSeries (k := k) u) = Hadic.exp k ((X : k⟦X⟧) • S u) := by
  have h := eval_mk_powers hS (fun m => C (algebraMap ℚ k (m.factorial : ℚ)⁻¹))
    (x := X * C u) (by simp)
  rw [map_mul, Hadic.seriesEval_X, Hadic.seriesEval_C, smul_one_mul] at h
  rw [Hadic.exp, ← h]
  congr 1
  ext N
  rw [expSeries, coeff_mk, coeff_mk, map_sum, Finset.sum_eq_single_of_mem N (by simp)]
  · rw [(commute_X (C u)).symm.mul_pow, scalarSeries, PowerSeries.map_C, ← map_pow,
      ← mul_assoc, ← X_pow_mul, mul_assoc, ← map_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_C, Algebra.smul_def]
  · intro m hm hne
    have := Finset.mem_range.1 hm
    rw [(commute_X (C u)).symm.mul_pow, scalarSeries, PowerSeries.map_C, ← map_pow,
      ← mul_assoc, ← X_pow_mul, mul_assoc, ← map_mul, coeff_X_pow_mul', if_pos (by omega), coeff_C,
      if_neg (by omega)]

/-- The value of the `q`-exponential `∑ xᵐ / (m)_p!` of the proofs is the official `q`-exponential
at the same base, for every series `x` without constant term and every base `p` with constant term
`1`. -/
theorem eval_qExp [Algebra ℚ k] {p : k⟦X⟧} (hp : constantCoeff p = 1) {x : PowerSeries A}
    (hx : constantCoeff x = 0) :
    Hadic.seriesEval (X : k⟦X⟧) S (qExp p x) =
      Hadic.qExp k p (Hadic.seriesEval (X : k⟦X⟧) S x) := by
  rw [Hadic.qExp_eq_tsum_smul k p fun m => Hadic.isUnit_prod_sum_range_pow hp m]
  exact eval_mk_powers hS _ hx

end Published2.Links.SymbolSeries
