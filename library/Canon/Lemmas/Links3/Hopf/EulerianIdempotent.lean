import Canon.Published3.Hopf.EulerianIdempotent
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# The first Eulerian idempotent as a projection

The logarithm of the identity map of a connected graded bialgebra for the convolution product has
values in the primitive elements if the bialgebra is cocommutative, and vanishes on products of
elements with counit `0` if the bialgebra is commutative. Both follow from the formula
`log (g * h) = log g + log h` for commuting elements `g` and `h` of a convolution algebra: the
coproduct is the convolution product of the two maps `A → A ⊗ A`, and the product is that of the two
maps `A ⊗ A → A`.

## Main results

* `Published3.Eulerian.comul_eulerianIdempotent`: the values are primitive.
* `Published3.Eulerian.eulerianIdempotent_of_primitive`: primitive elements are fixed.
* `Published3.Eulerian.eulerianIdempotent_mul_of_primitive`: the value at a product of two primitive
  elements.
* `Published3.Eulerian.eulerianIdempotent_mul`: the value at a product in a commutative bialgebra.
-/

open TensorProduct WithConv Coalgebra

namespace Published3.Eulerian

section Log

variable {R H M : Type*} [CommRing R] [Algebra ℚ R] [Ring H] [Algebra R H] [AddCommGroup M]
  [Module R M]

/-- If a linear map vanishes on all monomials in the commuting elements `x` and `y` of degree above
`N`, then it sends the logarithm of `(1 + x) * (1 + y)`, cut off after the `N`-th power, to the sum
of the values at the logarithms of `1 + x` and `1 + y`. -/
theorem map_log_mul (φ : H →ₗ[R] M) {x y : H} (hxy : Commute x y) {N : ℕ}
    (h : ∀ i j, N < i + j → φ (x ^ i * y ^ j) = 0) :
    ∑ k ∈ Finset.range N, algebraMap ℚ R ((-1) ^ k / (k + 1)) • φ ((x + y + x * y) ^ (k + 1)) =
      ∑ k ∈ Finset.range N, algebraMap ℚ R ((-1) ^ k / (k + 1)) • φ (x ^ (k + 1)) +
        ∑ k ∈ Finset.range N, algebraMap ℚ R ((-1) ^ k / (k + 1)) • φ (y ^ (k + 1)) := by
  let S (d : ℕ) : Submodule R H := Submodule.span R {z | ∃ i j, i + j = d ∧ x ^ i * y ^ j = z}
  have hS (i j : ℕ) : x ^ i * y ^ j ∈ S (i + j) := Submodule.subset_span ⟨i, j, rfl, rfl⟩
  have : SetLike.GradedMonoid S :=
    { one_mem := by simpa using hS 0 0
      mul_mem := by
        intro a b u v hu hv
        have huv := Submodule.mul_mem_mul hu hv
        rw [Submodule.span_mul_span] at huv
        refine Submodule.span_mono ?_ huv
        rintro _ ⟨_, ⟨i, j, rfl, rfl⟩, _, ⟨k, l, rfl, rfl⟩, rfl⟩
        refine ⟨i + k, j + l, by omega, ?_⟩
        change _ = x ^ i * y ^ j * (x ^ k * y ^ l)
        rw [pow_add, pow_add, mul_assoc, mul_assoc, ← mul_assoc (x ^ k), ← mul_assoc (y ^ j),
          (hxy.pow_pow k j).eq] }
  have h0 (d : ℕ) (hd : N < d) {z : H} (hz : z ∈ S d) : φ z = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ hz
    rintro _ ⟨i, j, rfl, rfl⟩
    exact h i j hd
  have hx : x ∈ S 1 := by simpa using hS 1 0
  have hy : y ∈ S 1 := by simpa using hS 0 1
  have hg {z : H} (hz : z ∈ S 1) (d : ℕ) :
      PowerSeries.coeff d (1 + ((Polynomial.monomial 1 z : Polynomial H) : PowerSeries H)) ∈
        S d := by
    rw [map_add, Polynomial.coeff_coe, Polynomial.coeff_monomial, PowerSeries.coeff_one]
    refine add_mem ?_ ?_
    · split_ifs with hd
      · exact hd ▸ SetLike.GradedOne.one_mem
      · exact zero_mem _
    · split_ifs with hd
      · exact hd ▸ hz
      · exact zero_mem _
  have key (f : GradedCompletion S) (p : Polynomial H) (hf : (f : PowerSeries H) = 1 + p)
      (hp : p.coeff 0 = 0) :
      ∑ d ∈ Finset.range (N + 1), φ (GradedCompletion.component S d (GradedCompletion.log f)) =
        ∑ k ∈ Finset.range N, algebraMap ℚ R ((-1) ^ k / (k + 1)) • φ (p.eval 1 ^ (k + 1)) := by
    have hp' : PowerSeries.constantCoeff (p : PowerSeries H) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hp]
    have hc (k d : ℕ) : (p ^ k).coeff d ∈ S d := by
      have hk : (((f - 1) ^ k : GradedCompletion S) : PowerSeries H) = (p ^ k : Polynomial H) := by
        rw [Polynomial.coe_pow, SubmonoidClass.coe_pow]
        congr 1
        exact sub_eq_of_eq_add' hf
      rw [← Polynomial.coeff_coe, ← hk]
      exact ((f - 1) ^ k).2 d
    have he (k : ℕ) : φ (p.eval 1 ^ (k + 1)) =
        ∑ d ∈ Finset.range (N + 1), φ ((p ^ (k + 1)).coeff d) := by
      let e := Polynomial.eval₂RingHom' (RingHom.id H) 1 fun _ => Commute.one_right _
      have h1 : p.eval 1 ^ (k + 1) = e (p ^ (k + 1)) := (map_pow e p (k + 1)).symm
      have h2 : e (p ^ (k + 1)) = Polynomial.eval₂ (RingHom.id H) 1 (p ^ (k + 1)) := rfl
      rw [h1, h2, Polynomial.eval₂_eq_sum_range'
        (n := (p ^ (k + 1)).natDegree + 1 + (N + 1)) _ (by omega), map_sum, eq_comm]
      simp only [one_pow, mul_one, RingHom.id_apply]
      refine Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_
      · rw [Finset.mem_range] at hd ⊢
        omega
      · rw [Finset.mem_range] at hd
        exact h0 d (by omega) (hc _ d)
    simp only [he, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_range] at hd
    have h3 : GradedCompletion.component S d (GradedCompletion.log f) = _ :=
      GradedCompletion.coeff_log f d
    rw [h3, map_sum]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.2 (by omega))
      (fun k hk => ?_) fun k _ => ?_
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
      rw [← Polynomial.coeff_coe, Polynomial.coe_pow,
        GradedCompletion.coeff_pow_eq_zero_of_lt hp' (by omega), map_zero, smul_zero]
    · rw [hf, add_sub_cancel_left, ← Polynomial.coe_pow, Polynomial.coeff_coe, map_smul]
  let g {z : H} (hz : z ∈ S 1) : GradedCompletion S := ⟨_, hg hz⟩
  have hg0 {z : H} (hz : z ∈ S 1) : GradedCompletion.component S 0 (g hz) = 1 := by
    change PowerSeries.coeff 0 (1 + ((Polynomial.monomial 1 z : Polynomial H) : PowerSeries H)) = 1
    rw [map_add, Polynomial.coeff_coe, Polynomial.coeff_monomial]
    simp
  have hm : ((Polynomial.monomial 1 x : Polynomial H) : PowerSeries H) * (Polynomial.monomial 1 y :
      Polynomial H) = (Polynomial.monomial 1 y : Polynomial H) * (Polynomial.monomial 1 x :
      Polynomial H) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_mul, Polynomial.monomial_mul_monomial,
      Polynomial.monomial_mul_monomial, hxy.eq]
  have hcomm : Commute (g hx) (g hy) := Subtype.ext
    ((Commute.one_left _).add_left ((Commute.one_right _).add_right hm))
  have hx1 := key (g hx) _ rfl (by simp)
  have hy1 := key (g hy) _ rfl (by simp)
  have hxy1 := key (g hx * g hy) (Polynomial.monomial 1 (x + y) + Polynomial.monomial 2 (x * y)) (by
    change (1 + ((Polynomial.monomial 1 x : Polynomial H) : PowerSeries H)) *
      (1 + ((Polynomial.monomial 1 y : Polynomial H) : PowerSeries H)) = _
    rw [Polynomial.coe_add, map_add, Polynomial.coe_add, show (2 : ℕ) = 1 + 1 from rfl,
      ← Polynomial.monomial_mul_monomial, Polynomial.coe_mul, add_mul, mul_add, mul_add, one_mul,
      one_mul, mul_one]
    abel) (by simp)
  rw [GradedCompletion.log_mul (hg0 hx) (hg0 hy) hcomm] at hxy1
  simp only [map_add, Finset.sum_add_distrib, hx1, hy1, Polynomial.eval_add,
    Polynomial.eval_monomial, one_pow, mul_one] at hxy1
  exact hxy1.symm

end Log

section Bialgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Bialgebra R A] [Ring B] [Algebra R B]

/-- A convolution product of maps that vanish in the degrees below `k` and below `l` vanishes in the
degrees below `k + l`. -/
theorem convMul_eq_zero (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜] {f g : WithConv (A →ₗ[R] B)}
    {k l : ℕ} (hf : ∀ n < k, ∀ a ∈ 𝒜 n, f a = 0) (hg : ∀ n < l, ∀ a ∈ 𝒜 n, g a = 0) {n : ℕ}
    (hn : n < k + l) {a : A} (ha : a ∈ 𝒜 n) : (f * g) a = 0 := by
  rw [LinearMap.convMul_apply]
  have h : Submodule.tensorAntidiagonal 𝒜 n ≤
      LinearMap.ker (LinearMap.mul' R B ∘ₗ TensorProduct.map f.ofConv g.ofConv) := by
    refine iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun u hu v hv => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply]
    by_cases hk : pq.1 < k
    · rw [show f.ofConv u = 0 from hf _ hk u hu, zero_mul]
    · rw [show g.ofConv v = 0 from hg _ (by omega) v hv, mul_zero]
  exact h (GradedCoalgebra.comul_mem n a ha)

/-- The powers of a map that vanishes in degree `0`. -/
theorem convPow_eq_zero (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜] {f : WithConv (A →ₗ[R] B)}
    (hf : ∀ a ∈ 𝒜 0, f a = 0) (k : ℕ) : ∀ n < k, ∀ a ∈ 𝒜 n, (f ^ k) a = 0 := by
  induction k with
  | zero => exact fun n hn => absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro n hn a ha
    rw [pow_succ]
    exact convMul_eq_zero 𝒜 ih (l := 1) (fun m hm b hb => hf b (Nat.lt_one_iff.1 hm ▸ hb)) hn ha

/-- In a connected graded bialgebra the operator `I` is the difference of the identity and the unit
of the convolution algebra. -/
theorem positiveDegreeProjection_eq (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]
    (h0 : 𝒜 0 = Submodule.span R {1}) :
    GradedBialgebra.positiveDegreeProjection 𝒜 = toConv LinearMap.id - 1 := by
  refine congrArg toConv (congrArg (LinearMap.id - ·) (LinearMap.ext fun a => ?_))
  change GradedAlgebra.proj 𝒜 0 a = algebraMap R A (counit a)
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous n a =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h0.le a.2)
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_coe, DirectSum.of_eq_same, ← hr, map_smul,
        Bialgebra.counit_one, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 a.2 hn.ne',
        GradedCoalgebra.counit_eq_zero (𝒜 := 𝒜) n hn.ne' _ a.2, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The value of the first Eulerian idempotent of a connected graded bialgebra in degree `n`. -/
theorem eulerianIdempotent_of_mem [Algebra ℚ R] (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]
    (h0 : 𝒜 0 = Submodule.span R {1}) {n : ℕ} {a : A} (ha : a ∈ 𝒜 n) :
    eulerianIdempotent 𝒜 a = ∑ k ∈ Finset.range n, algebraMap ℚ R ((-1) ^ k / (k + 1)) •
      ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) a := by
  have h := DirectSum.decomposeLinearEquiv_apply_coe 𝒜 n ⟨a, ha⟩
  rw [eulerianIdempotent, GradedBialgebra.primitiveProjection, LinearMap.comp_apply,
    LinearEquiv.coe_coe, h, DirectSum.toModule_lof, LinearMap.comp_apply]
  change (GradedBialgebra.logTruncated 𝒜 n) a = _
  rw [GradedBialgebra.logTruncated, positiveDegreeProjection_eq 𝒜 h0, ofConv_sum,
    LinearMap.sum_apply, Finset.sum_bij' (fun k _ => k - 1) (fun k _ => k + 1)]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.2 (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.2 (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro k _
    rfl
  · intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
    rw [Nat.add_sub_cancel, ofConv_smul, LinearMap.smul_apply, pow_succ, pow_succ]
    push_cast
    ring_nf

/-- Composition with an algebra map respects convolution powers. -/
theorem algHom_sub_one_pow (f : A →ₐ[R] B) (k : ℕ) :
    (toConv f.toLinearMap - 1 : WithConv (A →ₗ[R] B)) ^ k =
      toConv (f.toLinearMap ∘ₗ ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ k).ofConv) := by
  have h1 : (1 : WithConv (A →ₗ[R] B)) =
      toConv (f.toLinearMap ∘ₗ (1 : WithConv (A →ₗ[R] A)).ofConv) :=
    congrArg toConv (LinearMap.ext fun a => (f.commutes _).symm)
  induction k with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, LinearMap.algHom_comp_convMul_distrib, toConv_ofConv]
    congr 1
    rw [ofConv_sub, LinearMap.comp_sub, toConv_sub, ← h1]
    rfl

/-- The first Eulerian idempotent of a connected cocommutative graded bialgebra has values in the
primitive elements. -/
theorem comul_eulerianIdempotent [Algebra ℚ R] [IsCocomm R A] (𝒜 : ℕ → Submodule R A)
    [GradedBialgebra 𝒜] (h0 : 𝒜 0 = Submodule.span R {1}) (a : A) :
    comul (R := R) (eulerianIdempotent 𝒜 a) =
      eulerianIdempotent 𝒜 a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] eulerianIdempotent 𝒜 a := by
  let l : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  let x : WithConv (A →ₗ[R] A ⊗[R] A) := toConv l.toLinearMap - 1
  let y : WithConv (A →ₗ[R] A ⊗[R] A) := toConv r.toLinearMap - 1
  have hlr : toConv l.toLinearMap * toConv r.toLinearMap =
      toConv (Bialgebra.comulAlgHom R A).toLinearMap := by
    refine congrArg toConv (LinearMap.ext fun b => ?_)
    change LinearMap.mul' R _ (TensorProduct.map l.toLinearMap r.toLinearMap (comul b)) = comul b
    generalize comul (R := R) b = t
    induction t with
    | zero => simp
    | tmul u v => simp [l, r]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  have hrl : toConv r.toLinearMap * toConv l.toLinearMap =
      toConv (Bialgebra.comulAlgHom R A).toLinearMap := by
    refine congrArg toConv (LinearMap.ext fun b => ?_)
    change LinearMap.mul' R _ (TensorProduct.map r.toLinearMap l.toLinearMap (comul b)) = comul b
    conv_rhs => rw [← comm_comul R b]
    generalize comul (R := R) b = t
    induction t with
    | zero => simp
    | tmul u v => simp [l, r]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have hxy : Commute x y := by
    refine Commute.sub_left (Commute.sub_right ?_ (Commute.one_right _)) (Commute.one_left _)
    exact hlr.trans hrl.symm
  have hsum : x + y + x * y = toConv (Bialgebra.comulAlgHom R A).toLinearMap - 1 := by
    rw [← hlr]
    simp only [x, y, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hx0 (f : A →ₐ[R] A ⊗[R] A) : ∀ b ∈ 𝒜 0, (toConv f.toLinearMap - 1) b = 0 := by
    intro b hb
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (h0.le hb)
    change f (s • 1) - algebraMap R _ (counit (s • (1 : A))) = 0
    rw [map_smul, map_one, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one,
      Algebra.algebraMap_eq_smul_one, sub_self]
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | @homogeneous n a =>
    let φ : WithConv (A →ₗ[R] A ⊗[R] A) →ₗ[R] A ⊗[R] A :=
      LinearMap.applyₗ (a : A) ∘ₗ (WithConv.linearEquiv R (A →ₗ[R] A ⊗[R] A)).toLinearMap
    have h := map_log_mul φ hxy (N := n) fun i j hij => convMul_eq_zero 𝒜
      (convPow_eq_zero 𝒜 (hx0 l) i) (convPow_eq_zero 𝒜 (hx0 r) j) hij a.2
    have hf (f : A →ₐ[R] A ⊗[R] A) (k : ℕ) : φ ((toConv f.toLinearMap - 1) ^ k) =
        f (((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ k) a) := by
      rw [algHom_sub_one_pow]
      rfl
    simp only [hsum, x, y, hf] at h
    rw [eulerianIdempotent_of_mem 𝒜 h0 a.2]
    simp only [map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    exact h

/-- The value of the first Eulerian idempotent of a connected graded bialgebra at any element, as a
long enough finite sum. -/
theorem exists_eulerianIdempotent_eq_sum [Algebra ℚ R] (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]
    (h0 : 𝒜 0 = Submodule.span R {1}) (a : A) :
    ∃ N, ∀ m ≥ N, eulerianIdempotent 𝒜 a =
      ∑ k ∈ Finset.range m, algebraMap ℚ R ((-1) ^ k / (k + 1)) •
        ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, fun m _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨M, hM⟩ := ha
    obtain ⟨N, hN⟩ := hb
    refine ⟨max M N, fun m hm => ?_⟩
    rw [map_add, hM m (le_trans (le_max_left M N) hm), hN m (le_trans (le_max_right M N) hm),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [map_add, smul_add]
  | @homogeneous n a =>
    refine ⟨n, fun m hm => ?_⟩
    rw [eulerianIdempotent_of_mem 𝒜 h0 a.2]
    refine Finset.sum_subset (Finset.range_subset_range.2 hm) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [convPow_eq_zero 𝒜 (fun c hc => ?_) (k + 1) n (by omega) a a.2, smul_zero]
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (h0.le hc)
    change s • (1 : A) - algebraMap R A (counit (s • (1 : A))) = 0
    rw [map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      sub_self]

section Primitive

/-- The convolution powers of the difference of the identity and the unit vanish at `1`. -/
theorem sub_one_pow_one (k : ℕ) :
    ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) 1 = 0 := by
  rw [pow_succ, LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, LinearMap.mul'_apply]
  have h : (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) 1 = 0 := by
    change (1 : A) - algebraMap R A (counit 1) = 0
    rw [Bialgebra.counit_one, map_one, sub_self]
  exact (congrArg _ h).trans (mul_zero _)

/-- The counit vanishes on primitive elements. -/
theorem counit_of_primitive {p : A} (hp : comul (R := R) p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) :
    counit (R := R) p = 0 := by
  have h := congrArg (fun t => counit (R := R) (TensorProduct.lid R A (counit.rTensor A t))) hp
  simp only [rTensor_counit_comul, map_add, LinearMap.rTensor_tmul, Bialgebra.counit_one,
    TensorProduct.lid_tmul, one_smul, map_smul, smul_eq_mul, mul_one] at h
  exact (left_eq_add.1 h)

/-- The convolution powers of the difference of the identity and the unit at a primitive element. -/
theorem sub_one_pow_primitive {p : A} (hp : comul (R := R) p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) (k : ℕ) :
    ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) p = if k = 0 then p else 0 := by
  have h1 : (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) p = p := by
    change p - algebraMap R A (counit p) = p
    rw [counit_of_primitive hp, map_zero, sub_zero]
  have h0 := sub_one_pow_one (R := R) (A := A) 0
  rw [zero_add, pow_one] at h0
  rcases k with _ | k
  · rw [zero_add, pow_one, h1, if_pos rfl]
  · rw [pow_succ, LinearMap.convMul_apply, hp, map_add, map_add, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
      if_neg (Nat.succ_ne_zero k)]
    change _ * (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) 1 +
      ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) 1 * _ = 0
    rw [h0, sub_one_pow_one, mul_zero, zero_mul, add_zero]

/-- The first Eulerian idempotent of a connected graded bialgebra fixes the primitive elements. -/
theorem eulerianIdempotent_of_primitive [Algebra ℚ R] (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]
    (h0 : 𝒜 0 = Submodule.span R {1}) {p : A}
    (hp : comul (R := R) p = p ⊗ₜ[R] 1 + 1 ⊗ₜ[R] p) : eulerianIdempotent 𝒜 p = p := by
  obtain ⟨N, hN⟩ := exists_eulerianIdempotent_eq_sum 𝒜 h0 p
  rw [hN (N + 1) (Nat.le_succ N), Finset.sum_eq_single 0]
  · rw [sub_one_pow_primitive hp, if_pos rfl]
    simp
  · intro k _ hk
    rw [sub_one_pow_primitive hp, if_neg hk, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h

/-- The value at a product of two primitive elements is half of their commutator. -/
theorem eulerianIdempotent_mul_of_primitive [Algebra ℚ R] (𝒜 : ℕ → Submodule R A)
    [GradedBialgebra 𝒜] (h0 : 𝒜 0 = Submodule.span R {1}) {x y : A}
    (hx : comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hy : comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    eulerianIdempotent 𝒜 (x * y) = algebraMap ℚ R 2⁻¹ • (x * y - y * x) := by
  have h1 : (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) 1 = 0 := by
    have h := sub_one_pow_one (R := R) (A := A) 0
    rwa [zero_add, pow_one] at h
  have hx1 := sub_one_pow_primitive hx 0
  have hy1 := sub_one_pow_primitive hy 0
  rw [zero_add, pow_one, if_pos rfl] at hx1 hy1
  have hk (k : ℕ) : ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 2)) (x * y) =
      if k = 0 then x * y + y * x else 0 := by
    rw [pow_succ, LinearMap.convMul_apply, Bialgebra.comul_mul, hx, hy]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, map_add,
      TensorProduct.map_tmul, LinearMap.mul'_apply]
    change ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) (x * y) *
      (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) 1 +
      ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) y *
        (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) x +
      (((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) x *
        (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) y +
      ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ (k + 1)) 1 * _) = _
    rw [h1, hx1, hy1, sub_one_pow_one, sub_one_pow_primitive hx, sub_one_pow_primitive hy]
    split_ifs <;> simp [add_comm]
  have hk0 : (toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) (x * y) = x * y := by
    change x * y - algebraMap R A (counit (x * y)) = x * y
    rw [Bialgebra.counit_mul, counit_of_primitive hx, zero_mul, map_zero, sub_zero]
  obtain ⟨N, hN⟩ := exists_eulerianIdempotent_eq_sum 𝒜 h0 (x * y)
  rw [hN (N + 2) (by omega), Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp only [zero_add, pow_one, hk, hk0]
    have h2 : algebraMap ℚ R (-1 / (((1 : ℕ) : ℚ) + 1)) = -algebraMap ℚ R 2⁻¹ := by
      rw [← map_neg]
      norm_num
    have h3 : algebraMap ℚ R ((-1) ^ 0 / (((0 : ℕ) : ℚ) + 1)) =
        algebraMap ℚ R 2⁻¹ + algebraMap ℚ R 2⁻¹ := by
      rw [← map_add]
      norm_num
    simp only [if_true, h2, h3]
    module
  · intro k _
    rw [hk, if_neg (Nat.succ_ne_zero k), smul_zero]

end Primitive

end Bialgebra

section Comm

variable {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A]

/-- The convolution product of two maps out of `A ⊗ A` that are products of maps out of the
factors. -/
theorem lmul_map_mul (f g h k : WithConv (A →ₗ[R] A)) :
    (toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map f.ofConv g.ofConv) *
        toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map h.ofConv k.ofConv) :
      WithConv (A ⊗[R] A →ₗ[R] A)) =
      toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map (f * h).ofConv (g * k).ofConv) := by
  have h1 := LinearMap.algHom_comp_convMul_distrib (Algebra.TensorProduct.lmul' R (S := A))
    (toConv (TensorProduct.map f.ofConv g.ofConv)) (toConv (TensorProduct.map h.ofConv k.ofConv))
  rw [TensorProduct.map_convMul_map] at h1
  exact congrArg toConv h1.symm

/-- Powers of such products. -/
theorem lmul_map_pow (f g : WithConv (A →ₗ[R] A)) (k : ℕ) :
    (toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map f.ofConv g.ofConv) :
      WithConv (A ⊗[R] A →ₗ[R] A)) ^ k =
      toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map (f ^ k).ofConv (g ^ k).ofConv) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
    change algebraMap R A (counit (a ⊗ₜ[R] b)) =
      algebraMap R A (counit a) * algebraMap R A (counit b)
    rw [← map_mul]
    simp [mul_comm]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, lmul_map_mul]

/-- Composition with the multiplication of a commutative bialgebra respects convolution powers. -/
theorem mul_sub_one_pow (k : ℕ) :
    (toConv (LinearMap.mul' R A) - 1 : WithConv (A ⊗[R] A →ₗ[R] A)) ^ k =
      toConv (((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ k).ofConv ∘ₗ
        LinearMap.mul' R A) := by
  have h1 : (1 : WithConv (A ⊗[R] A →ₗ[R] A)) =
      toConv ((1 : WithConv (A →ₗ[R] A)).ofConv ∘ₗ LinearMap.mul' R A) := by
    refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
    change algebraMap R A (counit (a ⊗ₜ[R] b)) = algebraMap R A (counit (a * b))
    rw [Bialgebra.counit_mul]
    simp [mul_comm]
  induction k with
  | zero => rw [pow_zero, pow_zero, h1]
  | succ k ih =>
    have h2 : (toConv (LinearMap.mul' R A) - 1 : WithConv (A ⊗[R] A →ₗ[R] A)) =
        toConv ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)).ofConv ∘ₗ LinearMap.mul' R A) := by
      rw [ofConv_sub, LinearMap.sub_comp, toConv_sub, ← h1]
      rfl
    rw [pow_succ, pow_succ, ih, h2]
    exact (congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib
      ((toConv LinearMap.id - 1 : WithConv (A →ₗ[R] A)) ^ k) (toConv LinearMap.id - 1)
      (Bialgebra.mulCoalgHom R A))).symm

/-- The value of the first Eulerian idempotent of a connected commutative graded bialgebra at a
product. It vanishes if both factors have counit `0`. -/
theorem eulerianIdempotent_mul [Algebra ℚ R] (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]
    (h0 : 𝒜 0 = Submodule.span R {1}) (a b : A) :
    eulerianIdempotent 𝒜 (a * b) =
      counit (R := R) b • eulerianIdempotent 𝒜 a + counit (R := R) a • eulerianIdempotent 𝒜 b := by
  let J : WithConv (A →ₗ[R] A) := toConv LinearMap.id - 1
  let x : WithConv (A ⊗[R] A →ₗ[R] A) := toConv (LinearMap.mul' R A ∘ₗ
    TensorProduct.map J.ofConv (1 : WithConv (A →ₗ[R] A)).ofConv)
  let y : WithConv (A ⊗[R] A →ₗ[R] A) := toConv (LinearMap.mul' R A ∘ₗ
    TensorProduct.map (1 : WithConv (A →ₗ[R] A)).ofConv J.ofConv)
  have hxy : x * y = toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map J.ofConv J.ofConv) := by
    rw [lmul_map_mul, mul_one, one_mul]
  have hyx : y * x = toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map J.ofConv J.ofConv) := by
    rw [lmul_map_mul, mul_one, one_mul]
  have hsum : x + y + x * y = toConv (LinearMap.mul' R A) - 1 := by
    rw [hxy]
    refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
    change (a - algebraMap R A (counit a)) * algebraMap R A (counit b) +
      algebraMap R A (counit a) * (b - algebraMap R A (counit b)) +
        (a - algebraMap R A (counit a)) * (b - algebraMap R A (counit b)) =
      a * b - algebraMap R A (counit (a ⊗ₜ[R] b))
    have h : counit (R := R) (a ⊗ₜ[R] b) = counit (R := R) a * counit (R := R) b := by
      simp [mul_comm]
    rw [h, map_mul]
    ring
  have hJ : ∀ c ∈ 𝒜 0, J c = 0 := by
    intro c hc
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (h0.le hc)
    change s • (1 : A) - algebraMap R A (counit (s • (1 : A))) = 0
    rw [map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      sub_self]
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, map_add, smul_add, add_smul]; abel
  | @homogeneous p a =>
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, map_add, smul_add, add_smul]; abel
  | @homogeneous q b =>
    let φ : WithConv (A ⊗[R] A →ₗ[R] A) →ₗ[R] A :=
      LinearMap.applyₗ ((a : A) ⊗ₜ[R] (b : A)) ∘ₗ
        (WithConv.linearEquiv R (A ⊗[R] A →ₗ[R] A)).toLinearMap
    have hφ (f g : WithConv (A →ₗ[R] A)) :
        φ (toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map f.ofConv g.ofConv)) = f a * g b := rfl
    have h := map_log_mul φ (hxy.trans hyx.symm) (N := p + q) fun i j hij => by
      rw [lmul_map_pow, lmul_map_pow, lmul_map_mul, one_pow, one_pow, mul_one, one_mul, hφ]
      by_cases hi : p < i
      · rw [convPow_eq_zero 𝒜 hJ i p hi a a.2, zero_mul]
      · rw [convPow_eq_zero 𝒜 hJ j q (by omega) b b.2, mul_zero]
    have hm (k : ℕ) : φ ((toConv (LinearMap.mul' R A) - 1) ^ k) = (J ^ k) (a * b) := by
      rw [mul_sub_one_pow]
      rfl
    simp only [hsum, hm, x, y, lmul_map_pow, one_pow, hφ] at h
    have hz {n m : ℕ} (hnm : n ≤ m) {c : A} (hc : c ∈ 𝒜 n) :
        eulerianIdempotent 𝒜 c = ∑ k ∈ Finset.range m,
          algebraMap ℚ R ((-1) ^ k / (k + 1)) • (J ^ (k + 1)) c := by
      rw [eulerianIdempotent_of_mem 𝒜 h0 hc]
      refine Finset.sum_subset (Finset.range_subset_range.2 hnm) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      rw [convPow_eq_zero 𝒜 hJ (k + 1) n (by omega) c hc, smul_zero]
    rw [hz le_rfl (SetLike.GradedMul.mul_mem a.2 b.2), h, hz (Nat.le_add_right p q) a.2,
      hz (Nat.le_add_left q p) b.2, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
    · change _ • (_ * algebraMap R A (counit (b : A))) = _
      rw [mul_comm, ← Algebra.smul_def, smul_comm]
    · change _ • (algebraMap R A (counit (a : A)) * _) = _
      rw [← Algebra.smul_def, smul_comm]

end Comm

end Published3.Eulerian
