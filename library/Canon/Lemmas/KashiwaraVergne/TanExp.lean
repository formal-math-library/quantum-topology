import Canon.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tangential automorphisms and values of series at operators

Properties of the tangential automorphisms `KV.tanExp a = exp u` and of the values
`KV.Ass.opEval Φ N` of noncommutative series at operators:

* a tangential derivation raises starting degrees by one, so that `exp u (f)` is, up to terms
  of degree at least `N`, the sum of the `u ^ k f / k!` with `k < N`;
* `exp u` is multiplicative, fixes `1`, and has `exp (-u)` as inverse; the exponential law holds
  for tuples whose tangential derivations commute;
* for operators `N` that raise degrees, `Φ ↦ Φ(N)` is linear and multiplicative, sends `1` to
  the identity and a generator to its operator;
* filtered algebra maps (`KV.Ass.IsFilteredAlgHom`), among them the substitutions, the
  tangential automorphisms and the conjugations, are determined by their values on the
  generators and commute with the exponential and with the Campbell–Hausdorff series;
* if `u` kills `h` and sends `f` to `[f, h]`, then `exp u (f) = e^{-h} f e^{h}`
  (`KV.tanExp_apply_eq_conj`): the automorphism `R = exp (y, 0)` sends `x` to `e^{-y} x e^{y}`,
  the automorphisms `e^{ct}`, `t = (y, x)`, are conjugations by `e^{c(x + y)}`, and `R R^{2,1}`
  is the conjugation by `e^x e^y`;
* the derivations of the infinitesimal braids satisfy `[t^{i,j}, t^{l,m}] = 0` for disjoint
  pairs of strands and `[t^{i,j}, t^{i,l} + t^{j,l}] = 0` for three distinct strands
  (`KV.commute_tupleDer_infBraid_of_disjoint`, `KV.commute_tupleDer_infBraid_add`);
* the maps of tuples `KV.ins s` are compatible with the substitution of sums of new variables
  for the old ones: `u^s (f(x^s)) = (u f)(x^s)`, and the same for `exp u`
  (`KV.tupleDer_ins_subst`, `KV.tanExp_ins_subst`).
-/

open GradedCompletion (degreeGE component)
open FreeAlgebra (gradedPart basisFreeMonoid basisFreeMonoid_apply basisFreeMonoid_mul
  gradedPart_eq_span_basis basisFreeMonoid_mem_gradedPart)

namespace KV

open TensorProduct in
/-- The Leibniz rule for the powers of a derivation `D` of a (possibly noncommutative)
algebra: `D ^ k (x * y) = ∑ m ≤ k, (k choose m) • (D ^ m x * D ^ (k - m) y)`. -/
theorem pow_apply_mul_of_leibniz {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (D : B →ₗ[R] B) (hD : ∀ x y, D (x * y) = x * D y + D x * y) (k : ℕ) (x y : B) :
    (D ^ k) (x * y) =
      ∑ m ∈ Finset.range (k + 1), k.choose m • ((D ^ m) x * (D ^ (k - m)) y) := by
  let DL : Module.End R (B ⊗[R] B) := D.rTensor B
  let DR : Module.End R (B ⊗[R] B) := D.lTensor B
  have h_comm : Commute DL DR := by ext; simp [DL, DR]
  set μ : B ⊗[R] B →ₗ[R] B := LinearMap.mul' R B with hμ
  have h1 : D ∘ₗ μ = μ ∘ₗ (DL + DR) := by
    ext a b
    simp [DL, DR, hμ, hD, add_comm]
  have h2 : (D ^ k) ∘ₗ μ = μ ∘ₗ (DL + DR) ^ k := Module.End.commute_pow_left_of_commute h1 k
  have h3 := LinearMap.congr_fun h2 (x ⊗ₜ[R] y)
  simp only [LinearMap.comp_apply, hμ, LinearMap.mul'_apply] at h3
  rw [h3, h_comm.add_pow, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h4 : DL ^ m = (D ^ m).rTensor B := LinearMap.rTensor_pow (M := B) D m
  have h5 : DR ^ (k - m) = (D ^ (k - m)).lTensor B := LinearMap.lTensor_pow (M := B) D (k - m)
  rw [h4, h5, Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
    map_nsmul, map_nsmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]

/-- Summing a family `F i j` over the square `i, j < N` or over the triangle `i + j < N` gives
the same result up to a submodule that contains all the `F i j` with `N ≤ i + j`. -/
theorem sum_range_sum_range_sub_sum_diag_mem {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (S : Submodule R M) (F : ℕ → ℕ → M) (N : ℕ)
    (h : ∀ i j, N ≤ i + j → F i j ∈ S) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j -
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) ∈ S := by
  rw [Finset.sum_range_diag_flip N F, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hsub : Finset.range (N - i) ⊆ Finset.range N := Finset.range_mono (Nat.sub_le _ _)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j hj => h i j ?_
  have h1 := (Finset.mem_sdiff.mp hj).2
  have h2 := Finset.mem_range.mp hi
  simp only [Finset.mem_range, not_lt] at h1
  omega

/-- `(1 / k!) * (k choose m) = (1 / m!) * (1 / (k - m)!)` in a field of characteristic zero. -/
theorem inv_factorial_mul_choose_cast {K : Type*} [Field K] [CharZero K] {k m : ℕ}
    (h : m ≤ k) :
    (k.factorial : K)⁻¹ * (k.choose m : K) = (m.factorial : K)⁻¹ * ((k - m).factorial : K)⁻¹ := by
  have h2 : ((k.choose m : ℕ) : K) * m.factorial * (k - m).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hk : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hm : (m.factorial : K) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hkm : ((k - m).factorial : K) ≠ 0 := by exact_mod_cast (k - m).factorial_ne_zero
  field_simp
  rw [← h2]

variable {K : Type*} [Field K]

namespace Ass

variable {X : Type*}

/-- The commutator of a generator with any series starts in degree two. -/
theorem gen_mul_sub_mul_gen_mem_two (x : X) (a : Ass K X) :
    gen x * a - a * gen x ∈ degreeGE (gradedPart K X) 2 := by
  classical
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  match w, hw with
  | [], _ => simp [coeff_mul, coeff_gen]
  | [y], _ => simp [coeff_mul, coeff_gen, Finset.sum_range_succ, mul_comm]
  | _ :: _ :: _, hw => simp at hw

end Ass

open Ass

variable {n : ℕ}

/-- A tangential derivation sends a word of length `d` to a series starting in degree
`d + 1`. -/
theorem tupleDer_lift_gen_basis_mem (a : Fin n → Ass K (Fin n)) (w : FreeMonoid (Fin n)) :
    tupleDer a (FreeAlgebra.lift K (gen : Fin n → Ass K (Fin n)) (basisFreeMonoid K (Fin n) w)) ∈
      degreeGE (gradedPart K (Fin n)) (w.length + 1) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [basisFreeMonoid_apply, map_one, map_one, tupleDer_one]
    exact Submodule.zero_mem _
  | of_mul x w ih =>
    rw [← basisFreeMonoid_mul, map_mul, tupleDer_mul, FreeMonoid.length_mul, FreeMonoid.length_of,
      basisFreeMonoid_apply K (Fin n) (FreeMonoid.of x), FreeMonoid.lift_eval_of,
      FreeAlgebra.lift_ι_apply, tupleDer_gen]
    refine Submodule.add_mem _ ?_ ?_
    · have h := mul_mem_degreeGE (gen_mem_degreeGE_one (K := K) x) ih
      rwa [show 1 + (w.length + 1) = 1 + w.length + 1 by omega] at h
    · have h := mul_mem_degreeGE (gen_mul_sub_mul_gen_mem_two x (a x))
        (lift_gen_mem_degreeGE (basisFreeMonoid_mem_gradedPart w))
      rwa [show 2 + w.length = 1 + w.length + 1 by omega] at h

/-- A tangential derivation sends a polynomial that is homogeneous of degree `d` to a series
starting in degree `d + 1`. -/
theorem tupleDer_lift_gen_mem (a : Fin n → Ass K (Fin n)) {d : ℕ} {P : FreeAlgebra K (Fin n)}
    (hP : P ∈ gradedPart K (Fin n) d) :
    tupleDer a (FreeAlgebra.lift K (gen : Fin n → Ass K (Fin n)) P) ∈
      degreeGE (gradedPart K (Fin n)) (d + 1) := by
  rw [gradedPart_eq_span_basis] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    have hw : w.length = d := hw
    subst hw
    exact tupleDer_lift_gen_basis_mem a w
  | zero => simp
  | add P Q _ _ ihP ihQ => rw [map_add, map_add]; exact Submodule.add_mem _ ihP ihQ
  | smul r P _ ihP => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ihP

/-- A tangential derivation raises starting degrees by one. -/
theorem tupleDer_mem_degreeGE_succ (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    tupleDer a f ∈ degreeGE (gradedPart K (Fin n)) (m + 1) := by
  have h1 := tupleDer_mem_degreeGE a (sub_lift_gen_mem_degreeGE f (m + 1))
  have h2 : ∑ d ∈ Finset.range (m + 1), component (gradedPart K (Fin n)) d f =
      component (gradedPart K (Fin n)) m f := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro d hd
    exact (mem_degreeGE_iff.mp hf) d (Finset.mem_range.mp hd)
  rw [h2, map_sub] at h1
  have h3 := tupleDer_lift_gen_mem a (component_mem m f)
  have h4 := Submodule.add_mem _ h1 h3
  rwa [sub_add_cancel] at h4

/-- The `k`-th power of a tangential derivation raises starting degrees by `k`. -/
theorem tupleDer_pow_mem_degreeGE (a : Fin n → Ass K (Fin n)) (k : ℕ) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    (tupleDer a ^ k) f ∈ degreeGE (gradedPart K (Fin n)) (m + k) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact tupleDer_mem_degreeGE_succ a ih

/-- The coefficient of a word `w` in `exp u (f)`: only the terms `u ^ k f / k!` with
`k ≤ w.length` contribute. -/
theorem coeff_tanExp (a : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) (w : List (Fin n)) :
    coeff w (tanExp a f) =
      ∑ k ∈ Finset.range (w.length + 1), (k.factorial : K)⁻¹ * coeff w ((tupleDer a ^ k) f) := by
  simp only [tanExp, LinearMap.comp_apply, coeff_sum, LinearMap.pi_apply, LinearMap.smul_apply,
    map_smul, smul_eq_mul]

/-- Up to terms of degree at least `N`, `exp u (f)` is the sum of the `u ^ k f / k!` with
`k < N`. -/
theorem tanExp_sub_sum_mem_degreeGE (a : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) (N : ℕ) :
    tanExp a f - ∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • (tupleDer a ^ k) f ∈
      degreeGE (gradedPart K (Fin n)) N := by
  have e : tanExp a f = Ass.sum fun k => (k.factorial : K)⁻¹ • (tupleDer a ^ k) f := rfl
  rw [e]
  refine sum_sub_partial_mem_degreeGE (fun k => ?_) N
  · refine Submodule.smul_mem _ _ ?_
    have h0 : f ∈ degreeGE (gradedPart K (Fin n)) 0 := by
      rw [mem_degreeGE_iff]; intro d hd; omega
    simpa using tupleDer_pow_mem_degreeGE a k h0


/-- `exp u` does not lower starting degrees. -/
theorem tanExp_mem_degreeGE (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    tanExp a f ∈ degreeGE (gradedPart K (Fin n)) m := by
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  rw [coeff_tanExp]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h := tupleDer_pow_mem_degreeGE a k hf
  rw [mem_degreeGE_iff_coeff] at h
  rw [h w (by omega), mul_zero]

/-- The tangential derivation of the zero tuple is zero. -/
theorem tupleDer_zero : tupleDer (0 : Fin n → Ass K (Fin n)) = 0 := by
  have h := tupleDer_smul (0 : K) (0 : Fin n → Ass K (Fin n))
  rwa [zero_smul, zero_smul] at h

/-- The tangential derivation of the opposite tuple is the opposite derivation. -/
theorem tupleDer_neg (a : Fin n → Ass K (Fin n)) : tupleDer (-a) = -tupleDer a := by
  have h := tupleDer_smul (-1 : K) a
  rw [neg_one_smul K a] at h
  rw [h]
  exact neg_one_smul K (tupleDer a)

/-- The tangential derivations of a tuple and of its opposite commute. -/
theorem commute_tupleDer_neg (a : Fin n → Ass K (Fin n)) :
    Commute (tupleDer (-a)) (tupleDer a) := by
  have h := tupleDer_smul (-1 : K) a
  rw [neg_one_smul K a] at h
  rw [h]
  exact (Commute.refl (tupleDer a)).smul_left (-1 : K)

/-- The tangential automorphism of the zero tuple is the identity. -/
theorem tanExp_zero : tanExp (0 : Fin n → Ass K (Fin n)) = 1 := by
  refine LinearMap.ext fun f => Ass.ext fun w => ?_
  rw [coeff_tanExp, tupleDer_zero, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [zero_pow hk, LinearMap.zero_apply, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- `exp u` fixes `1`. -/
theorem tanExp_apply_one (a : Fin n → Ass K (Fin n)) : tanExp a (1 : Ass K (Fin n)) = 1 := by
  refine Ass.ext fun w => ?_
  rw [coeff_tanExp, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ, Module.End.mul_apply, tupleDer_one, map_zero, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- `exp u` is multiplicative: it is an algebra endomorphism of the series. -/
theorem tanExp_mul [CharZero K] (a : Fin n → Ass K (Fin n)) (f g : Ass K (Fin n)) :
    tanExp a (f * g) = tanExp a f * tanExp a g := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h0 : ∀ h : Ass K (Fin n), h ∈ degreeGE (gradedPart K (Fin n)) 0 := fun h => by
    rw [mem_degreeGE_iff]; intro d hd; omega
  let F : ℕ → ℕ → Ass K (Fin n) := fun i j =>
    ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • ((tupleDer a ^ i) f * (tupleDer a ^ j) g)
  have hF : ∀ i j, N ≤ i + j → F i j ∈ degreeGE (gradedPart K (Fin n)) N := by
    intro i j hij
    refine Submodule.smul_mem _ _ (Ass.degreeGE_antitone hij ?_)
    have h := Ass.mul_mem_degreeGE (tupleDer_pow_mem_degreeGE a i (h0 f))
      (tupleDer_pow_mem_degreeGE a j (h0 g))
    simpa using h
  have h1 := tanExp_sub_sum_mem_degreeGE a (f * g) N
  have h4 := mul_sub_mul_mem_degreeGE (tanExp_sub_sum_mem_degreeGE a f N)
    (tanExp_sub_sum_mem_degreeGE a g N)
  have h5 : ∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • (tupleDer a ^ k) (f * g) =
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_apply_mul_of_leibniz (tupleDer a) (tupleDer_mul a) k f g, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_factorial_mul_choose_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  have h6 : (∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • (tupleDer a ^ k) f) *
      ∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • (tupleDer a ^ k) g =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
  have h7 := sum_range_sum_range_sub_sum_diag_mem (degreeGE (gradedPart K (Fin n)) N) F N hF
  rw [h5] at h1
  rw [h6] at h4
  have h8 := Submodule.sub_mem _ (Submodule.sub_mem _ h1 h4) h7
  have e : tanExp a (f * g) - tanExp a f * tanExp a g =
      tanExp a (f * g) - ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) -
        (tanExp a f * tanExp a g - ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j) -
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j -
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m)) := by
    abel
  rw [e]
  exact h8

/-- The exponential law: if the tangential derivations of two tuples commute, the tangential
automorphism of the sum of the tuples is the composite of their tangential automorphisms. -/
theorem tanExp_add_of_commute [CharZero K] (a b : Fin n → Ass K (Fin n))
    (h : Commute (tupleDer a) (tupleDer b)) : tanExp (a + b) = tanExp a * tanExp b := by
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply]
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h0 : ∀ h : Ass K (Fin n), h ∈ degreeGE (gradedPart K (Fin n)) 0 := fun h => by
    rw [mem_degreeGE_iff]; intro d hd; omega
  let F : ℕ → ℕ → Ass K (Fin n) := fun i j =>
    ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • (tupleDer a ^ i) ((tupleDer b ^ j) f)
  have hF : ∀ i j, N ≤ i + j → F i j ∈ degreeGE (gradedPart K (Fin n)) N := by
    intro i j hij
    refine Submodule.smul_mem _ _ (Ass.degreeGE_antitone hij ?_)
    have h := tupleDer_pow_mem_degreeGE a i (tupleDer_pow_mem_degreeGE b j (h0 f))
    rwa [zero_add, add_comm] at h
  have h1 := tanExp_sub_sum_mem_degreeGE (a + b) f N
  have h5 : ∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • (tupleDer (a + b) ^ k) f =
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tupleDer_add, h.add_pow, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
      map_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_factorial_mul_choose_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  have h2 : tanExp a (tanExp b f) - ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j ∈
      degreeGE (gradedPart K (Fin n)) N := by
    have e : tanExp a (tanExp b f) - ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j =
        (tanExp a (tanExp b f) -
          ∑ i ∈ Finset.range N, (i.factorial : K)⁻¹ • (tupleDer a ^ i) (tanExp b f)) +
        ∑ i ∈ Finset.range N, (i.factorial : K)⁻¹ • (tupleDer a ^ i)
          (tanExp b f - ∑ j ∈ Finset.range N, (j.factorial : K)⁻¹ • (tupleDer b ^ j) f) := by
      simp only [F, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
        smul_smul]
      abel
    rw [e]
    refine Submodule.add_mem _ (tanExp_sub_sum_mem_degreeGE a (tanExp b f) N) ?_
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Ass.degreeGE_antitone (Nat.le_add_right N i)
      (tupleDer_pow_mem_degreeGE a i (tanExp_sub_sum_mem_degreeGE b f N))
  have h7 := sum_range_sum_range_sub_sum_diag_mem (degreeGE (gradedPart K (Fin n)) N) F N hF
  rw [h5] at h1
  have h8 := Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h7
  have e : tanExp (a + b) f - tanExp a (tanExp b f) =
      tanExp (a + b) f - ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) -
        (tanExp a (tanExp b f) - ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j) -
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j -
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m)) := by
    abel
  rw [e]
  exact h8

/-- The tangential automorphism of the opposite tuple is a left inverse of `exp u`. -/
theorem tanExp_neg_mul_tanExp [CharZero K] (a : Fin n → Ass K (Fin n)) :
    tanExp (-a) * tanExp a = 1 := by
  rw [← tanExp_add_of_commute (-a) a (commute_tupleDer_neg a), neg_add_cancel, tanExp_zero]

/-- The tangential automorphism of the opposite tuple is a right inverse of `exp u`. -/
theorem tanExp_mul_tanExp_neg [CharZero K] (a : Fin n → Ass K (Fin n)) :
    tanExp a * tanExp (-a) = 1 := by
  have h := tanExp_neg_mul_tanExp (-a)
  rwa [neg_neg] at h


/-- A series killed by the tangential derivation `u` is fixed by `exp u`. -/
theorem tanExp_apply_of_tupleDer_eq_zero (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)}
    (h : tupleDer a f = 0) : tanExp a f = f := by
  refine Ass.ext fun w => ?_
  rw [coeff_tanExp, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ, Module.End.mul_apply, h]
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- A linear operator on series that keeps starting degrees, satisfies the Leibniz rule and
kills the generators is zero. -/
theorem Ass.eq_zero_of_leibniz {X : Type*} {T : Module.End K (Ass K X)}
    (hT : ∀ n, ∀ f ∈ degreeGE (gradedPart K X) n, T f ∈ degreeGE (gradedPart K X) n)
    (hL : ∀ f g, T (f * g) = f * T g + T f * g) (hgen : ∀ x, T (gen x) = 0) : T = 0 := by
  refine linearMap_ext_of_lift_gen hT (fun n f _ => by simp) fun a => ?_
  have h1 : T 1 = 0 := by
    have h := hL 1 1
    rw [mul_one, one_mul, mul_one] at h
    simpa using h
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    simp
  | grade1 x => simpa using hgen x
  | mul a b ha hb =>
    rw [map_mul, hL, ha, hb]
    simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]; simp

/-- Two tangential derivations commute as soon as their composites agree on the generators. -/
theorem commute_tupleDer_of_gen (a b : Fin n → Ass K (Fin n))
    (h : ∀ k, tupleDer a (tupleDer b (gen k)) = tupleDer b (tupleDer a (gen k))) :
    Commute (tupleDer a) (tupleDer b) := by
  have key : tupleDer a * tupleDer b - tupleDer b * tupleDer a = 0 := by
    apply Ass.eq_zero_of_leibniz
    · intro m f hf
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
      exact Submodule.sub_mem _ (tupleDer_mem_degreeGE a (tupleDer_mem_degreeGE b hf))
        (tupleDer_mem_degreeGE b (tupleDer_mem_degreeGE a hf))
    · intro f g
      simp only [LinearMap.sub_apply, Module.End.mul_apply, tupleDer_mul, map_add, mul_sub,
        sub_mul]
      abel
    · intro k
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h k, sub_self]
  exact sub_eq_zero.mp key

/-- A tangential derivation depends only on the commutators `[x_k, a_k]`. -/
theorem tupleDer_congr {a b : Fin n → Ass K (Fin n)}
    (h : ∀ k, gen k * a k - a k * gen k = gen k * b k - b k * gen k) : tupleDer a = tupleDer b := by
  unfold tupleDer
  congr 1
  funext k
  exact h k

/-- Coefficients of words shorter than `N` do not see terms of degree at least `N`. -/
theorem Ass.coeff_eq_of_sub_mem_degreeGE {X : Type*} {f g : Ass K X} {N : ℕ}
    (h : f - g ∈ degreeGE (gradedPart K X) N) {w : List X} (hw : w.length < N) :
    coeff w f = coeff w g := by
  have h0 := (mem_degreeGE_iff_coeff.mp h) w hw
  rwa [map_sub, sub_eq_zero] at h0

/-- Up to terms of degree at least `m + 2`, `exp u (f)` is `f + u f` for a series `f` starting
in degree `m`. -/
theorem tanExp_sub_add_mem_degreeGE (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    tanExp a f - (f + tupleDer a f) ∈ degreeGE (gradedPart K (Fin n)) (m + 2) := by
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  have hk : ∀ k, 2 ≤ k → coeff w ((tupleDer a ^ k) f) = 0 := fun k hk =>
    (mem_degreeGE_iff_coeff.mp (tupleDer_pow_mem_degreeGE a k hf)) w (by omega)
  rw [map_sub, map_add, coeff_tanExp, sub_eq_zero]
  rcases Nat.lt_or_ge w.length 1 with h1 | h1
  · have h0 : coeff w (tupleDer a f) = 0 :=
      (mem_degreeGE_iff_coeff.mp (tupleDer_mem_degreeGE_succ a hf)) w (by omega)
    have hw0 : w.length = 0 := by omega
    rw [hw0, h0]
    simp
  · rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ w.length + 1 by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico 2 (w.length + 1)), add_zero]
    · simp [Finset.sum_range_succ]
    · intro k hk'
      rw [hk k (Finset.mem_Ico.mp hk').1, mul_zero]

/-- First-order bookkeeping for `exp u` on a series of the form `x_k + h + ⋯`, with `h`
starting in degree two and the dots in degree three. -/
theorem tanExp_sub_gen_add_mem (a : Fin n → Ass K (Fin n)) {f h : Ass K (Fin n)} {k : Fin n}
    (hf : f - (gen k + h) ∈ degreeGE (gradedPart K (Fin n)) 3)
    (hh : h ∈ degreeGE (gradedPart K (Fin n)) 2) :
    tanExp a f - (gen k + (h + tupleDer a (gen k))) ∈ degreeGE (gradedPart K (Fin n)) 3 ∧
      h + tupleDer a (gen k) ∈ degreeGE (gradedPart K (Fin n)) 2 := by
  have hg1 : (gen k : Ass K (Fin n)) ∈ degreeGE (gradedPart K (Fin n)) 1 := gen_mem_degreeGE_one k
  have hgh : gen k + h ∈ degreeGE (gradedPart K (Fin n)) 1 :=
    Submodule.add_mem _ hg1 (degreeGE_antitone (by norm_num) hh)
  have hf1 : f ∈ degreeGE (gradedPart K (Fin n)) 1 := by
    have := Submodule.add_mem _ (degreeGE_antitone (show 1 ≤ 3 by norm_num) hf) hgh
    rwa [sub_add_cancel] at this
  have h1 := tanExp_sub_add_mem_degreeGE a hf1
  have h2 : f - gen k ∈ degreeGE (gradedPart K (Fin n)) 2 := by
    have := Submodule.add_mem _ (degreeGE_antitone (show 2 ≤ 3 by norm_num) hf) hh
    have e : f - (gen k + h) + h = f - gen k := by abel
    rwa [e] at this
  have h3 := tupleDer_mem_degreeGE_succ a h2
  rw [map_sub] at h3
  have hd : tupleDer a (gen k) ∈ degreeGE (gradedPart K (Fin n)) 2 :=
    tupleDer_mem_degreeGE_succ a hg1
  refine ⟨?_, Submodule.add_mem _ hh hd⟩
  have := Submodule.add_mem _ (Submodule.add_mem _ h1 hf) h3
  have e : tanExp a f - (f + tupleDer a f) + (f - (gen k + h)) +
      (tupleDer a f - tupleDer a (gen k)) =
      tanExp a f - (gen k + (h + tupleDer a (gen k))) := by abel
  rwa [e] at this

/-- First-order bookkeeping for a substitution on a series of the form `x_k + h + ⋯`. -/
theorem subst_sub_gen_add_mem {m : ℕ} (b : Fin n → Ass K (Fin m)) {f h : Ass K (Fin n)} {k : Fin n}
    (hf : f - (gen k + h) ∈ degreeGE (gradedPart K (Fin n)) 3)
    (hh : h ∈ degreeGE (gradedPart K (Fin n)) 2) :
    subst b f - (subst b (gen k) + subst b h) ∈ degreeGE (gradedPart K (Fin m)) 3 ∧
      subst b h ∈ degreeGE (gradedPart K (Fin m)) 2 := by
  refine ⟨?_, subst_mem_degreeGE b hh⟩
  have := subst_mem_degreeGE b hf
  rwa [map_sub, map_add] at this


/-- Up to degree two, a composite of four tangential automorphisms acts on a generator through
the sum of the four derivations. -/
theorem coeff_tanExp_four_gen (a b c d : Fin n → Ass K (Fin n)) (k : Fin n) {w : List (Fin n)}
    (hw : w.length < 3) :
    coeff w ((tanExp a * tanExp b * tanExp c * tanExp d) (gen k)) =
      coeff w (gen k + (0 + tupleDer d (gen k) + tupleDer c (gen k) + tupleDer b (gen k) +
        tupleDer a (gen k))) := by
  have h0 : (gen k : Ass K (Fin n)) - (gen k + 0) ∈ degreeGE (gradedPart K (Fin n)) 3 := by simp
  obtain ⟨h1, h1'⟩ := tanExp_sub_gen_add_mem d h0 (Submodule.zero_mem _)
  obtain ⟨h2, h2'⟩ := tanExp_sub_gen_add_mem c h1 h1'
  obtain ⟨h3, h3'⟩ := tanExp_sub_gen_add_mem b h2 h2'
  obtain ⟨h4, -⟩ := tanExp_sub_gen_add_mem a h3 h3'
  exact coeff_eq_of_sub_mem_degreeGE h4 hw

/-- Up to degree two, the composite `exp a ∘ (σ ∘ exp u ∘ σ) ∘ exp e`, with `σ` the exchange of
the two variables, acts on `x` through the derivations of `a`, `u` and `e`. -/
theorem coeff_tanExp_swap_tanExp_gen (a u e : Fin 2 → Ass K (Fin 2)) {w : List (Fin 2)}
    (hw : w.length < 3) :
    coeff w ((tanExp a * (subst ![gen 1, gen 0] * tanExp u * subst ![gen 1, gen 0]) *
      tanExp e : Module.End K (Ass K (Fin 2))) (gen 0)) =
      coeff w (gen 0 + (subst ![gen 1, gen 0] (subst ![gen 1, gen 0] (0 + tupleDer e (gen 0)) +
        tupleDer u (gen 1)) + tupleDer a (gen 0))) := by
  have hs0 : subst ![gen 1, gen 0] (gen 0 : Ass K (Fin 2)) = (gen 1 : Ass K (Fin 2)) := by
    rw [subst_gen_of_coeff_nil] <;> simp [coeff_gen]
  have hs1 : subst ![gen 1, gen 0] (gen 1 : Ass K (Fin 2)) = (gen 0 : Ass K (Fin 2)) := by
    rw [subst_gen_of_coeff_nil] <;> simp [coeff_gen]
  have h0 : (gen 0 : Ass K (Fin 2)) - (gen 0 + 0) ∈ degreeGE (gradedPart K (Fin 2)) 3 := by simp
  obtain ⟨h1, h1'⟩ := tanExp_sub_gen_add_mem e h0 (Submodule.zero_mem _)
  obtain ⟨h2, h2'⟩ := subst_sub_gen_add_mem (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) h1 h1'
  rw [hs0] at h2
  obtain ⟨h3, h3'⟩ := tanExp_sub_gen_add_mem u h2 h2'
  obtain ⟨h4, h4'⟩ := subst_sub_gen_add_mem (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) h3 h3'
  rw [hs1] at h4
  obtain ⟨h5, -⟩ := tanExp_sub_gen_add_mem a h4 h4'
  exact coeff_eq_of_sub_mem_degreeGE h5 hw

namespace Ass

variable {X Y : Type*}

/-- An operator on series raises degrees when it sends a series starting in degree `m` to a
series starting in degree `m + 1`, for every `m`. -/
def RaisesDegree (T : Module.End K (Ass K X)) : Prop :=
  ∀ (m : ℕ) (f : Ass K X), f ∈ degreeGE (gradedPart K X) m →
    T f ∈ degreeGE (gradedPart K X) (m + 1)

/-- The sum of two operators that raise degrees raises degrees. -/
theorem RaisesDegree.add {S T : Module.End K (Ass K X)} (hS : RaisesDegree S)
    (hT : RaisesDegree T) : RaisesDegree (S + T) := fun m f hf =>
  Submodule.add_mem _ (hS m f hf) (hT m f hf)

/-- A scalar multiple of an operator that raises degrees raises degrees. -/
theorem RaisesDegree.smul {T : Module.End K (Ass K X)} (c : K) (hT : RaisesDegree T) :
    RaisesDegree (c • T) := fun m f hf => Submodule.smul_mem _ c (hT m f hf)

/-- When at every point only finitely many members of a family of linear maps are not zero,
their pointwise sum has there the finite sum of their values. -/
theorem pointwiseSum_apply {ι M P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P]
    [Module K P] {T : ι → M →ₗ[K] P} (h : ∀ x, (Function.support fun i => T i x).Finite) (x : M) :
    pointwiseSum T x = ∑ᶠ i, T i x := by
  rw [pointwiseSum, dif_pos h]
  rfl

/-- If at some point infinitely many members of a family of linear maps are not zero, their
pointwise sum is the zero map. -/
theorem pointwiseSum_of_not_forall {ι M P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P]
    [Module K P] {T : ι → M →ₗ[K] P} (h : ¬ ∀ x, (Function.support fun i => T i x).Finite) :
    pointwiseSum T = 0 := by
  rw [pointwiseSum, dif_neg h]

/-- The value of the pointwise sum lies in every submodule that contains all the values. -/
theorem pointwiseSum_mem {ι M P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P]
    [Module K P] {T : ι → M →ₗ[K] P} {S : Submodule K P} {x : M} (hS : ∀ i, T i x ∈ S) :
    pointwiseSum T x ∈ S := by
  by_cases h : ∀ x, (Function.support fun i => T i x).Finite
  · rw [pointwiseSum_apply h]
    exact finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) hS
  · rw [pointwiseSum_of_not_forall h]
    exact S.zero_mem

/-- When all but the members in a finite set of a family of linear maps vanish, their pointwise
sum is the sum over that set. -/
theorem pointwiseSum_eq_sum {ι M P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P]
    [Module K P] {T : ι → M →ₗ[K] P} {s : Finset ι} (h : ∀ i ∉ s, T i = 0) (x : M) :
    pointwiseSum T x = ∑ i ∈ s, T i x := by
  have hs : ∀ y, (Function.support fun i => T i y) ⊆ s := fun y =>
    Function.support_subset_iff'.mpr fun i hi => by rw [h i hi, LinearMap.zero_apply]
  rw [pointwiseSum_apply fun y => s.finite_toSet.subset (hs y),
    finsum_eq_sum_of_support_subset _ (hs x)]

/-- The pointwise sum commutes with scalar multiplication. -/
theorem pointwiseSum_smul {ι M P : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P]
    [Module K P] (c : K) (T : ι → M →ₗ[K] P) : pointwiseSum (c • T) = c • pointwiseSum T := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine LinearMap.ext fun x => ?_
    rw [pointwiseSum_eq_sum (s := ∅) (fun i _ => by simp)]
    simp
  · have hs : ∀ x, (Function.support fun i => (c • T) i x) = Function.support fun i => T i x :=
      fun x => Set.ext fun i => by simp [hc]
    by_cases h : ∀ x, (Function.support fun i => T i x).Finite
    · refine LinearMap.ext fun x => ?_
      rw [pointwiseSum_apply (fun y => hs y ▸ h y), LinearMap.smul_apply, pointwiseSum_apply h,
        smul_finsum' c (h x)]
      rfl
    · rw [pointwiseSum_of_not_forall h,
        pointwiseSum_of_not_forall fun h' => h fun y => hs y ▸ h' y, smul_zero]

/-- The term of degree `e` of `Φ(N) f`: the sum over `d` of those of `Φ_d(N) f`, taken series
by series. -/
theorem component_opEval (Φ : Ass K Y) (N : Y → Module.End K (Ass K X)) (e : ℕ) :
    component (gradedPart K X) e ∘ₗ opEval Φ N =
      pointwiseSum fun d => component (gradedPart K X) e ∘ₗ
        FreeAlgebra.lift K N (component (gradedPart K Y) d Φ) := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, opEval, component_mkLinear,
    FreeAlgebra.homogeneousComponent_of_mem]
  exact pointwiseSum_mem fun d => component_mem e _

/-- When in each degree all but the parts of `Φ` in a finite set contribute nothing, the value
has there the sum over that finite set. -/
theorem component_opEval_apply_eq_sum {Φ : Ass K Y} {N : Y → Module.End K (Ass K X)} {e : ℕ}
    {s : Finset ℕ} (h : ∀ d ∉ s, component (gradedPart K X) e ∘ₗ
      FreeAlgebra.lift K N (component (gradedPart K Y) d Φ) = 0) (f : Ass K X) :
    component (gradedPart K X) e (opEval Φ N f) = ∑ d ∈ s,
      component (gradedPart K X) e (FreeAlgebra.lift K N (component (gradedPart K Y) d Φ) f) := by
  have := LinearMap.congr_fun (component_opEval Φ N e) f
  rw [pointwiseSum_eq_sum h] at this
  exact this

/-- A word of length `d` in operators that raise degrees raises starting degrees by `d`. -/
theorem lift_basis_apply_mem_degreeGE {N : Y → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) (w : FreeMonoid Y) {m : ℕ} {f : Ass K X}
    (hf : f ∈ degreeGE (gradedPart K X) m) :
    FreeAlgebra.lift K N (basisFreeMonoid K Y w) f ∈
      degreeGE (gradedPart K X) (m + w.length) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [basisFreeMonoid_apply, map_one, map_one, Module.End.one_apply]
    simpa using hf
  | of_mul y w ih =>
    rw [← basisFreeMonoid_mul, map_mul, Module.End.mul_apply, FreeMonoid.length_mul,
      FreeMonoid.length_of, basisFreeMonoid_apply K Y (FreeMonoid.of y), FreeMonoid.lift_eval_of,
      FreeAlgebra.lift_ι_apply]
    have h := hN y _ _ ih
    rwa [show m + w.length + 1 = m + (1 + w.length) by omega] at h

/-- A polynomial that is homogeneous of degree `d`, evaluated at operators that raise degrees,
raises starting degrees by `d`. -/
theorem lift_apply_mem_degreeGE {N : Y → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) {d : ℕ} {P : FreeAlgebra K Y} (hP : P ∈ gradedPart K Y d)
    {m : ℕ} {f : Ass K X} (hf : f ∈ degreeGE (gradedPart K X) m) :
    FreeAlgebra.lift K N P f ∈ degreeGE (gradedPart K X) (m + d) := by
  rw [gradedPart_eq_span_basis] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    have hw : w.length = d := hw
    subst hw
    exact lift_basis_apply_mem_degreeGE hN w hf
  | zero => simp
  | add P Q _ _ ihP ihQ =>
    rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ihP ihQ
  | smul r P _ ihP =>
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ihP

/-- When the values of each part `Φ_d(N)` start in degree `d`, the value `Φ(N) f` is the sum of
the series with terms `Φ_d(N) f`. -/
theorem opEval_apply_of_mem_degreeGE {Φ : Ass K Y} {N : Y → Module.End K (Ass K X)}
    (h : ∀ d g, FreeAlgebra.lift K N (component (gradedPart K Y) d Φ) g ∈
      degreeGE (gradedPart K X) d) (f : Ass K X) :
    opEval Φ N f = Ass.sum fun d =>
      FreeAlgebra.lift K N (component (gradedPart K Y) d Φ) f := by
  refine ext_component fun e => ?_
  rw [component_sum]
  refine component_opEval_apply_eq_sum (fun d hd => LinearMap.ext fun g => ?_) f
  exact mem_degreeGE_iff.mp (h d g) e (by simp at hd; omega)

/-- The value of a series `Φ` at operators `N` that raise degrees, applied to `f`: the sum of
the series with terms `Φ_d(N) f`, where `Φ_d` is the part of degree `d` of `Φ`. -/
theorem opEval_apply {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    (Φ : Ass K Y) (f : Ass K X) :
    opEval Φ N f = Ass.sum fun d =>
      FreeAlgebra.lift K N (component (gradedPart K Y) d Φ) f :=
  opEval_apply_of_mem_degreeGE (fun d g => by
    have h := lift_apply_mem_degreeGE hN (component_mem d Φ)
      (show g ∈ degreeGE (gradedPart K X) 0 from mem_degreeGE_iff.mpr fun j hj => by omega)
    rwa [zero_add] at h) f

/-- The coefficient of a word `w` in `Φ(N) f`, for operators that raise degrees: only the parts
of `Φ` of degree at most `w.length` contribute. -/
theorem coeff_opEval {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    (Φ : Ass K Y) (f : Ass K X) (w : List X) :
    coeff w (opEval Φ N f) = ∑ d ∈ Finset.range (w.length + 1),
      coeff w (FreeAlgebra.lift K N (component (gradedPart K Y) d Φ) f) := by
  rw [opEval_apply hN, coeff_sum]

/-- The value at operators that raise degrees is additive in the series. -/
theorem opEval_add {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    (Φ Ψ : Ass K Y) : opEval (Φ + Ψ) N = opEval Φ N + opEval Ψ N := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply, opEval_apply hN, opEval_apply hN, opEval_apply hN, ← map_add]
  congr 1
  funext d
  rw [Pi.add_apply, map_add, map_add, LinearMap.add_apply]

/-- The value at operators is homogeneous in the series. -/
theorem opEval_smul (c : K) (Φ : Ass K Y) (N : Y → Module.End K (Ass K X)) :
    opEval (c • Φ) N = c • opEval Φ N := by
  refine LinearMap.ext fun f => ext_component fun e => ?_
  have h := LinearMap.congr_fun (component_opEval (c • Φ) N e) f
  simp only [map_smul, LinearMap.comp_smul] at h
  rw [← Pi.smul_def, pointwiseSum_smul, ← component_opEval] at h
  simpa using h

/-- The value at operators that raise degrees of a difference of series. -/
theorem opEval_sub {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    (Φ Ψ : Ass K Y) : opEval (Φ - Ψ) N = opEval Φ N - opEval Ψ N := by
  have h := opEval_add hN (Φ - Ψ) Ψ
  rw [sub_add_cancel] at h
  refine LinearMap.ext fun f => ?_
  rw [h, LinearMap.sub_apply, LinearMap.add_apply, add_sub_cancel_right]

/-- The value of the series `1` at any operators is the identity. -/
theorem opEval_one (N : Y → Module.End K (Ass K X)) : opEval (1 : Ass K Y) N = 1 := by
  refine LinearMap.ext fun f => ext_component fun e => ?_
  rw [component_opEval_apply_eq_sum (s := {0})]
  · simp
  · intro d hd
    rw [GradedCompletion.component_one, if_neg (by simpa using hd), map_zero, LinearMap.comp_zero]

/-- The value at operators that raise degrees, applied to a fixed series, as a linear map in
the series that is evaluated. -/
noncomputable def opEvalApply {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    (f : Ass K X) : Ass K Y →ₗ[K] Ass K X where
  toFun Φ := opEval Φ N f
  map_add' Φ Ψ := by rw [opEval_add hN, LinearMap.add_apply]
  map_smul' c Φ := by rw [opEval_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The linear map `opEvalApply hN f` sends `Φ` to `Φ(N) f`. -/
theorem opEvalApply_apply {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    (f : Ass K X) (Φ : Ass K Y) : opEvalApply hN f Φ = opEval Φ N f :=
  rfl

/-- If `Φ` starts in degree `n`, so does `Φ(N) f`, for operators `N` that raise degrees. -/
theorem opEval_apply_mem_degreeGE_left {Φ : Ass K Y} {n : ℕ}
    (hΦ : Φ ∈ degreeGE (gradedPart K Y) n) {N : Y → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) (f : Ass K X) :
    opEval Φ N f ∈ degreeGE (gradedPart K X) n := by
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  rw [coeff_opEval hN]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd' : d < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hw
  rw [(mem_degreeGE_iff.mp hΦ) d hd', map_zero, LinearMap.zero_apply, map_zero]

/-- If `f` starts in degree `m`, so does `Φ(N) f`, for operators `N` that raise degrees. -/
theorem opEval_apply_mem_degreeGE_right {N : Y → Module.End K (Ass K X)}
    (hN : ∀ y, RaisesDegree (N y)) (Φ : Ass K Y) {m : ℕ} {f : Ass K X}
    (hf : f ∈ degreeGE (gradedPart K X) m) :
    opEval Φ N f ∈ degreeGE (gradedPart K X) m := by
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  rw [coeff_opEval hN]
  refine Finset.sum_eq_zero fun d _ => ?_
  have h := lift_apply_mem_degreeGE hN (Ass.component_mem d Φ) hf
  rw [mem_degreeGE_iff_coeff] at h
  exact h w (by omega)

/-- The value of a noncommutative polynomial, viewed as a series, at any operators is the value
of the polynomial in the algebra of operators. -/
theorem opEval_lift_gen (N : Y → Module.End K (Ass K X)) (P : FreeAlgebra K Y) :
    opEval (FreeAlgebra.lift K (gen : Y → Ass K Y) P) N = FreeAlgebra.lift K N P := by
  classical
  let s : Finset ℕ := ((basisFreeMonoid K Y).repr P).support.image fun w => w.length
  have hc : ∀ d, component (gradedPart K Y) d (FreeAlgebra.lift K (gen : Y → Ass K Y) P) =
      ∑ w ∈ ((basisFreeMonoid K Y).repr P).support, if d = w.length then
        (basisFreeMonoid K Y).repr P w • basisFreeMonoid K Y w else 0 := by
    intro d
    conv_lhs =>
      rw [← (basisFreeMonoid K Y).linearCombination_repr P, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, map_smul, component_lift_gen_of_mem (basisFreeMonoid_mem_gradedPart w),
      smul_ite, smul_zero]
  refine LinearMap.ext fun f => ext_component fun e => ?_
  rw [component_opEval_apply_eq_sum (s := s)]
  · simp only [hc]
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, Finset.sum_comm]
    congr 3
    conv_rhs =>
      rw [← (basisFreeMonoid K Y).linearCombination_repr P, Finsupp.linearCombination_apply,
        Finsupp.sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_image_of_mem _ hw)]
  · intro d hd
    rw [hc, Finset.sum_eq_zero fun w hw => ?_, map_zero, LinearMap.comp_zero]
    refine if_neg ?_
    intro h
    exact hd (h ▸ Finset.mem_image_of_mem _ hw)

/-- The value of a letter at any operators is the operator of that letter. -/
theorem opEval_gen (N : Y → Module.End K (Ass K X)) (y : Y) :
    opEval (gen y : Ass K Y) N = N y := by
  have h := opEval_lift_gen N (FreeAlgebra.ι K y)
  rwa [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h

/-- The value at operators that raise degrees is multiplicative: the value of a product of
series is the composite of the values. -/
theorem opEval_mul {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y))
    (Φ Ψ : Ass K Y) : opEval (Φ * Ψ) N = opEval Φ N * opEval Ψ N := by
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply]
  -- first for a polynomial `Ψ`
  have hA : ∀ Q : FreeAlgebra K Y,
      opEvalApply hN f ∘ₗ LinearMap.mulRight K (FreeAlgebra.lift K (gen : Y → Ass K Y) Q) =
        opEvalApply hN (opEval (FreeAlgebra.lift K (gen : Y → Ass K Y) Q) N f) := by
    intro Q
    refine linearMap_ext_of_lift_gen (fun n Φ hΦ => ?_) (fun n Φ hΦ => ?_) (fun P => ?_)
    · rw [LinearMap.comp_apply, LinearMap.mulRight_apply, opEvalApply_apply]
      exact opEval_apply_mem_degreeGE_left (Ass.mul_mem_degreeGE_left hΦ _) hN f
    · rw [opEvalApply_apply]
      exact opEval_apply_mem_degreeGE_left hΦ hN _
    · rw [LinearMap.comp_apply, LinearMap.mulRight_apply, opEvalApply_apply, opEvalApply_apply,
        ← map_mul, opEval_lift_gen N, opEval_lift_gen N, opEval_lift_gen N, map_mul,
        Module.End.mul_apply]
  have hB : opEvalApply hN f ∘ₗ LinearMap.mulLeft K Φ = opEval Φ N ∘ₗ opEvalApply hN f := by
    refine linearMap_ext_of_lift_gen (fun n Ψ hΨ => ?_) (fun n Ψ hΨ => ?_) (fun Q => ?_)
    · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, opEvalApply_apply]
      exact opEval_apply_mem_degreeGE_left (Ass.mul_mem_degreeGE_right _ hΨ) hN f
    · rw [LinearMap.comp_apply, opEvalApply_apply]
      exact opEval_apply_mem_degreeGE_right hN Φ (opEval_apply_mem_degreeGE_left hΨ hN f)
    · have h := LinearMap.congr_fun (hA Q) Φ
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, opEvalApply_apply,
        opEvalApply_apply] at h
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, opEvalApply_apply, LinearMap.comp_apply,
        opEvalApply_apply, h]
  have h := LinearMap.congr_fun hB Ψ
  rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply, opEvalApply_apply, LinearMap.comp_apply,
    opEvalApply_apply] at h

/-- A tangential derivation raises degrees. -/
theorem raisesDegree_tupleDer {n : ℕ} (a : Fin n → Ass K (Fin n)) : RaisesDegree (tupleDer a) :=
  fun _ _ hf => tupleDer_mem_degreeGE_succ a hf

/-- The value of the exponential series `e^y` of a letter `y` at a family of tangential
derivations is the tangential automorphism `exp u` of the derivation `u` of that letter. -/
theorem opEval_exp_gen [CharZero K] {n : ℕ} (a : Y → Fin n → Ass K (Fin n)) (y : Y) :
    opEval (GradedCompletion.exp (gen y : Ass K Y)) (fun y => tupleDer (a y)) = tanExp (a y) := by
  have hmem : FreeAlgebra.ι K y ∈ gradedPart K Y 1 := by
    have h := (gen y : Ass K Y).2 1
    simpa [gen, PowerSeries.coeff_monomial] using h
  have hg : (gen y : Ass K Y) =
      GradedCompletion.ofHomogeneous (gradedPart K Y) 1 ⟨FreeAlgebra.ι K y, hmem⟩ :=
    rfl
  refine LinearMap.ext fun f => ?_
  rw [opEval_apply (fun y => raisesDegree_tupleDer (a y))]
  change _ = Ass.sum _
  congr 1
  funext d
  change _ = ((d.factorial : K)⁻¹ • tupleDer (a y) ^ d) f
  rw [hg, GradedCompletion.component_exp_ofHomogeneous_one, map_smul, map_pow,
    FreeAlgebra.lift_ι_apply, map_inv₀, map_natCast]

/-- The coefficients of the exponential of a series: only the powers `f ^ n` with `n` at most
the length of the word contribute. -/
theorem coeff_exp [CharZero K] (f : Ass K X) (w : List X) :
    coeff w (GradedCompletion.exp f) =
      ∑ n ∈ Finset.range (w.length + 1), (n.factorial : K)⁻¹ * coeff w (f ^ n) := by
  rw [coeff_apply, GradedCompletion.coeff_exp, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_apply, SubmonoidClass.coe_pow, map_inv₀,
    map_natCast]

/-- The coefficients of a power of a letter: `x ^ n` is the word `x x ⋯ x` of length `n`. -/
theorem coeff_gen_pow [DecidableEq X] (x : X) (n : ℕ) (w : List X) :
    coeff w ((gen x : Ass K X) ^ n) = if w = List.replicate n x then 1 else 0 := by
  induction n generalizing w with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ', coeff_gen_mul]
    cases w with
    | nil => simp [List.replicate_succ]
    | cons a w =>
      simp only [List.head?_cons, Option.some.injEq, List.tail_cons, ih, List.replicate_succ,
        List.cons.injEq]
      by_cases ha : a = x <;> simp [ha]

/-- The coefficients of `e^x` for a letter `x`: the word `x x ⋯ x` of length `n` has coefficient
`1 / n!`, and the other words do not occur. -/
theorem coeff_exp_gen [CharZero K] [DecidableEq X] (x : X) (w : List X) :
    coeff w (GradedCompletion.exp (gen x : Ass K X)) =
      if w = List.replicate w.length x then (w.length.factorial : K)⁻¹ else 0 := by
  rw [coeff_exp, Finset.sum_eq_single w.length]
  · rw [coeff_gen_pow]
    split_ifs <;> simp
  · intro n _ hn
    rw [coeff_gen_pow, if_neg, mul_zero]
    intro h
    apply hn
    rw [h, List.length_replicate]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

end Ass

/-! ### Filtered algebra maps, exponentials and conjugation -/

namespace Ass

variable {X Y Z : Type*}

/-- A linear map between algebras of noncommutative formal series is a filtered algebra map:
it sends `1` to `1`, is multiplicative and keeps starting degrees. -/
def IsFilteredAlgHom (T : Ass K X →ₗ[K] Ass K Y) : Prop :=
  T 1 = 1 ∧ (∀ f g, T (f * g) = T f * T g) ∧
    ∀ n, ∀ f ∈ degreeGE (gradedPart K X) n, T f ∈ degreeGE (gradedPart K Y) n

/-- Composites of filtered algebra maps are filtered algebra maps. -/
theorem IsFilteredAlgHom.comp {S : Ass K Y →ₗ[K] Ass K Z} {T : Ass K X →ₗ[K] Ass K Y}
    (hS : IsFilteredAlgHom S) (hT : IsFilteredAlgHom T) : IsFilteredAlgHom (S ∘ₗ T) :=
  ⟨by rw [LinearMap.comp_apply, hT.1, hS.1],
    fun f g => by rw [LinearMap.comp_apply, hT.2.1, hS.2.1]; rfl,
    fun n f hf => hS.2.2 n _ (hT.2.2 n f hf)⟩

/-- Substitution of series for the variables is a filtered algebra map. -/
theorem isFilteredAlgHom_subst (b : X → Ass K Y) : IsFilteredAlgHom (subst b) :=
  ⟨subst_one b, subst_mul b, fun _ _ hf => subst_mem_degreeGE b hf⟩

/-- A filtered algebra map sends series without constant term to series without constant
term. -/
theorem IsFilteredAlgHom.coeff_nil {T : Ass K X →ₗ[K] Ass K Y} (hT : IsFilteredAlgHom T)
    {f : Ass K X} (hf : coeff [] f = 0) : coeff [] (T f) = 0 :=
  mem_degreeGE_one_iff.mp (hT.2.2 1 f (mem_degreeGE_one_iff.mpr hf))

/-- A filtered algebra map commutes with powers. -/
theorem IsFilteredAlgHom.map_pow {T : Ass K X →ₗ[K] Ass K Y} (hT : IsFilteredAlgHom T)
    (f : Ass K X) (k : ℕ) : T (f ^ k) = T f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hT.1]
  | succ k ih => rw [pow_succ, pow_succ, hT.2.1, ih]

/-- Two filtered algebra maps that agree on the generators are equal. -/
theorem IsFilteredAlgHom.ext_gen {S T : Ass K X →ₗ[K] Ass K Y} (hS : IsFilteredAlgHom S)
    (hT : IsFilteredAlgHom T) (h : ∀ x, S (gen x) = T (gen x)) : S = T := by
  refine linearMap_ext_of_lift_gen hS.2.2 hT.2.2 fun a => ?_
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hS.1, hT.1]
  | grade1 x => simpa using h x
  | mul a b ha hb => rw [map_mul, hS.2.1, hT.2.1, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- Conjugation `f ↦ g' * f * g` by a series `g` with inverse `g'` is a filtered algebra
map. -/
theorem isFilteredAlgHom_conj {g g' : Ass K X} (h1 : g' * g = 1) (h2 : g * g' = 1) :
    IsFilteredAlgHom (LinearMap.mulLeft K g' ∘ₗ LinearMap.mulRight K g) := by
  refine ⟨by simp [h1], fun a b => ?_, fun n f hf => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    calc g' * (a * b * g) = g' * (a * 1 * b * g) := by rw [mul_one]
      _ = g' * (a * g) * (g' * (b * g)) := by rw [← h2]; simp only [mul_assoc]
  · exact mul_mem_degreeGE_right g' (mul_mem_degreeGE_left hf g)

variable [CharZero K]

/-- Up to terms of degree at least `N`, the exponential of a series `f` without constant term
is the sum of the `f ^ k / k!` with `k < N`. -/
theorem exp_sub_sum_mem_degreeGE {f : Ass K X} (hf : coeff [] f = 0) (N : ℕ) :
    GradedCompletion.exp f - ∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • f ^ k ∈
      degreeGE (gradedPart K X) N := by
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  rw [map_sub, coeff_exp, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range] at hk ⊢
    omega
  · rw [Finset.mem_range] at hk
    have h := pow_mem_degreeGE hf k
    rw [mem_degreeGE_iff_coeff] at h
    rw [h w (by omega), mul_zero]

/-- A filtered algebra map commutes with the exponential of series without constant term. -/
theorem IsFilteredAlgHom.map_exp {T : Ass K X →ₗ[K] Ass K Y} (hT : IsFilteredAlgHom T)
    {f : Ass K X} (hf : coeff [] f = 0) :
    T (GradedCompletion.exp f) = GradedCompletion.exp (T f) := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := hT.2.2 N _ (exp_sub_sum_mem_degreeGE hf N)
  have h2 := exp_sub_sum_mem_degreeGE (hT.coeff_nil hf) N
  rw [map_sub, map_sum] at h1
  simp only [map_smul, hT.map_pow] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- A filtered algebra map commutes with the Campbell–Hausdorff series. -/
theorem IsFilteredAlgHom.map_ch {T : Ass K X →ₗ[K] Ass K Y} (hT : IsFilteredAlgHom T)
    {f g : Ass K X} (hf : coeff [] f = 0) (hg : coeff [] g = 0) :
    T (ch f g) = ch (T f) (T g) := by
  apply eq_ch_of_exp_eq (hT.coeff_nil (coeff_nil_ch f g))
  rw [← hT.map_exp (coeff_nil_ch f g), exp_ch, hT.2.1, hT.map_exp hf, hT.map_exp hg]

/-- `exp (-h) * exp h = 1` for a series `h` without constant term. -/
theorem exp_neg_mul_exp {h : Ass K X} (hh : coeff [] h = 0) :
    GradedCompletion.exp (-h) * GradedCompletion.exp h = 1 := by
  have h1 := GradedCompletion.exp_mul_exp_neg (x := -h)
    (by rw [map_neg, component_zero_eq_zero_iff.mpr hh, neg_zero])
  rwa [neg_neg] at h1

/-- `exp h * exp (-h) = 1` for a series `h` without constant term. -/
theorem exp_mul_exp_neg {h : Ass K X} (hh : coeff [] h = 0) :
    GradedCompletion.exp h * GradedCompletion.exp (-h) = 1 :=
  GradedCompletion.exp_mul_exp_neg (component_zero_eq_zero_iff.mpr hh)

end Ass

/-- The tangential automorphism `exp u` is a filtered algebra map. -/
theorem isFilteredAlgHom_tanExp [CharZero K] (a : Fin n → Ass K (Fin n)) :
    IsFilteredAlgHom (tanExp a) :=
  ⟨tanExp_apply_one a, tanExp_mul a, fun _ _ hf => tanExp_mem_degreeGE a hf⟩

/-- If the tangential derivation `u` kills `h` and sends `f` to `[f, h]`, then
`u ^ k f = ∑ m ≤ k, (k choose m) (-h) ^ m f h ^ (k - m)`. -/
theorem tupleDer_pow_apply_of_inner (a : Fin n → Ass K (Fin n)) {f h : Ass K (Fin n)}
    (hDh : tupleDer a h = 0) (hDf : tupleDer a f = f * h - h * f) (k : ℕ) :
    (tupleDer a ^ k) f =
      ∑ m ∈ Finset.range (k + 1), k.choose m • ((-h) ^ m * f * h ^ (k - m)) := by
  set L : Module.End K (Ass K (Fin n)) := LinearMap.mulLeft K (-h) with hL
  set R : Module.End K (Ass K (Fin n)) := LinearMap.mulRight K h with hR
  have hLR : Commute L R := by
    refine LinearMap.ext fun g => ?_
    simp [hL, hR, mul_assoc]
  have hDL : Commute (tupleDer a) L := by
    refine LinearMap.ext fun g => ?_
    simp [hL, tupleDer_mul, hDh]
  have hDR : Commute (tupleDer a) R := by
    refine LinearMap.ext fun g => ?_
    simp [hR, tupleDer_mul, hDh]
  have hLpow : ∀ (m : ℕ) (g : Ass K (Fin n)), (L ^ m) g = (-h) ^ m * g := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih => intro g; rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_assoc]; rfl
  have hRpow : ∀ (m : ℕ) (g : Ass K (Fin n)), (R ^ m) g = g * h ^ m := by
    intro m
    induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ, ← mul_assoc]; rfl
  have key : ∀ k : ℕ, (tupleDer a ^ k) f = ((L + R) ^ k) f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : tupleDer a f = (L + R) f := by
        rw [hDf, LinearMap.add_apply, hL, hR, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        rw [sub_eq_add_neg, add_comm]
        exact congrArg (· + f * h) (neg_mul h f).symm
      have hc : Commute (tupleDer a ^ k) (L + R) := (hDL.add_right hDR).pow_left k
      rw [pow_succ, Module.End.mul_apply, h1, ← Module.End.mul_apply, hc.eq,
        Module.End.mul_apply, ih, ← Module.End.mul_apply, ← pow_succ']
  rw [key, hLR.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
    map_nsmul, hRpow, hLpow, mul_assoc]

/-- If the tangential derivation `u` kills a series `h` without constant term and sends `f` to
the commutator `[f, h]`, then `exp u` sends `f` to its conjugate `e^{-h} f e^{h}`. -/
theorem tanExp_apply_eq_conj [CharZero K] (a : Fin n → Ass K (Fin n)) {f h : Ass K (Fin n)}
    (hh : coeff [] h = 0) (hDh : tupleDer a h = 0) (hDf : tupleDer a f = f * h - h * f) :
    tanExp a f = GradedCompletion.exp (-h) * f * GradedCompletion.exp h := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have hnh : coeff [] (-h) = 0 := by rw [map_neg, hh, neg_zero]
  have h0 : ∀ g : Ass K (Fin n), g ∈ degreeGE (gradedPart K (Fin n)) 0 := fun g => by
    rw [mem_degreeGE_iff]; intro d hd; omega
  let F : ℕ → ℕ → Ass K (Fin n) := fun i j =>
    ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • ((-h) ^ i * f * h ^ j)
  have hF : ∀ i j, N ≤ i + j → F i j ∈ degreeGE (gradedPart K (Fin n)) N := by
    intro i j hij
    refine Submodule.smul_mem _ _ (Ass.degreeGE_antitone hij ?_)
    have h1 := Ass.mul_mem_degreeGE (Ass.mul_mem_degreeGE (pow_mem_degreeGE hnh i) (h0 f))
      (pow_mem_degreeGE hh j)
    simpa using h1
  have h1 := tanExp_sub_sum_mem_degreeGE a f N
  have h4 := mul_sub_mul_mem_degreeGE
    (mul_sub_mul_mem_degreeGE (exp_sub_sum_mem_degreeGE hnh N)
      (show f - f ∈ degreeGE (gradedPart K (Fin n)) N by
        rw [sub_self]; exact Submodule.zero_mem _))
    (exp_sub_sum_mem_degreeGE hh N)
  have h5 : ∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • (tupleDer a ^ k) f =
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tupleDer_pow_apply_of_inner a hDh hDf k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_factorial_mul_choose_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  have h6 : (∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • (-h) ^ k) * f *
      ∑ k ∈ Finset.range N, (k.factorial : K)⁻¹ • h ^ k =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j := by
    rw [Finset.sum_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, smul_mul_smul_comm]
  have h7 := sum_range_sum_range_sub_sum_diag_mem (degreeGE (gradedPart K (Fin n)) N) F N hF
  rw [h5] at h1
  rw [h6] at h4
  have h8 := Submodule.sub_mem _ (Submodule.sub_mem _ h1 h4) h7
  have e : tanExp a f - GradedCompletion.exp (-h) * f * GradedCompletion.exp h =
      tanExp a f - ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m) -
        (GradedCompletion.exp (-h) * f * GradedCompletion.exp h -
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j) -
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j -
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), F m (k - m)) := by
    abel
  rw [e]
  exact h8

/-! ### The automorphisms `R`, `e^{ct}` and conjugation -/

/-- The automorphism `R = exp r`, `r = (y, 0)`, sends `x` to `e^{-y} x e^{y}`. -/
theorem tanExp_r_gen_zero [CharZero K] :
    tanExp ![gen 1, 0] (gen 0 : Ass K (Fin 2)) =
      GradedCompletion.exp (-gen 1) * gen 0 * GradedCompletion.exp (gen 1) := by
  apply tanExp_apply_eq_conj
  · simp [coeff_gen]
  · simp [tupleDer_gen]
  · simp [tupleDer_gen]

/-- `e^{-h} h e^{h} = h`. -/
theorem exp_neg_mul_self_mul_exp [CharZero K] {n : ℕ} {h : Ass K (Fin n)} (hh : coeff [] h = 0) :
    GradedCompletion.exp (-h) * h * GradedCompletion.exp h = h := by
  have h1 := tanExp_apply_eq_conj (0 : Fin n → Ass K (Fin n)) (f := h) hh
    (by rw [tupleDer_zero, LinearMap.zero_apply])
    (by rw [tupleDer_zero, LinearMap.zero_apply, sub_self])
  rw [← h1, tanExp_zero, Module.End.one_apply]

/-- The automorphism `e^{ct}`, `t = (y, x)`, is the conjugation by `e^{c(x + y)}`, on the
generators. -/
theorem tanExp_smul_t_gen [CharZero K] (c : K) (k : Fin 2) :
    tanExp (c • ![gen 1, gen 0]) (gen k : Ass K (Fin 2)) =
      GradedCompletion.exp (-(c • (gen 0 + gen 1))) * gen k *
        GradedCompletion.exp (c • (gen 0 + gen 1)) := by
  apply tanExp_apply_eq_conj
  · simp [coeff_gen]
  · rw [map_smul, tupleDer_smul, LinearMap.smul_apply, map_add, tupleDer_gen, tupleDer_gen]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_add_sub_cancel, sub_self, smul_zero, smul_zero]
  · fin_cases k
    · simp only [tupleDer_smul, LinearMap.smul_apply, tupleDer_gen, Fin.zero_eta,
        Matrix.cons_val_zero, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← smul_sub]
      congr 1
      abel
    · simp only [tupleDer_smul, LinearMap.smul_apply, tupleDer_gen, Fin.mk_one,
        Matrix.cons_val_one, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← smul_sub]
      congr 1
      abel

/-- The exchange of the two variables commutes with `e^{ct}`, `t = (y, x)`. -/
theorem subst_swap_mul_tanExp_smul_t [CharZero K] (c : K) :
    (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * tanExp (c • ![gen 1, gen 0]) *
      subst ![gen 1, gen 0] = tanExp (c • ![gen 1, gen 0]) := by
  have hS := isFilteredAlgHom_subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
  have hE := isFilteredAlgHom_tanExp (c • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)))
  have hg : ∀ j : Fin 2, coeff [] (gen j : Ass K (Fin 2)) = 0 := fun j => by simp [coeff_gen]
  have hh : coeff [] (c • (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hh' : coeff [] (-(c • (gen 0 + gen 1)) : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hS0 : (subst ![gen 1, gen 0] (gen 0 : Ass K (Fin 2)) : Ass K (Fin 2)) = gen 1 :=
    subst_gen_of_coeff_nil (hg 1)
  have hS1 : (subst ![gen 1, gen 0] (gen 1 : Ass K (Fin 2)) : Ass K (Fin 2)) = gen 0 :=
    subst_gen_of_coeff_nil (hg 0)
  have hSh : (subst ![gen 1, gen 0] (c • (gen 0 + gen 1) : Ass K (Fin 2)) : Ass K (Fin 2)) =
      c • (gen 0 + gen 1) := by
    rw [map_smul, map_add, hS0, hS1, add_comm]
  have key : ∀ j : Fin 2, (subst ![gen 1, gen 0]
      (tanExp (c • ![gen 1, gen 0]) (gen j : Ass K (Fin 2))) : Ass K (Fin 2)) =
      GradedCompletion.exp (-(c • (gen 0 + gen 1))) *
        subst ![gen 1, gen 0] (gen j : Ass K (Fin 2)) *
        GradedCompletion.exp (c • (gen 0 + gen 1)) := by
    intro j
    rw [tanExp_smul_t_gen, hS.2.1, hS.2.1, hS.map_exp hh, hS.map_exp hh', map_neg, hSh]
  have e0 : (subst ![gen 1, gen 0] (tanExp (c • ![gen 1, gen 0])
      (subst ![gen 1, gen 0] (gen 0 : Ass K (Fin 2)) : Ass K (Fin 2))) : Ass K (Fin 2)) =
      GradedCompletion.exp (-(c • (gen 0 + gen 1))) * gen 0 *
        GradedCompletion.exp (c • (gen 0 + gen 1)) := by
    rw [hS0, key, hS1]
  have e1 : (subst ![gen 1, gen 0] (tanExp (c • ![gen 1, gen 0])
      (subst ![gen 1, gen 0] (gen 1 : Ass K (Fin 2)) : Ass K (Fin 2))) : Ass K (Fin 2)) =
      GradedCompletion.exp (-(c • (gen 0 + gen 1))) * gen 1 *
        GradedCompletion.exp (c • (gen 0 + gen 1)) := by
    rw [hS1, key, hS0]
  refine IsFilteredAlgHom.ext_gen ((hS.comp hE).comp hS) hE fun k => ?_
  rw [tanExp_smul_t_gen]
  fin_cases k
  · exact e0
  · exact e1

/-- The algebra behind `R R^{2,1}`: if `R` fixes `y` and sends `x` to `e^{-y} x e^{y}`, and `S`
exchanges `x` and `y`, then `R S R S` conjugates `x` and `y` by `e^x e^y`. -/
theorem conj_of_swap [CharZero K] {n : ℕ} {R S : Module.End K (Ass K (Fin n))}
    (hR : IsFilteredAlgHom R) (hS : IsFilteredAlgHom S) {x y : Ass K (Fin n)}
    (hx : coeff [] x = 0) (hy : coeff [] y = 0) (hS0 : S x = y) (hS1 : S y = x) (hR1 : R y = y)
    (hR0 : R x = GradedCompletion.exp (-y) * x * GradedCompletion.exp y) :
    R (S (R (S x))) = GradedCompletion.exp (-y) * GradedCompletion.exp (-x) *
        (x * (GradedCompletion.exp x * GradedCompletion.exp y)) ∧
      R (S (R (S y))) = GradedCompletion.exp (-y) * GradedCompletion.exp (-x) *
        (y * (GradedCompletion.exp x * GradedCompletion.exp y)) := by
  have hnx : coeff [] (-x) = 0 := by rw [map_neg, hx, neg_zero]
  have hny : coeff [] (-y) = 0 := by rw [map_neg, hy, neg_zero]
  constructor
  · rw [hS0, hR1, hS1, hR0]
    have h3 := exp_neg_mul_self_mul_exp hx
    calc GradedCompletion.exp (-y) * x * GradedCompletion.exp y =
        GradedCompletion.exp (-y) * (GradedCompletion.exp (-x) * x *
          GradedCompletion.exp x) * GradedCompletion.exp y := by rw [h3]
      _ = _ := by simp only [mul_assoc]
  · have hCy := isFilteredAlgHom_conj (exp_neg_mul_exp hy) (exp_mul_exp_neg hy)
    have hc : GradedCompletion.exp (GradedCompletion.exp (-y) * x * GradedCompletion.exp y) =
        GradedCompletion.exp (-y) * GradedCompletion.exp x * GradedCompletion.exp y := by
      have h := hCy.map_exp hx
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h
      rw [mul_assoc, mul_assoc, h]
    have hc' : GradedCompletion.exp (-(GradedCompletion.exp (-y) * x * GradedCompletion.exp y)) =
        GradedCompletion.exp (-y) * GradedCompletion.exp (-x) * GradedCompletion.exp y := by
      have h := hCy.map_exp hnx
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h
      have e : -(GradedCompletion.exp (-y) * x * GradedCompletion.exp y) =
          GradedCompletion.exp (-y) * (-x * GradedCompletion.exp y) := by
        rw [mul_assoc, neg_mul (α := Ass K (Fin n)), mul_neg (α := Ass K (Fin n))]
      rw [e, ← h, mul_assoc]
    have h3 : GradedCompletion.exp y * y * GradedCompletion.exp (-y) = y := by
      have h4 := exp_neg_mul_self_mul_exp hny
      rw [neg_neg, mul_neg (α := Ass K (Fin n)), neg_mul (α := Ass K (Fin n)), neg_inj] at h4
      exact h4
    rw [hS1, hR0, hS.2.1, hS.2.1, hS.map_exp hny, hS.map_exp hy, map_neg, hS1, hS0, hR.2.1,
      hR.2.1, hR.map_exp hnx, hR.map_exp hx, map_neg, hR0, hR1, hc, hc']
    calc GradedCompletion.exp (-y) * GradedCompletion.exp (-x) * GradedCompletion.exp y * y *
          (GradedCompletion.exp (-y) * GradedCompletion.exp x * GradedCompletion.exp y) =
        GradedCompletion.exp (-y) * GradedCompletion.exp (-x) *
          (GradedCompletion.exp y * y * GradedCompletion.exp (-y)) *
          (GradedCompletion.exp x * GradedCompletion.exp y) := by
          simp only [mul_assoc]
      _ = _ := by rw [h3]; simp only [mul_assoc]

/-- The composite `R R^{2,1}`, where `R^{2,1}` is `R` with `x` and `y` interchanged, is the
conjugation by `e^x e^y = e^{ch(x, y)}`. -/
theorem tanExp_r_mul_swap [CharZero K] :
    (tanExp ![gen 1, 0] * subst ![gen 1, gen 0] * tanExp ![gen 1, 0] *
      subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) =
      LinearMap.mulLeft K (GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0)) ∘ₗ
        LinearMap.mulRight K (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1)) := by
  have hS := isFilteredAlgHom_subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
  have hR := isFilteredAlgHom_tanExp (![gen 1, 0] : Fin 2 → Ass K (Fin 2))
  have hg : ∀ j : Fin 2, coeff [] (gen j : Ass K (Fin 2)) = 0 := fun j => by simp [coeff_gen]
  have hR1 : tanExp ![gen 1, 0] (gen 1 : Ass K (Fin 2)) = gen 1 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    simp [tupleDer_gen]
  have h1 : GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0) *
      (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1)) = (1 : Ass K (Fin 2)) := by
    rw [mul_assoc, ← mul_assoc (GradedCompletion.exp (-gen 0)), exp_neg_mul_exp (hg 0), one_mul,
      exp_neg_mul_exp (hg 1)]
  have h2 : GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1) *
      (GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0)) = (1 : Ass K (Fin 2)) := by
    rw [mul_assoc, ← mul_assoc (GradedCompletion.exp (gen 1)), exp_mul_exp_neg (hg 1), one_mul,
      exp_mul_exp_neg (hg 0)]
  have key := conj_of_swap hR hS (hg 0) (hg 1) (subst_gen_of_coeff_nil (hg 1))
    (subst_gen_of_coeff_nil (hg 0)) hR1 tanExp_r_gen_zero
  refine IsFilteredAlgHom.ext_gen (((hR.comp hS).comp hR).comp hS)
    (isFilteredAlgHom_conj h1 h2) fun k => ?_
  fin_cases k
  · exact key.1
  · exact key.2

/-- The derivation of `t = (y, x)` is the inner derivation with generator `x + y`:
`t(a) = [a, x + y]`. -/
theorem tupleDer_t_apply (a : Ass K (Fin 2)) :
    tupleDer ![gen 1, gen 0] a = a * (gen 0 + gen 1) - (gen 0 + gen 1) * a := by
  have h : LinearMap.mulRight K (gen 0 + gen 1 : Ass K (Fin 2)) -
      LinearMap.mulLeft K (gen 0 + gen 1 : Ass K (Fin 2)) = tupleDer ![gen 1, gen 0] := by
    apply tupleDer_unique
    · intro f g
      simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_sub,
        sub_mul, mul_assoc]
      abel
    · intro k
      fin_cases k <;>
        simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          mul_add, add_mul, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          <;> abel
  rw [← h]
  rfl

/-- The value of `R` on `ch(y, x)`: `R (ch(y, x)) = ch(y, e^{-y} x e^{y}) = ch(x, y)`. -/
theorem tanExp_r_ch [CharZero K] :
    tanExp ![gen 1, 0] (ch (gen 1) (gen 0) : Ass K (Fin 2)) = ch (gen 0) (gen 1) := by
  have hx : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hy : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hR : tanExp ![gen 1, 0] (gen 1 : Ass K (Fin 2)) = gen 1 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    simp [tupleDer_gen]
  rw [(isFilteredAlgHom_tanExp _).map_ch hy hx, hR, tanExp_r_gen_zero]
  symm
  apply eq_ch_of_exp_eq (coeff_nil_ch _ _)
  have hc := (isFilteredAlgHom_conj (exp_neg_mul_exp hy) (exp_mul_exp_neg hy)).map_exp hx
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hc
  rw [exp_ch, mul_assoc, ← hc, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg hy, one_mul]

/-- `t^{i,j} = t^{j,i}`. -/
theorem infBraid_comm (n : ℕ) (i j : Fin n) : infBraid K n i j = infBraid K n j i := by
  funext k
  simp only [infBraid]
  split_ifs with h1 h2 <;> simp_all

/-- The derivation of `t^{i,j}` on the variables. -/
theorem tupleDer_infBraid_gen (n : ℕ) (i j k : Fin n) :
    tupleDer (infBraid K n i j) (gen k) =
      if k = i then gen i * gen j - gen j * gen i
      else if k = j then gen j * gen i - gen i * gen j else 0 := by
  rw [tupleDer_gen]
  unfold infBraid
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rw [mul_zero, zero_mul, sub_zero]

/-- The relation `[t^{i,j}, t^{l,m}] = 0` for two disjoint pairs of strands. -/
theorem commute_tupleDer_infBraid_of_disjoint {n : ℕ} {i j l m : Fin n} (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    Commute (tupleDer (infBraid K n i j)) (tupleDer (infBraid K n l m)) := by
  apply commute_tupleDer_of_gen
  intro k
  simp only [tupleDer_infBraid_gen]
  by_cases h1 : k = i
  · subst h1
    simp [hil, him, tupleDer_mul, tupleDer_infBraid_gen, hjl, hjm]
  by_cases h2 : k = j
  · subst h2
    simp [h1, hjl, hjm, tupleDer_mul, tupleDer_infBraid_gen, hil, him]
  by_cases h3 : k = l
  · subst h3
    simp [h1, h2, tupleDer_mul, tupleDer_infBraid_gen, Ne.symm him, Ne.symm hjm]
  by_cases h4 : k = m
  · subst h4
    simp [h1, h2, h3, tupleDer_mul, tupleDer_infBraid_gen, Ne.symm hil, Ne.symm hjl]
  simp [h1, h2, h3, h4]

/-- The relation `[t^{i,j}, t^{i,l} + t^{j,l}] = 0` for three distinct strands. -/
theorem commute_tupleDer_infBraid_add {n : ℕ} {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    Commute (tupleDer (infBraid K n i j)) (tupleDer (infBraid K n i l + infBraid K n j l)) := by
  apply commute_tupleDer_of_gen
  intro k
  simp only [tupleDer_add, LinearMap.add_apply, tupleDer_infBraid_gen, map_add]
  by_cases h1 : k = i
  · subst h1
    simp only [↓reduceIte, map_sub, tupleDer_mul, tupleDer_infBraid_gen, Ne.symm hil, Ne.symm hjl,
      mul_zero, zero_add, zero_mul, add_zero, hij, hil, map_zero, Ne.symm hij, hjl, mul_sub,
      sub_mul, mul_assoc]
    abel
  by_cases h2 : k = j
  · subst h2
    simp only [Ne.symm hij, ↓reduceIte, hjl, map_zero, map_sub, tupleDer_mul, tupleDer_infBraid_gen,
      Ne.symm hil, Ne.symm hjl, mul_zero, zero_add, zero_mul, add_zero, hij, hil, mul_sub,
      sub_mul, mul_assoc]
    abel
  by_cases h3 : k = l
  · subst h3
    simp only [Ne.symm hil, ↓reduceIte, map_sub, tupleDer_mul, tupleDer_infBraid_gen, Ne.symm hjl,
      zero_mul, add_zero, mul_zero, zero_add, Ne.symm hij, map_zero, mul_sub, sub_mul,
      mul_assoc]
    abel
  simp [h1, h2, h3]

/-! ### Maps of tuples and substitution -/

variable {m : ℕ}

/-- The tuple of sums of new variables attached to a partial map `s` from the `n` new strands
to the `m` old ones: the old variable `x_l` is replaced by the sum of the new variables `x_i`
with `s i = l`. -/
noncomputable def strandSum (K : Type*) [Field K] (s : Fin n → Option (Fin m)) :
    Fin m → Ass K (Fin n) :=
  fun l => ∑ i ∈ Finset.univ.filter fun i => s i = some l, gen i

/-- The sums of new variables have no constant term. -/
theorem coeff_nil_strandSum (s : Fin n → Option (Fin m)) (l : Fin m) :
    coeff [] (strandSum K s l) = 0 := by
  rw [strandSum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_gen]

/-- At a strand `i` with `s i = l`, the tuple `ins s u` has the member `u_l` with the sums of new
variables substituted for the old variables. -/
theorem ins_apply_of_eq_some {s : Fin n → Option (Fin m)} (u : Fin m → Ass K (Fin m))
    {i : Fin n} {l : Fin m} (h : s i = some l) :
    ins s u i = subst (strandSum K s) (u l) := by
  unfold ins
  rw [h]
  rfl

/-- At a strand where `s` is not defined, the tuple `ins s u` has the member zero. -/
theorem ins_apply_of_eq_none {s : Fin n → Option (Fin m)} (u : Fin m → Ass K (Fin m))
    {i : Fin n} (h : s i = none) : ins s u i = 0 := by
  simp [ins, h]

/-- The derivation of `ins s u` and the derivation of `u` are intertwined by the substitution
of the sums of new variables for the old variables: `u^s (f(x^s)) = (u f)(x^s)`. -/
theorem tupleDer_ins_subst (s : Fin n → Option (Fin m)) (u : Fin m → Ass K (Fin m))
    (f : Ass K (Fin m)) :
    tupleDer (ins s u) (subst (strandSum K s) f) = subst (strandSum K s) (tupleDer u f) := by
  have key : tupleDer (ins s u) ∘ₗ subst (strandSum K s) = subst (strandSum K s) ∘ₗ tupleDer u := by
    refine linearMap_ext_of_lift_gen ?_ ?_ fun a => ?_
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact tupleDer_mem_degreeGE _ (subst_mem_degreeGE _ hg)
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact subst_mem_degreeGE _ (tupleDer_mem_degreeGE _ hg)
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply,
        LinearMap.comp_apply, map_smul, map_smul, map_smul, map_smul, subst_one, tupleDer_one,
        tupleDer_one, map_zero]
    | grade1 l =>
      simp only [FreeAlgebra.lift_ι_apply, LinearMap.comp_apply]
      rw [subst_gen_of_coeff_nil (coeff_nil_strandSum s l), tupleDer_gen, map_sub, subst_mul,
        subst_mul, subst_gen_of_coeff_nil (coeff_nil_strandSum s l)]
      simp only [strandSum, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [tupleDer_gen, ins_apply_of_eq_some u (Finset.mem_filter.mp hi).2]
    | mul a b ha hb =>
      simp only [LinearMap.comp_apply, map_mul] at ha hb ⊢
      rw [subst_mul, tupleDer_mul, ha, hb, tupleDer_mul, map_add, subst_mul, subst_mul]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  exact LinearMap.congr_fun key f

/-- The tangential automorphisms of `ins s u` and of `u` are intertwined by the substitution
of the sums of new variables for the old variables: `F^s (f(x^s)) = (F f)(x^s)` for
`F = exp u`. -/
theorem tanExp_ins_subst (s : Fin n → Option (Fin m)) (u : Fin m → Ass K (Fin m))
    (f : Ass K (Fin m)) :
    tanExp (ins s u) (subst (strandSum K s) f) = subst (strandSum K s) (tanExp u f) := by
  have hpow : ∀ k : ℕ, (tupleDer (ins s u) ^ k) (subst (strandSum K s) f) =
      subst (strandSum K s) ((tupleDer u ^ k) f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, tupleDer_ins_subst, pow_succ', Module.End.mul_apply]
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := tanExp_sub_sum_mem_degreeGE (ins s u) (subst (strandSum K s) f) N
  have h2 := subst_mem_degreeGE (strandSum K s) (tanExp_sub_sum_mem_degreeGE u f N)
  rw [map_sub, map_sum] at h2
  simp only [map_smul, ← hpow] at h2
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

end KV
