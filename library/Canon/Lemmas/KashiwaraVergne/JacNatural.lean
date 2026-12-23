import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# The cocycle `j`: naturality, perturbation and invariance

Properties of the value `KV.jac a = j(exp u)` of the group cocycle `j` of Alekseev and Torossian
on the exponential of the tangential derivation `u` of a tuple `a`, and of the maps induced on
the spaces `tr` of series modulo commutators.

## Main results

* `KV.tr.map_mk_of_isFilteredAlgHom`, `KV.tr.map_mk_of_leibniz`: the map `KV.tr.map T` induced
  on `tr` by an algebra map or by a derivation `T` sends the class of `f` to the class of `T f`.
* `KV.jac_ins`: naturality of `j` under the maps `KV.ins s` of tuples.
* `KV.exists_jac_sub_eq`: `j(exp a) - j(exp b)` is `div (a - b)` up to terms of higher degree.
* `KV.tr.mk_tanExp_evalSeries_gen`: a tangential automorphism fixes the class of a series in one
  variable.
* `KV.jac_eq_div_of_special`: `j(exp g) = div g` for a special derivation `g` whose divergence
  is a multiple of the class of `x ^ d + y ^ d - (x + y) ^ d`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] {X Y : Type*} {m n : ℕ}

/-! ### Maps induced on `tr` -/

/-- The map induced on `tr` by a filtered algebra map `T` sends the class of `f` to the class of
`T f`. -/
theorem tr.map_mk_of_isFilteredAlgHom {T : Ass K X →ₗ[K] Ass K Y} (hT : IsFilteredAlgHom T)
    (f : Ass K X) : tr.map T (tr.mk f) = tr.mk (T f) := by
  refine tr.map_mk (Submodule.span_le.mpr ?_) f
  rintro c (rfl | ⟨a, b, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hT.1, tr.mk_one]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, hT.2.1,
      hT.2.1, tr.mk_mul_comm, sub_self]

/-- A linear operator on series that satisfies the Leibniz rule kills the series `1`. -/
private theorem apply_one_of_leibniz {T : Module.End K (Ass K X)}
    (hT : ∀ f g, T (f * g) = f * T g + T f * g) : T 1 = 0 := by
  have h := hT 1 1
  rw [mul_one, one_mul, mul_one] at h
  exact left_eq_add.mp h

/-- The map induced on `tr` by a derivation `T` sends the class of `f` to the class of `T f`. -/
theorem tr.map_mk_of_leibniz {T : Module.End K (Ass K X)}
    (hT : ∀ f g, T (f * g) = f * T g + T f * g) (f : Ass K X) :
    tr.map T (tr.mk f) = tr.mk (T f) := by
  refine tr.map_mk (Submodule.span_le.mpr ?_) f
  rintro c (rfl | ⟨a, b, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, apply_one_of_leibniz hT,
      map_zero]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_sub, hT, hT, map_sub,
      map_add, map_add, tr.mk_mul_comm a, tr.mk_mul_comm (T a)]
    abel

/-! ### Derivations and classes in `tr` -/

/-- If a derivation `T` kills the series `f`, it kills the powers of `f`. -/
private theorem apply_pow_of_leibniz {T : Module.End K (Ass K X)}
    (hT : ∀ f g, T (f * g) = f * T g + T f * g) {f : Ass K X} (hf : T f = 0) (j : ℕ) :
    T (f ^ j) = 0 := by
  induction j with
  | zero => rw [pow_zero, apply_one_of_leibniz hT]
  | succ j ih => rw [pow_succ, hT, hf, ih, mul_zero, zero_mul, add_zero]

/-- For a derivation `T` and a series `y` that commutes with `x`, the class of
`T (x ^ (j + 1)) y` is `j + 1` times the class of `(T x) x ^ j y`. -/
private theorem tr.mk_apply_pow_succ_mul {T : Module.End K (Ass K X)}
    (hT : ∀ f g, T (f * g) = f * T g + T f * g) (x : Ass K X) (j : ℕ) :
    ∀ y : Ass K X, Commute x y →
      tr.mk (T (x ^ (j + 1)) * y) = ((j : K) + 1) • tr.mk (T x * (x ^ j * y)) := by
  induction j with
  | zero =>
    intro y _
    rw [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero, zero_add, one_smul]
  | succ j ih =>
    intro y hy
    rw [pow_succ x (j + 1), hT, add_mul, map_add, mul_assoc (T (x ^ (j + 1))),
      ih (x * y) ((Commute.refl x).mul_right hy), ← mul_assoc (x ^ j), ← pow_succ,
      mul_assoc (x ^ (j + 1)), tr.mk_mul_comm, mul_assoc (T x), ← (hy.pow_left (j + 1)).eq,
      Nat.cast_succ]
    module

/-- The class in `tr` of the image of a power of a variable under a tangential derivation
vanishes: `tr (u (x_k ^ j)) = j tr ([x_k, a_k] x_k ^ (j - 1)) = 0`. -/
private theorem tr.mk_tupleDer_gen_pow (a : Fin n → Ass K (Fin n)) (k : Fin n) (j : ℕ) :
    tr.mk (tupleDer a (gen k ^ j)) = 0 := by
  cases j with
  | zero => rw [pow_zero, tupleDer_one, map_zero]
  | succ j =>
    have h := tr.mk_apply_pow_succ_mul (tupleDer_mul a) (gen k) j 1 (Commute.one_right _)
    rw [mul_one, mul_one, tupleDer_gen, sub_mul, map_sub, mul_assoc, tr.mk_mul_comm, mul_assoc,
      mul_assoc, ← pow_succ, ← pow_succ', sub_self, smul_zero] at h
    exact h

/-- If the class in `tr` of a series vanishes, so do the classes of its images under the powers
of a tangential derivation. -/
private theorem tr.mk_tupleDer_pow_eq_zero (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)}
    (hf : tr.mk f = 0) (j : ℕ) : tr.mk ((tupleDer a ^ j) f) = 0 := by
  induction j with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ← tr.map_mk_of_leibniz (tupleDer_mul a), ih, map_zero]

/-! ### Sums of series -/

/-- A linear map that keeps starting degrees commutes with the sum of a sequence of series whose
`d`-th member starts in degree `d`. -/
private theorem map_sum_of_mem_degreeGE {T : Ass K X →ₗ[K] Ass K Y}
    (hT : ∀ n, ∀ f ∈ degreeGE (gradedPart K X) n, T f ∈ degreeGE (gradedPart K Y) n)
    {s : ℕ → Ass K X} (hs : ∀ d, s d ∈ degreeGE (gradedPart K X) d) :
    T (Ass.sum s) = Ass.sum fun d => T (s d) := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := hT N _ (sum_sub_partial_mem_degreeGE hs N)
  have h2 := sum_sub_partial_mem_degreeGE (s := fun d => T (s d)) (fun d => hT d _ (hs d)) N
  rw [map_sub, map_sum] at h1
  have h3 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

/-- If all the members but the first of a sequence of series start in degree `N`, the sum of the
sequence is its first member up to terms of degree at least `N`. -/
private theorem sum_sub_zero_mem_degreeGE {s : ℕ → Ass K X} {N : ℕ}
    (hs : ∀ d, s (d + 1) ∈ degreeGE (gradedPart K X) N) :
    Ass.sum s - s 0 ∈ degreeGE (gradedPart K X) N := by
  rw [mem_degreeGE_iff]
  intro e he
  rw [map_sub, component_sum, Finset.sum_range_succ', add_sub_cancel_right]
  exact Finset.sum_eq_zero fun d _ => mem_degreeGE_iff.mp (hs d) e he

/-- If the `d`-th member of a sequence of series starts in degree `d` and the classes in `tr` of
all the members but the first vanish, the class of the sum is the class of the first member. -/
private theorem tr.mk_sum_eq [Finite X] [CharZero K] {s : ℕ → Ass K X}
    (hs : ∀ d, s d ∈ degreeGE (gradedPart K X) d) (h : ∀ d, tr.mk (s (d + 1)) = 0) :
    tr.mk (Ass.sum s) = tr.mk (s 0) := by
  rw [← sub_eq_zero, ← map_sub]
  apply tr.mk_eq_zero_of_forall_exists_mem_degreeGE
  intro N
  refine ⟨Ass.sum s - ∑ d ∈ Finset.range (N + 1), s d,
    degreeGE_antitone (Nat.le_succ N) (sum_sub_partial_mem_degreeGE hs (N + 1)), ?_⟩
  rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_left, Finset.sum_range_succ',
    add_sub_cancel_right, map_sum]
  exact Finset.sum_eq_zero fun d _ => h d

/-- The `j`-th term of a series `∑ j, c_j u ^ j (f)` in the powers of a tangential derivation
`u` starts in degree `j`. -/
private theorem smul_tupleDer_pow_mem_degreeGE (a : Fin n → Ass K (Fin n)) (c : ℕ → K)
    (f : Ass K (Fin n)) (j : ℕ) :
    c j • (tupleDer a ^ j) f ∈ degreeGE (gradedPart K (Fin n)) j := by
  have h := tupleDer_pow_mem_degreeGE a j (f := f) (m := 0) (by simp)
  rw [zero_add] at h
  exact Submodule.smul_mem _ _ h

/-! ### Naturality -/

section Naturality

/-- The series `∑ i, x_i (∂_i a_i)` of the tuple `ins s a` is the series of `a` with the sums of
new variables substituted for the old variables. -/
private theorem sum_gen_mul_partialDeriv_ins (s : Fin n → Option (Fin m))
    (a : Fin m → Ass K (Fin m)) :
    ∑ i, gen i * partialDeriv i (ins s a i) =
      subst (strandSum K s) (∑ j, gen j * partialDeriv j (a j)) := by
  have h1 : ∀ i : Fin n, gen i * partialDeriv i (ins s a i) =
      ∑ j, if s i = some j then gen i * subst (strandSum K s) (partialDeriv j (a j))
        else 0 := by
    intro i
    rcases hsi : s i with _ | j
    · rw [ins_apply_of_eq_none a hsi]
      simp
    · rw [ins_apply_of_eq_some a hsi]
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      unfold strandSum
      rw [partialDeriv_subst_sum_gen]
      have hf : (Finset.univ.filter fun l => i ∈ Finset.univ.filter fun i => s i = some l) =
          {j} := by
        ext l
        simp [hsi, eq_comm]
      rw [hf, Finset.sum_singleton]
  simp_rw [h1]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [subst_mul, subst_gen_of_coeff_nil (coeff_nil_strandSum s j), strandSum, Finset.sum_mul,
    Finset.sum_filter]

/-- The powers of the derivation of `ins s a` and of the derivation of `a` are intertwined by
the substitution of the sums of new variables for the old variables. -/
private theorem tupleDer_pow_ins_subst (s : Fin n → Option (Fin m)) (a : Fin m → Ass K (Fin m))
    (j : ℕ) (f : Ass K (Fin m)) :
    (tupleDer (ins s a) ^ j) (subst (strandSum K s) f) =
      subst (strandSum K s) ((tupleDer a ^ j) f) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, tupleDer_ins_subst, pow_succ', Module.End.mul_apply]

variable [CharZero K]

/-- Naturality of the cocycle `j`: `j(exp u^s) = j(exp u)` with the variables substituted. -/
theorem jac_ins (s : Fin n → Option (Fin m)) (a : Fin m → Ass K (Fin m)) :
    jac (ins s a) = tr.map (subst (strandSum K s)) (jac a) := by
  rw [jac, jac, tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_subst _),
    map_sum_of_mem_degreeGE (isFilteredAlgHom_subst _).2.2
      (smul_tupleDer_pow_mem_degreeGE a (fun j => ((j + 1).factorial : K)⁻¹) _)]
  congr 2
  funext j
  rw [map_smul, sum_gen_mul_partialDeriv_ins, tupleDer_pow_ins_subst]

end Naturality

/-! ### Perturbation -/

section Perturbation

/-- If the tuples `a` and `b` agree up to degree `d`, the powers of their tangential derivations
agree up to a shift of the degrees by `d`. -/
private theorem tupleDer_pow_sub_mem_degreeGE {a b : Fin n → Ass K (Fin n)} {d : ℕ}
    (h : a - b ∈ tupleDegGE K n d) (j : ℕ) {f : Ass K (Fin n)} {e : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) e) :
    (tupleDer a ^ j) f - (tupleDer b ^ j) f ∈ degreeGE (gradedPart K (Fin n)) (e + d) := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, sub_self]
    exact Submodule.zero_mem _
  | succ j ih =>
    have e1 : (tupleDer a ^ (j + 1)) f - (tupleDer b ^ (j + 1)) f =
        tupleDer a ((tupleDer a ^ j) f - (tupleDer b ^ j) f) +
          tupleDer (a - b) ((tupleDer b ^ j) f) := by
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, map_sub,
        sub_eq_add_neg a b, tupleDer_add, tupleDer_neg, LinearMap.add_apply, LinearMap.neg_apply]
      abel
    rw [e1]
    refine Submodule.add_mem _ (tupleDer_mem_degreeGE a ih)
      (tupleDer_mem_degreeGE_add (a - b) (mem_tupleDegGE_iff.mp h) ?_)
    exact degreeGE_antitone (Nat.le_add_right e j) (tupleDer_pow_mem_degreeGE b j hf)

variable [CharZero K]

/-- Perturbation of `j`: if `a - b` starts in degree `d ≥ 1`, then
`j(exp a) - j(exp b) = div (a - b)` up to terms of degree `> d`. -/
theorem exists_jac_sub_eq {a b : Fin n → Ass K (Fin n)} (_ha : a ∈ tder K n)
    (_hb : b ∈ tder K n) {d : ℕ} (hd : 1 ≤ d) (h : a - b ∈ tupleDegGE K n d) :
    ∃ R ∈ degreeGE (gradedPart K (Fin n)) (d + 1), jac a - jac b = div (a - b) + tr.mk R := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hD : ∑ k, gen k * partialDeriv k (a k) - ∑ k, gen k * partialDeriv k (b k) =
      ∑ k, gen k * partialDeriv k ((a - b) k) := by
    simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
  have hDd : ∑ k, gen k * partialDeriv k ((a - b) k) ∈
      degreeGE (gradedPart K (Fin n)) (d + 1) :=
    Submodule.sum_mem _ fun k _ => degreeGE_antitone (Nat.le_of_eq (add_comm d 1))
      (Ass.mul_mem_degreeGE (gen_mem_degreeGE_one k)
        (partialDeriv_mem_degreeGE k (mem_tupleDegGE_iff.mp h k)))
  have hDb : ∑ k, gen k * partialDeriv k (b k) ∈ degreeGE (gradedPart K (Fin n)) 1 :=
    Submodule.sum_mem _ fun k _ => mul_mem_degreeGE_left (gen_mem_degreeGE_one k) _
  refine ⟨Ass.sum (fun j => ((j + 1).factorial : K)⁻¹ •
      ((tupleDer a ^ j) (∑ k, gen k * partialDeriv k (a k)) -
        (tupleDer b ^ j) (∑ k, gen k * partialDeriv k (b k)))) -
      ∑ k, gen k * partialDeriv k ((a - b) k), ?_, ?_⟩
  · have h0 := sum_sub_zero_mem_degreeGE (N := d + 1 + 1)
      (s := fun j => ((j + 1).factorial : K)⁻¹ •
        ((tupleDer a ^ j) (∑ k, gen k * partialDeriv k (a k)) -
          (tupleDer b ^ j) (∑ k, gen k * partialDeriv k (b k)))) fun j => ?_
    · rwa [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply, zero_add,
        Nat.factorial_one, Nat.cast_one, inv_one, one_smul, hD] at h0
    · refine Submodule.smul_mem _ _ ?_
      have e1 : (tupleDer a ^ (j + 1)) (∑ k, gen k * partialDeriv k (a k)) -
          (tupleDer b ^ (j + 1)) (∑ k, gen k * partialDeriv k (b k)) =
          (tupleDer a ^ (j + 1)) (∑ k, gen k * partialDeriv k ((a - b) k)) +
            ((tupleDer a ^ (j + 1)) (∑ k, gen k * partialDeriv k (b k)) -
              (tupleDer b ^ (j + 1)) (∑ k, gen k * partialDeriv k (b k))) := by
        rw [← hD, map_sub]
        abel
      rw [e1]
      exact Submodule.add_mem _
        (degreeGE_antitone (by omega) (tupleDer_pow_mem_degreeGE a (j + 1) hDd))
        (degreeGE_antitone (by omega) (tupleDer_pow_sub_mem_degreeGE h (j + 1) hDb))
  · rw [jac, jac, div_apply, ← map_sub, ← map_add, ← map_sub, add_sub_cancel]
    congr 2
    funext j
    rw [Pi.sub_apply, smul_sub]

end Perturbation

/-! ### Invariance -/

variable [CharZero K]

/-- A tangential automorphism fixes the class of a series in one variable. -/
theorem tr.mk_tanExp_evalSeries_gen {a : Fin n → Ass K (Fin n)} (_ha : a ∈ tder K n)
    (p : PowerSeries K) (k : Fin n) :
    tr.mk (tanExp a (evalSeries p (gen k))) = tr.mk (evalSeries p (gen k)) := by
  have hk : coeff [] (gen k : Ass K (Fin n)) = 0 := by
    rw [coeff_gen, if_neg (List.cons_ne_nil k []).symm]
  have h1 : tr.mk (tupleDer a (evalSeries p (gen k))) = 0 := by
    rw [Ass.evalSeries, map_sum_of_mem_degreeGE (fun _ _ hf => tupleDer_mem_degreeGE a hf)
      fun j => Submodule.smul_mem _ _ (pow_mem_degreeGE hk j),
      tr.mk_sum_eq (fun j => tupleDer_mem_degreeGE a
        (Submodule.smul_mem _ _ (pow_mem_degreeGE hk j))) fun j => ?_]
    · rw [map_smul, map_smul, tr.mk_tupleDer_gen_pow, smul_zero]
    · rw [map_smul, map_smul, tr.mk_tupleDer_gen_pow, smul_zero]
  have h2 : tanExp a (evalSeries p (gen k)) =
      Ass.sum fun j => (j.factorial : K)⁻¹ • (tupleDer a ^ j) (evalSeries p (gen k)) := rfl
  rw [h2, tr.mk_sum_eq (smul_tupleDer_pow_mem_degreeGE a (fun j => (j.factorial : K)⁻¹) _)
    fun j => ?_]
  · rw [pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  · rw [map_smul, pow_succ, Module.End.mul_apply, tr.mk_tupleDer_pow_eq_zero a h1, smul_zero]

/-- `j(exp g) = div g` for a special derivation `g` whose divergence lies in the image of `δ`
(Proposition 5.3). -/
theorem jac_eq_div_of_special {g : Fin 2 → Ass K (Fin 2)} (_hg : g ∈ tder K 2)
    (hsp : tupleDer g (gen 0 + gen 1) = 0) {c : K} {d : ℕ}
    (hdiv : div g = tr.mk (c • (gen 0 ^ d + gen 1 ^ d - (gen 0 + gen 1) ^ d))) :
    jac g = div g := by
  have h1 : tr.mk (tupleDer g (∑ k, gen k * partialDeriv k (g k))) = 0 := by
    rw [← tr.map_mk_of_leibniz (tupleDer_mul g), ← div_apply, hdiv,
      tr.map_mk_of_leibniz (tupleDer_mul g), map_smul, map_sub, map_add,
      apply_pow_of_leibniz (tupleDer_mul g) hsp, sub_zero, map_smul, map_add,
      tr.mk_tupleDer_gen_pow, tr.mk_tupleDer_gen_pow, add_zero, smul_zero]
  rw [jac, tr.mk_sum_eq (smul_tupleDer_pow_mem_degreeGE g (fun j => ((j + 1).factorial : K)⁻¹) _)
    fun j => ?_, div_apply]
  · rw [pow_zero, Module.End.one_apply, zero_add, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul]
  · rw [map_smul, pow_succ, Module.End.mul_apply, tr.mk_tupleDer_pow_eq_zero g h1, smul_zero]

end KV
