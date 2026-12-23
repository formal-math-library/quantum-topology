import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Tangential derivations, their divergence and the cocycle `j`: lemmas

* Membership in `KV.tder K n`; a tuple in `KV.tder K n` is determined by its tangential
  derivation (`KV.tupleDer_injOn_tder`), every tangential derivation given by Lie series comes
  from such a tuple, and `KV.tder K 1` is zero.
* The tuple of the commutator of two tangential derivations with tuples in `KV.tder K n` lies
  in `KV.tder K n`.
* `KV.div a` is the class of `∑ k, x_k (∂_k a_k)`, and the divergence is a cocycle
  (`KV.div_bracket`).
* The divergence under the simplicial and coproduct maps (`KV.div_ins`).
* `KV.jac`: it vanishes at zero, equals the divergence when the derivation kills the series
  `∑ k, x_k (∂_k a_k)`, in general starts as `div a + (u · div a) / 2`, and vanishes exactly
  when the divergence does (`KV.jac_eq_zero_iff`).
* The cocycle condition `j(g h) = j(g) + g · j(h)` for `g = exp u`, `h = exp v` with commuting
  tangential derivations (`KV.jac_add_of_commute`), in particular along the one-parameter
  subgroups `s ↦ exp (s u)` (`KV.jac_add_smul`).
-/

open Finset

namespace KV

/-- A Pascal-type identity for sums over antidiagonals. -/
theorem sum_antidiagonal_choose_succ_succ_nsmul {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M)
    (m : ℕ) :
    ∑ p ∈ antidiagonal (m + 1), (m + 2).choose p.1 • F p.1 p.2 =
      F (m + 1) 0 + ∑ p ∈ antidiagonal m, (m + 1).choose p.1 • F (p.1 + 1) p.2 +
        ∑ p ∈ antidiagonal m, (m + 1).choose p.1 • F p.1 (p.2 + 1) := by
  have h1 : ∑ p ∈ antidiagonal (m + 1), (m + 1).choose p.1 • F p.1 p.2 =
      F 0 (m + 1) + ∑ p ∈ antidiagonal m, (m + 1).choose (p.1 + 1) • F (p.1 + 1) p.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp
  have h2 : ∑ p ∈ antidiagonal (m + 1), (m + 1).choose p.1 • F p.1 p.2 =
      F (m + 1) 0 + ∑ p ∈ antidiagonal m, (m + 1).choose p.1 • F p.1 (p.2 + 1) := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.choose_succ_succ' (m + 1), add_smul, Finset.sum_add_distrib, Nat.choose_zero_right,
    one_smul]
  rw [add_comm (∑ p ∈ antidiagonal m, (m + 1).choose p.1 • F (p.1 + 1) p.2), ← add_assoc, ← h1, h2]
  abel

variable {K : Type*} [Field K] {n : ℕ}

/-- For commuting endomorphisms `U`, `V` and vectors `X`, `Y` with `U Y = V X`:
`(U + V) ^ m (X + Y) = U ^ m X + ∑ (m + 1 choose i) U ^ i V ^ j Y`, summed over `i + j = m`. -/
theorem add_pow_apply_add_of_commute {M : Type*} [AddCommGroup M] [Module K M]
    {U V : Module.End K M} (h : Commute U V) {X Y : M} (hXY : U Y = V X) (m : ℕ) :
    ((U + V) ^ m) (X + Y) =
      (U ^ m) X + ∑ p ∈ antidiagonal m, (m + 1).choose p.1 • (U ^ p.1) ((V ^ p.2) Y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hU : ∀ i j, U ((U ^ i) ((V ^ j) Y)) = (U ^ (i + 1)) ((V ^ j) Y) := fun i j => by
      rw [pow_succ', Module.End.mul_apply]
    have hV : ∀ i j, V ((U ^ i) ((V ^ j) Y)) = (U ^ i) ((V ^ (j + 1)) Y) := fun i j => by
      rw [← Module.End.mul_apply V, ← (h.pow_left i).eq, Module.End.mul_apply, pow_succ',
        Module.End.mul_apply]
    have hX : V ((U ^ m) X) = (U ^ (m + 1)) Y := by
      rw [← Module.End.mul_apply V, ← (h.pow_left m).eq, Module.End.mul_apply, ← hXY, pow_succ,
        Module.End.mul_apply]
    have hX' : U ((U ^ m) X) = (U ^ (m + 1)) X := by rw [pow_succ', Module.End.mul_apply]
    rw [pow_succ', Module.End.mul_apply, ih,
      sum_antidiagonal_choose_succ_succ_nsmul (fun i j => (U ^ i) ((V ^ j) Y)) m]
    simp only [map_add, map_sum, map_nsmul, LinearMap.add_apply, hU, hV, hX, hX', pow_zero,
      Module.End.one_apply, smul_add, Finset.sum_add_distrib]
    abel

/-- A tuple lies in `tder` exactly when each member `a_k` is a Lie series in which the
one-letter word `x_k` has coefficient zero. -/
theorem mem_tder_iff {a : Fin n → Ass K (Fin n)} :
    a ∈ tder K n ↔ ∀ k, a k ∈ lie K (Fin n) ∧ Ass.coeff [k] (a k) = 0 := by
  simp only [tder, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.proj_apply,
    Submodule.mem_inf, LinearMap.mem_ker]
  rfl

/-- A tuple in `tder` whose tangential derivation vanishes is zero. -/
theorem eq_zero_of_tupleDer_eq_zero {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (h : tupleDer a = 0) : a = 0 := by
  funext k
  obtain ⟨hl, hc⟩ := mem_tder_iff.mp ha k
  have hk : Ass.gen k * a k = a k * Ass.gen k := by
    have h' := LinearMap.congr_fun h (Ass.gen k)
    rwa [tupleDer_gen, LinearMap.zero_apply, sub_eq_zero] at h'
  apply Ass.ext
  intro w
  rw [Pi.zero_apply, map_zero]
  by_cases hw : ∃ y ∈ w, y ≠ k
  · exact Ass.coeff_eq_zero_of_gen_mul_eq hk hw
  · push Not at hw
    have hw' : w = List.replicate w.length k := List.eq_replicate_iff.mpr ⟨rfl, hw⟩
    rw [hw']
    by_cases h1 : w.length = 1
    · rw [h1]
      exact hc
    · exact coeff_replicate_of_mem_lie hl k h1

/-- Two tuples in `tder` with the same tangential derivation are equal: a tangential derivation
has only one tuple `(a_1, …, a_n)` of Lie series in which `a_k` has no term `x_k`. -/
theorem tupleDer_injOn_tder :
    Set.InjOn (tupleDer : (Fin n → Ass K (Fin n)) → Module.End K (Ass K (Fin n)))
      (tder K n : Set (Fin n → Ass K (Fin n))) := by
  intro a ha b hb h
  have h0 : tupleDer (a - b) = 0 := by
    rw [sub_eq_add_neg, tupleDer_add, ← neg_one_smul K b, tupleDer_smul, h,
      neg_one_smul K (tupleDer b), add_neg_cancel]
  exact sub_eq_zero.mp (eq_zero_of_tupleDer_eq_zero ((tder K n).sub_mem ha hb) h0)

attribute [local instance] LieRing.ofAssociativeRing in
/-- Every tangential derivation given by a tuple of Lie series is given by a tuple in `tder`:
subtract from `a_k` its term `x_k`. -/
theorem exists_mem_tder_tupleDer_eq {a : Fin n → Ass K (Fin n)} (ha : ∀ k, a k ∈ lie K (Fin n)) :
    ∃ b ∈ tder K n, tupleDer b = tupleDer a := by
  classical
  refine ⟨fun k => a k - Ass.coeff [k] (a k) • Ass.gen k, mem_tder_iff.mpr fun k => ⟨?_, ?_⟩, ?_⟩
  · exact (lie K (Fin n)).sub_mem (ha k) ((lie K (Fin n)).smul_mem _ (gen_mem_lie k))
  · rw [map_sub, map_smul, Ass.coeff_gen, if_pos rfl, smul_eq_mul, mul_one, sub_self]
  · rw [tupleDer, tupleDer]
    congr 1
    funext k
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    abel

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tuple of the commutator of two tangential derivations with tuples `a`, `b` in `tder`,
with `k`-th member `u(b_k) - v(a_k) + [a_k, b_k]`, lies in `tder`: it consists of Lie series
that start in degree two. -/
theorem bracket_mem_tder {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n) (hb : b ∈ tder K n) :
    (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) ∈ tder K n := by
  have hla : ∀ k, a k ∈ lie K (Fin n) := fun k => (mem_tder_iff.mp ha k).1
  have hlb : ∀ k, b k ∈ lie K (Fin n) := fun k => (mem_tder_iff.mp hb k).1
  have hda : ∀ k, a k ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1 :=
    fun k => lie_le_degreeGE_one (hla k)
  have hdb : ∀ k, b k ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1 :=
    fun k => lie_le_degreeGE_one (hlb k)
  refine mem_tder_iff.mpr fun k => ⟨?_, ?_⟩
  · exact (lie K (Fin n)).add_mem
      ((lie K (Fin n)).sub_mem (tupleDer_mem_lie hla (hlb k)) (tupleDer_mem_lie hlb (hla k)))
      (mul_sub_mul_mem_lie (hla k) (hlb k))
  · have h1 : tupleDer a (b k) ∈
        GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (1 + 1) :=
      tupleDer_mem_degreeGE_add a hda (hdb k)
    have h2 : tupleDer b (a k) ∈
        GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (1 + 1) :=
      tupleDer_mem_degreeGE_add b hdb (hda k)
    have h3 : a k * b k ∈
        GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (1 + 1) :=
      Ass.mul_mem_degreeGE (hda k) (hdb k)
    have h4 : b k * a k ∈
        GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (1 + 1) :=
      Ass.mul_mem_degreeGE (hdb k) (hda k)
    have h5 := Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) (Submodule.sub_mem _ h3 h4)
    exact Ass.mem_degreeGE_iff_coeff.mp h5 [k] (by simp)

/-- In one variable there is no tangential derivation but zero. -/
theorem tder_one_eq_bot : tder K 1 = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  funext k
  obtain ⟨hl, hc⟩ := mem_tder_iff.mp ha k
  apply Ass.ext
  intro w
  rw [Pi.zero_apply, map_zero]
  have hw' : w = List.replicate w.length k :=
    List.eq_replicate_iff.mpr ⟨rfl, fun y _ => Subsingleton.elim y k⟩
  rw [hw']
  by_cases h1 : w.length = 1
  · rw [h1]
    exact hc
  · exact coeff_replicate_of_mem_lie hl k h1

/-- The divergence of a tuple is the class in `tr` of the series `∑ k, x_k (∂_k a_k)`. -/
theorem div_apply (a : Fin n → Ass K (Fin n)) :
    div a = tr.mk (∑ k, Ass.gen k * Ass.partialDeriv k (a k)) := by
  simp [div]

/-- The divergence is a cocycle: for tuples `a`, `b` of series without constant terms, with
tangential derivations `u`, `v`, the divergence of the tuple of the commutator `[u, v]` is
`u · div v - v · div u`, a derivation acting on the class of a series through the series. -/
theorem div_bracket {a b : Fin n → Ass K (Fin n)} (ha : ∀ k, Ass.coeff [] (a k) = 0)
    (hb : ∀ k, Ass.coeff [] (b k) = 0) :
    div (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) =
      tr.mk (tupleDer a (∑ k, Ass.gen k * Ass.partialDeriv k (b k))) -
        tr.mk (tupleDer b (∑ k, Ass.gen k * Ass.partialDeriv k (a k))) := by
  have c1 : ∀ k, tr.mk (a k * Ass.gen k * Ass.partialDeriv k (b k)) =
      tr.mk (Ass.gen k * Ass.partialDeriv k (b k) * a k) := fun k => by
    rw [mul_assoc, tr.mk_mul_comm]
  have c2 : ∀ k, tr.mk (b k * Ass.gen k * Ass.partialDeriv k (a k)) =
      tr.mk (Ass.gen k * Ass.partialDeriv k (a k) * b k) := fun k => by
    rw [mul_assoc, tr.mk_mul_comm]
  have c3 : ∑ k, ∑ i, tr.mk (Ass.gen k * Ass.partialDeriv i (b k) * Ass.gen i *
        Ass.partialDeriv k (a i)) =
      ∑ k, ∑ j, tr.mk (Ass.gen k * Ass.partialDeriv j (a k) * Ass.gen j *
        Ass.partialDeriv k (b j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc (Ass.gen k * Ass.partialDeriv i (b k)), tr.mk_mul_comm]
    simp only [mul_assoc]
  rw [div_apply]
  simp only [map_add, map_sub, partialDeriv_tupleDer ha (hb _), partialDeriv_tupleDer hb (ha _),
    Ass.partialDeriv_mul, ha, hb, zero_smul, add_zero, map_sum, tupleDer_mul, tupleDer_gen,
    mul_add, mul_sub, sub_mul, Finset.mul_sum, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, c1, c2, c3]
  abel

/-- The operators `∂_i` after a substitution that replaces every letter by a sum of letters:
`∂_i (f(σ)) = ∑ l, (∂_l f)(σ)` over the letters `l` whose sum contains the letter `i`. -/
theorem Ass.partialDeriv_subst_sum_gen {m n : ℕ} (I : Fin m → Finset (Fin n)) (f : Ass K (Fin m))
    (i : Fin n) :
    Ass.partialDeriv i (Ass.subst (fun l => ∑ i' ∈ I l, Ass.gen i') f) =
      ∑ l ∈ univ.filter (fun l => i ∈ I l),
        Ass.subst (fun l => ∑ i' ∈ I l, (Ass.gen i' : Ass K (Fin n))) (Ass.partialDeriv l f) := by
  have h0 : ∀ l, Ass.coeff [] (∑ i' ∈ I l, (Ass.gen i' : Ass K (Fin n))) = 0 := by
    intro l
    rw [map_sum]
    exact Finset.sum_eq_zero fun i' _ => by rw [Ass.coeff_gen, if_neg (by simp)]
  conv_lhs => rw [Ass.eq_algebraMap_add_sum_partialDeriv f]
  rw [map_add, map_add, Ass.subst_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul,
    Ass.partialDeriv_one, smul_zero, zero_add, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Ass.subst_mul, Ass.subst_gen_of_coeff_nil
    (b := fun l => ∑ i' ∈ I l, (Ass.gen i' : Ass K (Fin n))) (x := l) (h0 l), Finset.mul_sum,
    map_sum]
  simp_rw [Ass.partialDeriv_mul_gen]
  rw [Finset.sum_ite_eq' (I l) i]

/-- A substitution of series acts on `tr`. -/
theorem tr.exists_subst_lift {X Y : Type*} (b : X → Ass K Y) :
    ∃ S : tr K X →ₗ[K] tr K Y, ∀ f, S (tr.mk f) = tr.mk (Ass.subst b f) := by
  refine tr.exists_lift (tr.mk ∘ₗ Ass.subst b) ?_ fun f g => ?_
  · rw [LinearMap.comp_apply, Ass.subst_one, tr.mk_one]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Ass.subst_mul, Ass.subst_mul,
      tr.mk_mul_comm]

/-- The divergence under the simplicial and coproduct maps, and under permutations: if the new
variable `x_i` is sent to the old one `x_(s i)`, then `div (ins s a)` is `div a` with every old
variable replaced by the sum of the new variables that are sent to it. -/
theorem div_ins {m n : ℕ} (s : Fin n → Option (Fin m)) (a : Fin m → Ass K (Fin m))
    {S : tr K (Fin m) →ₗ[K] tr K (Fin n)}
    (hS : ∀ f, S (tr.mk f) = tr.mk (Ass.subst
      (fun l => ∑ i ∈ univ.filter fun i => s i = some l, (Ass.gen i : Ass K (Fin n))) f)) :
    div (ins s a) = S (div a) := by
  rw [div_apply, div_apply, hS]
  congr 1
  rw [map_sum]
  have h1 : ∀ i : Fin n, Ass.gen i * Ass.partialDeriv i (ins s a i) =
      ∑ j, if s i = some j then Ass.gen i * Ass.subst
        (fun l => ∑ i ∈ univ.filter fun i => s i = some l, (Ass.gen i : Ass K (Fin n)))
        (Ass.partialDeriv j (a j)) else 0 := by
    intro i
    unfold ins
    rcases hsi : s i with _ | j
    · simp
    · simp only [Option.elim_some, Option.some.injEq]
      rw [Ass.partialDeriv_subst_sum_gen, Finset.sum_ite_eq, if_pos (mem_univ _)]
      have hf : (univ.filter fun l => i ∈ univ.filter fun i => s i = some l) = {j} := by
        ext l
        simp [hsi, eq_comm]
      rw [hf, Finset.sum_singleton]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Ass.subst_mul, Ass.subst_gen_of_coeff_nil (b := fun l =>
    ∑ i ∈ univ.filter fun i => s i = some l, (Ass.gen i : Ass K (Fin n))) (x := j)
    (by rw [map_sum]; exact Finset.sum_eq_zero fun i' _ => by rw [Ass.coeff_gen, if_neg (by simp)]),
    Finset.sum_mul, Finset.sum_filter]

/-- For tuples `a`, `b` in `tder` whose tangential derivations `u`, `v` commute, the classes of
`u (∑ k, x_k (∂_k b_k))` and of `v (∑ k, x_k (∂_k a_k))` agree: `u · div v = v · div u`. -/
theorem tr.mk_tupleDer_eq_of_commute {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (hb : b ∈ tder K n) (h : Commute (tupleDer a) (tupleDer b)) :
    tr.mk (tupleDer a (∑ k, Ass.gen k * Ass.partialDeriv k (b k))) =
      tr.mk (tupleDer b (∑ k, Ass.gen k * Ass.partialDeriv k (a k))) := by
  have hc : (fun k => tupleDer a (b k) - tupleDer b (a k) + (a k * b k - b k * a k)) = 0 := by
    apply eq_zero_of_tupleDer_eq_zero (bracket_mem_tder ha hb)
    rw [← tupleDer_mul_sub_mul, h.eq]
    exact sub_self (tupleDer b * tupleDer a)
  have hd := div_bracket (a := a) (b := b)
    (fun k => coeff_nil_of_mem_lie (mem_tder_iff.mp ha k).1)
    (fun k => coeff_nil_of_mem_lie (mem_tder_iff.mp hb k).1)
  rw [hc, map_zero] at hd
  exact sub_eq_zero.mp hd.symm

section

variable [CharZero K]

/-- The cocycle `j` vanishes at the exponential of the zero derivation. -/
theorem jac_zero : jac (0 : Fin n → Ass K (Fin n)) = 0 := by
  have h : (fun m : ℕ => ((m + 1).factorial : K)⁻¹ •
      (tupleDer (0 : Fin n → Ass K (Fin n)) ^ m)
        (∑ k, Ass.gen k * Ass.partialDeriv k ((0 : Fin n → Ass K (Fin n)) k))) = 0 := by
    funext m
    simp
  rw [jac, h, map_zero, map_zero]

/-- If the tangential derivation of a tuple `a` kills the series `∑ k, x_k (∂_k a_k)`, then
`j(exp u) = div u`. -/
theorem jac_eq_div_of_tupleDer_eq_zero {a : Fin n → Ass K (Fin n)}
    (h : tupleDer a (∑ k, Ass.gen k * Ass.partialDeriv k (a k)) = 0) : jac a = div a := by
  rw [jac, div_apply]
  congr 1
  apply Ass.ext_component
  intro e
  rw [Ass.component_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [pow_succ, Module.End.mul_apply, h, map_zero, smul_zero, map_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos e)) h0

/-- The first terms of `j(exp u) = div u + (u · div u) / 2 + ⋯` for a tuple `a` that starts in
degree `e ≥ 1`: if `∑ k, x_k (∂_k a_k)` starts in degree `d`, the rest is the class of a series
that starts in degree `d + 2 e`. -/
theorem exists_jac_eq {a : Fin n → Ass K (Fin n)} {e d : ℕ} (he : 1 ≤ e)
    (ha : ∀ k, a k ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) e)
    (hS : ∑ k, Ass.gen k * Ass.partialDeriv k (a k) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) d) :
    ∃ R ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (d + 2 * e),
      jac a = div a +
        (2 : K)⁻¹ • tr.mk (tupleDer a (∑ k, Ass.gen k * Ass.partialDeriv k (a k))) + tr.mk R := by
  obtain ⟨R, hR, h⟩ := exists_sum_smul_tupleDer_pow_eq a he ha hS
    fun m => ((m + 1).factorial : K)⁻¹
  refine ⟨R, hR, ?_⟩
  rw [jac, h, div_apply, map_add, map_add, map_smul, map_smul]
  norm_num

/-- For a tuple `a` of series without constant terms, `j(exp u)` vanishes exactly when the
divergence of `u` does. -/
theorem jac_eq_zero_iff {a : Fin n → Ass K (Fin n)} (ha : ∀ k, Ass.coeff [] (a k) = 0) :
    jac a = 0 ↔ div a = 0 := by
  classical
  have ha' : ∀ k, a k ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1 :=
    fun k => Ass.mem_degreeGE_one_iff.mpr (ha k)
  have hS : ∑ k, Ass.gen k * Ass.partialDeriv k (a k) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 1 :=
    Submodule.sum_mem _ fun k _ => Ass.mul_mem_degreeGE_left (Ass.gen_mem_degreeGE_one k) _
  rw [jac, div_apply]
  generalize (∑ k, Ass.gen k * Ass.partialDeriv k (a k)) = S at hS ⊢
  obtain ⟨U, hU⟩ := tr.exists_tupleDer_lift a
  have hUm : ∀ (m : ℕ) (f : Ass K (Fin n)), tr.mk ((tupleDer a ^ m) f) = (U ^ m) (tr.mk f) := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← hU, ih]
  have hs : ∀ m, ((m + 1).factorial : K)⁻¹ • (tupleDer a ^ m) S ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) (1 + m * 1) := fun m =>
    Submodule.smul_mem _ _ (tupleDer_pow_mem_degreeGE_mul a ha' m hS)
  have hR := Ass.sum_sub_partial_mem_degreeGE_add (le_refl 1) hs
  constructor
  · intro hJ
    apply tr.mk_eq_zero_of_forall_exists_mem_degreeGE
    intro N
    induction N with
    | zero => exact ⟨_, Ass.degreeGE_antitone (Nat.zero_le 1) hS, rfl⟩
    | succ N ih =>
      obtain ⟨g, hg, hSg⟩ := ih
      refine ⟨-(∑ m ∈ range N, ((m + 1 + 1).factorial : K)⁻¹ • (tupleDer a ^ (m + 1)) g) -
        (Ass.sum (fun m => ((m + 1).factorial : K)⁻¹ • (tupleDer a ^ m) S) -
          ∑ m ∈ range (N + 1), ((m + 1).factorial : K)⁻¹ • (tupleDer a ^ m) S), ?_, ?_⟩
      · refine Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun m _ =>
          Submodule.smul_mem _ _ ?_)) (Ass.degreeGE_antitone (by omega) (hR (N + 1)))
        have h1 := tupleDer_pow_mem_degreeGE_mul a ha' (m + 1) hg
        exact Ass.degreeGE_antitone (by omega) h1
      · rw [map_sub, map_neg, map_sub, hJ, zero_sub, sub_neg_eq_add, Finset.sum_range_succ',
          map_add, map_sum, map_sum]
        simp only [map_smul, hUm, hSg]
        simp
  · intro hD
    apply tr.mk_eq_zero_of_forall_exists_mem_degreeGE
    intro N
    refine ⟨_, Ass.degreeGE_antitone (by omega) (hR N), ?_⟩
    rw [map_sub, map_sum]
    simp only [map_smul, hUm, hD, map_zero, smul_zero, Finset.sum_const_zero, sub_zero]

/-- A tangential automorphism `exp u` acts on `tr`: there is a linear endomorphism of `tr` that
sends the class of a series `f` to the class of `exp u (f)`. -/
theorem tr.exists_tanExp_lift (a : Fin n → Ass K (Fin n)) :
    ∃ E : tr K (Fin n) →ₗ[K] tr K (Fin n), ∀ f, E (tr.mk f) = tr.mk (tanExp a f) := by
  refine tr.exists_lift (tr.mk ∘ₗ tanExp a) ?_ fun f g => ?_
  · rw [LinearMap.comp_apply, tanExp_apply_one, tr.mk_one]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, tanExp_mul, tanExp_mul, tr.mk_mul_comm]

/-- The cocycle condition `j(g h) = j(g) + g · j(h)` for `g = exp u`, `h = exp v` with commuting
tangential derivations `u`, `v`, so that `g h = exp (u + v)`, under the hypothesis
`u · div v = v · div u`; the automorphism `exp u` acts on `tr` through `E`. -/
theorem jac_add_of_commute_of_eq {a b : Fin n → Ass K (Fin n)}
    (hc : Commute (tupleDer a) (tupleDer b))
    (hrel : tr.mk (tupleDer a (∑ k, Ass.gen k * Ass.partialDeriv k (b k))) =
      tr.mk (tupleDer b (∑ k, Ass.gen k * Ass.partialDeriv k (a k))))
    {E : tr K (Fin n) →ₗ[K] tr K (Fin n)} (hE : ∀ f, E (tr.mk f) = tr.mk (tanExp a f)) :
    jac (a + b) = jac a + E (jac b) := by
  classical
  set x := ∑ k, Ass.gen k * Ass.partialDeriv k (a k) with hx
  set y := ∑ k, Ass.gen k * Ass.partialDeriv k (b k) with hy
  have hxy : ∑ k, Ass.gen k * Ass.partialDeriv k ((a + b) k) = x + y := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  obtain ⟨U, hU⟩ := tr.exists_tupleDer_lift a
  obtain ⟨V, hV⟩ := tr.exists_tupleDer_lift b
  have hUV : Commute U V := by
    refine LinearMap.ext fun t => ?_
    obtain ⟨f, rfl⟩ := tr.mk_surjective t
    rw [Module.End.mul_apply, Module.End.mul_apply, hV, hU, hU, hV,
      ← Module.End.mul_apply (tupleDer a), hc.eq, Module.End.mul_apply]
  have hXY : U (tr.mk y) = V (tr.mk x) := by rw [hU, hV, hrel]
  have hUm : ∀ (m : ℕ) (f : Ass K (Fin n)), tr.mk ((tupleDer a ^ m) f) = (U ^ m) (tr.mk f) := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← hU, ih]
  have hVm : ∀ (m : ℕ) (f : Ass K (Fin n)), tr.mk ((tupleDer b ^ m) f) = (V ^ m) (tr.mk f) := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← hV, ih]
  have hWm : ∀ (m : ℕ) (f : Ass K (Fin n)),
      tr.mk (((tupleDer a + tupleDer b) ^ m) f) = ((U + V) ^ m) (tr.mk f) := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih,
        LinearMap.add_apply, LinearMap.add_apply, map_add, hU, hV]
  let c : ℕ → K := fun m => ((m + 1).factorial : K)⁻¹
  let sL : ℕ → Ass K (Fin n) := fun m => c m • ((tupleDer a + tupleDer b) ^ m) (x + y)
  let sR : ℕ → Ass K (Fin n) := fun m => c m • (tupleDer a ^ m) x
  let sB : ℕ → Ass K (Fin n) := fun m => c m • (tupleDer b ^ m) y
  let F : ℕ → ℕ → Ass K (Fin n) := fun i j =>
    ((i.factorial : K)⁻¹ * c j) • (tupleDer a ^ i) ((tupleDer b ^ j) y)
  have hjab : jac (a + b) = tr.mk (Ass.sum sL) := by
    rw [jac, hxy, tupleDer_add]
  have hja : jac a = tr.mk (Ass.sum sR) := rfl
  have hjb : jac b = tr.mk (Ass.sum sB) := rfl
  have key : ∀ k, tr.mk (sL k) = tr.mk (sR k) + tr.mk (∑ m ∈ range (k + 1), F m (k - m)) := by
    intro k
    have e1 : tr.mk (sL k) = c k • ((U + V) ^ k) (tr.mk x + tr.mk y) := by
      change tr.mk (c k • ((tupleDer a + tupleDer b) ^ k) (x + y)) = _
      rw [map_smul, hWm, map_add tr.mk x y]
    have e2 : tr.mk (sR k) = c k • (U ^ k) (tr.mk x) := by
      change tr.mk (c k • (tupleDer a ^ k) x) = _
      rw [map_smul, hUm]
    have e3 : tr.mk (∑ m ∈ range (k + 1), F m (k - m)) =
        ∑ m ∈ range (k + 1), ((m.factorial : K)⁻¹ * c (k - m)) •
          (U ^ m) ((V ^ (k - m)) (tr.mk y)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change tr.mk (((m.factorial : K)⁻¹ * c (k - m)) •
        (tupleDer a ^ m) ((tupleDer b ^ (k - m)) y)) = _
      rw [map_smul, hUm, hVm]
    rw [e1, e2, e3, add_pow_apply_add_of_commute hUV hXY k, smul_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (k + 1).choose i • (U ^ i) ((V ^ j) (tr.mk y))) k, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_factorial_mul_choose_cast (show i ≤ k + 1 by omega), show k + 1 - i = k - i + 1 by omega]
  rw [hjab, hja, hjb, hE, ← map_add, ← sub_eq_zero, ← map_sub]
  apply tr.mk_eq_zero_of_forall_exists_mem_degreeGE
  intro N
  have h0 : ∀ f : Ass K (Fin n),
      f ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) 0 := fun f => by
    rw [Ass.mem_degreeGE_iff]; intro d hd; omega
  have hsL : ∀ m, sL m ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) m := by
    intro m
    have h := tupleDer_pow_mem_degreeGE (a + b) m (h0 (x + y))
    rw [zero_add, tupleDer_add] at h
    exact Submodule.smul_mem _ _ h
  have hsR : ∀ m, sR m ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) m := by
    intro m
    have h := tupleDer_pow_mem_degreeGE a m (h0 x)
    rw [zero_add] at h
    exact Submodule.smul_mem _ _ h
  have hsB : ∀ m, sB m ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) m := by
    intro m
    have h := tupleDer_pow_mem_degreeGE b m (h0 y)
    rw [zero_add] at h
    exact Submodule.smul_mem _ _ h
  have h1 := Ass.sum_sub_partial_mem_degreeGE hsL N
  have h2 := Ass.sum_sub_partial_mem_degreeGE hsR N
  have h3 : tanExp a (Ass.sum sB) - ∑ i ∈ range N, ∑ j ∈ range N, F i j ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) N := by
    have e : tanExp a (Ass.sum sB) - ∑ i ∈ range N, ∑ j ∈ range N, F i j =
        (tanExp a (Ass.sum sB) -
          ∑ i ∈ range N, (i.factorial : K)⁻¹ • (tupleDer a ^ i) (Ass.sum sB)) +
        ∑ i ∈ range N, (i.factorial : K)⁻¹ • (tupleDer a ^ i)
          (Ass.sum sB - ∑ j ∈ range N, sB j) := by
      simp only [F, sB, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
        Finset.smul_sum, smul_smul]
      abel
    rw [e]
    refine Submodule.add_mem _ (tanExp_sub_sum_mem_degreeGE a _ N)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    exact Ass.degreeGE_antitone (Nat.le_add_right N i)
      (tupleDer_pow_mem_degreeGE a i (Ass.sum_sub_partial_mem_degreeGE hsB N))
  have hF : ∀ i j, N ≤ i + j →
      F i j ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) N := by
    intro i j hij
    refine Submodule.smul_mem _ _ (Ass.degreeGE_antitone hij ?_)
    have h := tupleDer_pow_mem_degreeGE a i (tupleDer_pow_mem_degreeGE b j (h0 y))
    rwa [zero_add, add_comm] at h
  have h4 := sum_range_sum_range_sub_sum_diag_mem
    (GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin n)) N) F N hF
  refine ⟨(Ass.sum sL - ∑ m ∈ range N, sL m) - (Ass.sum sR - ∑ m ∈ range N, sR m) -
    (tanExp a (Ass.sum sB) - ∑ i ∈ range N, ∑ j ∈ range N, F i j) -
    (∑ i ∈ range N, ∑ j ∈ range N, F i j - ∑ k ∈ range N, ∑ m ∈ range (k + 1), F m (k - m)),
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3) h4, ?_⟩
  have hsum : tr.mk (∑ m ∈ range N, sL m) = tr.mk (∑ m ∈ range N, sR m) +
      tr.mk (∑ k ∈ range N, ∑ m ∈ range (k + 1), F m (k - m)) := by
    rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => key k
  simp only [map_sub, map_add]
  rw [hsum]
  abel

/-- The cocycle condition `j(g h) = j(g) + g · j(h)` on commuting elements: for tuples `a`, `b`
in `tder` whose tangential derivations `u`, `v` commute, `j(exp (u + v))` is
`j(exp u) + exp u · j(exp v)`; the automorphism `exp u` acts on `tr` through `E`. -/
theorem jac_add_of_commute {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n) (hb : b ∈ tder K n)
    (hc : Commute (tupleDer a) (tupleDer b)) {E : tr K (Fin n) →ₗ[K] tr K (Fin n)}
    (hE : ∀ f, E (tr.mk f) = tr.mk (tanExp a f)) : jac (a + b) = jac a + E (jac b) :=
  jac_add_of_commute_of_eq hc (tr.mk_tupleDer_eq_of_commute ha hb hc) hE

/-- The cocycle condition along a one-parameter subgroup: for every tuple `a` with derivation
`u`, `j(exp ((s + t) u)) = j(exp (s u)) + exp (s u) · j(exp (t u))`. -/
theorem jac_add_smul (a : Fin n → Ass K (Fin n)) (s t : K)
    {E : tr K (Fin n) →ₗ[K] tr K (Fin n)} (hE : ∀ f, E (tr.mk f) = tr.mk (tanExp (s • a) f)) :
    jac ((s + t) • a) = jac (s • a) + E (jac (t • a)) := by
  rw [add_smul]
  refine jac_add_of_commute_of_eq ?_ ?_ hE
  · rw [tupleDer_smul, tupleDer_smul]
    exact ((Commute.refl (tupleDer a)).smul_left s).smul_right t
  · simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← Finset.smul_sum, tupleDer_smul,
      LinearMap.smul_apply, smul_smul, mul_comm]

end

end KV
