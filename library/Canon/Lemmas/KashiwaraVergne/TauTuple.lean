import Canon.Lemmas.KashiwaraVergne.PentagonTuple
import Canon.Lemmas.KashiwaraVergne.StrandSum
import Canon.Lemmas.KashiwaraVergne.Subst

/-!
# The tuple of `τ(F)`

For a tangential automorphism `F = exp u` of the free Lie algebra in two variables, Alekseev and
Torossian put `τ(F) = R F^{2,1} e^{-t/2}` with `R = exp r`, `r = (y, 0)` and `t = (y, x)`. This
file gives the tuple in `tder_2` of `τ(F)`:

* `KV.tauTuple u`: the Campbell–Hausdorff series of the tuples `r`, `u^{2,1}` and `-t / 2`;
* `KV.tanExp_ins_swap`: the tangential automorphism of `u^{2,1}` is the conjugate of `exp u` by
  the exchange of the two variables;
* `KV.tanExp_tauTuple`: its tangential automorphism is `KV.tau (KV.tanExp u)`;
* `KV.tauTuple_sub_mem_tupleDegGE`: its part of degree one is `r / 2` when that of `u` is;
* `KV.tanExp_ins_tauTuple`: its images under the coface maps.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K]

/-- The tuple in `tder_2` of `τ(F) = R F^{2,1} e^{-t/2}` for `F = exp u`. -/
noncomputable def tauTuple (u : Fin 2 → Ass K (Fin 2)) : Fin 2 → Ass K (Fin 2) :=
  bch (bch (rTuple K) (ins ![some 1, some 0] u)) (-(1 / 2 : K) • tTuple K)

/-- The tuple of `τ(F)` lies in `tder_2`. -/
theorem tauTuple_mem_tder {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
    tauTuple u ∈ tder K 2 :=
  bch_mem_tder (bch_mem_tder rTuple_mem_tder (ins_mem_tder _ hu))
    (Submodule.smul_mem _ _ tTuple_mem_tder)

omit [CharZero K] in
/-- Exchanging the two variables twice is the identity. -/
theorem subst_swap_subst_swap (f : Ass K (Fin 2)) :
    subst ![gen 1, gen 0] (subst ![gen 1, gen 0] f) = f := by
  have h : (fun x => subst ![gen 1, gen 0] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x)) =
      (gen : Fin 2 → Ass K (Fin 2)) := by
    funext x
    fin_cases x <;> simp [subst_gen_of_coeff_nil, coeff_gen]
  rw [subst_subst _ _ (fun x => by fin_cases x <;> simp [coeff_gen]), h, subst_gen_self]

omit [CharZero K] in
/-- The tangential automorphism of `u^{2,1}` is `F^{2,1}`, the conjugate of `F = exp u` by the
exchange of the two variables. -/
theorem tanExp_ins_swap (u : Fin 2 → Ass K (Fin 2)) :
    tanExp (ins ![some 1, some 0] u) =
      subst ![gen 1, gen 0] * tanExp u * subst ![gen 1, gen 0] := by
  refine LinearMap.ext fun f => ?_
  have h := tanExp_ins_subst ![some 1, some 0] u (subst ![gen 1, gen 0] f)
  rw [strandSum_one_zero, subst_swap_subst_swap] at h
  rw [h]
  rfl

/-- `τ(F)` is the tangential automorphism of its tuple. -/
theorem tanExp_tauTuple {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
    tanExp (tauTuple u) = tau (tanExp u) := by
  have hr := tder_le_tupleDegGE_one (K := K) 2 rTuple_mem_tder
  have hu' := tder_le_tupleDegGE_one (K := K) 2 (ins_mem_tder ![some 1, some 0] hu)
  have ht : -(1 / 2 : K) • tTuple K ∈ tupleDegGE K 2 1 :=
    Submodule.smul_mem _ _ (tder_le_tupleDegGE_one (K := K) 2 tTuple_mem_tder)
  rw [tauTuple, tanExp_bch (tder_le_tupleDegGE_one (K := K) 2
    (bch_mem_tder rTuple_mem_tder (ins_mem_tder _ hu))) ht, tanExp_bch hr hu', tanExp_ins_swap]
  rfl

/-- The image of `τ(F)` under a map `ins s`: the product `R^s (F^{2,1})^s (e^{-t/2})^s`. -/
theorem tanExp_ins_tauTuple {n : ℕ} (s : Fin n → Option (Fin 2)) {u : Fin 2 → Ass K (Fin 2)}
    (hu : u ∈ tder K 2) :
    tanExp (ins s (tauTuple u)) =
      tanExp (ins s (rTuple K)) * tanExp (ins (fun i => (s i).bind ![some 1, some 0]) u) *
        tanExp (-(1 / 2 : K) • ins s (tTuple K)) := by
  have hr := tder_le_tupleDegGE_one (K := K) n (ins_mem_tder s rTuple_mem_tder)
  have hu1 := ins_mem_tder s (ins_mem_tder ![some 1, some 0] hu)
  have hu' := tder_le_tupleDegGE_one (K := K) n hu1
  have ht : ins s (-(1 / 2 : K) • tTuple K) ∈ tupleDegGE K n 1 :=
    tder_le_tupleDegGE_one (K := K) n
      (ins_mem_tder s (Submodule.smul_mem _ _ tTuple_mem_tder))
  rw [tauTuple, ins_bch, ins_bch, tanExp_bch (tder_le_tupleDegGE_one (K := K) n
    (bch_mem_tder (ins_mem_tder s rTuple_mem_tder) hu1)) ht, tanExp_bch hr hu', ins_ins, ins_smul]

/-- The Campbell–Hausdorff series of two tuples that start in degree one is their sum up to
degree two. -/
private theorem bch_sub_add_mem {n : ℕ} {a b : Fin n → Ass K (Fin n)}
    (ha : a ∈ tupleDegGE K n 1) (hb : b ∈ tupleDegGE K n 1) :
    bch a b - (a + b) ∈ tupleDegGE K n 2 := by
  have h3 := tupleDegGE_antitone (K := K) n (show 2 ≤ 3 by norm_num)
    (bch_sub_mem_tupleDegGE ha hb)
  have h2 := Submodule.smul_mem _ (2 : K)⁻¹ (tbr_mem_tupleDegGE ha hb)
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h2
  have e : bch a b - (a + b) =
      bch a b - (a + b + (2 : K)⁻¹ • tbr a b) + (2 : K)⁻¹ • tbr a b := by
    abel
  rw [e]
  exact Submodule.add_mem _ h3 h2

/-- If `u = r / 2` in degree one, so is the tuple of `τ(F)`. -/
theorem tauTuple_sub_mem_tupleDegGE {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2) :
    tauTuple u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2 := by
  have hr := tder_le_tupleDegGE_one (K := K) 2 rTuple_mem_tder
  have hu21 := ins_mem_tder (![some 1, some 0] : Fin 2 → Option (Fin 2)) hu
  have hu' := tder_le_tupleDegGE_one (K := K) 2 hu21
  have ht : -(1 / 2 : K) • tTuple K ∈ tupleDegGE K 2 1 :=
    Submodule.smul_mem _ _ (tder_le_tupleDegGE_one (K := K) 2 tTuple_mem_tder)
  have hb := tder_le_tupleDegGE_one (K := K) 2 (bch_mem_tder rTuple_mem_tder hu21)
  have e1 := bch_sub_add_mem hb ht
  have e2 := bch_sub_add_mem hr hu'
  have e3 := ins_mem_tupleDegGE (![some 1, some 0] : Fin 2 → Option (Fin 2)) h1
  rw [ins_sub, ins_smul] at e3
  have hins : ins (![some 1, some 0] : Fin 2 → Option (Fin 2)) (rTuple K) = ![0, gen 0] := by
    funext i
    fin_cases i
    · simp [ins, rTuple]
    · simp [ins, rTuple, Finset.sum_filter, Fin.sum_univ_two, subst_gen_of_coeff_nil, coeff_gen]
  have e4 : rTuple K + (2 : K)⁻¹ • (![0, gen 0] : Fin 2 → Ass K (Fin 2)) +
      -(1 / 2 : K) • tTuple K - (2 : K)⁻¹ • rTuple K = 0 := by
    funext i
    fin_cases i
    · simp [rTuple, tTuple]
      module
    · simp [rTuple, tTuple]
  have e : tauTuple u - (2 : K)⁻¹ • rTuple K =
      (bch (bch (rTuple K) (ins ![some 1, some 0] u)) (-(1 / 2 : K) • tTuple K) -
        (bch (rTuple K) (ins ![some 1, some 0] u) + -(1 / 2 : K) • tTuple K)) +
      (bch (rTuple K) (ins ![some 1, some 0] u) - (rTuple K + ins ![some 1, some 0] u)) +
      (ins ![some 1, some 0] u - (2 : K)⁻¹ • ins ![some 1, some 0] (rTuple K)) +
      (rTuple K + (2 : K)⁻¹ • ins ![some 1, some 0] (rTuple K) +
        -(1 / 2 : K) • tTuple K - (2 : K)⁻¹ • rTuple K) := by
    rw [tauTuple]
    abel
  rw [e, hins, e4, add_zero]
  rw [hins] at e3
  exact Submodule.add_mem _ (Submodule.add_mem _ e1 e2) e3

end KV
