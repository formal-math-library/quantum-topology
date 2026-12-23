import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# Commuting tangential derivations

Criteria for two tangential derivations of the algebra of noncommutative formal series to
commute (Alekseev–Torossian, §3.2, Proposition 3.4 and the proof of Proposition 8.8):

* `KV.commute_tupleDer_ins_of_disjoint`: derivations that live on disjoint sets of strands commute;
* `KV.commute_tupleDer_ins_of_special`: a derivation on a block of strands that kills the sum of
  the variables of the block commutes with every derivation that sees the block as one strand;
* `KV.commute_tupleDer_r_coproduct_ins`: the derivation of `r^{12,3}` commutes with that of
  `g^{1,2}`;
* `KV.commute_tupleDer_infBraid_sum`: the derivation of `t^{1,2} + t^{1,3} + t^{2,3}` is the inner
  derivation of `x + y + z` and commutes with the derivations that kill `x + y + z`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-! ### Derivations and substitution -/

/-- A derivation of series that sends each series `b x` to its commutator with `H` sends every
series obtained by substituting the `b x` for the variables to its commutator with `H`. -/
private theorem apply_subst_of_leibniz {X Y : Type*} {D : Module.End K (Ass K Y)}
    (hdeg : ∀ n, ∀ f ∈ degreeGE (gradedPart K Y) n, D f ∈ degreeGE (gradedPart K Y) n)
    (hL : ∀ f g, D (f * g) = f * D g + D f * g) (b : X → Ass K Y) (H : Ass K Y)
    (hb : ∀ x, D (b x) = b x * H - H * b x) (f : Ass K X) :
    D (subst b f) = subst b f * H - H * subst b f := by
  have h1 : D 1 = 0 := by
    have h := hL 1 1
    rw [mul_one, one_mul, mul_one] at h
    exact left_eq_add.mp h
  have key : D ∘ₗ subst b =
      (LinearMap.mulRight K H - LinearMap.mulLeft K H) ∘ₗ subst b := by
    refine linearMap_ext_of_lift_gen ?_ ?_ fun a => ?_
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact hdeg _ _ (subst_mem_degreeGE _ hg)
    · intro k g hg
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply]
      exact Submodule.sub_mem _ (mul_mem_degreeGE_left (subst_mem_degreeGE _ hg) H)
        (mul_mem_degreeGE_right H (subst_mem_degreeGE _ hg))
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply]
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, subst_one, map_smul, h1,
        smul_zero, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
    | grade1 x =>
      rw [FreeAlgebra.lift_ι_apply, subst_gen, Algebra.algebraMap_eq_smul_one, map_sub, map_smul,
        h1, smul_zero, sub_zero, hb, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one]
      abel
    | mul p q hp hq =>
      rw [map_mul, subst_mul, hL, hp, hq]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq, add_mul, mul_add]
      abel
  exact LinearMap.congr_fun key f

variable {m n : ℕ}

/-- A tangential derivation that sends each series `b x` to its commutator with `H` sends every
series obtained by substituting the `b x` for the variables to its commutator with `H`. -/
private theorem tupleDer_subst_eq (a : Fin n → Ass K (Fin n)) {X : Type*} (b : X → Ass K (Fin n))
    (H : Ass K (Fin n)) (hb : ∀ x, tupleDer a (b x) = b x * H - H * b x) (f : Ass K X) :
    tupleDer a (subst b f) = subst b f * H - H * subst b f :=
  apply_subst_of_leibniz (fun _ _ hf => tupleDer_mem_degreeGE a hf) (tupleDer_mul a) b H hb f

/-- A tangential derivation that kills each series `b x` kills every series obtained by
substituting the `b x` for the variables. -/
private theorem tupleDer_subst_eq_zero (a : Fin n → Ass K (Fin n)) {X : Type*}
    (b : X → Ass K (Fin n)) (hb : ∀ x, tupleDer a (b x) = 0) (f : Ass K X) :
    tupleDer a (subst b f) = 0 := by
  have h := tupleDer_subst_eq a b 0 (fun x => by rw [hb, mul_zero, zero_mul, sub_zero]) f
  rwa [mul_zero, zero_mul, sub_zero] at h

/-- A tangential derivation kills the generators at which its tuple vanishes. -/
private theorem tupleDer_gen_of_eq_zero {a : Fin n → Ass K (Fin n)} {k : Fin n} (h : a k = 0) :
    tupleDer a (gen k) = 0 := by
  rw [tupleDer_gen, h, mul_zero, zero_mul, sub_zero]

/-- A tangential derivation that kills the sums of strands of `s` kills the members of the
tuples `ins s b`. -/
private theorem tupleDer_ins_apply_eq_zero (a : Fin n → Ass K (Fin n))
    (s : Fin n → Option (Fin m)) (hs : ∀ l, tupleDer a (strandSum K s l) = 0)
    (b : Fin m → Ass K (Fin m)) (k : Fin n) : tupleDer a (ins s b k) = 0 := by
  cases h : s k with
  | none => rw [ins_apply_of_eq_none b h, map_zero]
  | some l => rw [ins_apply_of_eq_some b h, tupleDer_subst_eq_zero a _ hs]

/-! ### Disjoint strands -/

/-- The derivation of `ins s a` kills the members of `ins s' b` when no strand lies in the
domains of both `s` and `s'`. -/
private theorem tupleDer_ins_apply_ins_of_disjoint {m' : ℕ} (s : Fin n → Option (Fin m))
    (s' : Fin n → Option (Fin m')) (hs : ∀ i, s i = none ∨ s' i = none)
    (a : Fin m → Ass K (Fin m)) (b : Fin m' → Ass K (Fin m')) (k : Fin n) :
    tupleDer (ins s a) (ins s' b k) = 0 := by
  refine tupleDer_ins_apply_eq_zero _ s' (fun l => ?_) b k
  rw [strandSum, map_sum]
  refine Finset.sum_eq_zero fun i hi => tupleDer_gen_of_eq_zero (ins_apply_of_eq_none a ?_)
  rcases hs i with h | h
  · exact h
  · rw [(Finset.mem_filter.mp hi).2] at h
    exact absurd h (Option.some_ne_none l)

/-- Tangential derivations that live on disjoint sets of strands commute: if no strand lies in
the domains of both `s` and `s'`, the derivations of `ins s a` and `ins s' b` commute. -/
theorem commute_tupleDer_ins_of_disjoint {m' : ℕ} (s : Fin n → Option (Fin m))
    (s' : Fin n → Option (Fin m')) (hs : ∀ i, s i = none ∨ s' i = none)
    (a : Fin m → Ass K (Fin m)) (b : Fin m' → Ass K (Fin m')) :
    Commute (tupleDer (ins s a)) (tupleDer (ins s' b)) := by
  refine commute_tupleDer_of_gen _ _ fun k => ?_
  have h1 := tupleDer_ins_apply_ins_of_disjoint s s' hs a b k
  have h2 := tupleDer_ins_apply_ins_of_disjoint s' s (fun i => (hs i).symm) b a k
  rcases hs k with h | h
  · have h3 : tupleDer (ins s a) (gen k) = 0 := tupleDer_gen_of_eq_zero (ins_apply_of_eq_none a h)
    rw [h3, map_zero, tupleDer_gen, map_sub, tupleDer_mul, tupleDer_mul, h1, h3, mul_zero, zero_mul,
      mul_zero, zero_mul, add_zero, sub_zero]
  · have h3 : tupleDer (ins s' b) (gen k) = 0 := tupleDer_gen_of_eq_zero (ins_apply_of_eq_none b h)
    rw [h3, map_zero, tupleDer_gen, map_sub, tupleDer_mul, tupleDer_mul, h2, h3, mul_zero, zero_mul,
      mul_zero, zero_mul, add_zero, sub_zero]

/-! ### A special derivation on a block of strands -/

/-- A special derivation on a block of strands commutes with every tangential derivation that
sees the block as a single strand (Alekseev–Torossian, end of §3.2:
`[u^{1,2,…,n}, v^{12…n,n+1,…}] = 0` for `u` special). Here `g` kills the sum of its variables and
`s'` is defined exactly on the strands that `s` sends to the strand `j`. -/
theorem commute_tupleDer_ins_of_special {m' : ℕ} (s : Fin n → Option (Fin m))
    (s' : Fin n → Option (Fin m')) (j : Fin m) (hs : ∀ i, (s' i).isSome ↔ s i = some j)
    {g : Fin m' → Ass K (Fin m')} (hg : tupleDer g (∑ l, gen l) = 0) (h : Fin m → Ass K (Fin m)) :
    Commute (tupleDer (ins s' g)) (tupleDer (ins s h)) := by
  classical
  -- the derivation of `ins s' g` kills the sums of strands of `s`
  have hD : ∀ l, tupleDer (ins s' g) (strandSum K s l) = 0 := by
    intro l
    by_cases hl : l = j
    · subst hl
      have e : strandSum K s l = ∑ l', strandSum K s' l' := by
        simp only [strandSum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hi : s' i with
        | none =>
          have hne : s i ≠ some l := fun hsi => by
            have h1 := (hs i).2 hsi
            rw [hi] at h1
            exact absurd h1 (by simp)
          rw [if_neg hne]
          simp
        | some l₀ =>
          have hsi : s i = some l := (hs i).1 (by rw [hi]; rfl)
          rw [if_pos hsi]
          simp [Finset.sum_ite_eq]
      have e' : strandSum K s l = subst (strandSum K s') (∑ l', gen l') := by
        rw [e, map_sum]
        exact Finset.sum_congr rfl fun l' _ =>
          (subst_gen_of_coeff_nil (coeff_nil_strandSum s' l')).symm
      rw [e', tupleDer_ins_subst, hg, map_zero]
    · rw [strandSum, map_sum]
      refine Finset.sum_eq_zero fun i hi => tupleDer_gen_of_eq_zero (ins_apply_of_eq_none g ?_)
      have h1 : s i = some l := (Finset.mem_filter.mp hi).2
      have h2 : ¬(s' i).isSome := fun h3 =>
        hl (Option.some.inj (h1.symm.trans ((hs i).1 h3)))
      exact Option.not_isSome_iff_eq_none.1 h2
  have hDins : ∀ i, tupleDer (ins s' g) (ins s h i) = 0 := tupleDer_ins_apply_eq_zero _ s hD h
  -- on the series in the variables of the block, the derivation of `ins s h` is inner
  have hE : ∀ f : Ass K (Fin m'), tupleDer (ins s h) (subst (strandSum K s') f) =
      subst (strandSum K s') f * subst (strandSum K s) (h j) -
        subst (strandSum K s) (h j) * subst (strandSum K s') f := by
    refine tupleDer_subst_eq _ _ _ fun l' => ?_
    rw [strandSum, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsi : s i = some j := (hs i).1 (by rw [(Finset.mem_filter.mp hi).2]; rfl)
    rw [tupleDer_gen, ins_apply_of_eq_some h hsi]
  refine commute_tupleDer_of_gen _ _ fun k => ?_
  cases hk : s' k with
  | none =>
    have h3 : tupleDer (ins s' g) (gen k) = 0 := tupleDer_gen_of_eq_zero (ins_apply_of_eq_none g hk)
    rw [h3, map_zero, tupleDer_gen, map_sub, tupleDer_mul, tupleDer_mul, hDins k, h3, mul_zero,
      zero_mul, mul_zero, zero_mul, add_zero, sub_zero]
  | some l' =>
    have hsk : s k = some j := (hs k).1 (by rw [hk]; rfl)
    have h4 := hDins k
    rw [ins_apply_of_eq_some h hsk] at h4
    rw [tupleDer_gen (ins s h), tupleDer_gen (ins s' g), ins_apply_of_eq_some h hsk,
      ins_apply_of_eq_some g hk, map_sub, map_sub, tupleDer_mul, tupleDer_mul, tupleDer_mul,
      tupleDer_mul, h4, hE, tupleDer_gen, tupleDer_gen, ins_apply_of_eq_some h hsk,
      ins_apply_of_eq_some g hk]
    simp only [mul_sub, sub_mul, mul_zero, zero_mul, mul_assoc]
    abel

/-! ### Inner derivations -/

/-- A tangential derivation that acts on the generators as the commutator with `z` commutes
with every tangential derivation that kills `z`. -/
private theorem commute_tupleDer_of_inner {ρ φ : Fin n → Ass K (Fin n)} {z : Ass K (Fin n)}
    (hρ : ∀ k, gen k * ρ k - ρ k * gen k = gen k * z - z * gen k) (hφ : tupleDer φ z = 0) :
    Commute (tupleDer ρ) (tupleDer φ) := by
  have e : LinearMap.mulRight K z - LinearMap.mulLeft K z = tupleDer ρ := by
    apply tupleDer_unique
    · intro f g
      simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        mul_sub, sub_mul, mul_assoc]
      abel
    · intro k
      rw [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hρ]
  rw [← e]
  change (LinearMap.mulRight K z - LinearMap.mulLeft K z) * tupleDer φ =
    tupleDer φ * (LinearMap.mulRight K z - LinearMap.mulLeft K z)
  refine LinearMap.ext fun f => ?_
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply]
  rw [map_sub, tupleDer_mul, tupleDer_mul, hφ, mul_zero, zero_mul, zero_add, add_zero]

/-- The tuple `r^{12,3}` is `(z, z, 0)`. -/
private theorem ins_rTuple_coproduct :
    ins ![some 0, some 0, some 1] (rTuple K) = ![gen 2, gen 2, 0] := by
  have h1 : strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) 1 = gen 2 := by
    rw [strandSum, show (Finset.univ.filter fun i : Fin 3 =>
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) i = some 1) = {2} from by decide,
      Finset.sum_singleton]
  have h2 : subst (strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)))
      (gen 1) = gen 2 := by
    rw [subst_gen_of_coeff_nil (coeff_nil_strandSum _ _), h1]
  have e0 : ins (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (rTuple K) 0 = gen 2 :=
    (ins_apply_of_eq_some (s := ![some 0, some 0, some 1]) (rTuple K) (i := 0) (l := 0)
      rfl).trans h2
  have e1 : ins (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (rTuple K) 1 = gen 2 :=
    (ins_apply_of_eq_some (s := ![some 0, some 0, some 1]) (rTuple K) (i := 1) (l := 0)
      rfl).trans h2
  have e2 : ins (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (rTuple K) 2 = 0 :=
    (ins_apply_of_eq_some (s := ![some 0, some 0, some 1]) (rTuple K) (i := 2) (l := 1)
      rfl).trans (map_zero _)
  funext k
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-- The derivation of `r^{12,3} = (z, z, 0)` is `f ↦ [f, z]`; it commutes with the derivation of
`g^{1,2}` for every tuple `g` in two variables (Alekseev–Torossian, proof of Proposition 8.8). -/
theorem commute_tupleDer_r_coproduct_ins (g : Fin 2 → Ass K (Fin 2)) :
    Commute (tupleDer (ins ![some 0, some 0, some 1] (rTuple K)))
      (tupleDer (ins ![some 0, some 1, none] g)) := by
  refine commute_tupleDer_of_inner (z := gen 2) (fun k => ?_)
    (tupleDer_gen_of_eq_zero (ins_apply_of_eq_none g rfl))
  rw [ins_rTuple_coproduct]
  fin_cases k
  · rfl
  · rfl
  · simp

/-- The derivation of `c = t^{1,2} + t^{1,3} + t^{2,3}` is inner, with generator `x + y + z`, and
commutes with every special derivation (Proposition 3.4 of Alekseev–Torossian, three
variables). -/
theorem commute_tupleDer_infBraid_sum {φ : Fin 3 → Ass K (Fin 3)}
    (hφ : tupleDer φ (gen 0 + gen 1 + gen 2) = 0) :
    Commute (tupleDer (infBraid K 3 0 1 + infBraid K 3 0 2 + infBraid K 3 1 2)) (tupleDer φ) := by
  refine commute_tupleDer_of_inner (z := gen 0 + gen 1 + gen 2) (fun k => ?_) hφ
  fin_cases k <;> simp [infBraid, mul_add, add_mul] <;> abel

end KV
