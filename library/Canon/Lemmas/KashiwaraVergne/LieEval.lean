import Canon.Lemmas.KashiwaraVergne.Dynkin
import Canon.Lemmas.KashiwaraVergne.LowDegree
import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KashiwaraVergne.TupleDegree

/-!
# Lie series evaluated at tuples of series

For a series `Λ` in the letters `Y` and a family `c` of tuples of series, `KV.lieEval Λ c` is
the value of `Λ` at `c`, computed with the bracket `KV.tbr` of tuples. This file shows that the
tangential derivation of the value of a Lie series is the value of the series at the tangential
derivations (`KV.tupleDer_lieEval`), that the value lies in `KV.tder K n`, commutes with the
coface maps `KV.ins` and is linear in the series, and it gives the values of a letter and of a
commutator of two letters. The value of a series at operators is compatible with substitution
(`KV.Ass.opEval_subst`), and so the exponential of the value of a Lie series is the value of
the exponential of the series at the tangential derivations (`KV.tanExp_lieEval`).
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

variable {m n : ℕ} {Y : Type*}

/-! ### Iterated brackets of tuples -/

/-- The tangential derivation of an iterated bracket of tuples is the iterated commutator of
their tangential derivations. -/
theorem tupleDer_bracketWord (c : Y → Fin n → Ass K (Fin n)) (w : List Y) :
    tupleDer (bracketWord c w) = commWord (fun y => tupleDer (c y)) w := by
  cases w with
  | nil => exact tupleDer_zero
  | cons y w =>
    have key : ∀ (a : Fin n → Ass K (Fin n)) (A : Module.End K (Ass K (Fin n))),
        tupleDer a = A →
        tupleDer (w.foldl (fun acc z => tbr acc (c z)) a) =
          w.foldl (fun acc z => acc * tupleDer (c z) - tupleDer (c z) * acc) A := by
      induction w with
      | nil => intro a A h; exact h
      | cons z w ih =>
        intro a A h
        rw [List.foldl_cons, List.foldl_cons]
        exact ih _ _ (by rw [tupleDer_tbr, h])
    exact key _ _ rfl

/-- An iterated bracket of tuples in `KV.tder K n` lies in `KV.tder K n`. -/
theorem bracketWord_mem_tder {c : Y → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tder K n)
    (w : List Y) : bracketWord c w ∈ tder K n := by
  cases w with
  | nil => exact Submodule.zero_mem _
  | cons y w =>
    have key : ∀ a : Fin n → Ass K (Fin n), a ∈ tder K n →
        w.foldl (fun acc z => tbr acc (c z)) a ∈ tder K n := by
      induction w with
      | nil => intro a h; exact h
      | cons z w ih =>
        intro a h
        rw [List.foldl_cons]
        exact ih _ (tbr_mem_tder h (hc z))
    exact key _ (hc y)

/-- An iterated bracket along a word of length `d` of tuples that start in degree one starts
in degree `d`. -/
theorem bracketWord_mem_tupleDegGE {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) (w : List Y) :
    bracketWord c w ∈ tupleDegGE K n w.length := by
  cases w with
  | nil => exact Submodule.zero_mem _
  | cons y w =>
    have key : ∀ (a : Fin n → Ass K (Fin n)) (d : ℕ), a ∈ tupleDegGE K n d →
        w.foldl (fun acc z => tbr acc (c z)) a ∈ tupleDegGE K n (d + w.length) := by
      induction w with
      | nil => intro a d h; exact h
      | cons z w ih =>
        intro a d h
        have hd : d + (z :: w).length = d + 1 + w.length := by
          rw [List.length_cons]; omega
        rw [List.foldl_cons, hd]
        exact ih _ _ (tbr_mem_tupleDegGE h (hc z))
    have h1 : (y :: w).length = 1 + w.length := by rw [List.length_cons]; omega
    rw [h1]
    exact key (c y) 1 (hc y)

/-- The coface maps commute with iterated brackets of tuples. -/
theorem ins_bracketWord (s : Fin n → Option (Fin m)) (c : Y → Fin m → Ass K (Fin m))
    (w : List Y) : ins s (bracketWord c w) = bracketWord (fun y => ins s (c y)) w := by
  cases w with
  | nil => exact ins_zero s
  | cons y w =>
    have key : ∀ a : Fin m → Ass K (Fin m),
        ins s (w.foldl (fun acc z => tbr acc (c z)) a) =
          w.foldl (fun acc z => tbr acc (ins s (c z))) (ins s a) := by
      induction w with
      | nil => intro a; rfl
      | cons z w ih =>
        intro a
        rw [List.foldl_cons, List.foldl_cons, ih, ins_tbr]
    exact key _


/-! ### The value of a Lie series at tuples -/

variable [Fintype Y]

/-- The tangential derivation of a tuple, as a linear map of the tuple. -/
private noncomputable def tupleDerLin (K : Type*) [Field K] (n : ℕ) :
    (Fin n → Ass K (Fin n)) →ₗ[K] Module.End K (Ass K (Fin n)) where
  toFun := tupleDer
  map_add' := tupleDer_add
  map_smul' c a := tupleDer_smul c a

/-- The term of degree `d` of the value of a series at a family of tuples. -/
private noncomputable def lieTerm (Λ : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) (d : ℕ) :
    Fin n → Ass K (Fin n) :=
  (d : K)⁻¹ • ∑ w : Fin d → Y, coeff (List.ofFn w) Λ • bracketWord c (List.ofFn w)

/-- The members of the value of a series at tuples are the sums of the members of its terms. -/
private theorem lieEval_apply (Λ : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) (k : Fin n) :
    lieEval Λ c k = Ass.sum fun d => lieTerm Λ c d k := by
  simp only [lieEval, lieTerm, Pi.smul_apply, Finset.sum_apply]

/-- The term of degree `d` of the value at tuples that start in degree one starts in degree
`d`. -/
private theorem lieTerm_mem_tupleDegGE (Λ : Ass K Y) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) (d : ℕ) : lieTerm Λ c d ∈ tupleDegGE K n d := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_)
  have h := bracketWord_mem_tupleDegGE hc (List.ofFn w)
  rwa [List.length_ofFn] at h

/-- The terms of the value at tuples in `KV.tder K n` lie in `KV.tder K n`. -/
private theorem lieTerm_mem_tder (Λ : Ass K Y) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tder K n) (d : ℕ) : lieTerm Λ c d ∈ tder K n :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (bracketWord_mem_tder hc _))

/-- The terms of the value of a series that starts in degree `d` vanish below `d`. -/
private theorem lieTerm_eq_zero_of_lt {Λ : Ass K Y} {d : ℕ}
    (hΛ : Λ ∈ degreeGE (gradedPart K Y) d) (c : Y → Fin n → Ass K (Fin n)) {e : ℕ}
    (he : e < d) : lieTerm Λ c e = 0 := by
  rw [lieTerm, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [mem_degreeGE_iff_coeff.1 hΛ (List.ofFn w) (by rwa [List.length_ofFn]), zero_smul]

/-- The value of a series at tuples that start in degree one is the sum of its terms: it
differs from the sum of the terms of degree below `N` by a tuple that starts in degree `N`. -/
private theorem lieEval_sub_sum_mem_tupleDegGE (Λ : Ass K Y) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) (N : ℕ) :
    lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d ∈ tupleDegGE K n N := by
  rw [mem_tupleDegGE_iff]
  intro k
  rw [Pi.sub_apply, Finset.sum_apply, lieEval_apply]
  exact sum_sub_partial_mem_degreeGE
    (fun d => mem_tupleDegGE_iff.1 (lieTerm_mem_tupleDegGE Λ hc d) k) N

/-- The tangential derivation of the term of degree `d` of the value of a Lie series is the
value of the part of degree `d` of the series at the tangential derivations. -/
private theorem tupleDer_lieTerm [CharZero K] {Λ : Ass K Y} (hΛ : Λ ∈ lie K Y)
    (c : Y → Fin n → Ass K (Fin n)) (d : ℕ) :
    tupleDer (lieTerm Λ c d) =
      FreeAlgebra.lift K (fun y => tupleDer (c y)) (component (gradedPart K Y) d Λ) := by
  rw [lift_eq_sum_commWord (fun y => tupleDer (c y)) (mem_lie_iff.1 hΛ d) (Ass.component_mem d Λ)]
  change tupleDerLin K n (lieTerm Λ c d) = _
  rw [lieTerm, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul]
  change _ • tupleDer (bracketWord c (List.ofFn w)) = _
  rw [tupleDer_bracketWord, coeff_eq_repr_component, List.length_ofFn]

/-- The tangential derivation of the value of a Lie series at tuples is the value of the series
at their tangential derivations. -/
theorem tupleDer_lieEval [CharZero K] {Λ : Ass K Y} (hΛ : Λ ∈ lie K Y)
    {c : Y → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tupleDegGE K n 1) :
    tupleDer (lieEval Λ c) = opEval Λ fun y => tupleDer (c y) := by
  refine LinearMap.ext fun f => eq_of_forall_sub_mem_degreeGE fun N => ?_
  have hf : f ∈ degreeGE (gradedPart K (Fin n)) 0 := mem_degreeGE_iff.2 fun d hd => by omega
  -- the partial sums on the side of the tuples
  have h1 : tupleDer (lieEval Λ c) f - ∑ d ∈ Finset.range N, tupleDer (lieTerm Λ c d) f ∈
      degreeGE (gradedPart K (Fin n)) N := by
    have h := tupleDer_mem_degreeGE_add (lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d)
      (mem_tupleDegGE_iff.1 (lieEval_sub_sum_mem_tupleDegGE Λ hc N)) hf
    rw [zero_add] at h
    have e : tupleDer (lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d) f =
        tupleDer (lieEval Λ c) f - ∑ d ∈ Finset.range N, tupleDer (lieTerm Λ c d) f := by
      change tupleDerLin K n (lieEval Λ c - ∑ d ∈ Finset.range N, lieTerm Λ c d) f = _
      rw [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
      rfl
    rwa [e] at h
  -- the partial sums on the side of the operators
  have h2 : opEval Λ (fun y => tupleDer (c y)) f -
      ∑ d ∈ Finset.range N, tupleDer (lieTerm Λ c d) f ∈
        degreeGE (gradedPart K (Fin n)) N := by
    rw [opEval_apply (fun y => raisesDegree_tupleDer (c y))]
    have h := sum_sub_partial_mem_degreeGE (s := fun d =>
      FreeAlgebra.lift K (fun y => tupleDer (c y)) (component (gradedPart K Y) d Λ) f)
      (fun d => by
        have := lift_apply_mem_degreeGE (fun y => raisesDegree_tupleDer (c y))
          (Ass.component_mem d Λ) hf
        rwa [zero_add] at this) N
    simpa only [tupleDer_lieTerm hΛ] using h
  have := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_sub_cancel_right] at this

/-- The value of a series at tuples in `KV.tder K n` lies in `KV.tder K n`. -/
theorem lieEval_mem_tder [CharZero K] (Λ : Ass K Y) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tder K n) : lieEval Λ c ∈ tder K n := by
  rw [mem_tder_iff]
  intro k
  have h : ∀ d, lieTerm Λ c d k ∈ lie K (Fin n) ∧ coeff [k] (lieTerm Λ c d k) = 0 :=
    fun d => mem_tder_iff.1 (lieTerm_mem_tder Λ hc d) k
  rw [lieEval_apply]
  refine ⟨sum_mem_lie fun d => (h d).1, ?_⟩
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun d _ => (h d).2

/-! ### Linearity in the series -/

/-- The terms of the value at tuples are additive in the series. -/
private theorem lieTerm_add (Λ Λ' : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) (d : ℕ) :
    lieTerm (Λ + Λ') c d = lieTerm Λ c d + lieTerm Λ' c d := by
  simp only [lieTerm, map_add, add_smul, Finset.sum_add_distrib, smul_add]

/-- The terms of the value at tuples are homogeneous in the series. -/
private theorem lieTerm_smul (r : K) (Λ : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) (d : ℕ) :
    lieTerm (r • Λ) c d = r • lieTerm Λ c d := by
  simp only [lieTerm, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => smul_comm _ _ _

/-- The value at tuples is additive in the series. -/
theorem lieEval_add (Λ Λ' : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) :
    lieEval (Λ + Λ') c = lieEval Λ c + lieEval Λ' c := by
  funext k
  rw [Pi.add_apply, lieEval_apply, lieEval_apply, lieEval_apply, ← map_add]
  congr 1
  funext d
  rw [lieTerm_add]
  rfl

/-- The value at tuples is homogeneous in the series. -/
theorem lieEval_smul (r : K) (Λ : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) :
    lieEval (r • Λ) c = r • lieEval Λ c := by
  funext k
  rw [Pi.smul_apply, lieEval_apply, lieEval_apply, ← map_smul]
  congr 1
  funext d
  rw [lieTerm_smul]
  rfl

/-- The value at tuples of a difference of series. -/
private theorem lieEval_sub (Λ Λ' : Ass K Y) (c : Y → Fin n → Ass K (Fin n)) :
    lieEval (Λ - Λ') c = lieEval Λ c - lieEval Λ' c := by
  have h := lieEval_add (Λ - Λ') Λ' c
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-! ### Starting degrees -/

/-- If `Λ` starts in degree `d` and the tuples start in degree `1`, the value starts in degree
`d`. -/
theorem lieEval_mem_tupleDegGE (Λ : Ass K Y) {d : ℕ} (hΛ : Λ ∈ degreeGE (gradedPart K Y) d)
    {c : Y → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tupleDegGE K n 1) :
    lieEval Λ c ∈ tupleDegGE K n d := by
  have h := lieEval_sub_sum_mem_tupleDegGE Λ hc d
  rwa [Finset.sum_eq_zero fun e he => lieTerm_eq_zero_of_lt hΛ c (Finset.mem_range.1 he),
    sub_zero] at h

/-- The value depends on `Λ` only up to the degree considered. -/
theorem lieEval_sub_mem_tupleDegGE (Λ Λ' : Ass K Y) {d : ℕ}
    (h : Λ - Λ' ∈ degreeGE (gradedPart K Y) d) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) : lieEval Λ c - lieEval Λ' c ∈ tupleDegGE K n d := by
  rw [← lieEval_sub]
  exact lieEval_mem_tupleDegGE _ h hc

/-! ### Coface maps -/

/-- The coface maps commute with the terms of the value of a series at tuples. -/
private theorem ins_lieTerm (s : Fin n → Option (Fin m)) (Λ : Ass K Y)
    (c : Y → Fin m → Ass K (Fin m)) (d : ℕ) :
    ins s (lieTerm Λ c d) = lieTerm Λ (fun y => ins s (c y)) d := by
  rw [lieTerm, lieTerm, ins_smul]
  congr 1
  rw [← insLin_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [insLin_apply, ins_smul, ins_bracketWord]

/-- A partial map that is defined at all members of a list keeps the length of the list. -/
private theorem length_filterMap_of_forall_isSome {α β : Type*} (s : α → Option β) :
    ∀ v : List α, (∀ i ∈ v, (s i).isSome) → (v.filterMap s).length = v.length
  | [], _ => rfl
  | a :: v, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    rw [List.filterMap_cons_some hb, List.length_cons, List.length_cons,
      length_filterMap_of_forall_isSome s v fun i hi => h i (List.mem_cons_of_mem _ hi)]

/-- Substitution of the sums of new variables commutes with the sum of any sequence. -/
private theorem subst_strandSum_sum (s : Fin n → Option (Fin m)) (t : ℕ → Ass K (Fin m)) :
    subst (strandSum K s) (Ass.sum t) = Ass.sum fun d => subst (strandSum K s) (t d) := by
  refine Ass.ext fun v => ?_
  rw [Ass.coeff_subst_strandSum, coeff_sum _ v]
  simp only [Ass.coeff_subst_strandSum]
  split_ifs with h
  · rw [coeff_sum, length_filterMap_of_forall_isSome s v h]
  · rw [Finset.sum_const_zero]

/-- The coface maps commute with the value of a series at tuples. -/
theorem ins_lieEval (s : Fin n → Option (Fin m)) (Λ : Ass K Y)
    (c : Y → Fin m → Ass K (Fin m)) :
    ins s (lieEval Λ c) = lieEval Λ fun y => ins s (c y) := by
  funext i
  rw [lieEval_apply]
  simp only [← ins_lieTerm]
  cases h : s i with
  | none =>
    have h0 : (fun d => ins s (lieTerm Λ c d) i) = 0 :=
      funext fun d => ins_apply_of_eq_none _ h
    rw [ins_apply_of_eq_none _ h, h0, map_zero]
  | some j =>
    have h1 : (fun d => ins s (lieTerm Λ c d) i) =
        fun d => subst (strandSum K s) (lieTerm Λ c d j) :=
      funext fun d => ins_apply_of_eq_some _ h
    rw [ins_apply_of_eq_some _ h, lieEval_apply, subst_strandSum_sum, h1]

/-! ### Values at words -/

/-- A sequence of series with one term only, which starts in its own degree, has that term as
its sum. -/
private theorem sum_eq_of_forall_ne {X : Type*} {t : ℕ → Ass K X} {d : ℕ}
    (hd : t d ∈ degreeGE (gradedPart K X) d) (h : ∀ e, e ≠ d → t e = 0) :
    Ass.sum t = t d := by
  refine Ass.ext fun w => ?_
  rw [coeff_sum]
  by_cases hw : d ≤ w.length
  · rw [Finset.sum_eq_single d]
    · intro e _ he
      rw [h e he, map_zero]
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hw)) hnot
  · rw [mem_degreeGE_iff_coeff.1 hd w (by omega)]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [h e (by have := Finset.mem_range.1 he; omega), map_zero]

/-- A sum over the words of a given length of a function that vanishes off one word. -/
private theorem sum_ofFn_ite [DecidableEq Y] {M : Type*} [AddCommMonoid M] (l : List Y)
    (F : List Y → M) :
    ∑ w : Fin l.length → Y, (if List.ofFn w = l then F (List.ofFn w) else 0) = F l := by
  rw [Fintype.sum_eq_single l.get]
  · rw [if_pos (List.ofFn_get l), List.ofFn_get]
  · intro w hw
    rw [if_neg]
    intro h
    exact hw (List.ofFn_injective (h.trans (List.ofFn_get l).symm))

/-- The terms of the value of a series with the word `l` as its only term. -/
private theorem lieTerm_of_coeff [DecidableEq Y] {Λ : Ass K Y} {l : List Y}
    (h : ∀ w, coeff w Λ = if w = l then 1 else 0) (c : Y → Fin n → Ass K (Fin n)) (d : ℕ) :
    lieTerm Λ c d = if d = l.length then (d : K)⁻¹ • bracketWord c l else 0 := by
  split_ifs with hd
  · subst hd
    rw [lieTerm]
    congr 1
    simp only [h, ite_smul, one_smul, zero_smul]
    exact sum_ofFn_ite l (bracketWord c)
  · rw [lieTerm, Finset.sum_eq_zero, smul_zero]
    intro w _
    rw [h, if_neg, zero_smul]
    intro hw
    apply hd
    rw [← hw, List.length_ofFn]

/-- The value of a series with the word `l` as its only term. -/
private theorem lieEval_of_coeff [DecidableEq Y] {Λ : Ass K Y} {l : List Y}
    (h : ∀ w, coeff w Λ = if w = l then 1 else 0) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) :
    lieEval Λ c = (l.length : K)⁻¹ • bracketWord c l := by
  funext k
  rw [lieEval_apply, sum_eq_of_forall_ne (d := l.length)
    (mem_tupleDegGE_iff.1 (lieTerm_mem_tupleDegGE Λ hc _) k)
    (fun e he => by rw [lieTerm_of_coeff h, if_neg he]; rfl), lieTerm_of_coeff h, if_pos rfl]

omit [Fintype Y] in
/-- The product of two letters is the word of these letters. -/
private theorem coeff_gen_mul_gen [DecidableEq Y] (y z : Y) (w : List Y) :
    coeff w (gen y * gen z : Ass K Y) = if w = [y, z] then 1 else 0 := by
  rw [coeff_gen_mul, coeff_gen]
  cases w with
  | nil => simp
  | cons a w =>
    simp only [List.head?_cons, List.tail_cons, Option.some.injEq, List.cons.injEq]
    split_ifs <;> simp_all

/-- The bracket of tuples is antisymmetric. -/
private theorem tbr_swap (a b : Fin n → Ass K (Fin n)) : tbr b a = -tbr a b := by
  funext k
  simp only [tbr, Pi.neg_apply]
  abel

/-- The value of a letter. -/
theorem lieEval_gen [DecidableEq Y] (y : Y) {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tupleDegGE K n 1) : lieEval (gen y : Ass K Y) c = c y := by
  rw [lieEval_of_coeff (l := [y]) (fun w => coeff_gen y w) hc, List.length_singleton,
    Nat.cast_one, inv_one, one_smul]
  rfl

/-- The value of a commutator of two letters. -/
theorem lieEval_gen_mul_sub [CharZero K] [DecidableEq Y] (y z : Y)
    {c : Y → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tupleDegGE K n 1) :
    lieEval (gen y * gen z - gen z * gen y : Ass K Y) c = tbr (c y) (c z) := by
  have h1 : bracketWord c [y, z] = tbr (c y) (c z) := rfl
  have h2 : bracketWord c [z, y] = tbr (c z) (c y) := rfl
  have h3 : (([y, z] : List Y).length : K) = 2 := by
    rw [List.length_cons, List.length_singleton]; norm_num
  have h4 : (([z, y] : List Y).length : K) = 2 := by
    rw [List.length_cons, List.length_singleton]; norm_num
  rw [lieEval_sub, lieEval_of_coeff (l := [y, z]) (fun w => coeff_gen_mul_gen y z w) hc,
    lieEval_of_coeff (l := [z, y]) (fun w => coeff_gen_mul_gen z y w) hc, h1, h2, h3, h4,
    tbr_swap (c y) (c z), smul_neg, sub_neg_eq_add, ← add_smul, ← two_mul,
    mul_inv_cancel₀ (two_ne_zero' K), one_smul]

/-! ### Substitution and exponentials -/

omit [Fintype Y] in
/-- The value of a series at operators that raise degrees, after a substitution. -/
theorem Ass.opEval_subst {X Z : Type*} (b : Z → Ass K Y) (hb : ∀ z, coeff [] (b z) = 0)
    {N : Y → Module.End K (Ass K X)} (hN : ∀ y, RaisesDegree (N y)) (Φ : Ass K Z) :
    opEval (subst b Φ) N = opEval Φ fun z => opEval (b z) N := by
  have hN' : ∀ z, RaisesDegree (opEval (b z) N) := fun z =>
    raisesDegreeBy_one_iff_raisesDegree.1
      (raisesDegreeBy_opEval hN (mem_degreeGE_one_iff.2 (hb z)))
  -- the case of polynomials
  have poly : ∀ P : FreeAlgebra K Z,
      opEval (subst b (FreeAlgebra.lift K (gen : Z → Ass K Z) P)) N =
        FreeAlgebra.lift K (fun z => opEval (b z) N) P := by
    intro P
    induction P using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, subst_algebraMap, Algebra.algebraMap_eq_smul_one,
        opEval_smul, opEval_one, Algebra.algebraMap_eq_smul_one]
    | grade1 z =>
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, subst_gen_of_coeff_nil (hb z)]
    | mul P Q hP hQ =>
      rw [map_mul, subst_mul, opEval_mul hN, hP, hQ, map_mul]
    | add P Q hP hQ =>
      rw [map_add, map_add, opEval_add hN, hP, hQ, map_add]
  -- approximation by polynomials
  refine LinearMap.ext fun f => eq_of_forall_sub_mem_degreeGE fun M => ?_
  have hΦ := sub_lift_gen_mem_degreeGE Φ M
  have hA := opEval_apply_mem_degreeGE_left (subst_mem_degreeGE b hΦ) hN f
  have hB := opEval_apply_mem_degreeGE_left hΦ hN' f
  rw [map_sub, opEval_sub hN, LinearMap.sub_apply, poly] at hA
  rw [opEval_sub hN', LinearMap.sub_apply, opEval_lift_gen] at hB
  have := Submodule.sub_mem _ hA hB
  rwa [sub_sub_sub_cancel_right] at this

/-- The exponential of the value of a Lie series at tuples is the value of the exponential of
the series at their tangential derivations. -/
theorem tanExp_lieEval [CharZero K] {Λ : Ass K Y} (hΛ : Λ ∈ lie K Y)
    {c : Y → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tupleDegGE K n 1) :
    tanExp (lieEval Λ c) = opEval (GradedCompletion.exp Λ) fun y => tupleDer (c y) := by
  have h0 : coeff [] Λ = 0 := coeff_nil_of_mem_lie hΛ
  have h1 := opEval_exp_gen (K := K) (fun _ : Unit => lieEval Λ c) ()
  have h2 : GradedCompletion.exp Λ =
      subst (fun _ : Unit => Λ) (GradedCompletion.exp (gen () : Ass K Unit)) := by
    rw [(isFilteredAlgHom_subst _).map_exp (by simp [coeff_gen]), subst_gen_of_coeff_nil h0]
  rw [← h1, h2, Ass.opEval_subst (fun _ : Unit => Λ) (fun _ => h0)
    fun y => raisesDegree_tupleDer (c y)]
  congr 1
  funext _
  exact tupleDer_lieEval hΛ hc

end KV
