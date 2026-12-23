import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.LieEval

/-!
# The tangential derivation of a Drinfeld associator

For a Drinfeld associator `Φ` (`KV.IsDrinfeldAssociator`) the series `log Φ` is a Lie series, and
its value `ψ = (log Φ)(t^{1,2}, t^{2,3})` at the infinitesimal braids, computed in the Lie algebra
of tuples (`KV.lieEval`), is a tangential derivation in three variables whose exponential is the
operator `Φ^{1,2,3}` (`KV.assocAut`). The main result `KV.exists_tder_assocAut` records the
properties of `ψ` used in the proof of the existence theorem of Alekseev and Torossian: `ψ`
starts in degree two, kills `x + y + z`, has `j(exp ψ) = 0`, the functional `π` takes the value
`1 / 8` on its part of degree two, and `exp ψ` satisfies the inversion and pentagon relations.

The file also contains

* the infinitesimal braids as tangential derivations without divergence
  (`KV.infBraid_mem_tder`, `KV.div_infBraid`) and their images under the coface maps
  (`KV.ins_infBraid` and its instances);
* the vanishing of the divergence of the value of a series at tangential derivations without
  divergence (`KV.div_lieEval_eq_zero`);
* the terms of low degree of a group-like series and of a Drinfeld associator
  (`KV.IsDrinfeldAssociator.coeff_letter`, `KV.IsDrinfeldAssociator.coeff_AB`,
  `KV.IsDrinfeldAssociator.log_sub_mem_degreeGE_three`) and the inversion relation for the
  operators `Φ^{i,j,k}` (`KV.IsDrinfeldAssociator.assocAut_mul_assocAut`).
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-! ### Infinitesimal braids -/

/-- The tuple `t^{i,j}` of two distinct strands is a tangential derivation. -/
theorem infBraid_mem_tder {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    infBraid K n i j ∈ tder K n := by
  rw [mem_tder_iff]
  intro k
  unfold infBraid
  split_ifs with h1 h2
  · subst h1
    refine ⟨gen_mem_lie j, ?_⟩
    rw [coeff_gen, if_neg]
    simpa using hij
  · subst h2
    refine ⟨gen_mem_lie i, ?_⟩
    rw [coeff_gen, if_neg]
    simpa using h1
  · exact ⟨(lie K (Fin n)).zero_mem, map_zero _⟩

/-- The members of a tuple in `KV.tder K n` have no constant term. -/
theorem coeff_nil_of_mem_tder {n : ℕ} {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (k : Fin n) : coeff [] (a k) = 0 :=
  coeff_nil_of_mem_lie ((mem_tder_iff.1 ha k).1)

/-! ### The divergence of a Lie series of tuples without divergence -/

/-- The tuple `t^{i,j}` of two distinct strands has divergence zero. -/
theorem div_infBraid {n : ℕ} {i j : Fin n} (hij : i ≠ j) : div (infBraid K n i j) = 0 := by
  rw [div_apply]
  have h : ∀ k : Fin n, gen k * partialDeriv k (infBraid K n i j k) = 0 := by
    intro k
    unfold infBraid
    split_ifs with h1 h2
    · subst h1
      rw [partialDeriv_gen, if_neg (Ne.symm hij), mul_zero]
    · subst h2
      rw [partialDeriv_gen, if_neg hij, mul_zero]
    · rw [map_zero, mul_zero]
  rw [Finset.sum_eq_zero fun k _ => h k, map_zero]

/-- The bracket of two tuples of series without constant term and without divergence has
divergence zero. -/
theorem div_tbr_eq_zero {n : ℕ} {a b : Fin n → Ass K (Fin n)} (ha : ∀ k, coeff [] (a k) = 0)
    (hb : ∀ k, coeff [] (b k) = 0) (hda : div a = 0) (hdb : div b = 0) : div (tbr a b) = 0 := by
  obtain ⟨U, hU⟩ := tr.exists_tupleDer_lift a
  obtain ⟨V, hV⟩ := tr.exists_tupleDer_lift b
  have h := div_bracket ha hb
  rw [← hU, ← hV, ← div_apply, ← div_apply, hda, hdb, map_zero, map_zero, sub_zero] at h
  exact h

/-- Iterated brackets of tangential derivations without divergence have divergence zero. -/
theorem div_bracketWord_eq_zero {n : ℕ} {Y : Type*} {c : Y → Fin n → Ass K (Fin n)}
    (hc : ∀ y, c y ∈ tder K n) (hd : ∀ y, div (c y) = 0) (w : List Y) :
    div (bracketWord c w) = 0 := by
  have key : ∀ (w : List Y) (acc : Fin n → Ass K (Fin n)), acc ∈ tder K n → div acc = 0 →
      div (w.foldl (fun acc z => tbr acc (c z)) acc) = 0 := by
    intro w
    induction w with
    | nil => exact fun acc _ h => h
    | cons z w ih =>
      intro acc hacc h
      exact ih _ (tbr_mem_tder hacc (hc z))
        (div_tbr_eq_zero (coeff_nil_of_mem_tder hacc) (coeff_nil_of_mem_tder (hc z)) h (hd z))
  cases w with
  | nil => exact map_zero _
  | cons y w => exact key w (c y) (hc y) (hd y)

/-- The series `∑ k, x_k (∂_k a_k)` of a tuple whose members start in degree `N` starts in
degree `N`. -/
theorem sum_gen_mul_partialDeriv_mem_degreeGE {n : ℕ} {a : Fin n → Ass K (Fin n)} {N : ℕ}
    (ha : a ∈ tupleDegGE K n N) :
    ∑ k, gen k * partialDeriv k (a k) ∈ degreeGE (gradedPart K (Fin n)) N := by
  cases N with
  | zero => exact mem_degreeGE_zero _
  | succ N =>
    refine Submodule.sum_mem _ fun k _ => ?_
    have h := Ass.mul_mem_degreeGE (gen_mem_degreeGE_one k)
      (partialDeriv_mem_degreeGE k (mem_tupleDegGE_iff.1 ha k))
    rwa [add_comm] at h

/-- The value of a series at tangential derivations without divergence has divergence zero. -/
theorem div_lieEval_eq_zero [CharZero K] {n : ℕ} {Y : Type*} [Fintype Y] (Λ : Ass K Y)
    {c : Y → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tder K n) (hd : ∀ y, div (c y) = 0) :
    div (lieEval Λ c) = 0 := by
  set s : ℕ → Fin n → Ass K (Fin n) := fun d => (d : K)⁻¹ •
    ∑ w : Fin d → Y, coeff (List.ofFn w) Λ • bracketWord c (List.ofFn w) with hs
  have hs0 : ∀ d, div (s d) = 0 := by
    intro d
    rw [hs, map_smul, map_sum]
    rw [Finset.sum_eq_zero, smul_zero]
    intro w _
    rw [map_smul, div_bracketWord_eq_zero hc hd, smul_zero]
  have hsd : ∀ d, s d ∈ tupleDegGE K n d := by
    intro d
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_)
    have h := bracketWord_mem_tupleDegGE (fun y => tder_le_tupleDegGE_one _ (hc y))
      (List.ofFn w)
    rwa [List.length_ofFn] at h
  have hk : ∀ k, lieEval Λ c k = Ass.sum fun d => s d k := by
    intro k
    unfold lieEval
    congr 1
    funext d
    simp [hs, Finset.sum_apply]
  have hrem : ∀ N, lieEval Λ c - ∑ d ∈ Finset.range N, s d ∈ tupleDegGE K n N := by
    intro N
    rw [mem_tupleDegGE_iff]
    intro k
    have h := sum_sub_partial_mem_degreeGE (s := fun d => s d k)
      (fun d => mem_tupleDegGE_iff.1 (hsd d) k) N
    rw [← hk k] at h
    simpa [Finset.sum_apply] using h
  rw [div_apply]
  refine tr.mk_eq_zero_of_forall_exists_mem_degreeGE fun N => ?_
  refine ⟨_, sum_gen_mul_partialDeriv_mem_degreeGE (hrem N), ?_⟩
  rw [← div_apply, ← div_apply, map_sub, map_sum, Finset.sum_eq_zero fun d _ => hs0 d, sub_zero]

/-! ### Series evaluated at operators that kill an element -/

/-- A series without constant term, evaluated at operators that all kill `f`, kills `f`. -/
theorem opEval_apply_eq_zero {X Y : Type*} {N : Y → Module.End K (Ass K X)} {f : Ass K X}
    (hN : ∀ y, N y f = 0) {Λ : Ass K Y} (hΛ : coeff [] Λ = 0) : opEval Λ N f = 0 := by
  have h : ∀ d, FreeAlgebra.lift K N (component (gradedPart K Y) d Λ) f = 0 := by
    intro d
    cases d with
    | zero => rw [Ass.component_zero_eq_zero_iff.2 hΛ, map_zero]; rfl
    | succ d =>
      have hP := Ass.component_mem (d + 1) Λ
      rw [gradedPart_eq_span_basis] at hP
      refine Submodule.span_induction (p := fun P _ => FreeAlgebra.lift K N P f = 0)
        ?_ ?_ ?_ ?_ hP
      · rintro _ ⟨w, hw, rfl⟩
        rw [lift_basisFreeMonoid N w]
        rcases List.eq_nil_or_concat (FreeMonoid.toList w) with hnil | ⟨l, y, hl⟩
        · have hw' : w.length = d + 1 := hw
          rw [FreeMonoid.length, hnil] at hw'
          simp at hw'
        · rw [hl, List.concat_eq_append, List.map_append, List.prod_append,
            List.map_singleton, List.prod_singleton, Module.End.mul_apply, hN, map_zero]
      · rw [map_zero]; rfl
      · intro P Q _ _ hP hQ
        rw [map_add, LinearMap.add_apply, hP, hQ, add_zero]
      · intro r P _ hP
        rw [map_smul, LinearMap.smul_apply, hP, smul_zero]
  refine Ass.ext_component fun e => ?_
  have he := LinearMap.congr_fun (component_opEval Λ N e) f
  rw [LinearMap.comp_apply] at he
  rw [he, map_zero]
  exact (Submodule.mem_bot K).1 (pointwiseSum_mem fun d => (Submodule.mem_bot K).2
    (by rw [LinearMap.comp_apply, h d, map_zero]))

/-! ### The terms of low degree of the logarithm -/

/-- A series whose one-letter words have coefficient zero has no term of degree one. -/
theorem component_one_eq_zero_of_coeff {X : Type*} {Φ : Ass K X} (h : ∀ y, coeff [y] Φ = 0) :
    component (gradedPart K X) 1 Φ = 0 := by
  apply (basisFreeMonoid K X).ext_elem
  intro w
  rw [map_zero, Finsupp.zero_apply]
  by_cases hw : w.length = 1
  · obtain ⟨y, hy⟩ : ∃ y, w = FreeMonoid.ofList [y] := List.length_eq_one_iff.1 hw
    subst hy
    have e := coeff_eq_repr_component [y] Φ
    rw [h y] at e
    exact e.symm
  · exact repr_eq_zero_of_mem_gradedPart (Ass.component_mem 1 Φ) hw

/-- The logarithm of a series without terms of degree one starts in degree two. -/
theorem log_mem_degreeGE_two [CharZero K] {X : Type*} {Φ : Ass K X}
    (h1 : ∀ y, coeff [y] Φ = 0) : GradedCompletion.log Φ ∈ degreeGE (gradedPart K X) 2 := by
  rw [Ass.mem_degreeGE_iff]
  intro d hd
  interval_cases d
  · exact component_zero_log Φ
  · rw [component_one_log]
    exact component_one_eq_zero_of_coeff h1

/-- The terms of degree two of a series `1 + ⋯` without terms of degree one and of its
logarithm agree. -/
theorem coeff_pair_log [CharZero K] {X : Type*} {Φ : Ass K X}
    (h0 : component (gradedPart K X) 0 Φ = 1) (h1 : ∀ y, coeff [y] Φ = 0) (x y : X) :
    coeff [x, y] (GradedCompletion.log Φ) = coeff [x, y] Φ := by
  rw [coeff_eq_repr_component, coeff_eq_repr_component]
  show (basisFreeMonoid K X).repr (component (gradedPart K X) 2 (GradedCompletion.log Φ)) _ = _
  rw [component_two_log h0, component_one_eq_zero_of_coeff h1, mul_zero, smul_zero, sub_zero]
  rfl

/-! ### Group-like series and Drinfeld associators in low degrees -/

/-- In a group-like series the coefficient of `x x` is half the square of the coefficient of
`x`. -/
theorem Ass.IsGroupLike.coeff_sq {X : Type*} {Φ : Ass K X} (h : Ass.IsGroupLike Φ) (x : X) :
    coeff [x] Φ * coeff [x] Φ = 2 * coeff [x, x] Φ := by
  have h2 := h.2 [x] [x]
  simp only [shuffles, shufflesAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append] at h2
  rw [h2]; ring

/-- In a group-like series the coefficients of `x y` and `y x` add up to the product of the
coefficients of `x` and `y`. -/
theorem Ass.IsGroupLike.coeff_add_coeff {X : Type*} {Φ : Ass K X} (h : Ass.IsGroupLike Φ)
    (x y : X) : coeff [x, y] Φ + coeff [y, x] Φ = coeff [x] Φ * coeff [y] Φ := by
  have h2 := h.2 [x] [y]
  simp only [shuffles, shufflesAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append] at h2
  rw [h2]; ring

variable [CharZero K]

/-- A Drinfeld associator has no term of degree one. -/
theorem IsDrinfeldAssociator.coeff_letter {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ)
    (y : Fin 2) : coeff [y] Φ = 0 :=
  coeff_letter_of_pentagonDefect h.1.1 h.2.2.1 y

/-- Every Drinfeld associator starts as `Φ(A, B) = 1 - [A, B] / 24 + ⋯`: the coefficient of
`A B` is `-1 / 24`. The group-like series `Φ` has no term of degree one, so its term of degree
two is `c [A, B]`, and the first hexagon equation in degree two reads
`(1 / 8 + 3 c) [t^{1,3}, t^{2,3}] = 0`. -/
theorem IsDrinfeldAssociator.coeff_AB {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ) :
    coeff [0, 1] Φ = -(1 / 24) := by
  have hA := h.coeff_letter 0
  have hB := h.coeff_letter 1
  obtain ⟨hg, _, _, hh, _⟩ := h
  have h0 := hg.1
  have hAA : coeff [0, 0] Φ = 0 := by
    have h1 := hg.coeff_sq 0
    rw [hA, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBB : coeff [1, 1] Φ = 0 := by
    have h1 := hg.coeff_sq 1
    rw [hB, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBA : coeff [1, 0] Φ = -coeff [0, 1] Φ := by
    have h1 := hg.coeff_add_coeff 0 1
    rw [hA, zero_mul] at h1
    linear_combination h1
  have hΦ := fun i j k : Fin 3 => hasExpansion_opEval_of_coeff
    (raisesDegree_pair (infBraid K 3 i j) (infBraid K 3 j k)) h0 hA hB hAA hBB hBA
  have hE := fun a : Fin 3 → Ass K (Fin 3) => hasExpansion_tanExp ((1 / 2 : K) • a)
  have hL := hE (infBraid K 3 0 2 + infBraid K 3 1 2)
  have hR := ((((hΦ 1 0 2).mul (hE (infBraid K 3 0 2))).mul (hΦ 0 2 1)).mul
    (hE (infBraid K 3 1 2))).mul (hΦ 2 1 0)
  have key := hL.coeff_add_eq_of_sub_eq_zero hR hh 0 (w := [0, 2, 1]) (by simp)
  simp [tupleDer_smul, tupleDer_add, tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul,
    mul_add, add_mul, mul_assoc, smul_sub, smul_add, coeff_gen_mul, coeff_mul_gen, coeff_gen] at key
  linear_combination (1 / 3 : K) * key

/-- The inversion relation for the operators `Φ^{i,j,k}` of a Drinfeld associator:
`Φ^{k,j,i}` is the inverse of `Φ^{i,j,k}`. -/
theorem IsDrinfeldAssociator.assocAut_mul_assocAut {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) {n : ℕ} (i j k : Fin n) :
    assocAut Φ i j k * assocAut Φ k j i = 1 ∧ assocAut Φ k j i * assocAut Φ i j k = 1 := by
  have hb : (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) =
      fun x => gen ((![1, 0] : Fin 2 → Fin 2) x) := by
    funext x
    fin_cases x <;> rfl
  have hN := raisesDegree_pair (infBraid K n i j) (infBraid K n j k)
  have e : assocAut Φ k j i = assocAut (subst ![gen 1, gen 0] Φ) i j k := by
    unfold assocAut
    rw [hb, opEval_subst_gen, infBraid_comm n k j, infBraid_comm n j i]
    congr 1
    funext x
    fin_cases x <;> rfl
  have h1 := h.2.1
  have h2 := Ass.mul_eq_one_comm_of_coeff_nil h.1.1 h1
  rw [e]
  unfold assocAut
  rw [← opEval_mul hN, ← opEval_mul hN, h1, h2, opEval_one]
  exact ⟨rfl, rfl⟩

/-- The logarithm of a Drinfeld associator `Φ` is a Lie series, and `Φ` has constant term
`1`. -/
theorem IsDrinfeldAssociator.log_mem_lie {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ) :
    component (gradedPart K (Fin 2)) 0 Φ = 1 ∧ GradedCompletion.log Φ ∈ lie K (Fin 2) :=
  (Ass.isGroupLike_iff_log_mem_lie Φ).1 ((Ass.isGroupLike_iff_comul Φ).1 h.1)

/-- The logarithm of a Drinfeld associator starts as `-[A, B] / 24`. -/
theorem IsDrinfeldAssociator.log_sub_mem_degreeGE_three {Φ : Ass K (Fin 2)}
    (h : IsDrinfeldAssociator Φ) :
    GradedCompletion.log Φ - (-(1 / 24) : K) • (gen 0 * gen 1 - gen 1 * gen 0) ∈
      degreeGE (gradedPart K (Fin 2)) 3 := by
  have hA := h.coeff_letter 0
  have hB := h.coeff_letter 1
  have hAB := h.coeff_AB
  have hg := h.1
  have hAA : coeff [0, 0] Φ = 0 := by
    have h1 := hg.coeff_sq 0
    rw [hA, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBB : coeff [1, 1] Φ = 0 := by
    have h1 := hg.coeff_sq 1
    rw [hB, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBA : coeff [1, 0] Φ = 1 / 24 := by
    have h1 := hg.coeff_add_coeff 0 1
    rw [hA, zero_mul, hAB] at h1
    linear_combination h1
  have h2 := log_mem_degreeGE_two h.coeff_letter
  rw [mem_degreeGE_iff_coeff] at h2 ⊢
  intro w hw
  match w, hw with
  | [], _ =>
    rw [map_sub, h2 [] (by simp), map_smul]
    simp [coeff_gen_mul]
  | [x], _ =>
    rw [map_sub, h2 [x] (by simp), map_smul]
    simp [coeff_gen_mul, coeff_gen]
  | [x, y], _ =>
    rw [map_sub, coeff_pair_log h.log_mem_lie.1 h.coeff_letter, map_smul]
    fin_cases x <;> fin_cases y <;>
      simp [coeff_gen_mul, coeff_gen, hAA, hBB, hAB, hBA]
  | _ :: _ :: _ :: _, hw => simp at hw; omega

/-! ### Cofaces of infinitesimal braids -/

omit [CharZero K] in
/-- The image of `t^{i,j}` under a coface map: at a strand sent to `i` stands the sum of the
new variables of the strands sent to `j`, and conversely. -/
theorem ins_infBraid {m n : ℕ} (s : Fin n → Option (Fin m)) (i j : Fin m) :
    ins s (infBraid K m i j) = fun p => if s p = some i then strandSum K s j
      else if s p = some j then strandSum K s i else 0 := by
  funext p
  cases h : s p with
  | none => rw [ins_apply_of_eq_none _ h]; simp
  | some l =>
    rw [ins_apply_of_eq_some _ h]
    unfold infBraid
    by_cases h1 : l = i
    · subst h1
      simp [subst_gen_of_coeff_nil (coeff_nil_strandSum s j)]
    · by_cases h2 : l = j
      · subst h2
        simp [h1, subst_gen_of_coeff_nil (coeff_nil_strandSum s i)]
      · simp [h1, h2]

omit [CharZero K] in
/-- The cofaces `t^{12,3} = t^{1,3} + t^{2,3}` and `t^{3,4}` of `t^{1,2}` and `t^{2,3}`. -/
theorem ins_infBraid_double_zero :
    ins ![some 0, some 0, some 1, some 2] (infBraid K 3 0 1) =
        infBraid K 4 0 2 + infBraid K 4 1 2 ∧
      ins ![some 0, some 0, some 1, some 2] (infBraid K 3 1 2) = infBraid K 4 2 3 := by
  constructor <;> rw [ins_infBraid] <;> funext p <;> fin_cases p <;>
    simp [strandSum, infBraid, Finset.sum_filter, Fin.sum_univ_four]

omit [CharZero K] in
/-- The cofaces `t^{1,2}` and `t^{2,34} = t^{2,3} + t^{2,4}` of `t^{1,2}` and `t^{2,3}`. -/
theorem ins_infBraid_double_two :
    ins ![some 0, some 1, some 2, some 2] (infBraid K 3 0 1) = infBraid K 4 0 1 ∧
      ins ![some 0, some 1, some 2, some 2] (infBraid K 3 1 2) =
        infBraid K 4 1 2 + infBraid K 4 1 3 := by
  constructor <;> rw [ins_infBraid] <;> funext p <;> fin_cases p <;>
    simp [strandSum, infBraid, Finset.sum_filter, Fin.sum_univ_four]

omit [CharZero K] in
/-- The cofaces `t^{1,23} = t^{1,2} + t^{1,3}` and `t^{23,4} = t^{2,4} + t^{3,4}` of `t^{1,2}`
and `t^{2,3}`. -/
theorem ins_infBraid_double_one :
    ins ![some 0, some 1, some 1, some 2] (infBraid K 3 0 1) =
        infBraid K 4 0 1 + infBraid K 4 0 2 ∧
      ins ![some 0, some 1, some 1, some 2] (infBraid K 3 1 2) =
        infBraid K 4 1 3 + infBraid K 4 2 3 := by
  constructor <;> rw [ins_infBraid] <;> funext p <;> fin_cases p <;>
    simp [strandSum, infBraid, Finset.sum_filter, Fin.sum_univ_four]

omit [CharZero K] in
/-- The images of `t^{1,2}` and `t^{2,3}` in four variables, on the first three strands. -/
theorem ins_infBraid_last :
    ins ![some 0, some 1, some 2, none] (infBraid K 3 0 1) = infBraid K 4 0 1 ∧
      ins ![some 0, some 1, some 2, none] (infBraid K 3 1 2) = infBraid K 4 1 2 := by
  constructor <;> rw [ins_infBraid] <;> funext p <;> fin_cases p <;>
    simp [strandSum, infBraid, Finset.sum_filter, Fin.sum_univ_four]

omit [CharZero K] in
/-- The images of `t^{1,2}` and `t^{2,3}` in four variables, on the last three strands. -/
theorem ins_infBraid_first :
    ins ![none, some 0, some 1, some 2] (infBraid K 3 0 1) = infBraid K 4 1 2 ∧
      ins ![none, some 0, some 1, some 2] (infBraid K 3 1 2) = infBraid K 4 2 3 := by
  constructor <;> rw [ins_infBraid] <;> funext p <;> fin_cases p <;>
    simp [strandSum, infBraid, Finset.sum_filter, Fin.sum_univ_four]

omit [CharZero K] in
/-- The images of `t^{1,2}` and `t^{2,3}` under the exchange of the first and third strands. -/
theorem ins_infBraid_reverse :
    ins ![some 2, some 1, some 0] (infBraid K 3 0 1) = infBraid K 3 2 1 ∧
      ins ![some 2, some 1, some 0] (infBraid K 3 1 2) = infBraid K 3 1 0 := by
  constructor <;> rw [ins_infBraid] <;> funext p <;> fin_cases p <;>
    simp [strandSum, infBraid, Finset.sum_filter, Fin.sum_univ_three]

/-! ### The associator as a tangential automorphism -/

omit [CharZero K] in
/-- The tangential derivations of a pair of tuples. -/
theorem tupleDer_pair {n : ℕ} (a b : Fin n → Ass K (Fin n)) :
    (fun y : Fin 2 => tupleDer ((![a, b] : Fin 2 → Fin n → Ass K (Fin n)) y)) =
      ![tupleDer a, tupleDer b] := by
  funext y
  fin_cases y <;> rfl

/-- The exponential of the value of the logarithm of `Φ` at a pair of tuples is the value of `Φ`
at their tangential derivations. -/
theorem tanExp_lieEval_log {Φ : Ass K (Fin 2)} (h0 : component (gradedPart K (Fin 2)) 0 Φ = 1)
    (hlie : GradedCompletion.log Φ ∈ lie K (Fin 2)) {n : ℕ} {a b : Fin n → Ass K (Fin n)}
    (ha : a ∈ tupleDegGE K n 1) (hb : b ∈ tupleDegGE K n 1) :
    tanExp (lieEval (GradedCompletion.log Φ) ![a, b]) = opEval Φ ![tupleDer a, tupleDer b] := by
  have hc : ∀ y : Fin 2,
      (![a, b] : Fin 2 → Fin n → Ass K (Fin n)) y ∈ tupleDegGE K n 1 := by
    intro y
    fin_cases y
    exacts [ha, hb]
  rw [tanExp_lieEval hlie hc, exp_log h0, tupleDer_pair]

omit [CharZero K] in
/-- A coface of the value of a series at a pair of tuples. -/
theorem ins_lieEval_pair {m n : ℕ} (s : Fin n → Option (Fin m)) (Λ : Ass K (Fin 2))
    (a b : Fin m → Ass K (Fin m)) :
    ins s (lieEval Λ ![a, b]) = lieEval Λ ![ins s a, ins s b] := by
  rw [ins_lieEval]
  congr 1
  funext y
  fin_cases y <;> rfl

omit [CharZero K] in
/-- The value of the functional `π` on the bracket `[t^{1,2}, t^{2,3}]`. -/
theorem piTwo_tbr_infBraid :
    piTwo (tbr (infBraid K 3 0 1) (infBraid K 3 1 2)) = -3 := by
  simp [piTwo_apply, tbr, infBraid, tupleDer_gen, coeff_mul_gen, coeff_gen]
  norm_num

omit [CharZero K] in
/-- The functional `π` only sees the part of degree two. -/
theorem piTwo_homTuple_two (a : Fin 3 → Ass K (Fin 3)) : piTwo (homTuple 2 a) = piTwo a := by
  simp [piTwo_apply, coeff_homComp]

omit [CharZero K] in
/-- The functional `π` vanishes on the tuples that start in degree three. -/
theorem piTwo_eq_zero_of_mem_tupleDegGE {a : Fin 3 → Ass K (Fin 3)}
    (ha : a ∈ tupleDegGE K 3 3) : piTwo a = 0 := by
  have h := fun k => Ass.mem_degreeGE_iff_coeff.1 (mem_tupleDegGE_iff.1 ha k)
  rw [piTwo_apply, h 0 [1, 2] (by simp), h 1 [2, 0] (by simp), h 2 [0, 1] (by simp)]
  simp

/-- **The associator as a tangential automorphism.** For a Drinfeld associator `Φ`, the tuple
`ψ = (log Φ)(t^{1,2}, t^{2,3})` is a tangential derivation in three variables whose exponential
is the operator `Φ^{1,2,3}`; it starts in degree two, kills `x + y + z`, has `j(exp ψ) = 0`, its
part of degree two has `π = 1 / 8`, and its exponential satisfies the inversion and pentagon
relations. -/
theorem exists_tder_assocAut {Φ : Ass K (Fin 2)} (h : IsDrinfeldAssociator Φ) :
    ∃ ψ ∈ tder K 3,
      tanExp ψ = assocAut Φ 0 1 2 ∧ ψ ∈ tupleDegGE K 3 2 ∧
      tupleDer ψ (gen 0 + gen 1 + gen 2) = 0 ∧ jac ψ = 0 ∧ piTwo (homTuple 2 ψ) = 1 / 8 ∧
      tanExp (ins ![some 2, some 1, some 0] ψ) * tanExp ψ = 1 ∧
      tanExp (ins ![some 0, some 0, some 1, some 2] ψ) *
          tanExp (ins ![some 0, some 1, some 2, some 2] ψ) =
        tanExp (ins ![some 0, some 1, some 2, none] ψ) *
          tanExp (ins ![some 0, some 1, some 1, some 2] ψ) *
          tanExp (ins ![none, some 0, some 1, some 2] ψ) := by
  obtain ⟨h0, hlie⟩ := h.log_mem_lie
  have hT3 : ∀ {i j : Fin 3}, i ≠ j → infBraid K 3 i j ∈ tupleDegGE K 3 1 := fun hij =>
    tder_le_tupleDegGE_one _ (infBraid_mem_tder hij)
  have hT4 : ∀ {i j : Fin 4}, i ≠ j → infBraid K 4 i j ∈ tupleDegGE K 4 1 := fun hij =>
    tder_le_tupleDegGE_one _ (infBraid_mem_tder hij)
  have ht : ∀ y : Fin 2, (![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) y ∈ tder K 3 := by
    intro y
    fin_cases y
    exacts [infBraid_mem_tder (by decide), infBraid_mem_tder (by decide)]
  have ht1 : ∀ y : Fin 2, (![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) y ∈ tupleDegGE K 3 1 := fun y =>
    tder_le_tupleDegGE_one _ (ht y)
  have hd : ∀ y : Fin 2, div ((![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) y) = 0 := by
    intro y
    fin_cases y
    exacts [div_infBraid (by decide), div_infBraid (by decide)]
  have hmem := lieEval_mem_tder (GradedCompletion.log Φ) ht
  refine ⟨lieEval (GradedCompletion.log Φ) ![infBraid K 3 0 1, infBraid K 3 1 2], hmem,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tanExp_lieEval_log h0 hlie (hT3 (by decide)) (hT3 (by decide))]
    rfl
  · exact lieEval_mem_tupleDegGE _ (log_mem_degreeGE_two h.coeff_letter) ht1
  · rw [tupleDer_lieEval hlie ht1]
    refine opEval_apply_eq_zero ?_ (coeff_nil_of_mem_lie hlie)
    intro y
    fin_cases y
    · change tupleDer (infBraid K 3 0 1) (gen 0 + gen 1 + gen 2) = 0
      rw [map_add, map_add, tupleDer_infBraid_gen, tupleDer_infBraid_gen, tupleDer_infBraid_gen]
      simp
    · change tupleDer (infBraid K 3 1 2) (gen 0 + gen 1 + gen 2) = 0
      rw [map_add, map_add, tupleDer_infBraid_gen, tupleDer_infBraid_gen, tupleDer_infBraid_gen]
      simp
  · exact (jac_eq_zero_iff fun k => coeff_nil_of_mem_tder hmem k).2
      (div_lieEval_eq_zero _ ht hd)
  · rw [piTwo_homTuple_two]
    have hdiff := lieEval_sub_mem_tupleDegGE (GradedCompletion.log Φ)
      ((-(1 / 24) : K) • (gen 0 * gen 1 - gen 1 * gen 0)) h.log_sub_mem_degreeGE_three ht1
    rw [lieEval_smul, lieEval_gen_mul_sub 0 1 ht1] at hdiff
    have hz := piTwo_eq_zero_of_mem_tupleDegGE hdiff
    rw [map_sub, map_smul] at hz
    have hb : piTwo (tbr ((![infBraid K 3 0 1, infBraid K 3 1 2] :
        Fin 2 → Fin 3 → Ass K (Fin 3)) 0) ((![infBraid K 3 0 1, infBraid K 3 1 2] :
        Fin 2 → Fin 3 → Ass K (Fin 3)) 1)) = -3 := piTwo_tbr_infBraid
    rw [hb, smul_eq_mul] at hz
    linear_combination hz
  · rw [ins_lieEval_pair, ins_infBraid_reverse.1, ins_infBraid_reverse.2,
      tanExp_lieEval_log h0 hlie (hT3 (by decide)) (hT3 (by decide)),
      tanExp_lieEval_log h0 hlie (hT3 (by decide)) (hT3 (by decide))]
    exact (h.assocAut_mul_assocAut 0 1 2).2
  · have hpent := h.2.2.1
    unfold IsDrinfeldAssociator.pentagonDefect assocAut at hpent
    rw [ins_lieEval_pair, ins_lieEval_pair, ins_lieEval_pair, ins_lieEval_pair, ins_lieEval_pair,
      ins_infBraid_double_zero.1, ins_infBraid_double_zero.2, ins_infBraid_double_two.1,
      ins_infBraid_double_two.2, ins_infBraid_double_one.1, ins_infBraid_double_one.2,
      ins_infBraid_last.1, ins_infBraid_last.2, ins_infBraid_first.1, ins_infBraid_first.2,
      tanExp_lieEval_log h0 hlie
        ((tupleDegGE K 4 1).add_mem (hT4 (by decide)) (hT4 (by decide))) (hT4 (by decide)),
      tanExp_lieEval_log h0 hlie (hT4 (by decide))
        ((tupleDegGE K 4 1).add_mem (hT4 (by decide)) (hT4 (by decide))),
      tanExp_lieEval_log h0 hlie (hT4 (by decide)) (hT4 (by decide)),
      tanExp_lieEval_log h0 hlie
        ((tupleDegGE K 4 1).add_mem (hT4 (by decide)) (hT4 (by decide)))
        ((tupleDegGE K 4 1).add_mem (hT4 (by decide)) (hT4 (by decide))),
      tanExp_lieEval_log h0 hlie (hT4 (by decide)) (hT4 (by decide))]
    exact sub_eq_zero.1 hpent

end KV
