/-
The adjoint action on the extra letter and the divergence of tuples of Lie series.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceCocycle
import Canon.Lemmas.GoldmanTuraev.Solutions.Jacobian

/-!
# The adjoint action on the extra letter

A series acts on `T` from the right by nested commutators with its letters.  On a tuple of Lie
series the tangential divergence is minus the pair of classes of the action of the ordinary
divergence, and this pair of classes only depends on the class of the series.

## Main definitions

* `GoldmanTuraev.adjointExtra b`: the series `T · b` of nested commutators.

## Main results

* `GoldmanTuraev.pairClass_tdivLift_of_mem_lie`: the two divergences of a tuple of Lie series.
* `GoldmanTuraev.pairClass_adjointExtra_congr`: the pair of classes only sees the class.
* `GoldmanTuraev.tupleDer_adjointExtra`: the action commutes with derivations of Lie tuples.
* `GoldmanTuraev.pairClass_tupleDer_adjointExtra_pow`: powers that derivations kill.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- The extra letter acted on by the nested commutators of a word. -/
abbrev nestedExtra (w : List (Fin n)) : Ass K (Fin (n + 1)) :=
  w.foldl (fun g i => g * extend (Ass.gen i) - extend (Ass.gen i) * g) extra

/-- The series `T · b`: the letters act from the right by commutators. -/
def adjointExtra : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
  Ass.extend ((basisFreeMonoid K (Fin n)).constr K fun w => nestedExtra (FreeMonoid.toList w))

theorem nestedExtra_append_singleton (w : List (Fin n)) (i : Fin n) :
    (nestedExtra (w ++ [i]) : Ass K (Fin (n + 1))) =
      nestedExtra w * extend (Ass.gen i) - extend (Ass.gen i) * nestedExtra w := by
  rw [nestedExtra, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem nestedExtra_mem_degreeGE (w : List (Fin n)) :
    (nestedExtra w : Ass K (Fin (n + 1))) ∈ degreeGE (gradedPart K (Fin (n + 1))) (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => exact Ass.gen_mem_degreeGE_one _
  | append_singleton w i ih =>
    have hx : (extend (Ass.gen i) : Ass K (Fin (n + 1))) ∈
        degreeGE (gradedPart K (Fin (n + 1))) 1 :=
      Ass.subst_mem_degreeGE _ (Ass.gen_mem_degreeGE_one i)
    rw [nestedExtra_append_singleton, List.length_append, List.length_singleton]
    exact Submodule.sub_mem _ (Ass.mul_mem_degreeGE ih hx)
      (Ass.degreeGE_antitone (by omega) (Ass.mul_mem_degreeGE hx ih))

theorem adjointExtra_mem_degreeGE {b : Ass K (Fin n)} {m : ℕ}
    (hb : b ∈ degreeGE (gradedPart K (Fin n)) m) :
    adjointExtra b ∈ degreeGE (gradedPart K (Fin (n + 1))) m :=
  Ass.extend_mem_degreeGE _ hb

theorem adjointExtra_word (w : List (Fin n)) :
    adjointExtra (word w : Ass K (Fin n)) = nestedExtra w := by
  have h : (word w : Ass K (Fin n)) =
      FreeAlgebra.lift K Ass.gen (basisFreeMonoid K (Fin n) (FreeMonoid.ofList w)) := by
    rw [KV.lift_basisFreeMonoid, FreeMonoid.toList_ofList]
  rw [h, adjointExtra, Ass.extend_lift_gen, Module.Basis.constr_basis, FreeMonoid.toList_ofList]
  intro d a ha
  rw [gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v, hv, rfl⟩ := ha
    have hv : v.length = d := hv
    subst hv
    rw [Module.Basis.constr_basis]
    exact Ass.degreeGE_antitone (Nat.le_succ _) (nestedExtra_mem_degreeGE (FreeMonoid.toList v))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha

theorem adjointExtra_one : adjointExtra (1 : Ass K (Fin n)) = extra := by
  simpa [word] using adjointExtra_word (K := K) (n := n) []

theorem isLinearExtra_adjointExtra (b : Ass K (Fin n)) : IsLinearExtra (adjointExtra b) := by
  refine isLinearExtra_of_words (fun _ _ hf => adjointExtra_mem_degreeGE hf) (fun w => ?_) b
  rw [adjointExtra_word]
  induction w using List.reverseRecOn with
  | nil => exact isLinearExtra_extra
  | append_singleton w i ih =>
    rw [nestedExtra_append_singleton]
    exact (ih.mul_extend _).sub (ih.extend_mul _)

theorem adjointExtra_mul_gen (a : Ass K (Fin n)) (i : Fin n) :
    adjointExtra (a * Ass.gen i) =
      adjointExtra a * extend (Ass.gen i) - extend (Ass.gen i) * adjointExtra a := by
  refine LinearMap.congr_fun (linearMap_eq_of_words
    (φ := adjointExtra ∘ₗ LinearMap.mulRight K (Ass.gen i))
    (ψ := (LinearMap.mulRight K (extend (Ass.gen i)) - LinearMap.mulLeft K (extend (Ass.gen i))) ∘ₗ
      adjointExtra) (fun m f hf => adjointExtra_mem_degreeGE (Ass.mul_mem_degreeGE_left hf _))
    (fun m f hf => Submodule.sub_mem _
      (Ass.mul_mem_degreeGE_left (adjointExtra_mem_degreeGE hf) _)
      (Ass.mul_mem_degreeGE_right _ (adjointExtra_mem_degreeGE hf))) fun w => ?_) a
  have e : (word w : Ass K (Fin n)) * Ass.gen i = word (w ++ [i]) := by simp [word]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, e, adjointExtra_word, nestedExtra_append_singleton]

/-- The action of a product: the action of the second factor on that of the first. -/
theorem adjointExtra_mul (a b : Ass K (Fin n)) :
    adjointExtra (a * b) = insertExtra (adjointExtra a) (adjointExtra b) := by
  refine LinearMap.congr_fun (linearMap_eq_of_words
    (φ := adjointExtra ∘ₗ LinearMap.mulLeft K a)
    (ψ := insertExtra (adjointExtra a) ∘ₗ adjointExtra)
    (fun m f hf => adjointExtra_mem_degreeGE (Ass.mul_mem_degreeGE_right _ hf))
    (fun m f hf => Ass.der_mem_degreeGE _ (adjointExtra_mem_degreeGE hf)) fun w => ?_) b
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, adjointExtra_word]
  induction w using List.reverseRecOn with
  | nil => simp [word, nestedExtra, insertExtra_extra (isLinearExtra_adjointExtra a).coeff_nil]
  | append_singleton w i ih =>
    have e : a * word (w ++ [i]) = a * word w * Ass.gen i := by simp [word, mul_assoc]
    rw [e, adjointExtra_mul_gen, ih, nestedExtra_append_singleton,
      (insertExtra _).map_sub, insertExtra_mul_extend, insertExtra_extend_mul]

/-! ### Lie series -/

/-- Two linear maps that lower degrees by one at most agree on Lie series if they agree on Lie
polynomials. -/
theorem apply_eq_of_mem_lie {X : Type*} {φ ψ : Ass K (Fin n) →ₗ[K] Ass K X}
    (hφ : ∀ m, ∀ f ∈ degreeGE (gradedPart K (Fin n)) (m + 1), φ f ∈ degreeGE (gradedPart K X) m)
    (hψ : ∀ m, ∀ f ∈ degreeGE (gradedPart K (Fin n)) (m + 1), ψ f ∈ degreeGE (gradedPart K X) m)
    (h : ∀ p ∈ LieSubalgebra.lieSpan K (FreeAlgebra K (Fin n)) (Set.range (FreeAlgebra.ι K)),
      φ (FreeAlgebra.lift K Ass.gen p) = ψ (FreeAlgebra.lift K Ass.gen p))
    {a : Ass K (Fin n)} (ha : a ∈ lie K (Fin n)) : φ a = ψ a := by
  refine Ass.ext fun w => ?_
  have hP := h _ (sum_mem fun d (_ : d ∈ range (w.length + 2)) => mem_lie_iff.1 ha d)
  have hd := Ass.sub_lift_gen_mem_degreeGE a (w.length + 2)
  have h1 := hφ (w.length + 1) _ hd
  have h2 := hψ (w.length + 1) _ hd
  rw [map_sub] at h1 h2
  rw [Ass.coeff_eq_of_sub_mem_degreeGE h1 (Nat.lt_succ_self _),
    Ass.coeff_eq_of_sub_mem_degreeGE h2 (Nat.lt_succ_self _), hP]

theorem adjointExtra_commutator {P Q : Ass K (Fin n)}
    (hp : adjointExtra P = extra * extend P - extend P * extra)
    (hq : adjointExtra Q = extra * extend Q - extend Q * extra) :
    adjointExtra (P * Q - Q * P) =
      extra * extend (P * Q - Q * P) - extend (P * Q - Q * P) * extra := by
  have hP := (isLinearExtra_adjointExtra P).coeff_nil
  have hQ := (isLinearExtra_adjointExtra Q).coeff_nil
  rw [hp] at hP
  rw [hq] at hQ
  rw [map_sub, map_sub, adjointExtra_mul, adjointExtra_mul, hp, hq,
    insertExtra_extra_commutator hP, insertExtra_extra_commutator hQ, extend_mul, extend_mul]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

/-- A Lie series acts on the extra letter by its commutator. -/
theorem adjointExtra_of_mem_lie {a : Ass K (Fin n)} (ha : a ∈ lie K (Fin n)) :
    adjointExtra a = extra * extend a - extend a * extra := by
  refine apply_eq_of_mem_lie
    (ψ := (LinearMap.mulLeft K extra - LinearMap.mulRight K extra) ∘ₗ extend)
    (fun m f hf => Ass.degreeGE_antitone (Nat.le_succ m) (adjointExtra_mem_degreeGE hf))
    (fun m f hf => by
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply]
      exact Ass.degreeGE_antitone (Nat.le_succ m) (Submodule.sub_mem _
        (Ass.mul_mem_degreeGE_right _ (Ass.subst_mem_degreeGE _ hf))
        (Ass.mul_mem_degreeGE_left (Ass.subst_mem_degreeGE _ hf) _)))
    (fun p hp => ?_) ha
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    rw [FreeAlgebra.lift_ι_apply, ← one_mul (Ass.gen i : Ass K (Fin n)), adjointExtra_mul_gen,
      one_mul, adjointExtra_one]
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add, hp, hq, mul_add, add_mul]
    abel
  | smul c p _ hp => simp only [map_smul, hp, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie p q _ _ hp hq =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul]
    exact adjointExtra_commutator hp hq

theorem leftDeriv_mem_degreeGE (k : Fin n) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) (m + 1)) :
    leftDeriv k f ∈ degreeGE (gradedPart K (Fin n)) m :=
  Ass.mem_degreeGE_iff_coeff.2 fun w hw => by
    rw [coeff_leftDeriv]
    exact Ass.mem_degreeGE_iff_coeff.1 hf _ (by simp; omega)

theorem leftDeriv_mul (k : Fin n) (a b : Ass K (Fin n)) :
    leftDeriv k (a * b) = leftDeriv k a * b + Ass.coeff [] a • leftDeriv k b := by
  refine Ass.ext fun w => ?_
  rw [coeff_leftDeriv, map_add, map_smul, smul_eq_mul, coeff_leftDeriv, Ass.coeff_mul,
    Ass.coeff_mul, List.length_cons, Finset.sum_range_succ']
  simp [coeff_leftDeriv]

theorem doubleDeriv_commutator {P Q : Ass K (Fin n)} (hP : P ∈ lie K (Fin n))
    (hQ : Q ∈ lie K (Fin n)) {k : Fin n} (hp : doubleDeriv k P = adjointExtra (leftDeriv k P))
    (hq : doubleDeriv k Q = adjointExtra (leftDeriv k Q)) :
    doubleDeriv k (P * Q - Q * P) = adjointExtra (leftDeriv k (P * Q - Q * P)) := by
  rw [map_sub, map_sub, map_sub, doubleDeriv_mul, doubleDeriv_mul, leftDeriv_mul, leftDeriv_mul,
    coeff_nil_of_mem_lie hP, coeff_nil_of_mem_lie hQ, zero_smul, zero_smul, add_zero, add_zero,
    adjointExtra_mul, adjointExtra_mul, adjointExtra_of_mem_lie hP, adjointExtra_of_mem_lie hQ,
    insertExtra_extra_commutator (isLinearExtra_adjointExtra _).coeff_nil,
    insertExtra_extra_commutator (isLinearExtra_adjointExtra _).coeff_nil, hp, hq]
  abel

/-- The double derivative of a Lie series, from the first letters. -/
theorem doubleDeriv_eq_adjointExtra {a : Ass K (Fin n)} (ha : a ∈ lie K (Fin n)) (k : Fin n) :
    doubleDeriv k a = adjointExtra (leftDeriv k a) := by
  refine apply_eq_of_mem_lie (ψ := adjointExtra ∘ₗ leftDeriv k)
    (fun m f hf => Ass.degreeGE_antitone (Nat.le_succ m) (doubleDeriv_mem_degreeGE k hf))
    (fun m f hf => by
      rw [LinearMap.comp_apply]
      exact adjointExtra_mem_degreeGE (leftDeriv_mem_degreeGE k hf)) (fun p hp => ?_) ha
  rw [LinearMap.comp_apply]
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    have e : leftDeriv k (Ass.gen i : Ass K (Fin n)) = if i = k then 1 else 0 :=
      Ass.ext fun w => by
        rw [coeff_leftDeriv, Ass.coeff_gen]
        split_ifs <;> simp_all [Ass.coeff_one]
    rw [FreeAlgebra.lift_ι_apply, doubleDeriv_gen, e, apply_ite adjointExtra, adjointExtra_one,
      map_zero]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq]
  | smul c p _ hp => simp only [map_smul, hp]
  | lie p q hp' hq' hp hq =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul]
    exact doubleDeriv_commutator (lift_gen_mem_lie hp') (lift_gen_mem_lie hq') hp hq

/-- The tangential divergence of a tuple of Lie series is minus the action of its divergence. -/
theorem pairClass_tdivLift_of_mem_lie {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, u k ∈ lie K (Fin n)) :
    pairClass (tdivLift u) = -pairClass (adjointExtra (∑ k, Ass.gen k * leftDeriv k (u k))) := by
  rw [tdivLift_apply, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adjointExtra_mul, adjointExtra_of_mem_lie (gen_mem_lie k),
    pairClass_insertExtra_comm
      ((isLinearExtra_extra.mul_extend _).sub (isLinearExtra_extra.extend_mul _))
      (isLinearExtra_adjointExtra _),
    insertExtra_extra_commutator (isLinearExtra_adjointExtra _).coeff_nil,
    ← doubleDeriv_eq_adjointExtra (hu k), map_sub, map_sub, neg_sub]

/-! ### Classes -/

/-- A linear functional that only sees finitely many degrees and the cyclic word of a word factors
through the class. -/
theorem apply_eq_zero_of_cyclicClass_eq_zero (N : ℕ) {φ : Ass K (Fin n) →ₗ[K] K}
    (hφ : ∀ f ∈ degreeGE (gradedPart K (Fin n)) N, φ f = 0)
    (hrot : ∀ p p' : List (Fin n), (↑p : Cycle (Fin n)) = ↑p' → φ (word p) = φ (word p'))
    {b : Ass K (Fin n)} (h0 : Ass.cyclicClass b = 0) : φ b = 0 := by
  let S : Finset (Cycle (Fin n)) := (range N).biUnion (cyclicWords n)
  have hmem : ∀ c : Cycle (Fin n), c ∈ S ↔ c.length < N := fun c => by
    simp [S, mem_cyclicWords]
  let ψ : Ass K (Fin n) →ₗ[K] K :=
    ∑ c ∈ S, φ (word (cycleWord c)) • (LinearMap.proj c ∘ₗ Ass.cyclicClass)
  have hψ : ψ b = 0 := by
    simp [ψ, h0]
  rw [← hψ]
  refine apply_eq_of_words N hφ (fun g hg => ?_) (fun w => ?_) b
  · simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply]
    refine sum_eq_zero fun c hc => ?_
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Ass.cyclicClass_apply,
      sum_eq_zero fun w hw => Ass.mem_degreeGE_iff_coeff.1 hg w ?_, smul_zero]
    rw [← Cycle.length_coe, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]
    exact (hmem c).1 hc
  simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Ass.cyclicClass_prod_gen, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq, hmem, Cycle.length_coe]
  split_ifs with hw
  · exact hrot _ _ (coe_cycleWord _).symm
  · exact hφ _ (Ass.degreeGE_antitone (not_lt.1 hw) (word_mem_degreeGE w))

/-- The pair of classes of the action of a series only sees the class of the series. -/
theorem pairClass_adjointExtra_congr {a b : Ass K (Fin n)}
    (h : Ass.cyclicClass a = Ass.cyclicClass b) :
    pairClass (adjointExtra a) = pairClass (adjointExtra b) := by
  have h0 : Ass.cyclicClass (a - b) = 0 := by rw [map_sub, h, sub_self]
  funext cd
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub, ← map_sub]
  refine apply_eq_zero_of_cyclicClass_eq_zero (φ := LinearMap.proj cd ∘ₗ pairClass ∘ₗ adjointExtra)
    (cd.1.length + cd.2.length + 2)
    (fun g hg => pairClass_eq_zero_of_mem (adjointExtra_mem_degreeGE hg) cd (by omega))
    (fun p p' hp => ?_) h0
  refine apply_word_eq_of_coe_eq (fun a b => ?_) hp
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, adjointExtra_mul,
    pairClass_insertExtra_comm (isLinearExtra_adjointExtra a) (isLinearExtra_adjointExtra b)]

theorem coeff_extra_cons_adjointExtra (b : Ass K (Fin n)) (q : List (Fin n)) :
    Ass.coeff (Fin.last n :: q.map Fin.castSucc) (adjointExtra b) = Ass.coeff q b := by
  refine apply_eq_of_words (φ := Ass.coeff (Fin.last n :: q.map Fin.castSucc) ∘ₗ adjointExtra)
    (ψ := Ass.coeff q) (q.length + 2)
    (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (adjointExtra_mem_degreeGE hg)
      (Fin.last n :: q.map Fin.castSucc) (by simp))
    (fun g hg => Ass.mem_degreeGE_iff_coeff.1 hg q (by omega)) (fun w => ?_) b
  rw [LinearMap.comp_apply, adjointExtra_word, Ass.coeff_prod_map_gen]
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    simp only [nestedExtra, List.foldl_nil, extra, Ass.coeff_gen]
    rcases q with - | ⟨j, q⟩ <;> simp
  | append_singleton w i ih =>
    rw [nestedExtra_append_singleton, map_sub, extend_gen, Ass.coeff_gen_mul, Ass.coeff_mul_gen]
    rcases List.eq_nil_or_concat q with rfl | ⟨l, j, rfl⟩
    · simp [(Fin.castSucc_ne_last i).symm]
    · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
        List.head?_cons, Option.some.injEq, if_neg (Fin.castSucc_ne_last i).symm, sub_zero]
      rw [← List.cons_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        List.dropLast_concat]
      simp only [Option.some.injEq, Fin.castSucc_inj]
      by_cases hji : j = i
      · subst hji
        simp [ih]
      · simp [hji]

/-- The action commutes with the derivations of tuples of Lie series. -/
theorem tupleDer_adjointExtra {w : Fin n → Ass K (Fin n)} (hw : ∀ k, w k ∈ lie K (Fin n))
    (b : Ass K (Fin n)) :
    tupleDer (extendTuple w) (adjointExtra b) = adjointExtra (tupleDer w b) := by
  refine LinearMap.congr_fun (linearMap_eq_of_words
    (φ := KV.tupleDer (extendTuple w) ∘ₗ adjointExtra) (ψ := adjointExtra ∘ₗ KV.tupleDer w)
    (fun m f hf => tupleDer_mem_degreeGE _ (adjointExtra_mem_degreeGE hf))
    (fun m f hf => adjointExtra_mem_degreeGE (tupleDer_mem_degreeGE _ hf)) fun v => ?_) b
  simp only [LinearMap.comp_apply]
  induction v using List.reverseRecOn with
  | nil => simp [word, tupleDer_one, adjointExtra_one, tupleDer_extendTuple_extra]
  | append_singleton v i ih =>
    have e : (word (v ++ [i]) : Ass K (Fin n)) = word v * Ass.gen i := by simp [word]
    rw [e, adjointExtra_mul_gen, map_sub, tupleDer_extendTuple_mul_extend,
      tupleDer_extendTuple_extend_mul, tupleDer_mul w, map_add, adjointExtra_mul_gen,
      adjointExtra_mul, adjointExtra_of_mem_lie (tupleDer_mem_lie hw (gen_mem_lie i)),
      insertExtra_extra_commutator (isLinearExtra_adjointExtra _).coeff_nil, ih]
    abel

/-- A derivation with `W y = [y, v]` kills the pair of classes of the action of the powers of
`y`. -/
theorem pairClass_tupleDer_adjointExtra_pow {y v : Ass K (Fin n)} (hy : y ∈ lie K (Fin n))
    (w : Fin n → Ass K (Fin n)) (h : tupleDer w y = y * v - v * y) (m : ℕ) :
    pairClass (tupleDer (extendTuple w) (adjointExtra (y ^ m))) = 0 := by
  have hcls : ∀ a, Ass.cyclicClass (tupleDer w (y ^ a)) = 0 := fun a => by
    have e : tupleDer w (y ^ a) = y ^ a * v - v * y ^ a := by
      induction a with
      | zero => simp [tupleDer_one]
      | succ a ih =>
        rw [pow_succ, tupleDer_mul, ih, h, mul_sub, sub_mul]
        simp only [mul_assoc]
        abel
    rw [e, map_sub, Ass.cyclicClass_mul_comm, sub_self]
  suffices H : ∀ m a b, pairClass (tupleDer (extendTuple w)
      (extend (y ^ a) * adjointExtra (y ^ m) * extend (y ^ b))) = 0 by
    simpa [extend_one] using H m 0 0
  intro m
  induction m with
  | zero =>
    intro a b
    funext cd
    rw [pow_zero, adjointExtra_one, tupleDer_extendTuple_split, map_add]
    simp [pairClass_split, hcls]
  | succ m ih =>
    intro a b
    have e : extend (y ^ a) * adjointExtra (y ^ (m + 1)) * extend (y ^ b) =
        (extend (y ^ a) * adjointExtra (y ^ m) * extend (y ^ (b + 1)) -
          extend (y ^ (a + 1)) * adjointExtra (y ^ m) * extend (y ^ b) : Ass K (Fin (n + 1))) := by
      rw [pow_succ, adjointExtra_mul, adjointExtra_of_mem_lie hy,
        insertExtra_extra_commutator (isLinearExtra_adjointExtra _).coeff_nil, pow_succ' y b,
        pow_succ y a, extend_mul, extend_mul]
      simp only [mul_sub, sub_mul, mul_assoc]
    rw [e, map_sub, map_sub, ih, ih, sub_self]

/-- Every derivation of a tuple kills the pair of classes of the action of a power of a letter. -/
theorem pairClass_tupleDer_adjointExtra_gen_pow (w : Fin n → Ass K (Fin n)) (i : Fin n) (m : ℕ) :
    pairClass (tupleDer (extendTuple w) (adjointExtra (Ass.gen i ^ m))) = 0 :=
  pairClass_tupleDer_adjointExtra_pow (gen_mem_lie i) w (tupleDer_gen w i) m

/-- A derivation that kills the sum of the letters kills the pair of classes of the action of its
powers. -/
theorem pairClass_tupleDer_adjointExtra_sum_gen_pow {w : Fin n → Ass K (Fin n)}
    (h : tupleDer w (∑ i, Ass.gen i) = 0) (m : ℕ) :
    pairClass (tupleDer (extendTuple w) (adjointExtra ((∑ i, Ass.gen i) ^ m))) = 0 :=
  pairClass_tupleDer_adjointExtra_pow (v := 0)
    (show (∑ i, Ass.gen i : Ass K (Fin n)) ∈ (lie K (Fin n)).toSubmodule from
      Submodule.sum_mem _ fun i _ => gen_mem_lie i) w (by rw [h, mul_zero, zero_mul, sub_zero]) m

end GoldmanTuraev

end
