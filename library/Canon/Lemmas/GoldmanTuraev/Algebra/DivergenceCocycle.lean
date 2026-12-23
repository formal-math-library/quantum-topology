/-
The tangential divergence with the extra letter is a cocycle.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceInsert
import Canon.Lemmas.GoldmanTuraev.Algebra.TupleActionBasic

/-!
# The divergence cocycle with the extra letter

For a tuple `u` the series `∑ k, [xₖ, ∂ₖ uₖ]` in the extra letter has as pair of classes the
tangential divergence of `u`.  A double derivative of the value of a tangential derivation is the
derivation of the double derivative plus substitutions, and with the symmetry of substitution
this makes the tangential divergence a cocycle.

## Main definitions

* `GoldmanTuraev.tdivLift u`: the series `∑ k, [xₖ, ∂ₖ uₖ]`.

## Main results

* `GoldmanTuraev.doubleDeriv_tupleDer`: `∂ₖ` of `W a`.
* `GoldmanTuraev.pairClass_tdivLift_bracketTuple`: the cocycle identity.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The series `∑ k, [xₖ, ∂ₖ uₖ]` in the extra letter, linearly in the tuple `u`. -/
def tdivLift : (Fin n → Ass K (Fin n)) →ₗ[K] Ass K (Fin (n + 1)) :=
  ∑ k, (LinearMap.mulLeft K (extend (Ass.gen k)) - LinearMap.mulRight K (extend (Ass.gen k))) ∘ₗ
    doubleDeriv k ∘ₗ LinearMap.proj k

theorem tdivLift_apply (u : Fin n → Ass K (Fin n)) :
    tdivLift u = ∑ k, (extend (Ass.gen k) * doubleDeriv k (u k) -
      doubleDeriv k (u k) * extend (Ass.gen k)) := by
  simp [tdivLift]

theorem IsLinearExtra.commutator {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f)
    (a : Ass K (Fin n)) :
    IsLinearExtra (GoldmanTuraev.extend a * f - f * GoldmanTuraev.extend a) :=
  (hf.extend_mul a).sub (hf.mul_extend a)

theorem isLinearExtra_tdivLift (u : Fin n → Ass K (Fin n)) : IsLinearExtra (tdivLift u) := by
  rw [tdivLift_apply]
  exact (HasExtraDegree.sum _ fun k _ =>
    ((isLinearExtra_doubleDeriv k (u k)).commutator _).hasExtraDegree).isLinearExtra

/-- `∂ₖ` of the value of the derivation of a tuple: the derivation of `∂ₖ`, plus the series
`∂ₖ (W xⱼ)` put for `T` in `∂ⱼ`. -/
theorem doubleDeriv_tupleDer (w : Fin n → Ass K (Fin n)) (k : Fin n) (a : Ass K (Fin n)) :
    doubleDeriv k (tupleDer w a) = tupleDer (extendTuple w) (doubleDeriv k a) +
      ∑ j, insertExtra (doubleDeriv k (tupleDer w (Ass.gen j))) (doubleDeriv j a) := by
  let φ : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
    doubleDeriv k ∘ₗ KV.tupleDer w - (KV.tupleDer (extendTuple w) ∘ₗ doubleDeriv k +
      ∑ j, insertExtra (doubleDeriv k (tupleDer w (Ass.gen j))) ∘ₗ doubleDeriv j)
  have happ : ∀ f, φ f = doubleDeriv k (tupleDer w f) -
      (tupleDer (extendTuple w) (doubleDeriv k f) +
        ∑ j, insertExtra (doubleDeriv k (tupleDer w (Ass.gen j))) (doubleDeriv j f)) :=
    fun f => by simp only [φ, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.comp_apply]
  have h : φ = 0 := by
    refine eq_zero_of_leibniz_extend (fun m f hf => ?_) (fun a b => ?_) (fun i => ?_)
    · rw [happ]
      exact Submodule.sub_mem _ (doubleDeriv_mem_degreeGE k (tupleDer_mem_degreeGE w hf))
        (Submodule.add_mem _ (tupleDer_mem_degreeGE _ (doubleDeriv_mem_degreeGE k hf))
          (Submodule.sum_mem _ fun j _ => Ass.der_mem_degreeGE _ (doubleDeriv_mem_degreeGE j hf)))
    · simp only [happ, tupleDer_mul, map_add, doubleDeriv_mul, tupleDer_extendTuple_extend,
        insertExtra_extend_mul, insertExtra_mul_extend, Finset.sum_add_distrib, mul_sub, sub_mul,
        mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      abel
    · rw [happ, doubleDeriv_gen, apply_ite (tupleDer (extendTuple w)), map_zero,
        tupleDer_extendTuple_extra, ite_self, zero_add, Finset.sum_eq_single i, doubleDeriv_gen,
        if_pos rfl, insertExtra_extra (isLinearExtra_doubleDeriv _ _).coeff_nil, sub_self]
      · intro j _ hj
        rw [doubleDeriv_gen, if_neg (Ne.symm hj), map_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
  rw [← sub_eq_zero, ← happ, h, LinearMap.zero_apply]

/-- `∂ₖ` of the value of the derivation of a tuple on a letter. -/
theorem doubleDeriv_tupleDer_gen (u : Fin n → Ass K (Fin n)) (k j : Fin n) :
    doubleDeriv k (tupleDer u (Ass.gen j)) =
      (if j = k then extra * extend (u j) - extend (u j) * extra else 0) +
        (extend (Ass.gen j) * doubleDeriv k (u j) - doubleDeriv k (u j) * extend (Ass.gen j)) := by
  rw [tupleDer_gen, map_sub, doubleDeriv_mul, doubleDeriv_mul, doubleDeriv_gen]
  split_ifs
  · abel
  · rw [mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, zero_add, ← sub_eq_add_neg]

theorem insertExtra_commutator (h : Ass K (Fin (n + 1))) (a : Ass K (Fin n))
    (f : Ass K (Fin (n + 1))) :
    insertExtra h (extend a * f - f * extend a) =
      extend a * insertExtra h f - insertExtra h f * extend a := by
  rw [(insertExtra h).map_sub, insertExtra_extend_mul, insertExtra_mul_extend]

theorem insertExtra_extra_commutator {h : Ass K (Fin (n + 1))} (hh : Ass.coeff [] h = 0)
    (a : Ass K (Fin n)) :
    insertExtra h (extra * extend a - extend a * extra) = h * extend a - extend a * h := by
  rw [(insertExtra h).map_sub, insertExtra_mul_extend, insertExtra_extend_mul, insertExtra_extra hh]

theorem tupleDer_extendTuple_commutator (u : Fin n → Ass K (Fin n)) (a : Ass K (Fin n))
    (f : Ass K (Fin (n + 1))) :
    tupleDer (extendTuple u) (extend a * f - f * extend a) =
      (extend a * tupleDer (extendTuple u) f - tupleDer (extendTuple u) f * extend a) +
        (extend (tupleDer u a) * f - f * extend (tupleDer u a)) := by
  rw [map_sub, tupleDer_extendTuple_extend_mul, tupleDer_extendTuple_mul_extend]
  abel

/-- The term `[xₖ, ∂ₖ (U wₖ)]` of the divergence of a bracket, up to pairs of classes. -/
theorem pairClass_commutator_doubleDeriv_tupleDer (u w : Fin n → Ass K (Fin n)) (k : Fin n) :
    pairClass (extend (Ass.gen k) * doubleDeriv k (tupleDer u (w k)) -
        doubleDeriv k (tupleDer u (w k)) * extend (Ass.gen k)) =
      pairClass (tupleDer (extendTuple u) (extend (Ass.gen k) * doubleDeriv k (w k) -
          doubleDeriv k (w k) * extend (Ass.gen k))) +
        pairClass (((extend (Ass.gen k) * doubleDeriv k (w k) -
              doubleDeriv k (w k) * extend (Ass.gen k)) * extend (u k) -
            extend (u k) * (extend (Ass.gen k) * doubleDeriv k (w k) -
              doubleDeriv k (w k) * extend (Ass.gen k))) -
          (extend (tupleDer u (Ass.gen k)) * doubleDeriv k (w k) -
            doubleDeriv k (w k) * extend (tupleDer u (Ass.gen k)))) +
        ∑ j, pairClass (insertExtra
          (extend (Ass.gen j) * doubleDeriv k (u j) - doubleDeriv k (u j) * extend (Ass.gen j))
          (extend (Ass.gen k) * doubleDeriv j (w k) -
            doubleDeriv j (w k) * extend (Ass.gen k))) := by
  set X := (extend (Ass.gen k) : Ass K (Fin (n + 1))) with hX
  set D := doubleDeriv k (w k)
  set c := (extra * extend (u k) - extend (u k) * extra : Ass K (Fin (n + 1)))
  have hD : IsLinearExtra (X * D - D * X) := (isLinearExtra_doubleDeriv k (w k)).commutator _
  have hc : IsLinearExtra c :=
    (isLinearExtra_extra.mul_extend (u k)).sub (isLinearExtra_extra.extend_mul (u k))
  have hsym : pairClass (insertExtra c (X * D - D * X)) =
      pairClass ((X * D - D * X) * extend (u k) - extend (u k) * (X * D - D * X)) := by
    rw [pairClass_insertExtra_comm hc hD, insertExtra_extra_commutator hD.coeff_nil]
  have h0 : doubleDeriv k (tupleDer u (w k)) = tupleDer (extendTuple u) D + (insertExtra c D +
      ∑ j, insertExtra
        (extend (Ass.gen j) * doubleDeriv k (u j) - doubleDeriv k (u j) * extend (Ass.gen j))
        (doubleDeriv j (w k))) := by
    rw [doubleDeriv_tupleDer, Finset.sum_congr rfl fun j _ => by
      rw [doubleDeriv_tupleDer_gen, insertExtra.map_add, LinearMap.add_apply],
      Finset.sum_add_distrib, Finset.sum_eq_single k
        (fun j _ hj => by rw [if_neg hj, map_zero, LinearMap.zero_apply])
        (fun hk => absurd (Finset.mem_univ k) hk), if_pos rfl]
  have e : X * doubleDeriv k (tupleDer u (w k)) - doubleDeriv k (tupleDer u (w k)) * X =
      tupleDer (extendTuple u) (X * D - D * X) -
          (extend (tupleDer u (Ass.gen k)) * D - D * extend (tupleDer u (Ass.gen k))) +
        insertExtra c (X * D - D * X) +
        ∑ j, insertExtra
          (extend (Ass.gen j) * doubleDeriv k (u j) - doubleDeriv k (u j) * extend (Ass.gen j))
          (X * doubleDeriv j (w k) - doubleDeriv j (w k) * X) := by
    rw [h0, Finset.sum_congr rfl fun j _ => insertExtra_commutator _ (Ass.gen k) _]
    simp only [hX, tupleDer_extendTuple_commutator, insertExtra_commutator, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    abel
  rw [e, map_add, map_add, map_sum, hsym]
  simp only [map_sub]
  abel

/-- The series `[xⱼ, ∂ₖ uⱼ]` put for `T` in `[xₖ, ∂ⱼ wₖ]`, as a pair of classes. -/
def crossTerm (u w : Fin n → Ass K (Fin n)) (k j : Fin n) :
    Cycle (Fin n) × Cycle (Fin n) → K :=
  pairClass (insertExtra
    (extend (Ass.gen j) * doubleDeriv k (u j) - doubleDeriv k (u j) * extend (Ass.gen j))
    (extend (Ass.gen k) * doubleDeriv j (w k) - doubleDeriv j (w k) * extend (Ass.gen k)))

theorem crossTerm_comm (u w : Fin n → Ass K (Fin n)) (k j : Fin n) :
    crossTerm u w k j = crossTerm w u j k :=
  pairClass_insertExtra_comm ((isLinearExtra_doubleDeriv _ _).commutator _)
    ((isLinearExtra_doubleDeriv _ _).commutator _)

/-- The terms that do not cancel by symmetry cancel among themselves. -/
theorem commutator_identity {R : Type*} [Ring R] (x a b D E : R) :
    ((x * D - D * x) * a - a * (x * D - D * x) - ((x * a - a * x) * D - D * (x * a - a * x))) -
        ((x * E - E * x) * b - b * (x * E - E * x) -
          ((x * b - b * x) * E - E * (x * b - b * x))) +
      (x * ((a * D + E * b) - (b * E + D * a)) - ((a * D + E * b) - (b * E + D * a)) * x) = 0 := by
  noncomm_ring

/-- The term `[xₖ, ∂ₖ wₖ]` of the divergence of a bracket, up to pairs of classes. -/
theorem pairClass_commutator_doubleDeriv_bracketTuple (u w : Fin n → Ass K (Fin n)) (k : Fin n) :
    pairClass (extend (Ass.gen k) * doubleDeriv k (bracketTuple u w k) -
        doubleDeriv k (bracketTuple u w k) * extend (Ass.gen k)) =
      pairClass (tupleDer (extendTuple u) (extend (Ass.gen k) * doubleDeriv k (w k) -
          doubleDeriv k (w k) * extend (Ass.gen k))) -
        pairClass (tupleDer (extendTuple w) (extend (Ass.gen k) * doubleDeriv k (u k) -
          doubleDeriv k (u k) * extend (Ass.gen k))) +
        (∑ j, crossTerm u w k j - ∑ j, crossTerm w u k j) := by
  have h1 := pairClass_commutator_doubleDeriv_tupleDer u w k
  have h2 := pairClass_commutator_doubleDeriv_tupleDer w u k
  have h3 := congrArg pairClass (commutator_identity
    (extend (Ass.gen k) : Ass K (Fin (n + 1))) (extend (u k)) (extend (w k))
    (doubleDeriv k (w k)) (doubleDeriv k (u k)))
  rw [(pairClass (K := K) (n := n)).map_zero, (pairClass (K := K) (n := n)).map_add, (pairClass (K := K) (n := n)).map_sub] at h3
  have e : ∀ u : Fin n → Ass K (Fin n), extend (tupleDer u (Ass.gen k)) =
      (extend (Ass.gen k) * extend (u k) - extend (u k) * extend (Ass.gen k) :
        Ass K (Fin (n + 1))) := fun u => by
    rw [tupleDer_gen, map_sub, extend_mul, extend_mul]
  simp only [e] at h1 h2
  have e' : doubleDeriv k (u k * w k - w k * u k) =
      (extend (u k) * doubleDeriv k (w k) + doubleDeriv k (u k) * extend (w k)) -
        (extend (w k) * doubleDeriv k (u k) + doubleDeriv k (w k) * extend (u k)) := by
    rw [map_sub, doubleDeriv_mul, doubleDeriv_mul]
  have e'' : ∀ x P Q S : Ass K (Fin (n + 1)), x * (P - Q + S) - (P - Q + S) * x =
      (x * P - P * x) - (x * Q - Q * x) + (x * S - S * x) := fun x P Q S => by
    rw [mul_add, add_mul, mul_sub, sub_mul]
    abel
  rw [bracketTuple_apply, tbr, (doubleDeriv k).map_add, (doubleDeriv k).map_sub, e', e'',
    (pairClass (K := K) (n := n)).map_add, (pairClass (K := K) (n := n)).map_sub,
    h1, h2, eq_neg_of_add_eq_zero_right h3]
  simp only [crossTerm]
  abel

/-- The cocycle identity of the tangential divergence. -/
theorem pairClass_tdivLift_bracketTuple (u w : Fin n → Ass K (Fin n)) :
    pairClass (tdivLift (bracketTuple u w)) =
      pairClass (tupleDer (extendTuple u) (tdivLift w) -
        tupleDer (extendTuple w) (tdivLift u)) := by
  have hG : ∑ k, ∑ j, crossTerm u w k j = ∑ k, ∑ j, crossTerm w u k j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => crossTerm_comm u w j k
  rw [tdivLift_apply, tdivLift_apply, tdivLift_apply, map_sum,
    Finset.sum_congr rfl fun k _ => pairClass_commutator_doubleDeriv_bracketTuple u w k,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hG, sub_self, add_zero,
    map_sub, map_sum, map_sum, map_sum, map_sum]

end GoldmanTuraev

end
