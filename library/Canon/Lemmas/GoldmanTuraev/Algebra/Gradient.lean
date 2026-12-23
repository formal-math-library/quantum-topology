/-
The gradient of a series with the extra letter, and the injectivity it gives.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.ExtraLetterBasic

/-!
# The gradient with the extra letter

The gradient of `|T b|` in the letters `x₁, …, xₙ` has the components `q T p`, over the occurrences
`b = p xₖ q`; it satisfies `∑ k, [xₖ, gradTₖ b] = b T - T b`.  Linearity in `T` makes the commutator
with the letters injective on tuples, and the commutator with the sum of the letters injective.

## Main results

* `GoldmanTuraev.sum_commutator_extraGradient`: the moment identity.
* `GoldmanTuraev.eq_zero_of_sum_commutator_eq_zero`: injectivity on tuples.
* `GoldmanTuraev.eq_zero_of_commutator_sum_gen_eq_zero`: injectivity for the sum of the letters.
* `GoldmanTuraev.coeff_forgetExtra_extraGradient`: forgetting `T` gives the cyclic gradient.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The component `k` of the gradient of `|T b|`: the sum of the `q T p` with `b = p xₖ q`. -/
def extraGradient (k : Fin n) : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
  swapSides ∘ₗ doubleDeriv k

theorem isLinearExtra_extraGradient (k : Fin n) (b : Ass K (Fin n)) :
    IsLinearExtra (extraGradient k b) :=
  isLinearExtra_swapSides _

theorem coeff_extraGradient (k : Fin n) (b : Ass K (Fin n)) (p q : List (Fin n)) :
    Ass.coeff (q.map Fin.castSucc ++ Fin.last n :: p.map Fin.castSucc) (extraGradient k b) =
      Ass.coeff (p ++ k :: q) b := by
  rw [extraGradient, LinearMap.comp_apply, coeff_swapSides, coeff_doubleDeriv]

/-- The commutator with an old letter keeps linearity. -/
theorem IsLinearExtra.commutator_gen {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) (k : Fin n) :
    IsLinearExtra (Ass.gen k.castSucc * f - f * Ass.gen k.castSucc) := by
  rw [← extend_gen]
  exact (hf.extend_mul _).sub (hf.mul_extend _)

/-- The coefficient of `q T p` in the sum of the commutators of the letters with a tuple. -/
theorem coeff_sum_commutator (d : Fin n → Ass K (Fin (n + 1))) (p q : List (Fin n)) :
    Ass.coeff (q.map Fin.castSucc ++ Fin.last n :: p.map Fin.castSucc)
        (∑ k, (Ass.gen k.castSucc * d k - d k * Ass.gen k.castSucc)) =
      (∑ k, if q.head? = some k then
          Ass.coeff (q.tail.map Fin.castSucc ++ Fin.last n :: p.map Fin.castSucc) (d k) else 0) -
        ∑ k, if p.getLast? = some k then
          Ass.coeff (q.map Fin.castSucc ++ Fin.last n :: p.dropLast.map Fin.castSucc) (d k)
          else 0 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub, Ass.coeff_gen_mul, Ass.coeff_mul_gen]
  congr 1
  · cases q with
    | nil => simp [(Fin.castSucc_ne_last k).symm]
    | cons j q => simp
  · rcases List.eq_nil_or_concat p with rfl | ⟨p, j, rfl⟩
    · simp [(Fin.castSucc_ne_last k).symm]
    · simp [List.getLast?_cons, List.dropLast_cons_of_ne_nil]

/-- The moment identity `∑ k, [xₖ, gradTₖ b] = b T - T b`. -/
theorem sum_commutator_extraGradient (b : Ass K (Fin n)) :
    ∑ k, (Ass.gen k.castSucc * extraGradient k b - extraGradient k b * Ass.gen k.castSucc) =
      extend b * extra - extra * extend b := by
  refine IsLinearExtra.ext (isLinearExtra_sum _ fun k _ =>
    (isLinearExtra_extraGradient k b).commutator_gen k)
    ((isLinearExtra_extra.extend_mul b).sub (isLinearExtra_extra.mul_extend b)) fun q p => ?_
  rw [coeff_sum_commutator, map_sub, extra, Ass.coeff_mul_gen, Ass.coeff_gen_mul]
  simp only [coeff_extraGradient]
  have hq : (∑ k, if q.head? = some k then Ass.coeff (p ++ k :: q.tail) b else 0) =
      if q = [] then 0 else Ass.coeff (p ++ q) b := by
    cases q with
    | nil => simp
    | cons j q => simp
  have hp : (∑ k, if p.getLast? = some k then Ass.coeff (p.dropLast ++ k :: q) b else 0) =
      if p = [] then 0 else Ass.coeff (p ++ q) b := by
    rcases List.eq_nil_or_concat p with rfl | ⟨p, j, rfl⟩
    · simp
    · simp [List.append_assoc]
  rw [hq, hp]
  rcases List.eq_nil_or_concat p with rfl | ⟨p', j, rfl⟩
  · cases q with
    | nil => simp
    | cons i q =>
      have h : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      simp [h, List.getLast?_cons, List.dropLast_cons_of_ne_nil, ← coeff_extend_map b (i :: q)]
  · cases q with
    | nil =>
      have e := coeff_extend_map b (p' ++ [j])
      rw [List.map_append, List.map_singleton] at e
      simp [Fin.castSucc_ne_last, List.getLast?_cons, ← e]
    | cons i q => simp [Fin.castSucc_ne_last, List.getLast?_cons]
/-- **Injectivity.**  A tuple linear in `T` whose commutators with the letters add up to zero is
zero. -/
theorem eq_zero_of_sum_commutator_eq_zero {d : Fin n → Ass K (Fin (n + 1))}
    (hd : ∀ k, IsLinearExtra (d k))
    (h : ∑ k, (Ass.gen k.castSucc * d k - d k * Ass.gen k.castSucc) = 0) (k : Fin n) :
    d k = 0 := by
  refine (hd k).ext isLinearExtra_zero fun q p => ?_
  induction p using List.reverseRecOn generalizing k q with
  | nil =>
    have e := coeff_sum_commutator d [] (k :: q)
    rw [h, map_zero] at e
    simpa using e.symm
  | append_singleton p j ih =>
    have e := coeff_sum_commutator d (p ++ [j]) (k :: q)
    rw [h, map_zero] at e
    have ij := ih j (k :: q)
    simp at ij
    simpa [ij] using e.symm

/-- A series linear in `T` that commutes with the sum of the letters is zero. -/
theorem eq_zero_of_commutator_sum_gen_eq_zero {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f)
    (h : (∑ k : Fin n, Ass.gen k.castSucc) * f - f * ∑ k : Fin n, Ass.gen k.castSucc = 0)
    (hn : 0 < n) : f = 0 := by
  refine eq_zero_of_sum_commutator_eq_zero (d := fun _ => f) (fun _ => hf) ?_ ⟨0, hn⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  exact h

/-- Forgetting `T` in the gradient: the sum over the ways of cutting `w` of the rotations of
`xₖ w`. -/
theorem coeff_forgetExtra_extraGradient (k : Fin n) (b : Ass K (Fin n)) (w : List (Fin n)) :
    Ass.coeff w (forgetExtra (extraGradient k b)) =
      ∑ i ∈ Finset.range (w.length + 1), Ass.coeff (w.drop i ++ k :: w.take i) b := by
  rw [coeff_forgetExtra]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← coeff_extraGradient]
  congr 2
  conv_lhs => rw [← List.take_append_drop i w, List.map_append]
  have hl : i = ((w.take i).map Fin.castSucc).length := by simp at hi ⊢; omega
  conv_lhs => enter [2]; rw [hl]
  rw [insertIdx_length_append]

end GoldmanTuraev

end
