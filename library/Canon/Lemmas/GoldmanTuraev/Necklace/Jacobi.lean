/-
The Jacobi identity for the necklace bracket.
-/
import Canon.Lemmas.GoldmanTuraev.Necklace.WordGradient

/-!
# The Jacobi identity for the necklace bracket

The bracket of two series only sees, in each degree, finitely many cyclic words, and it is
bilinear.  So the Jacobi identity reduces to words, where it says that the derivation of the
gradient of a bracket is the commutator of the derivations of the gradients.

## Main results

* `GoldmanTuraev.necklaceBracketLinear`: the bracket as a bilinear map.
* `GoldmanTuraev.necklaceBracket_jacobi`: the Jacobi identity.
* `GoldmanTuraev.necklaceBracket_neg_sum_gen_pow`: the powers of `x₀ = -(x₁ + ⋯ + xₙ)` are central.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The necklace bracket as a bilinear map. -/
def necklaceBracketLinear :
    CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n) :=
  LinearMap.mk₂ K necklaceBracket
    (fun a a' b => by
      funext c
      simp [necklaceBracket, extendBracket, add_mul, sum_add_distrib])
    (fun r a b => by
      funext c
      simp [necklaceBracket, extendBracket, mul_sum, mul_assoc])
    (fun a b b' => by
      funext c
      simp [necklaceBracket, extendBracket, mul_add, add_mul, sum_add_distrib])
    fun r a b => by
      funext c
      simp [necklaceBracket, extendBracket, mul_sum, mul_left_comm, mul_assoc]

@[simp]
theorem necklaceBracketLinear_apply (a b : CyclicSeries K (Fin n)) :
    necklaceBracketLinear a b = necklaceBracket a b :=
  rfl

/-- The coefficient of a cyclic word only sees the words at most one letter longer. -/
theorem necklaceBracket_eq_zero_of_left {a : CyclicSeries K (Fin n)} {L : ℕ} (c : Cycle (Fin n))
    (hc : c.length + 1 ≤ L) (ha : ∀ u, u.length ≤ L → a u = 0) (b : CyclicSeries K (Fin n)) :
    necklaceBracket a b c = 0 := by
  rw [necklaceBracket, extendBracket]
  exact sum_eq_zero fun p hp => sum_eq_zero fun u hu => sum_eq_zero fun v _ => by
    rw [ha u (by have := mem_cyclicWords.1 hu; simp at hp; omega), zero_mul, zero_mul]

/-- The same for the second argument. -/
theorem necklaceBracket_eq_zero_of_right {b : CyclicSeries K (Fin n)} {L : ℕ} (c : Cycle (Fin n))
    (hc : c.length + 1 ≤ L) (hb : ∀ u, u.length ≤ L → b u = 0) (a : CyclicSeries K (Fin n)) :
    necklaceBracket a b c = 0 := by
  rw [necklaceBracket, extendBracket]
  exact sum_eq_zero fun p _ => sum_eq_zero fun u _ => sum_eq_zero fun v hv => by
    rw [hb v (by have := mem_cyclicWords.1 hv; omega), mul_zero, zero_mul]

/-- A linear functional that only sees the short cyclic words is zero if it kills each word. -/
theorem eq_zero_of_cyclicWords (φ : CyclicSeries K (Fin n) →ₗ[K] K) (L : ℕ)
    (hφ : ∀ a : CyclicSeries K (Fin n), (∀ u, u.length ≤ L → a u = 0) → φ a = 0)
    (h : ∀ u : Cycle (Fin n), φ (Pi.single u 1) = 0) (a : CyclicSeries K (Fin n)) : φ a = 0 := by
  set s : CyclicSeries K (Fin n) :=
    ∑ p ∈ range (L + 1), ∑ u ∈ cyclicWords n p, a u • Pi.single u 1 with hs
  have h1 : φ s = 0 := by simp [hs, h]
  have h2 : φ (a - s) = 0 := hφ _ fun v hv => by
    rw [Pi.sub_apply, sub_eq_zero, hs, Finset.sum_apply, sum_eq_single v.length, Finset.sum_apply,
      sum_eq_single v]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · exact fun hne => absurd (mem_cyclicWords.2 rfl) hne
    · intro p _ hp
      rw [Finset.sum_apply]
      refine sum_eq_zero fun u hu => ?_
      have : v ≠ u := fun e => hp (by rw [← mem_cyclicWords.1 hu, e])
      simp [this]
    · intro hne
      simp at hne
      omega
  rwa [map_sub, h1, sub_zero] at h2

/-- **The Jacobi identity on three words.** -/
theorem necklaceBracket_jacobi_word (x y z : List (Fin n)) :
    necklaceBracket (Ass.cyclicClass (word x)) (necklaceBracket (Ass.cyclicClass (word y))
        (Ass.cyclicClass (word z : Ass K (Fin n)))) =
      necklaceBracket (necklaceBracket (Ass.cyclicClass (word x)) (Ass.cyclicClass (word y)))
          (Ass.cyclicClass (word z)) +
        necklaceBracket (Ass.cyclicClass (word y))
          (necklaceBracket (Ass.cyclicClass (word x)) (Ass.cyclicClass (word z))) := by
  have hneg : ∀ a b : CyclicSeries K (Fin n), necklaceBracket (-a) b = -necklaceBracket a b :=
    fun a b => LinearMap.congr_fun (map_neg necklaceBracketLinear a) b
  have hneg' : ∀ a b : CyclicSeries K (Fin n), necklaceBracket a (-b) = -necklaceBracket a b :=
    fun a b => map_neg (necklaceBracketLinear a) b
  simp only [necklaceBracket_cyclicClass, hneg, hneg', neg_neg]
  rw [show cyclicGradient (Ass.cyclicClass (tupleDer
      (cyclicGradient (Ass.cyclicClass (word x : Ass K (Fin n)))) (word y))) = _ from
    funext fun j => cyclicGradient_tupleDer_word x y j, ← tupleDer_mul_sub_mul]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, sub_add_cancel]

/-- **The Jacobi identity**: the necklace bracket with a series is a derivation of the bracket. -/
theorem necklaceBracket_jacobi (a b c : CyclicSeries K (Fin n)) :
    necklaceBracket a (necklaceBracket b c) =
      necklaceBracket (necklaceBracket a b) c + necklaceBracket b (necklaceBracket a c) := by
  let B := necklaceBracketLinear (K := K) (n := n)
  let J : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n) →
      CyclicSeries K (Fin n) := fun p q r => B p (B q r) - B (B p q) r - B q (B p r)
  suffices h : ∀ p q r e, J p q r e = 0 by
    funext e
    have := h a b c e
    simp only [J, B, necklaceBracketLinear_apply, Pi.sub_apply] at this
    rw [Pi.add_apply]
    linear_combination this
  intro p q r e
  have hsmall : ∀ {f : CyclicSeries K (Fin n)}, (∀ u, u.length ≤ e.length + 2 → f u = 0) →
      (∀ g, ∀ u : Cycle (Fin n), u.length ≤ e.length + 1 → necklaceBracket f g u = 0) ∧
        ∀ g, ∀ u : Cycle (Fin n), u.length ≤ e.length + 1 → necklaceBracket g f u = 0 := fun hf =>
    ⟨fun g u hu => necklaceBracket_eq_zero_of_left u (by omega) hf g,
      fun g u hu => necklaceBracket_eq_zero_of_right u (by omega) hf g⟩
  have hp : ∀ q r, (∀ u : Cycle (Fin n), J (Pi.single u 1) q r e = 0) → J p q r e = 0 :=
      fun q r h =>
    eq_zero_of_cyclicWords (LinearMap.proj e ∘ₗ (B.flip (B q r) - B.flip r ∘ₗ B.flip q -
      B q ∘ₗ B.flip r)) (e.length + 2) (fun f hf => by
        have hf' : ∀ u, u.length ≤ e.length + 1 → f u = 0 := fun u hu => hf u (by omega)
        simp [B, necklaceBracket_eq_zero_of_left e le_rfl hf',
          necklaceBracket_eq_zero_of_left e le_rfl ((hsmall hf).1 q),
          necklaceBracket_eq_zero_of_right e le_rfl ((hsmall hf).1 r)]) h p
  refine hp q r fun x => ?_
  have hq : ∀ x r, (∀ u : Cycle (Fin n), J x (Pi.single u 1) r e = 0) → J x q r e = 0 :=
      fun x r h =>
    eq_zero_of_cyclicWords (LinearMap.proj e ∘ₗ (B x ∘ₗ B.flip r - B.flip r ∘ₗ B x -
      B.flip (B x r))) (e.length + 2) (fun f hf => by
        have hf' : ∀ u, u.length ≤ e.length + 1 → f u = 0 := fun u hu => hf u (by omega)
        simp [B, necklaceBracket_eq_zero_of_left e le_rfl hf',
          necklaceBracket_eq_zero_of_right e le_rfl ((hsmall hf).1 r),
          necklaceBracket_eq_zero_of_left e le_rfl ((hsmall hf).2 x)]) h q
  refine hq _ r fun y => ?_
  have hr : ∀ x y, (∀ u : Cycle (Fin n), J x y (Pi.single u 1) e = 0) → J x y r e = 0 :=
      fun x y h =>
    eq_zero_of_cyclicWords (LinearMap.proj e ∘ₗ (B x ∘ₗ B y - B (B x y) - B y ∘ₗ B x))
      (e.length + 2) (fun f hf => by
        have hf' : ∀ u, u.length ≤ e.length + 1 → f u = 0 := fun u hu => hf u (by omega)
        simp [B, necklaceBracket_eq_zero_of_right e le_rfl hf',
          necklaceBracket_eq_zero_of_right e le_rfl ((hsmall hf).2 x),
          necklaceBracket_eq_zero_of_right e le_rfl ((hsmall hf).2 y)]) h r
  refine hr _ _ fun z => ?_
  have hword : ∀ u : Cycle (Fin n),
      (Pi.single u 1 : CyclicSeries K (Fin n)) = Ass.cyclicClass (word (cycleWord u)) := fun u => by
    funext v
    rw [word, Ass.cyclicClass_prod_gen, coe_cycleWord, Pi.single_apply]
    simp only [eq_comm]
  simp only [J, B, necklaceBracketLinear_apply, hword, Pi.sub_apply]
  rw [necklaceBracket_jacobi_word, Pi.add_apply]
  abel

/-- **The powers of `x₀ = -(x₁ + ⋯ + xₙ)` are central.** -/
theorem necklaceBracket_neg_sum_gen_pow (m : ℕ) (a : CyclicSeries K (Fin n)) :
    necklaceBracket (Ass.cyclicClass ((-∑ i, Ass.gen i : Ass K (Fin n)) ^ m)) a = 0 ∧
      necklaceBracket a (Ass.cyclicClass ((-∑ i, Ass.gen i : Ass K (Fin n)) ^ m)) = 0 := by
  have h := necklaceBracket_sum_evalSeries_eq_zero (K := K) (n := n) (fun _ => 0)
    (PowerSeries.X ^ m) a
  have e : ((∑ i : Fin n, Ass.evalSeries (0 : PowerSeries K) (Ass.gen i)) -
      Ass.evalSeries (PowerSeries.X ^ m) (∑ i, Ass.gen i) : Ass K (Fin n)) =
        (-(-1 : K) ^ m) • (-∑ i, Ass.gen i) ^ m := by
    refine Ass.ext fun w => ?_
    have h0 : ∀ i, Ass.coeff w (Ass.evalSeries (0 : PowerSeries K) (Ass.gen i : Ass K (Fin n))) =
        0 :=
      fun i => by rw [Ass.coeff_evalSeries_gen]; simp
    rw [show (-∑ i, Ass.gen i : Ass K (Fin n)) = (-1 : K) • ∑ i,
        Ass.gen i from (neg_one_smul K _).symm,
      smul_pow, map_sub, map_sum, sum_eq_zero fun i _ => h0 i, Ass.coeff_evalSeries_sum_gen,
      PowerSeries.coeff_X_pow, smul_smul, map_smul, smul_eq_mul, Ass.coeff_sum_gen_pow]
    rw [neg_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, neg_one_mul, zero_sub]
  rw [e, map_smul] at h
  have hne : (-(-1 : K) ^ m) ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have h' := map_smul (necklaceBracketLinear a) (-(-1 : K) ^ m)
    (Ass.cyclicClass ((-∑ i, Ass.gen i : Ass K (Fin n)) ^ m))
  simp only [necklaceBracketLinear_apply, h] at h'
  have h₂ := (smul_eq_zero.1 h'.symm).resolve_left hne
  exact ⟨funext fun c => by rw [necklaceBracket_neg_swap, h₂]; simp, h₂⟩

end GoldmanTuraev

end
