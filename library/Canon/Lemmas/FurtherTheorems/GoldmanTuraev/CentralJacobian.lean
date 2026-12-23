/-
Central Jacobians and the transport of the framed cobracket.
-/
import Canon.Lemmas.GoldmanTuraev.Assembly.Operations

/-!
# Central Jacobians

Let `F = exp u` be a tangential automorphism, `u` a tuple of Lie series.  The elements of the kernel
of the action are the exponentials of the tuples of multiples of the letters; they are central, so
`F` changed by one of them is the exponential of a sum of tuples.  The Jacobian of `F⁻¹` is central
for the necklace bracket exactly when `F`, so changed, has a Duflo function.  If moreover `F` sends
`x₁ + ⋯ + xₙ` to `log (e^{x₁} ⋯ e^{xₙ})`, this says that the special expansion of `F` carries the
framed cobracket to `δ^alg`, at all pairs of cyclic words.

## Main results

* `FurtherTheorems.GoldmanTuraev.jacobian_add_smul_gen`
* `FurtherTheorems.GoldmanTuraev.exists_hasDufloFunction_add_smul_gen_iff`
* `FurtherTheorems.GoldmanTuraev.carriesFramedCobracket_iff_exists_hasDufloFunction`
* `FurtherTheorems.GoldmanTuraev.carriesFramedCobracket_iff_jacobian_central`
-/

open Finset

noncomputable section

namespace FurtherTheorems.GoldmanTuraev

open KV GradedCompletion _root_.GoldmanTuraev

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- A change of a tuple by multiples of its letters adds their classes to the Jacobian. -/
theorem jacobian_add_smul_gen (u : Fin n → Ass K (Fin n)) (c : Fin n → K) :
    jacobian (fun i => u i + c i • Ass.gen i) =
      jacobian u + Ass.cyclicClass (∑ i, c i • Ass.gen i : Ass K (Fin n)) := by
  have hD := tupleDer_add_smul_gen u c
  have hgen : ∑ i, Ass.gen i * Ass.partialDeriv i (c i • Ass.gen i : Ass K (Fin n)) =
      ∑ i, c i • Ass.gen i := by
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul_comm, Ass.partialDeriv_gen, if_pos rfl, mul_one]
  ext v
  rw [jacobian, jacobian, Pi.add_apply, cyclicClass_sum_apply, cyclicClass_sum_apply, hD]
  simp only [map_add, mul_add, sum_add_distrib, hgen, smul_add, Pi.add_apply]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro m _ hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [map_smul, pow_succ, Module.End.mul_apply, map_sum, map_sum, map_sum,
      sum_eq_zero fun i _ => ?_]
    · simp
    · rw [map_smul, map_smul, map_smul, tupleDer_gen, map_sub, map_sub,
        cyclicClass_tupleDer_pow_mul_comm, sub_self, smul_zero]
  · simp

omit [CharZero K] in
/-- The inverse of a tangential automorphism changed by multiples of the letters. -/
theorem neg_add_smul_gen (u : Fin n → Ass K (Fin n)) (c : Fin n → K) :
    (-fun i => u i + c i • Ass.gen i) = fun i => (-u) i + (-c) i • Ass.gen i := by
  funext i
  simp [add_comm]

/-- The Jacobian on the powers of a letter: it only sees the linear term of `uₖ` in `xₖ`. -/
theorem jacobian_apply_replicate {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (k : Fin n) (L : ℕ) :
    jacobian u ↑(List.replicate L k) = if L = 1 then Ass.coeff [k] (u k) else 0 := by
  have e := leftJacobian_apply_replicate hu k L
  rw [leftJacobian_eq_neg_cyclicClass_antipode hu, Pi.neg_apply, Ass.cyclicClass_antipode_apply,
    Cycle.reverse_coe, List.reverse_replicate, ← jacobian_eq_cyclicClass_jacRep, Cycle.length_coe,
    List.length_replicate] at e
  split_ifs at e ⊢ with hL
  · rw [← e, hL]
    simp
  · simpa using e

/-- The Jacobian has no constant term. -/
theorem jacobian_apply_nil (u : Fin n → Ass K (Fin n)) :
    jacobian u ↑([] : List (Fin n)) = 0 := by
  rw [jacobian_eq_cyclicClass_jacRep, Ass.cyclicClass_apply_nil, coeff_nil_jacRep]

omit [CharZero K] in
/-- The classes of the letters are central. -/
theorem necklaceBracket_sum_smul_gen_eq_zero (a : CyclicSeries K (Fin n)) (c : Fin n → K) :
    necklaceBracket a (Ass.cyclicClass (∑ i, c i • Ass.gen i : Ass K (Fin n))) = 0 := by
  have hL : (∑ i, c i • Ass.gen i : Ass K (Fin n)) =
      (∑ i, Ass.evalSeries (c i • PowerSeries.X) (Ass.gen i)) -
        Ass.evalSeries 0 (∑ i, Ass.gen i) := by
    rw [Ass.evalSeries_zero, sub_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [Ass.evalSeries_smul, Ass.evalSeries_X (by simp [Ass.coeff_gen])]
  rw [hL, necklaceBracket_sum_evalSeries_eq_zero]

/-- **The criterion for a Duflo function**: `F = exp u`, changed by multiples of the letters, has
one exactly when the Jacobian of `F⁻¹` is central for the necklace bracket. -/
theorem exists_hasDufloFunction_add_smul_gen_iff {u : Fin n → Ass K (Fin n)}
    (hu : ∀ i, u i ∈ lie K (Fin n)) :
    (∃ c : Fin n → K, HasDufloFunction fun i => u i + c i • Ass.gen i) ↔
      ∀ a, necklaceBracket a (jacobian (-u)) = 0 := by
  have key : ∀ (c : Fin n → K) (a : CyclicSeries K (Fin n)),
      necklaceBracket a (jacobian (-fun i => u i + c i • Ass.gen i)) =
        necklaceBracket a (jacobian (-u)) := fun c a => by
    rw [neg_add_smul_gen, jacobian_add_smul_gen, necklaceBracket_add_right,
      necklaceBracket_sum_smul_gen_eq_zero, add_zero]
  constructor
  · rintro ⟨c, h, hh⟩ a
    rw [← key c a, hh, dufloSeries]
    exact necklaceBracket_sum_evalSeries_eq_zero (fun _ => h) h a
  · intro hj
    let c : Fin n → K := fun i => -Ass.coeff [i] (u i)
    have hlie : ∀ i, (-fun i => u i + c i • Ass.gen i) i ∈ lie K (Fin n) := fun i =>
      (lie K (Fin n)).neg_mem (add_mem (hu i) ((lie K (Fin n)).smul_mem _ (gen_mem_lie i)))
    obtain ⟨h, hh⟩ := exists_powerSeries_of_central _ (fun a => (key c a).trans (hj a))
      (jacobian_apply_nil _) fun k L => by
        rw [jacobian_apply_replicate hlie]
        split_ifs
        · simp [Ass.coeff_gen, c]
        · rfl
    exact ⟨c, h, hh⟩

variable {P : PlanarSurface n} {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
  {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} {u : Fin n → Ass K (Fin n)}

/-- A special expansion fitted by the tuple `u` carries the framed cobracket to `δ^alg` exactly when
`exp u`, changed by multiples of the letters, has a Duflo function. -/
theorem carriesFramedCobracket_iff_exists_hasDufloFunction (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) (hu : ∀ i, u i ∈ lie K (Fin n))
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) :
    CarriesFramedCobracket γ θ f divCobracket ↔
      ∃ c : Fin n → K, HasDufloFunction fun i => u i + c i • Ass.gen i := by
  constructor
  · intro h
    obtain ⟨v, hv, hvfit, hD⟩ := IsHomomorphicExpansion.exists_hasDufloFunction ⟨hθ, f, hf, h⟩
    choose c hc using exists_eq_add_smul_gen_of_tanExp_gen_eq hu hv
      fun i => (hfit i).trans (hvfit i).symm
    exact ⟨c, (funext hc : v = _) ▸ hD⟩
  · rintro ⟨c, hD⟩
    refine hθ.carriesFramed_divCobracket hf
      (fun i => add_mem (hu i) ((lie K (Fin n)).smul_mem _ (gen_mem_lie i))) (fun i => ?_) hD
    rw [← hfit i]
    simp only [tanExp, neg_add_smul_gen, tupleDer_add_smul_gen]

/-- **The transport of the framed cobracket is centrality**: a special expansion fitted by the tuple
`u` carries the framed cobracket to `δ^alg` exactly when the Jacobian of `exp (-u)` is central for
the necklace bracket. -/
theorem carriesFramedCobracket_iff_jacobian_central (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) (hu : ∀ i, u i ∈ lie K (Fin n))
    (hfit : ∀ i, tanExp (-u) (Ass.gen i) = log (θ (γ i))) :
    CarriesFramedCobracket γ θ f divCobracket ↔ ∀ a, necklaceBracket a (jacobian (-u)) = 0 :=
  (carriesFramedCobracket_iff_exists_hasDufloFunction hθ hf hu hfit).trans
    (exists_hasDufloFunction_add_smul_gen_iff hu)

end FurtherTheorems.GoldmanTuraev

end
