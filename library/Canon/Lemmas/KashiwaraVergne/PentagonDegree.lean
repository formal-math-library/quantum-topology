import Canon.Lemmas.KashiwaraVergne.Commutation
import Canon.Lemmas.KashiwaraVergne.PentagonTuple

/-!
# The pentagon equation of `Φ_F` up to a degree

For a tangential automorphism `F = exp u` in two variables, the pentagon solution
`Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` satisfies the pentagon equation
`Φ^{12,3,4} Φ^{1,2,34} = Φ^{1,2,3} Φ^{1,23,4} Φ^{2,3,4}` as soon as `Φ^{1,2,3}` commutes with
`F^{123,4}` and `Φ^{2,3,4}` commutes with `F^{1,234}`, which holds when `Φ_F` is special. This
file proves the version up to a degree used in the proof of Theorem 7.1 of Alekseev and
Torossian:

* `KV.raisesDegreeBy_pentagon`: if `Φ_F = exp φ` agrees up to degree `d` with the exponential
  of a special derivation `ψ`, then the two sides of the pentagon equation for `φ` agree up to
  degree `d + 1`.

The five images of `Φ_F` under the coface maps are products of images of `F` and of its inverse
(`KV.tanExp_ins_pentTuple`); the difference of the two sides of the pentagon equation is then a
combination of the two commutators above, and these are small because the images of `exp ψ`
commute with the images of `F` in question.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- The pentagon identity for the products of coface operators, in a ring: if the five
operators `Φ₁, …, Φ₅` are the products of the ten operators `a', b', c', e, f, g, k, m, n, p`
and of inverses as below, the difference of the two sides of the pentagon equation is a
combination of the commutators `[a', Φ₃]` and `[Φ₅, g]`. -/
private theorem pentagon_ring_identity {R : Type*} [Ring R]
    {Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ a' b' c' e f g k k' m m' n n' p p' : R} (h1 : Φ₁ = a' * b' * e * k)
    (h2 : Φ₂ = k' * c' * f * g) (h3 : Φ₃ = b' * c' * m * n) (h4 : Φ₄ = a' * n' * p * g)
    (h5 : Φ₅ = p' * m' * e * f) (hk : k * k' = 1) (hn : n * n' = 1) (hp : p * p' = 1)
    (hm : m * m' = 1) (hec : e * c' = c' * e) :
    Φ₁ * Φ₂ - Φ₃ * Φ₄ * Φ₅ =
      (a' * Φ₃ - Φ₃ * a') * (n' * p * g * Φ₅) + a' * Φ₃ * n' * p * (Φ₅ * g - g * Φ₅) := by
  have hk' : ∀ x, k * (k' * x) = x := fun x => by rw [← mul_assoc, hk, one_mul]
  have hn' : ∀ x, n * (n' * x) = x := fun x => by rw [← mul_assoc, hn, one_mul]
  have hp' : ∀ x, p * (p' * x) = x := fun x => by rw [← mul_assoc, hp, one_mul]
  have hm' : ∀ x, m * (m' * x) = x := fun x => by rw [← mul_assoc, hm, one_mul]
  have hec' : ∀ x, e * (c' * x) = c' * (e * x) := fun x => by
    rw [← mul_assoc, hec, mul_assoc]
  subst h1 h2 h3 h4 h5
  simp only [mul_assoc, mul_sub, sub_mul, hk', hn', hp', hm', hec']
  abel

/-- The composite of two partial maps of strands, as a tuple of four values. -/
private theorem bind_comp_eq (σ : Fin 4 → Option (Fin 3)) (τ : Fin 3 → Option (Fin 2)) :
    (fun i => (σ i).bind τ) = ![(σ 0).bind τ, (σ 1).bind τ, (σ 2).bind τ, (σ 3).bind τ] := by
  funext i
  fin_cases i <;> rfl

/-- The commutator of an operator `P` with an operator `S` is small when `P` is close to an
operator that commutes with `S`: if `Q` commutes with `S`, `P - Q` raises degrees by `d` and
`S - 1` raises degrees by one, then `P S - S P` and `S P - P S` raise degrees by `d + 1`. -/
private theorem raisesDegreeBy_commutator {X : Type*} {P Q S : Module.End K (Ass K X)} {d : ℕ}
    (hc : Commute Q S) (hP : RaisesDegreeBy d (P - Q)) (hS : RaisesDegreeBy 1 (S - 1)) :
    RaisesDegreeBy (d + 1) (P * S - S * P) ∧ RaisesDegreeBy (d + 1) (S * P - P * S) := by
  have hc' : ∀ x, Q (S x) = S (Q x) := fun x => LinearMap.congr_fun hc.eq x
  have e1 : P * S - S * P = (P - Q) * (S - 1) - (S - 1) * (P - Q) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, map_sub, hc']
    abel
  have e2 : S * P - P * S = (S - 1) * (P - Q) - (P - Q) * (S - 1) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, map_sub, hc']
    abel
  have h1 : RaisesDegreeBy (d + 1) ((P - Q) * (S - 1)) := hP.mul hS
  have h2 : RaisesDegreeBy (d + 1) ((S - 1) * (P - Q)) := by
    have h := hS.mul hP
    rwa [add_comm 1 d] at h
  rw [e1, e2]
  exact ⟨h1.sub h2, h2.sub h1⟩

/-- The pentagon equation up to a degree, for operators: if `Φ₁, …, Φ₅` are products as in
`pentagon_ring_identity` of operators that keep starting degrees, and the commutators
`[a', Φ₃]` and `[Φ₅, g]` raise degrees by `d`, then `Φ₁ Φ₂ - Φ₃ Φ₄ Φ₅` raises degrees by `d`. -/
private theorem raisesDegreeBy_pentagon_of_commutators {X : Type*} {d : ℕ}
    {Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ a' b' c' e f g k k' m m' n n' p p' : Module.End K (Ass K X)}
    (h1 : Φ₁ = a' * b' * e * k) (h2 : Φ₂ = k' * c' * f * g) (h3 : Φ₃ = b' * c' * m * n)
    (h4 : Φ₄ = a' * n' * p * g) (h5 : Φ₅ = p' * m' * e * f) (hk : k * k' = 1) (hn : n * n' = 1)
    (hp : p * p' = 1) (hm : m * m' = 1) (hec : e * c' = c' * e)
    (hC1 : RaisesDegreeBy d (a' * Φ₃ - Φ₃ * a')) (hC2 : RaisesDegreeBy d (Φ₅ * g - g * Φ₅))
    (ha : RaisesDegreeBy 0 a') (hg : RaisesDegreeBy 0 g) (hn0 : RaisesDegreeBy 0 n')
    (hp0 : RaisesDegreeBy 0 p) (h30 : RaisesDegreeBy 0 Φ₃) (h50 : RaisesDegreeBy 0 Φ₅) :
    RaisesDegreeBy d (Φ₁ * Φ₂ - Φ₃ * Φ₄ * Φ₅) := by
  have key : Φ₁ * Φ₂ - Φ₃ * Φ₄ * Φ₅ =
      (a' * Φ₃ - Φ₃ * a') * (n' * p * g * Φ₅) + a' * Φ₃ * n' * p * (Φ₅ * g - g * Φ₅) :=
    pentagon_ring_identity (R := Module.End K (Ass K X)) h1 h2 h3 h4 h5 hk hn hp hm hec
  rw [key]
  have hX := ((hn0.mul hp0).mul hg).mul h50
  have hY := ((ha.mul h30).mul hn0).mul hp0
  have hS := hC1.mul hX
  have hT := hY.mul hC2
  simp only [zero_add, add_zero] at hS hT
  exact hS.add hT

variable [CharZero K]

/-- The five images of the pentagon solution under the coface maps from three to four strands,
as products of images of `F = exp u` and of its inverse. -/
private theorem tanExp_ins_pentTuple_cofaces {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
    tanExp (ins ![some 0, some 0, some 1, some 2] (pentTuple u)) =
        tanExp (-ins ![some 0, some 0, some 0, some 1] u) *
          tanExp (-ins ![some 0, some 0, some 1, none] u) *
          tanExp (ins ![none, none, some 0, some 1] u) *
          tanExp (ins ![some 0, some 0, some 1, some 1] u) ∧
      tanExp (ins ![some 0, some 1, some 2, some 2] (pentTuple u)) =
        tanExp (-ins ![some 0, some 0, some 1, some 1] u) *
          tanExp (-ins ![some 0, some 1, none, none] u) *
          tanExp (ins ![none, some 0, some 1, some 1] u) *
          tanExp (ins ![some 0, some 1, some 1, some 1] u) ∧
      tanExp (ins ![some 0, some 1, some 2, none] (pentTuple u)) =
        tanExp (-ins ![some 0, some 0, some 1, none] u) *
          tanExp (-ins ![some 0, some 1, none, none] u) *
          tanExp (ins ![none, some 0, some 1, none] u) *
          tanExp (ins ![some 0, some 1, some 1, none] u) ∧
      tanExp (ins ![some 0, some 1, some 1, some 2] (pentTuple u)) =
        tanExp (-ins ![some 0, some 0, some 0, some 1] u) *
          tanExp (-ins ![some 0, some 1, some 1, none] u) *
          tanExp (ins ![none, some 0, some 0, some 1] u) *
          tanExp (ins ![some 0, some 1, some 1, some 1] u) ∧
      tanExp (ins ![none, some 0, some 1, some 2] (pentTuple u)) =
        tanExp (-ins ![none, some 0, some 0, some 1] u) *
          tanExp (-ins ![none, some 0, some 1, none] u) *
          tanExp (ins ![none, none, some 0, some 1] u) *
          tanExp (ins ![none, some 0, some 1, some 1] u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [tanExp_ins_pentTuple _ hu]
      simp only [bind_comp_eq]
      rfl

/-- The pentagon equation up to a degree: if `Φ_F = exp φ` agrees up to degree `d` with the
exponential of a special derivation `ψ`, it satisfies the pentagon equation up to degree
`d + 1`. -/
theorem raisesDegreeBy_pentagon {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    {φ ψ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3) (hψ : ψ ∈ tder K 3)
    (hφu : tanExp φ = pentagonSolution u) (hsp : tupleDer ψ (gen 0 + gen 1 + gen 2) = 0) {d : ℕ}
    (hd : 1 ≤ d) (h : φ - ψ ∈ tupleDegGE K 3 d) :
    RaisesDegreeBy (d + 1)
      (tanExp (ins ![some 0, some 0, some 1, some 2] φ) *
          tanExp (ins ![some 0, some 1, some 2, some 2] φ) -
        tanExp (ins ![some 0, some 1, some 2, none] φ) *
          tanExp (ins ![some 0, some 1, some 1, some 2] φ) *
          tanExp (ins ![none, some 0, some 1, some 2] φ)) := by
  have hφe : φ = pentTuple u :=
    tanExp_injOn_tder hφ (pentTuple_mem_tder hu) (hφu.trans (tanExp_pentTuple hu).symm)
  have hu1 := tder_le_tupleDegGE_one 2 hu
  have hφ1 := tder_le_tupleDegGE_one 3 hφ
  have hψ1 := tder_le_tupleDegGE_one 3 hψ
  have hsum : tupleDer ψ (∑ l, gen l) = 0 := by rw [Fin.sum_univ_three]; exact hsp
  -- the images of `Φ_F` agree with those of `exp ψ` up to degree `d`
  have hclose : ∀ σ : Fin 4 → Option (Fin 3),
      RaisesDegreeBy d (tanExp (ins σ φ) - tanExp (ins σ ψ)) := by
    intro σ
    have h1 : ins σ (φ - ψ) ∈ tupleDegGE K 4 d := ins_mem_tupleDegGE σ h
    have h2 := raisesDegreeBy_tanExp_sub (ins_mem_tupleDegGE σ hφ1) (ins_mem_tupleDegGE σ hψ1)
      hd (by rw [← ins_sub]; exact h1)
    rw [← ins_sub] at h2
    exact (h2.mono (Nat.le_succ d)).of_sub (raisesDegreeBy_tupleDer h1)
  -- the images of `F` and of its inverse are the identity up to operators that raise degrees
  have hone : ∀ s : Fin 4 → Option (Fin 2),
      RaisesDegreeBy 1 (tanExp (ins s u) - 1) ∧ RaisesDegreeBy 1 (tanExp (-ins s u) - 1) :=
    fun s => ⟨raisesDegreeBy_tanExp_sub_one le_rfl (ins_mem_tupleDegGE s hu1),
      raisesDegreeBy_tanExp_sub_one le_rfl (Submodule.neg_mem _ (ins_mem_tupleDegGE s hu1))⟩
  -- the two commutators
  have hc3 : Commute (tanExp (ins ![some 0, some 1, some 2, none] ψ))
      (tanExp (-ins ![some 0, some 0, some 0, some 1] u)) := by
    rw [← ins_neg]
    exact commute_tanExp_of_commute (commute_tupleDer_ins_of_special
      ![some 0, some 0, some 0, some 1] ![some 0, some 1, some 2, none] 0
      (by intro i; fin_cases i <;> simp) hsum (-u))
  have hc5 : Commute (tanExp (ins ![none, some 0, some 1, some 2] ψ))
      (tanExp (ins ![some 0, some 1, some 1, some 1] u)) :=
    commute_tanExp_of_commute (commute_tupleDer_ins_of_special ![some 0, some 1, some 1, some 1]
      ![none, some 0, some 1, some 2] 1 (by intro i; fin_cases i <;> simp) hsum u)
  have hC1 := (raisesDegreeBy_commutator hc3 (hclose ![some 0, some 1, some 2, none])
    (hone ![some 0, some 0, some 0, some 1]).2).2
  have hC2 := (raisesDegreeBy_commutator hc5 (hclose ![none, some 0, some 1, some 2])
    (hone ![some 0, some 1, some 1, some 1]).1).1
  -- the relations between the images of `F`
  have hec : tanExp (ins ![none, none, some 0, some 1] u) *
      tanExp (-ins ![some 0, some 1, none, none] u) =
      tanExp (-ins ![some 0, some 1, none, none] u) *
        tanExp (ins ![none, none, some 0, some 1] u) := by
    rw [← ins_neg]
    exact (commute_tanExp_of_commute (commute_tupleDer_ins_of_disjoint
      ![none, none, some 0, some 1] ![some 0, some 1, none, none]
      (by intro i; fin_cases i <;> simp) u (-u))).eq
  subst hφe
  obtain ⟨e1, e2, e3, e4, e5⟩ := tanExp_ins_pentTuple_cofaces hu
  exact raisesDegreeBy_pentagon_of_commutators e1 e2 e3 e4 e5
    (tanExp_mul_tanExp_neg (ins ![some 0, some 0, some 1, some 1] u))
    (tanExp_mul_tanExp_neg (ins ![some 0, some 1, some 1, none] u))
    (tanExp_mul_tanExp_neg (ins ![none, some 0, some 0, some 1] u))
    (tanExp_mul_tanExp_neg (ins ![none, some 0, some 1, none] u)) hec hC1 hC2
    (raisesDegreeBy_zero_tanExp _) (raisesDegreeBy_zero_tanExp _)
    (raisesDegreeBy_zero_tanExp _) (raisesDegreeBy_zero_tanExp _)
    (raisesDegreeBy_zero_tanExp _) (raisesDegreeBy_zero_tanExp _)

end KV
