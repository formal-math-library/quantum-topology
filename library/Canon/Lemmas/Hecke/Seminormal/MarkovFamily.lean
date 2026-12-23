/-
The rescaled Ocneanu traces form a trace family.
-/
import Canon.Lemmas.Hecke.BlockTrace
import Canon.Lemmas.Hecke.Seminormal.RowMarkovSpecial
import Canon.Lemmas.Hecke.Seminormal.SchurTrace

/-!
# Markov traces as trace families

For scalars `δ`, `p` the maps `x ↦ δ ^ n tr_p x` on the Hecke algebras, `tr_p` the Ocneanu trace
with parameter `p`, take juxtapositions to products, and at `δ = (s ^ N - s ^ (-N)) / (s - s⁻¹)`,
`δ p = s ^ (N + 1)` they take the Schur functions of `s ^ (1 - N), …, s ^ (N - 1)` as values at the
diagonal matrix units.

* `HeckeAlgebraB.ContentRep.isTraceFamily_markovFamily`: the family is a trace family.
* `HeckeAlgebraB.ContentRep.rowValue_markovFamily`: its values at the rows.
* `HeckeAlgebraB.ContentRep.markovFamily_matUnit`: its values at the primitive idempotents.
-/

namespace HeckeAlgebraB

namespace ContentRep

open Induced YoungDiagram JacobiTrudi

variable {K : Type*} [Field K] {t : Kˣ}

/-- The Ocneanu trace with parameter `p`, times `δ` to the number of strands. -/
noncomputable def markovFamily (t : Kˣ) (δ p : K) (n : ℕ) :
    HeckeAlgebraB K ((t : K) - 1) t n →ₗ[K] K :=
  δ ^ n • Induced.family p n

/-- The value, unfolded. -/
theorem markovFamily_apply (δ p : K) (n : ℕ) (x : HeckeAlgebraB K ((t : K) - 1) t n) :
    markovFamily t δ p n x = δ ^ n * Induced.family p n x := rfl

/-- One more strand. -/
theorem markovFamily_incl (δ p : K) (n : ℕ) (x : HeckeAlgebraB K ((t : K) - 1) t n) :
    markovFamily t δ p (n + 1) (incl _ _ (Nat.le_succ n) x) = δ * markovFamily t δ p n x := by
  rw [markovFamily_apply, markovFamily_apply, family_incl, pow_succ]
  ring

/-- The Markov rule. -/
theorem markovFamily_incl_mul_T (δ p : K) (n : ℕ) (x : HeckeAlgebraB K ((t : K) - 1) t (n + 1)) :
    markovFamily t δ p (n + 1 + 1) (incl _ _ (Nat.le_succ (n + 1)) x *
        T _ _ (n := n + 2) (Fin.last n)) =
      δ * p * markovFamily t δ p (n + 1) x := by
  have h := family_mid p n x (1 : HeckeAlgebraB K ((t : K) - 1) t (n + 1))
  rw [map_one, mul_one, mul_one] at h
  rw [markovFamily_apply, markovFamily_apply, h, pow_succ]
  ring

/-- An added cycle of `m - q + 1` strands multiplies the value. -/
theorem markovFamily_incl_mul_cw (δ p : K) (q m : ℕ) (hq : q ≤ m)
    (y : HeckeAlgebraB K ((t : K) - 1) t q) :
    markovFamily t δ p (m + 1) (incl _ _ (hq.trans (Nat.le_succ m)) y * cw m q) =
      markovFamily t δ p q y * (δ * (δ * p) ^ (m - q)) := by
  induction m, hq using Nat.le_induction with
  | base =>
    rw [cw_of_le le_rfl, mul_one, markovFamily_incl, Nat.sub_self, pow_zero, mul_one, mul_comm]
  | succ m hq ih =>
    have e : incl _ _ (Nat.le_succ (m + 1)) (incl _ _ (hq.trans (Nat.le_succ m)) y) =
        incl ((t : K) - 1) (t : K) ((hq.trans (Nat.le_succ m)).trans (Nat.le_succ (m + 1))) y :=
      incl_incl _ _ _ _ y
    rw [cw_succ_eq hq, ← mul_assoc, ← e, show (up m (cw m q) :
      HeckeAlgebraB K ((t : K) - 1) t (m + 1 + 1)) = incl _ _ (Nat.le_succ (m + 1)) (cw m q) from rfl,
      ← map_mul, gen_of_lt (Nat.lt_succ_self m)]
    refine (markovFamily_incl_mul_T δ p m _).trans ?_
    rw [ih, Nat.succ_sub hq, pow_succ]
    ring

/-- **The rescaled Ocneanu traces form a trace family.** -/
theorem isTraceFamily_markovFamily (δ p : K) : IsTraceFamily t (markovFamily t δ p) := by
  have h0 : markovFamily t δ p 0 1 = 1 := by
    rw [markovFamily_apply, family_one, pow_zero, mul_one]
  have hc : ∀ n x y, markovFamily t δ p n (x * y) = markovFamily t δ p n (y * x) := fun n x y => by
    rw [markovFamily_apply, markovFamily_apply, family_comm]
  exact ⟨h0, hc, fun k l x y => map_incl_mul_shift_of_blocks (μ := LinearMap.mul K K) (e := (1 : K))
    (τ := markovFamily t δ p) (A := fun j => δ * (δ * p) ^ j) mul_assoc mul_one h0 hc
    (fun q m hq z => markovFamily_incl_mul_cw δ p q m hq z) k l x y⟩

/-- **The rows at `v = s ^ (-N)`.** -/
theorem rowValue_markovFamily [CharZero K] (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (ht : Admissible (s ^ 2)) (N : ℕ) (δ p : K)
    (hδ : δ * ((s : K) - ((s⁻¹ : Kˣ) : K)) =
      ((s ^ (N : ℤ) : Kˣ) : K) - ((s ^ (-(N : ℤ)) : Kˣ) : K))
    (hp : δ * p = ((s ^ ((N : ℤ) + 1) : Kˣ) : K)) :
    rowValue (markovFamily (s ^ 2) δ p) ht =
      completeHom fun a : Fin N => ((s ^ (2 * (a : ℤ) + 1 - N) : Kˣ) : K) := by
  have hfam := isTraceFamily_markovFamily (t := s ^ 2) δ p
  funext k
  cases k with
  | zero => rw [hfam.rowValue_zero, completeHom_zero]
  | succ k =>
    exact markov_matUnit_row_eq_completeHom s hs ht N _ δ hδ
      (by rw [markovFamily_apply, family_one, pow_one, mul_one]) hfam.map_mul_comm
      (fun m x => markovFamily_incl δ p (m + 1) x)
      (fun m x => by rw [markovFamily_incl_mul_T, hp]) k

/-- **The primitive idempotents at `v = s ^ (-N)`.**  The value is the Schur function of the shape
in `s ^ (1 - N), …, s ^ (N - 1)`. -/
theorem markovFamily_matUnit [CharZero K] (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (ht : Admissible (s ^ 2)) (N : ℕ) (δ p : K)
    (hδ : δ * ((s : K) - ((s⁻¹ : Kˣ) : K)) =
      ((s ^ (N : ℤ) : Kˣ) : K) - ((s ^ (-(N : ℤ)) : Kˣ) : K))
    (hp : δ * p = ((s ^ ((N : ℤ) + 1) : Kˣ) : K)) {n : ℕ} (U : Std n) :
    markovFamily (s ^ 2) δ p n (matUnit ht U U) =
      jtDet (completeHom fun a : Fin N => ((s ^ (2 * (a : ℤ) + 1 - N) : Kˣ) : K))
        (U.shape.rowSeq (U.shape.colLen 0)) := by
  rw [(isTraceFamily_markovFamily δ p).apply_matUnit_eq_jtDet ht _ U le_rfl,
    rowValue_markovFamily s hs ht N δ p hδ hp]

end ContentRep

end HeckeAlgebraB
