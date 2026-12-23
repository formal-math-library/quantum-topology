import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.Soergel.DemazureRelations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The nilHecke ring acts on the coinvariants

The dots and the divided differences act on the polynomials modulo the symmetric polynomials
without constant term, and the `n`-th power of each of the `n` dots acts by zero. So the nilHecke
ring is not zero modulo the `n`-th power of a dot.

## Main results

* `FurtherTheory.Webster.exists_nilHecke_representation`: a representation in which these powers
  vanish.
-/

universe u v

namespace FurtherTheory.Webster

open KLRAlgebra MvPolynomial Soergel

section Ideal

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The ideal of the symmetric polynomials without constant term. -/
noncomputable def coinvariantIdeal : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span {p | p.IsSymmetric ∧ constantCoeff p = 0}

variable {k n}

/-- The polynomials of the ideal have no constant term. -/
theorem constantCoeff_eq_zero_of_mem {f : MvPolynomial (Fin n) k} (hf : f ∈ coinvariantIdeal k n) :
    constantCoeff f = 0 :=
  (Ideal.span_le.2 fun _ hp => hp.2 : coinvariantIdeal k n ≤ RingHom.ker constantCoeff) hf

/-- The high powers of the variables are in the ideal. -/
theorem X_pow_mem_coinvariantIdeal (a : Fin n) {m : ℕ} (hm : n ≤ m) :
    (X a : MvPolynomial (Fin n) k) ^ m ∈ coinvariantIdeal k n := by
  have h := congrArg (Polynomial.eval (-X a)) (prod_C_add_X_eq_sum_esymm (R := k) (σ := Fin n))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ a) (by simp),
    Polynomial.eval_finsetSum, Finset.sum_range_succ'] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    esymm_zero, one_mul, Nat.sub_zero, Fintype.card_fin] at h
  have h1 : (-X a : MvPolynomial (Fin n) k) ^ n ∈ coinvariantIdeal k n := by
    rw [eq_neg_of_add_eq_zero_right h.symm]
    refine neg_mem (sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span
      ⟨esymm_isSymmetric _ _ _, ?_⟩))
    rw [esymm, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hs).2]; omega)
    rw [map_prod]
    exact Finset.prod_eq_zero hb (constantCoeff_X k b)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h2 : (X a : MvPolynomial (Fin n) k) ^ n = (-1) ^ n * (-X a) ^ n := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  rw [pow_add, h2]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h1)

/-- The divided differences keep the ideal. -/
theorem demazure_mem_coinvariantIdeal {a b : Fin n} (hab : a ≠ b) {f : MvPolynomial (Fin n) k}
    (hf : f ∈ coinvariantIdeal k n) : demazure a b f ∈ coinvariantIdeal k n := by
  suffices h : ∀ g, demazure a b (g * f) ∈ coinvariantIdeal k n by simpa using h 1
  induction hf using Submodule.span_induction with
  | mem p hp =>
    intro g
    rw [mul_comm, demazure_invariant_mul hab (hp.1 _)]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span hp)
  | zero => simp
  | add p q _ _ hp hq =>
    intro g
    rw [mul_add, map_add]
    exact add_mem (hp g) (hq g)
  | smul r p _ hp =>
    intro g
    rw [smul_eq_mul, ← mul_assoc]
    exact hp _

end Ideal

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- **A representation of the nilHecke ring** in which the `n`-th powers of the `n` dots vanish. -/
theorem exists_nilHecke_representation [Nontrivial k] (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) :
    ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V) (ρ : KLRAlgebra Q ν →ₐ[k] Module.End k V),
      Nontrivial V ∧ ∀ a m, Multiset.card ν ≤ m → ρ (dotSum Q a ^ m) = 0 := by
  let J := (coinvariantIdeal k (Multiset.card ν)).restrictScalars k
  let X' : Fin (Multiset.card ν) → Module.End k (MvPolynomial (Fin (Multiset.card ν)) k ⧸ J) :=
    fun a => J.mapQ J (LinearMap.mulLeft k (X a)) fun f hf => Ideal.mul_mem_left _ _ hf
  have hne : ∀ a : Fin (Multiset.card ν - 1), lo a ≠ hi a := fun a h => by
    have := congrArg Fin.val h
    simp [lo, hi] at this
  let T' : Fin (Multiset.card ν - 1) → Module.End k (MvPolynomial (Fin (Multiset.card ν)) k ⧸ J) :=
    fun a => J.mapQ J (demazure (lo a) (hi a)) fun f hf => demazure_mem_coinvariantIdeal (hne a) hf
  have hext : ∀ F G : Module.End k (MvPolynomial (Fin (Multiset.card ν)) k ⧸ J),
      (∀ f, F (J.mkQ f) = G (J.mkQ f)) → F = G := fun F G hFG =>
    LinearMap.ext fun v => by
      obtain ⟨f, rfl⟩ := J.mkQ_surjective v
      exact hFG f
  have hlo : ∀ (a : Fin (Multiset.card ν - 1)) (f : MvPolynomial (Fin (Multiset.card ν)) k),
      demazure (lo a) (hi a) (X (lo a) * f) = X (hi a) * demazure (lo a) (hi a) f + f :=
    fun a f => by
      rw [demazure_mul (hne a), demazure_X_left (hne a), rename_X, Equiv.swap_apply_left, one_mul,
        add_comm]
  have hhi : ∀ (a : Fin (Multiset.card ν - 1)) (f : MvPolynomial (Fin (Multiset.card ν)) k),
      demazure (lo a) (hi a) (X (hi a) * f) + f = X (lo a) * demazure (lo a) (hi a) f :=
    fun a f => by
      rw [demazure_mul (hne a), demazure_X_right (hne a), rename_X, Equiv.swap_apply_right]
      ring
  have hbraid : ∀ a b : Fin (Multiset.card ν - 1), b.1 = a.1 + 1 →
      ∀ f : MvPolynomial (Fin (Multiset.card ν)) k,
        demazure (lo a) (hi a) (demazure (lo b) (hi b) (demazure (lo a) (hi a) f)) =
          demazure (lo b) (hi b) (demazure (lo a) (hi a) (demazure (lo b) (hi b) f)) := by
    intro a b hab f
    obtain e : lo b = hi a := Fin.ext hab
    have h2 : lo a ≠ hi b := fun e => by
      have h3 : (a : ℕ) = b + 1 := congrArg Fin.val e
      omega
    rw [e]
    exact demazure_braid (hne a) h2 (e ▸ hne b) f
  have hfar : ∀ a b : Fin (Multiset.card ν - 1), a.1 + 1 < b.1 →
      ∀ f : MvPolynomial (Fin (Multiset.card ν)) k,
        demazure (lo a) (hi a) (demazure (lo b) (hi b) f) =
          demazure (lo b) (hi b) (demazure (lo a) (hi a) f) := by
    intro a b hab
    refine demazure_comm_of_disjoint (hne a) (hne b) ?_ ?_ ?_ ?_ <;> rw [Ne, Fin.ext_iff]
    · show (a : ℕ) ≠ b
      omega
    · show (a : ℕ) ≠ b + 1
      omega
    · show (a : ℕ) + 1 ≠ b
      omega
    · show (a : ℕ) + 1 ≠ b + 1
      omega
  let ρ : KLRAlgebra Q ν →ₐ[k] Module.End k (MvPolynomial (Fin (Multiset.card ν)) k ⧸ J) :=
    liftNil Q h X' T' (fun a b => hext _ _ fun f => congrArg J.mkQ (mul_left_comm _ _ _))
      (fun a => hext _ _ fun f => (congrArg J.mkQ (demazure_demazure (hne a) f)).trans
        (map_zero _))
      (fun a b hab => hext _ _ fun f => congrArg J.mkQ (hfar a b hab f))
      (fun a b h1 h2 => hext _ _ fun f => congrArg J.mkQ (demazure_invariant_mul (hne a)
        (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne h1 h2]) f))
      (fun a => hext _ _ fun f => congrArg J.mkQ (hlo a f))
      (fun a => hext _ _ fun f => congrArg J.mkQ (hhi a f))
      (fun a b hab => hext _ _ fun f => congrArg J.mkQ (hbraid a b hab f))
  refine ⟨_, inferInstance, inferInstance, ρ, ?_, fun a m hm => ?_⟩
  · exact (Submodule.Quotient.nontrivial_iff).2 fun hJ => one_ne_zero (α := k)
      ((map_one constantCoeff).symm.trans (constantCoeff_eq_zero_of_mem
        (show (1 : MvPolynomial _ k) ∈ J from hJ ▸ Submodule.mem_top)))
  · have := Seq.subsingleton_of_forall_eq h
    obtain ⟨s⟩ := Seq.nonempty ν
    have h1 : ρ (dotSum Q a) = X' a := by
      rw [dotSum, Fintype.sum_subsingleton _ s]
      exact liftNil_dot Q h X' T' _ _ _ _ _ _ _ a s
    have h2 : ∀ m f, (X' a ^ m) (J.mkQ f) = J.mkQ (X a ^ m * f) := fun m => by
      induction m with
      | zero => exact fun f => congrArg J.mkQ (by rw [pow_zero, one_mul])
      | succ m ih =>
        intro f
        rw [pow_succ, Module.End.mul_apply, pow_succ, mul_assoc]
        exact ih (X a * f)
    rw [map_pow, h1]
    refine hext _ _ fun f => (h2 m f).trans ((Submodule.Quotient.mk_eq_zero J).2 ?_)
    exact Ideal.mul_mem_right _ _ (X_pow_mem_coinvariantIdeal a hm)

end FurtherTheory.Webster
