/-
The idempotent `b_n` of Rouquier's monoidal category in the nil affine Hecke algebra.
-/
import Canon.Lemmas.KacMoody.HalfNilIdempotent
import Canon.Lemmas.KLR.NilHeckeDual

/-!
# The idempotent `b_n` in the nil affine Hecke algebra

The endomorphisms of `E_s^n` in Rouquier's category `B` are the nil affine Hecke algebra on the
dots `X_a` and the crossings `T_a`, and `b_n` is its element `T_{w_0} X_1^{n-1} ⋯ X_{n-1}`.

## Main results

* `KacMoody.B.exists_equiv_nilHecke`.
-/

universe u w

open CategoryTheory PresentedBicategory KLRAlgebra

namespace KacMoody.B

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- **The idempotent `b_n` is `T_{w_0} X_1^{n-1} ⋯ X_{n-1}`.**  The endomorphisms of `E_s^n` are the
nil affine Hecke algebra of `n` strands of the colour `s`: the dot on a strand is `X_a`, the
crossing of two neighbouring strands is `T_a`, and what is applied later stands on the left. -/
theorem exists_equiv_nilHecke (s : I) (n : ℕ) :
    ∃ e : (power k Q s n ⟶ power k Q s n) ≃ₗ[k] KLRAlgebra Q (Multiset.replicate n s),
      e (𝟙 _) = 1 ∧ (∀ η θ, e (η ≫ θ) = e θ * e η) ∧
      (∀ (a : Fin (Multiset.card (Multiset.replicate n s))) h,
        e (cell _ _ (halfDot k (List.replicate a s) s (List.replicate (n - 1 - a) s)) h) =
          dotSum Q a) ∧
      (∀ (a : Fin (Multiset.card (Multiset.replicate n s) - 1)) h,
        e (cell _ _ (halfCross k (List.replicate a s) s s (List.replicate (n - 2 - a) s)) h) =
          crossSum Q a) ∧
      e (divIdem k Q s n) = longCross Q _ * stairDots Q _ := by
  have hw : ((List.replicate n s : List I) : Multiset I) = Multiset.replicate n s :=
    Multiset.coe_replicate n s
  have h1 := wordIdem_replicate Q s n
  have hb : Function.Bijective
      (halfKLR Q (Multiset.replicate n s) (power k Q s n) (power k Q s n)) := by
    refine ⟨homKLR_injective hw hw, fun r => ?_⟩
    obtain ⟨η, hη⟩ := exists_homKLR_eq (Q := Q) hw hw r
    exact ⟨η, hη.trans (by rw [h1, one_mul, mul_one])⟩
  have hc : ∀ m h, halfKLR Q (Multiset.replicate n s) (power k Q s n) (power k Q s n)
      (cell _ _ m h) = diagKLR Q _ m := fun m h => (halfKLR_cell h).trans (by
        rw [show (power k Q s n).1 = List.replicate n s from rfl, h1, one_mul])
  have hs := Seq.subsingleton_of_forall_eq (forall_eq_replicate s n)
  refine ⟨LinearEquiv.ofBijective _ hb, ?_, fun η θ => ?_, fun a h => ?_, fun a h => ?_, ?_⟩
  · exact (halfKLR_id _).trans h1
  · exact halfKLR_comp η θ
  · have hx : List.replicate (a : ℕ) s ++ s :: List.replicate (n - 1 - a) s =
        List.replicate n s := by
      rw [← List.replicate_succ, ← List.replicate_add]
      congr 1
      have := a.2.trans_eq (Multiset.card_replicate n s)
      omega
    refine (hc _ h).trans ?_
    rw [halfDot, diagKLR_dot hw hx a (by simp), dotSum,
      Fintype.sum_subsingleton _ (Seq.ofWord _ hw)]
  · have hx : List.replicate (a : ℕ) s ++ s :: s :: List.replicate (n - 2 - a) s =
        List.replicate n s := by
      rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
      congr 1
      have := a.2.trans_eq (congrArg (· - 1) (Multiset.card_replicate n s))
      omega
    refine (hc _ h).trans ?_
    rw [halfCross, diagKLR_cross hw hx a (by simp), crossSum,
      Fintype.sum_subsingleton _ (Seq.ofWord _ hw)]
  · refine (hc _ _).trans ?_
    rw [diagKLR_halfStair_mul_halfLong, psi_stairDots_mul_longCross Q (forall_eq_replicate s n)]

end KacMoody.B
