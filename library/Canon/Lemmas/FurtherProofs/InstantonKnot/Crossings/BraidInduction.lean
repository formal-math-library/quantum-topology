/-
Induction on closed braids by crossings.
-/
import Canon.Lemmas.Braid.SkeinUniqueness

/-!
# Properties of closed braids that pass over crossings

Let a property of braids be invariant under Markov equivalence, hold for the trivial braid on one
strand and for the braids with a free last strand, and let it pass over a crossing whenever it holds
for the braid without the crossing.  Then all braids have it.  The induction is that of the
uniqueness of an invariant with a skein relation.

## Main results

* `FurtherProofs.InstantonKnot.forall_braidGroup_of_skein`
-/

open Braid Braid.BraidGroup

namespace FurtherProofs.InstantonKnot

/-- The property `P` of braids passes over crossings, and the braids `ι a` and `ι a * s * ι b` have
it, where `ι` adds a last strand and `s` is the last generator. -/
private structure PassesOver (k : ℕ) (P : BraidGroup (k + 1) → Prop) : Prop where
  skein : ∀ (x y : BraidGroup (k + 1)) (i : Fin k), P (x * y) →
    (P (x * σ (n := k + 1) i * y) ↔ P (x * (σ (n := k + 1) i)⁻¹ * y))
  incl : ∀ a : BraidGroup k, P (inclSucc k a)
  mid : ∀ j : Fin k, j.val + 1 = k → ∀ a b : BraidGroup k,
    P (inclSucc k a * σ (n := k + 1) j * inclSucc k b)

/-- The braids `s * ι a * s * ι b`. -/
private theorem PassesOver.last_mul {k : ℕ}
    (ih : ∀ P : BraidGroup (k + 1) → Prop, PassesOver k P → ∀ x, P x)
    {P : BraidGroup (k + 2) → Prop} (hP : PassesOver (k + 1) P) (a b : BraidGroup (k + 1)) :
    P (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a * σ (n := k + 2) (Fin.last k) *
      inclSucc (k + 1) b) := by
  refine ih (fun a => P (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a *
    σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b)) ⟨fun x y i h => ?_, fun c => ?_,
      fun j hj c d => ?_⟩ a
  · have h1 := hP.skein (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) x)
      (inclSucc (k + 1) y * σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b) i.castSucc
    simp only [map_mul, map_inv, inclSucc_σ_castSucc, mul_assoc] at h h1 ⊢
    exact h1 h
  · have h1 := hP.skein (inclSucc (k + 1) (inclSucc k c) * σ (n := k + 2) (Fin.last k))
      (inclSucc (k + 1) b) (Fin.last k) (hP.mid (Fin.last k) rfl _ _)
    rw [mul_inv_cancel_right, ← map_mul] at h1
    show P (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) (inclSucc k c) * _ * _)
    rw [(commute_σ_last_inclSucc_inclSucc k c).eq]
    exact h1.2 (hP.incl _)
  · have hc := (commute_σ_last_inclSucc_inclSucc k c).eq
    have hd := (commute_σ_last_inclSucc_inclSucc k d).eq
    have hbr : σ (n := k + 2) (Fin.last k) * σ (n := k + 2) j.castSucc *
        σ (n := k + 2) (Fin.last k) =
        σ (n := k + 2) j.castSucc * σ (n := k + 2) (Fin.last k) * σ (n := k + 2) j.castSucc :=
      (σ_braid (n := k + 2) (i := j.castSucc) (j := Fin.last k) (by simpa using hj)).symm
    have h := hP.mid (Fin.last k) rfl (inclSucc k c * σ (n := k + 1) j)
      (σ (n := k + 1) j * inclSucc k d * b)
    have e : σ (n := k + 2) (Fin.last k) *
        inclSucc (k + 1) (inclSucc k c * σ (n := k + 1) j * inclSucc k d) *
          σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b =
        inclSucc (k + 1) (inclSucc k c * σ (n := k + 1) j) * σ (n := k + 2) (Fin.last k) *
          inclSucc (k + 1) (σ (n := k + 1) j * inclSucc k d * b) := by
      simp only [map_mul, inclSucc_σ_castSucc]
      calc _ = σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) (inclSucc k c) *
            σ (n := k + 2) j.castSucc * (inclSucc (k + 1) (inclSucc k d) *
              σ (n := k + 2) (Fin.last k)) * inclSucc (k + 1) b := by simp only [mul_assoc]
        _ = inclSucc (k + 1) (inclSucc k c) * (σ (n := k + 2) (Fin.last k) *
            σ (n := k + 2) j.castSucc * σ (n := k + 2) (Fin.last k)) *
              inclSucc (k + 1) (inclSucc k d) * inclSucc (k + 1) b := by
          rw [hc, ← hd]
          simp only [mul_assoc]
        _ = _ := by
          rw [hbr]
          simp only [mul_assoc]
    exact e ▸ h

/-- The property of the products with a generator or its inverse on the left. -/
private theorem PassesOver.translate {k : ℕ} {P : BraidGroup (k + 2) → Prop}
    (hP : PassesOver (k + 1) P)
    (hlast : ∀ a b : BraidGroup (k + 1), P (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a *
      σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b)) (i : Fin (k + 1)) :
    PassesOver (k + 1) (fun y => P (σ (n := k + 2) i * y)) ∧
      PassesOver (k + 1) (fun y => P ((σ (n := k + 2) i)⁻¹ * y)) := by
  have hj : ∀ j : Fin (k + 1), j.val + 1 = k + 1 → j = Fin.last k := fun j hj =>
    Fin.ext (by simpa using hj)
  have hs : ∀ a : BraidGroup (k + 1), P (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a) :=
    fun a => by simpa using hP.mid (Fin.last k) rfl 1 a
  have hinv : ∀ y, P y → P (σ (n := k + 2) (Fin.last k) * y) →
      P ((σ (n := k + 2) (Fin.last k))⁻¹ * y) := fun y h h' => by
    have h1 := hP.skein 1 y (Fin.last k)
    rw [one_mul, one_mul, one_mul] at h1
    exact (h1 h).1 h'
  refine ⟨⟨fun x y i' h => ?_, fun a => ?_, fun j hj' a b => ?_⟩, fun x y i' h => ?_, fun a => ?_,
    fun j hj' a b => ?_⟩
  · have h1 := hP.skein (σ (n := k + 2) i * x) y i'
    simp only [mul_assoc] at h h1 ⊢
    exact h1 h
  · rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · simpa only [map_mul, inclSucc_σ_castSucc] using hP.incl (σ (n := k + 1) i' * a)
    · exact hs a
  · obtain rfl := hj j hj'
    rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · simpa only [map_mul, inclSucc_σ_castSucc, mul_assoc] using
        hP.mid (Fin.last k) rfl (σ (n := k + 1) i' * a) b
    · simpa only [mul_assoc] using hlast a b
  · have h1 := hP.skein ((σ (n := k + 2) i)⁻¹ * x) y i'
    simp only [mul_assoc] at h h1 ⊢
    exact h1 h
  · rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · simpa only [map_mul, map_inv, inclSucc_σ_castSucc] using
        hP.incl ((σ (n := k + 1) i')⁻¹ * a)
    · exact hinv _ (hP.incl a) (hs a)
  · obtain rfl := hj j hj'
    rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · simpa only [map_mul, map_inv, inclSucc_σ_castSucc, mul_assoc] using
        hP.mid (Fin.last k) rfl ((σ (n := k + 1) i')⁻¹ * a) b
    · exact hinv _ (hP.mid (Fin.last k) rfl a b) (by simpa only [mul_assoc] using hlast a b)

/-- All braids have the property. -/
private theorem PassesOver.all :
    ∀ (k : ℕ) (P : BraidGroup (k + 1) → Prop), PassesOver k P → ∀ x, P x
  | 0, P, hP, x => by
    have := subsingleton_of_le_one (n := 1) le_rfl
    rw [Subsingleton.elim x (inclSucc 0 1)]
    exact hP.incl 1
  | k + 1, P, hP, x => by
    induction x using induction_left generalizing P with
    | one => simpa using hP.incl 1
    | mul i x ihx => exact ihx _ (hP.translate (hP.last_mul (PassesOver.all k)) i).1
    | inv_mul i x ihx => exact ihx _ (hP.translate (hP.last_mul (PassesOver.all k)) i).2

/-- **A property that passes over crossings** holds for all braids with at least one strand, if it
is invariant under Markov equivalence and holds for the trivial braid on one strand and for the
braids with a free last strand. -/
theorem forall_braidGroup_of_skein {P : ∀ n, BraidGroup n → Prop}
    (hM : ∀ x y : Σ n, BraidGroup n, MarkovEquiv x y → P x.1 x.2 → P y.1 y.2) (h1 : P 1 1)
    (hsplit : ∀ (n : ℕ) (α : BraidGroup (n + 1)), P (n + 2) (inclSucc (n + 1) α))
    (hS : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)), P n (α * γ) →
      (P n (α * σ i * γ) ↔ P n (α * (σ i)⁻¹ * γ))) (n : ℕ) (β : BraidGroup (n + 1)) :
    P (n + 1) β := by
  induction n with
  | zero =>
    have := subsingleton_of_le_one (n := 1) le_rfl
    rwa [Subsingleton.elim β 1]
  | succ n ih =>
    refine PassesOver.all (n + 1) (P (n + 2)) ⟨hS (n + 2), hsplit n, fun j hj a b => ?_⟩ β
    obtain rfl : j = Fin.last n := Fin.ext (by simpa using hj)
    have h2 := hM _ _ (MarkovEquiv.stab (b * a)) (ih (b * a))
    rw [map_mul, mul_assoc] at h2
    exact hM _ _ (MarkovEquiv.of_move (MarkovMove.mul_comm _ _)) h2

end FurtherProofs.InstantonKnot
