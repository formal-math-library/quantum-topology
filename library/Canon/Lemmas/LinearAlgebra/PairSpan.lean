/-
Sums of two pairs with a common point.
-/
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Sums of two pairs with a common point

A finite set is cut into two nonempty parts.  The functions on its unordered pairs that are sums
of the indicators of two pairs `{a, p}`, `{b, p}` with `a` and `b` in different parts span all but
at most one dimension: a functional that kills them is, up to a scalar, `-1` on pairs inside a
part and `1` on the others.

## Main results

* `Sym2.exists_eq_ite_of_add_eq_zero`: the functionals.
* `Sym2.choose_two_le_finrank_add_one`: the span.
-/

namespace Sym2

variable {S K : Type*} [Field K] (σ : S → Bool)

/-- A function on pairs killed by all sums of two pairs with a common point and ends in different
parts is, up to a scalar, the difference of mixed and unmixed pairs. -/
theorem exists_eq_ite_of_add_eq_zero (g : Sym2 S → K) (hσ : ∃ a b, σ a ≠ σ b)
    (h : ∀ a b p, σ a ≠ σ b → p ≠ a → p ≠ b → g s(a, p) + g s(b, p) = 0) :
    ∃ c : K, ∀ p q, p ≠ q → g s(p, q) = if σ p = σ q then -c else c := by
  obtain ⟨a₀, b₀, h₀⟩ := hσ
  refine ⟨g s(a₀, b₀), ?_⟩
  -- mixed pairs with a common point
  have share : ∀ a a' b, σ a ≠ σ b → σ a' ≠ σ b → g s(a', b) = g s(a, b) := by
    intro a a' b hab ha'b
    rcases eq_or_ne a' a with rfl | hne
    · rfl
    have e₁ := h a b a' hab hne (fun e => ha'b (e ▸ rfl))
    have e₂ := h a' b a ha'b hne.symm (fun e => hab (e ▸ rfl))
    rw [eq_swap (a := a') (b := a), eq_swap (a := b) (b := a)] at e₂
    rw [eq_swap (a := b) (b := a')] at e₁
    exact add_left_cancel (e₁.trans e₂.symm)
  intro p q hpq
  split_ifs with hs
  · obtain ⟨b, hb, hc⟩ : ∃ b, σ p ≠ σ b ∧ g s(b, q) = g s(a₀, b₀) := by
      by_cases hpa : σ p = σ a₀
      · refine ⟨b₀, fun e => h₀ (hpa.symm.trans e), ?_⟩
        rw [eq_swap]
        exact share a₀ q b₀ h₀ (fun e => h₀ (hpa.symm.trans (hs.trans e)))
      · refine ⟨a₀, hpa, ?_⟩
        rw [eq_swap, share b₀ q a₀ (Ne.symm h₀) (hs ▸ hpa), eq_swap]
    have e := h p b q hb hpq.symm (fun e => hb (hs.trans (congrArg σ e)))
    rw [hc] at e
    exact eq_neg_of_add_eq_zero_left e
  · by_cases hpa : σ p = σ a₀
    · rw [share a₀ p q (fun e => hs (hpa.trans e)) hs, eq_swap,
        share b₀ q a₀ (Ne.symm h₀) (fun e => hs (hpa.trans e.symm)), eq_swap]
    · have hqa : σ q = σ a₀ := by
        revert hs hpa
        cases σ p <;> cases σ q <;> cases σ a₀ <;> simp
      rw [eq_swap, share a₀ q p (Ne.symm hpa) (Ne.symm hs), eq_swap,
        share b₀ p a₀ (Ne.symm h₀) hpa, eq_swap]

variable [Fintype S] [DecidableEq S]

/-- The sums of two pairs with a common point span all but at most one dimension. -/
theorem choose_two_le_finrank_add_one (hσ : ∃ a b, σ a ≠ σ b)
    (W : Submodule K ({z : Sym2 S // ¬ z.IsDiag} → K))
    (hW : ∀ (a b p : S) (hap : p ≠ a) (hbp : p ≠ b), σ a ≠ σ b →
      (Pi.single ⟨s(a, p), by simpa using hap.symm⟩ 1 +
        Pi.single ⟨s(b, p), by simpa using hbp.symm⟩ 1 : {z : Sym2 S // ¬ z.IsDiag} → K) ∈ W) :
    (Fintype.card S).choose 2 ≤ Module.finrank K W + 1 := by
  classical
  let Q := {z : Sym2 S // ¬ z.IsDiag}
  let sgn : Sym2 S → K := Sym2.lift ⟨fun p q => if σ p = σ q then -1 else 1, fun p q => by
    simp only [eq_comm]⟩
  let φ₀ : Module.Dual K (Q → K) := ∑ z : Q, sgn z.1 • LinearMap.proj z
  have hann : W.dualAnnihilator ≤ Submodule.span K {φ₀} := by
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    let g : Sym2 S → K := fun z => if h : z.IsDiag then 0 else φ (Pi.single ⟨z, h⟩ 1)
    obtain ⟨c, hc⟩ := exists_eq_ite_of_add_eq_zero σ g hσ fun a b p hab hap hbp => by
      simp only [g, dif_neg (show ¬ Sym2.IsDiag s(a, p) by simpa using hap.symm),
        dif_neg (show ¬ Sym2.IsDiag s(b, p) by simpa using hbp.symm)]
      rw [← map_add]
      exact hφ _ (hW a b p hap hbp hab)
    refine Submodule.mem_span_singleton.2 ⟨c, (Pi.basisFun K Q).ext fun z => ?_⟩
    obtain ⟨z, hz⟩ := z
    induction z with
    | h p q =>
      have := hc p q (by simpa using hz)
      simp only [g, dif_neg hz] at this
      rw [Pi.basisFun_apply, this]
      simp only [φ₀, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, sgn]
      rw [Finset.sum_eq_single (⟨s(p, q), hz⟩ : Q) (fun b _ hb => if_neg hb)
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Sym2.lift_mk]
      split_ifs with h <;> simp [h]
  have h1 : Module.finrank K W.dualAnnihilator ≤ 1 :=
    (Submodule.finrank_mono hann).trans
      ((finrank_span_le_card ({φ₀} : Set (Module.Dual K (Q → K)))).trans (by simp))
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_pi, Sym2.card_subtype_not_diag] at h2
  omega

end Sym2
