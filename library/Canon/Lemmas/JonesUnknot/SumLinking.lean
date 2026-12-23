/-
The components and the linking numbers of a connected sum of links.
-/
import Canon.Lemmas.JonesUnknot.SumNumbering
import Canon.Lemmas.Knot.LinkingHomology

/-!
# Linking numbers of a connected sum of links

The components of a connected sum of two links are those of the summands, except that the two
components along which the sum is taken become one.  Two components of one summand have the
linking number that they have in the sum, and two components of different summands, neither of
them the common one, have linking number zero.

## Main results

* `JonesUnknot.linkingIntegral_eq_zero_of_halfSpace`
* `JonesUnknot.exists_numbering_of_isConnectedSum`
-/

open scoped Manifold ContDiff

namespace JonesUnknot

open Knot

/-- Two closed curves on different sides of a plane `x = 0` have linking integral zero. -/
theorem linkingIntegral_eq_zero_of_halfSpace {c d : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ 2 c) (hd : ContDiff ℝ 2 d) (pc : Function.Periodic c (2 * Real.pi))
    (pd : Function.Periodic d (2 * Real.pi)) (σ : ℝ) (hσc : ∀ t, 0 < σ * c t 0)
    (hσ : ∀ t, σ * d t 0 ≤ 0) : linkingIntegral c d = 0 := by
  have hne : ∀ s t, c s ≠ d t := fun s t h => (hσc s).not_ge (h ▸ hσ t)
  rw [linkingIntegral_eq_of_halfSpace hc (c' := fun _ => c 0) contDiff_const hd pc (fun _ => rfl) pd
    hne σ hσ fun t => .inr ⟨hσc t, hσc 0⟩, linkingIntegral_symm contDiff_const (hd.of_le one_le_two)
    fun _ t => hne 0 t, linkingIntegral_const_right]

variable {n₁ n₂ n : ℕ}

/-- **The components and the linking numbers of a connected sum of links.**  The components of the
two summands are numbered by those of the sum: the components `i₁` and `i₂` are the two parts of
one component of the sum, and every other component of a summand is one of the sum.  The linking
numbers in the summands are those in the sum, and components of different summands have linking
number zero. -/
theorem exists_numbering_of_isConnectedSum {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L₁.IsConnectedSum L₂ L) :
    ∃ (e₁ : Fin n₁ ↪ Fin n) (e₂ : Fin n₂ ↪ Fin n) (i₁ : Fin n₁) (i₂ : Fin n₂),
      e₁ i₁ = e₂ i₂ ∧ (∀ a b, e₁ a = e₂ b → a = i₁ ∧ b = i₂) ∧
      (∀ k, (∃ a, e₁ a = k) ∨ ∃ b, e₂ b = k) ∧
      (∀ a b, L.linkingNumber (e₁ a) (e₁ b) = L₁.linkingNumber a b) ∧
      (∀ a b, L.linkingNumber (e₂ a) (e₂ b) = L₂.linkingNumber a b) ∧
      (∀ a b, a ≠ i₁ → b ≠ i₂ → L.linkingNumber (e₁ a) (e₂ b) = 0) ∧
      (∀ a, a ≠ i₁ → (L.component (e₁ a)).IsotopicB (L₁.component a)) ∧
      (∀ b, b ≠ i₂ → (L.component (e₂ b)).IsotopicB (L₂.component b)) ∧
      Knot.IsConnectedSum (L₁.component i₁) (L₂.component i₂) (L.component (e₁ i₁)) := by
  obtain ⟨l₁, l₂, l, e₁, e₂, i₁, i₂, h₁, h₂, hl, he, hsum, hleft, hright, hmeet, hcover,
    hlk₁, hlk₂⟩ := exists_isSumPosition_of_isConnectedSum h
  have hcomp : ∀ {m : ℕ} {l' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {a : Fin m} {k : Fin n},
      l k = l' a → l.component k = l'.component a := fun h => Link.ext fun _ t => congrFun h t
  refine ⟨e₁, e₂, i₁, i₂, he, hmeet, hcover, fun a b => ?_, fun a b => ?_, fun a b ha hb => ?_,
    fun a ha => ?_, fun b hb => ?_, l₁.component i₁, l₂.component i₂, l.component (e₁ i₁),
    h₁.component i₁, h₂.component i₂, hl.component _, hsum⟩
  · rw [← hl.linkingNumber_eq, ← h₁.linkingNumber_eq, hlk₁]
  · rw [← hl.linkingNumber_eq, ← h₂.linkingNumber_eq, hlk₂]
  · rw [← hl.linkingNumber_eq, Link.linkingNumber_of_ne _ fun hne => ha (hmeet a b hne).1,
      (hleft a ha).1, (hright b hb).1,
      linkingIntegral_eq_zero_of_halfSpace ((l₁.contDiff a).of_le ENat.LEInfty.out)
        ((l₂.contDiff b).of_le ENat.LEInfty.out) (l₁.periodic a) (l₂.periodic b) (-1)
        (fun t => by linarith [(hleft a ha).2 t]) fun t => by linarith [(hright b hb).2 t]]
    simp
  · exact (hl.component _).symm.trans (hcomp (hleft a ha).1 ▸ h₁.component a)
  · exact (hl.component _).symm.trans (hcomp (hright b hb).1 ▸ h₂.component b)

end JonesUnknot
