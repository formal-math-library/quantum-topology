/-
An admissible triple has finitely many non-negative domains in each coset of periodic domains.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Mathlib.Order.WellFoundedSet

/-!
# Finiteness from admissibility of triples

On an admissible triple two domains that differ by a sum of periodic domains of the pairs, with
evaluations summing to zero, are never comparable.  So only finitely many domains of one index
have no negative multiplicity, and where the evaluations vanish finitely many at all (Ozsváth and
Szabó, Lemmas 8.9 and 8.10).

## Main definitions

* `FloerTheory.TriangleStepTests.IsPeriodicSum`: the sums of periodic domains of the three pairs.
* `FloerTheory.TriangleStepTests.HasValues`: relations with values that change sign with the domain.

## Main results

* `FloerTheory.TriangleStepTests.eq_zero_of_nonneg`: a sum with no negative multiplicity vanishes.
* `FloerTheory.TriangleStepTests.finite_nonneg_domains`, `finite_nonneg_domains_of_values`:
  finitely many non-negative domains.
-/

open Set HeegaardFloer FloerAnalysis
open Manifold3 (circleSet IsPeriodicDomain)

namespace FloerTheory.TriangleStepTests

variable {M : Type} [TopologicalSpace M] {g : ℕ} {S : Set M} {A B C : Fin g → Circle → M} {z : M}
  {f : Flavour}

/-- The sums of periodic domains of the three pairs. -/
def IsPeriodicSum (S : Set M) (A B C : Fin g → Circle → M) (z : M) (P : M → ℤ) : Prop :=
  ∃ P₁ P₂ P₃ : M → ℤ, IsPeriodicDomain S (circleSet A) (circleSet B) {z} P₁ ∧
    IsPeriodicDomain S (circleSet B) (circleSet C) {z} P₂ ∧
    IsPeriodicDomain S (circleSet A) (circleSet C) {z} P₃ ∧ ∀ p, P p = P₁ p + P₂ p + P₃ p

/-- Differences of sums of periodic domains are such sums. -/
theorem IsPeriodicSum.sub {P Q : M → ℤ} (hP : IsPeriodicSum S A B C z P)
    (hQ : IsPeriodicSum S A B C z Q) : IsPeriodicSum S A B C z fun p => P p - Q p := by
  obtain ⟨P₁, P₂, P₃, h₁, h₂, h₃, hP⟩ := hP
  obtain ⟨Q₁, Q₂, Q₃, k₁, k₂, k₃, hQ⟩ := hQ
  exact ⟨_, _, _,
    SpinAdmissible.isPeriodicDomain_add h₁ (isPeriodicDomain_neg k₁),
    SpinAdmissible.isPeriodicDomain_add h₂ (isPeriodicDomain_neg k₂),
    SpinAdmissible.isPeriodicDomain_add h₃ (isPeriodicDomain_neg k₃),
    fun p => by simp only [hP, hQ]; ring⟩

/-- Relations that hold at the values of evaluations `e₁`, `e₂`, `e₃` which respect differences:
for a `Spin^c` structure the pairings of its three restrictions with the periodic domains. -/
def HasValues (S : Set M) (A B C : Fin g → Circle → M) (z : M) (c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop)
    (e₁ e₂ e₃ : (M → ℤ) → ℤ) : Prop :=
  (∀ P, IsPeriodicDomain S (circleSet A) (circleSet B) {z} P →
    c₁ P (e₁ P) ∧ c₁ (fun p => -P p) (-e₁ P)) ∧
  (∀ P, IsPeriodicDomain S (circleSet B) (circleSet C) {z} P →
    c₂ P (e₂ P) ∧ c₂ (fun p => -P p) (-e₂ P)) ∧
  ∀ P, IsPeriodicDomain S (circleSet A) (circleSet C) {z} P →
    c₃ P (e₃ P) ∧ c₃ (fun p => -P p) (-e₃ P)

variable {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop} {e₁ e₂ e₃ : (M → ℤ) → ℤ}

/-- **Evaluations summing to zero**: a sum of periodic domains of that kind with no negative
multiplicity is zero off the circles, for weak and for strong admissibility. -/
theorem eq_zero_of_values (h : IsAdmissibleForPairings S A B C z c₁ c₂ c₃ f)
    (he : HasValues S A B C z c₁ c₂ c₃ e₁ e₂ e₃) {P₁ P₂ P₃ : M → ℤ}
    (h₁ : IsPeriodicDomain S (circleSet A) (circleSet B) {z} P₁)
    (h₂ : IsPeriodicDomain S (circleSet B) (circleSet C) {z} P₂)
    (h₃ : IsPeriodicDomain S (circleSet A) (circleSet C) {z} P₃)
    (hk : e₁ P₁ + e₂ P₂ + e₃ P₃ = 0)
    (h0 : ∀ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C), 0 ≤ P₁ p + P₂ p + P₃ p) {p : M}
    (hp : p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C)) : P₁ p + P₂ p + P₃ p = 0 := by
  by_contra hne
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · obtain ⟨q, hq, hlt⟩ := (h _ _ _ (isPeriodicDomain_neg h₁) (isPeriodicDomain_neg h₂)
      (isPeriodicDomain_neg h₃) ⟨p, hp, by intro h; exact hne (by linarith)⟩ _ _ _ (he.1 _ h₁).2
      (he.2.1 _ h₂).2 (he.2.2 _ h₃).2).1 hf 0 (by push_cast; linarith)
    have := h0 q hq
    simp only [Nat.cast_zero] at hlt
    linarith
  · obtain ⟨-, q, hq, hlt⟩ := (h P₁ P₂ P₃ h₁ h₂ h₃ ⟨p, hp, hne⟩ _ _ _ (he.1 _ h₁).1
      (he.2.1 _ h₂).1 (he.2.2 _ h₃).1).2 hf hk
    have := h0 q hq
    linarith

/-- **With vanishing evaluations** a sum of periodic domains with no negative multiplicity is
zero off the circles, for weak and for strong admissibility. -/
theorem eq_zero_of_nonneg
    (h : IsAdmissibleForPairings S A B C z (fun _ k => k = 0) (fun _ k => k = 0) (fun _ k => k = 0)
      f) {P : M → ℤ} (hP : IsPeriodicSum S A B C z P)
    (h0 : ∀ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C), 0 ≤ P p) {p : M}
    (hp : p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C)) : P p = 0 := by
  obtain ⟨P₁, P₂, P₃, h₁, h₂, h₃, e⟩ := hP
  rw [e]
  exact eq_zero_of_values h (e₁ := fun _ => 0) (e₂ := fun _ => 0) (e₃ := fun _ => 0)
    ⟨fun _ _ => ⟨rfl, neg_zero⟩, fun _ _ => ⟨rfl, neg_zero⟩, fun _ _ => ⟨rfl, neg_zero⟩⟩
    h₁ h₂ h₃ rfl (fun q hq => e q ▸ h0 q hq) hp

/-- **Finitely many non-negative domains of one index**: read on a finite set that meets every
region, the translates of a domain by sums of periodic domains of one evaluation with no negative
multiplicity are finitely many (Ozsváth and Szabó, Lemma 8.10). -/
theorem finite_nonneg_domains_of_values (h : IsAdmissibleForPairings S A B C z c₁ c₂ c₃ f)
    (he : HasValues S A B C z c₁ c₂ c₃ e₁ e₂ e₃)
    (hadd₁ : ∀ P Q, IsPeriodicDomain S (circleSet A) (circleSet B) {z} P →
      IsPeriodicDomain S (circleSet A) (circleSet B) {z} Q →
      e₁ (fun p => P p + -Q p) = e₁ P - e₁ Q)
    (hadd₂ : ∀ P Q, IsPeriodicDomain S (circleSet B) (circleSet C) {z} P →
      IsPeriodicDomain S (circleSet B) (circleSet C) {z} Q →
      e₂ (fun p => P p + -Q p) = e₂ P - e₂ Q)
    (hadd₃ : ∀ P Q, IsPeriodicDomain S (circleSet A) (circleSet C) {z} P →
      IsPeriodicDomain S (circleSet A) (circleSet C) {z} Q →
      e₃ (fun p => P p + -Q p) = e₃ P - e₃ Q)
    (F : Finset M) (hF : ↑F ⊆ S \ (circleSet A ∪ circleSet B ∪ circleSet C))
    (hmeet : ∀ P, IsPeriodicSum S A B C z P →
      ∀ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C), ∃ q ∈ F, P p = P q)
    (D₀ : M → ℤ) (K : ℤ) :
    {E : F → ℕ | ∃ P₁ P₂ P₃, IsPeriodicDomain S (circleSet A) (circleSet B) {z} P₁ ∧
      IsPeriodicDomain S (circleSet B) (circleSet C) {z} P₂ ∧
      IsPeriodicDomain S (circleSet A) (circleSet C) {z} P₃ ∧ e₁ P₁ + e₂ P₂ + e₃ P₃ = K ∧
      ∀ q : F, (E q : ℤ) = D₀ q + (P₁ q + P₂ q + P₃ q)}.Finite := by
  refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
  rintro E ⟨P₁, P₂, P₃, h₁, h₂, h₃, hP, hE⟩ E' ⟨Q₁, Q₂, Q₃, k₁, k₂, k₃, hQ, hE'⟩ hne hle
  refine hne (funext fun q => ?_)
  have d₁ := SpinAdmissible.isPeriodicDomain_add k₁ (isPeriodicDomain_neg h₁)
  have d₂ := SpinAdmissible.isPeriodicDomain_add k₂ (isPeriodicDomain_neg h₂)
  have d₃ := SpinAdmissible.isPeriodicDomain_add k₃ (isPeriodicDomain_neg h₃)
  have hsum : IsPeriodicSum S A B C z fun p =>
      (Q₁ p + -P₁ p) + (Q₂ p + -P₂ p) + (Q₃ p + -P₃ p) := ⟨_, _, _, d₁, d₂, d₃, fun _ => rfl⟩
  have hk : e₁ (fun p => Q₁ p + -P₁ p) + e₂ (fun p => Q₂ p + -P₂ p) +
      e₃ (fun p => Q₃ p + -P₃ p) = 0 := by
    rw [hadd₁ _ _ k₁ h₁, hadd₂ _ _ k₂ h₂, hadd₃ _ _ k₃ h₃]
    linarith
  have hnn : ∀ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C),
      0 ≤ (Q₁ p + -P₁ p) + (Q₂ p + -P₂ p) + (Q₃ p + -P₃ p) := fun p hp => by
    obtain ⟨r, hr, er⟩ := hmeet _ hsum p hp
    rw [er]
    have : (E ⟨r, hr⟩ : ℤ) ≤ E' ⟨r, hr⟩ := by exact_mod_cast hle ⟨r, hr⟩
    have h1 := hE ⟨r, hr⟩
    have h2 := hE' ⟨r, hr⟩
    simp only at h1 h2
    linarith
  have h3 := eq_zero_of_values h he d₁ d₂ d₃ hk hnn (hF q.2)
  have h1 := hE q
  have h2 := hE' q
  omega

/-- **Finitely many non-negative domains**: read on a finite set that meets every region, the
translates of a domain by sums of periodic domains with no negative multiplicity are finitely
many. -/
theorem finite_nonneg_domains
    (h : IsAdmissibleForPairings S A B C z (fun _ k => k = 0) (fun _ k => k = 0) (fun _ k => k = 0)
      f) (F : Finset M)
    (hF : ↑F ⊆ S \ (circleSet A ∪ circleSet B ∪ circleSet C))
    (hmeet : ∀ P, IsPeriodicSum S A B C z P →
      ∀ p ∈ S \ (circleSet A ∪ circleSet B ∪ circleSet C), ∃ q ∈ F, P p = P q)
    (D₀ : M → ℤ) :
    {E : F → ℕ | ∃ P, IsPeriodicSum S A B C z P ∧ ∀ q : F, (E q : ℤ) = D₀ q + P q}.Finite := by
  refine (finite_nonneg_domains_of_values h (e₁ := fun _ => 0) (e₂ := fun _ => 0)
    (e₃ := fun _ => 0) ⟨fun _ _ => ⟨rfl, neg_zero⟩, fun _ _ => ⟨rfl, neg_zero⟩,
      fun _ _ => ⟨rfl, neg_zero⟩⟩ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) F hF hmeet
    D₀ 0).subset ?_
  rintro E ⟨P, ⟨P₁, P₂, P₃, h₁, h₂, h₃, e⟩, hE⟩
  exact ⟨P₁, P₂, P₃, h₁, h₂, h₃, rfl, fun q => by rw [hE q, e]⟩

end FloerTheory.TriangleStepTests
